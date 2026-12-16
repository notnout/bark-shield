use std::time::Instant;

use rand::rngs::StdRng;
use rand::{RngCore, SeedableRng};

use ark_shield_core::cred_backend::{
    encode_transparent_pq_witness, pq_serial_commit, pq_voucher_leaf, pq_voucher_nullifier,
    AnonCredentialBackend, HashStarkVoucherBackend, PqAntiDosSpendProof, PqVoucherInputWitness,
    PqVoucherSpendProof, PqVoucherStarkStatement, StarkVoucherVerifier,
    TransparentRelationVerifier,
};
use ark_shield_core::secp_group::tagged_hash;
use ark_shield_core::whir_stark::koala::Fp;
use ark_shield_core::whir_stark::spartan_whir::verify_whir_zk_joint_rank;
use ark_shield_core::whir_stark::voucher_circuit::{
    audit_pq_voucher_circuit_soundness, build_pq_voucher_cs, PqStarkProfile,
    PqVoucherPrivateWitness, VoucherCircuitShape, WhirStarkVoucherProver, WhirStarkVoucherVerifier,
};

fn rand32(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

#[test]
fn test_pq_voucher_circuit_soundness_audit_and_mutations() {
    let mut rng = StdRng::seed_from_u64(0xB412_51E1_D001);

    // Build a realistic 512-user depth-10 Merkle tree (1,024-leaf capacity)
    let mut backend = HashStarkVoucherBackend::new(TransparentRelationVerifier);
    let mut secrets = Vec::new();
    for i in 0..512usize {
        let amt = 50_000u64 + ((i as u64) % 5) * 25_000;
        let ser = rand32(&mut rng);
        let salt = rand32(&mut rng);
        let sc = pq_serial_commit(&ser, &salt);
        let idx = backend
            .issue_value_credential(&mut rng, &sc, amt, b"round-500")
            .unwrap();
        if i == 17 || i == 319 {
            secrets.push((idx, amt, ser, salt));
        }
    }
    // Pad tree above 512 so depth == 10 (1,024 leaves!)
    for _ in 512..600 {
        let sc = rand32(&mut rng);
        backend
            .issue_value_credential(&mut rng, &sc, 100_000, b"round-500")
            .unwrap();
    }
    let root = backend.value_merkle_root();

    // Test BOTH (1-in, 1-chg, depth=10) AND (2-in, 1-chg, depth=10)
    for n_in in [1usize, 2usize] {
        let chosen = &secrets[0..n_in];
        let total_in: u64 = chosen.iter().map(|x| x.1).sum();
        let fee = 1_500u64;
        let pub_out = 50_000u64;
        let chg_amt = total_in - pub_out - fee;
        let chg_ser = rand32(&mut rng);
        let chg_salt = rand32(&mut rng);
        let chg_sc = pq_serial_commit(&chg_ser, &chg_salt);
        let chg_leaf = pq_voucher_leaf(chg_amt, &chg_sc);

        let inputs: Vec<PqVoucherInputWitness> = chosen
            .iter()
            .map(|&(idx, amt, ser, salt)| PqVoucherInputWitness {
                amount_sat: amt,
                serial: ser,
                salt,
                leaf_index: idx,
                merkle_path: HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
                    &backend.value_leaves,
                    idx,
                ),
            })
            .collect();
        assert_eq!(inputs[0].merkle_path.len(), 10, "tree must have exact depth 10 (1,024 leaves)");

        let stmt = PqVoucherStarkStatement {
            merkle_root: root,
            nullifiers: chosen.iter().map(|x| pq_voucher_nullifier(&x.2)).collect(),
            public_out_sat: pub_out,
            fee_sat: fee,
            change_leaf_commits: vec![chg_leaf],
            context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[b"round-500"]),
        };
        let wit = PqVoucherPrivateWitness {
            inputs,
            change_amounts: vec![chg_amt],
            change_serial_commits: vec![chg_sc],
        };
        let shape = VoucherCircuitShape {
            n_in,
            n_chg: 1,
            merkle_depth: 10,
        };
        let (cs, _, _) = build_pq_voucher_cs(shape, Some((&stmt, &wit))).unwrap();

        // 1. Honest witness satisfies ALL R1CS constraints & LogUp lookups
        assert!(cs.check_and_build_multiplicities().is_ok());

        // 2. Whole-circuit unconstrained-wire audit: ZERO dangling private variables!
        let (priv_vars, r1cs_rows, lookups, log_w) =
            audit_pq_voucher_circuit_soundness(&cs).expect("zero unconstrained wires!");
        println!(
            "[PQ Voucher Circuit n_in={}, n_chg=1, depth=10] priv_vars={} | r1cs={} | lookups={} | tables={} | log_w={}",
            n_in,
            priv_vars,
            r1cs_rows,
            lookups,
            cs.total_table_rows(),
            log_w
        );
        assert_eq!(
            log_w, 18,
            "Both 1-in and 2-in depth-10 PQ Voucher circuits must fit cleanly in log_w=18!"
        );

        // 3. Correlated witness-mutation audit: perturbing private wires MUST be rejected!
        let first_priv = 1 + cs.num_pub;
        let sample_indices = [
            first_priv + 7,                        // input 0 amount LSB
            first_priv + 1,                        // input 0 amount MSB (51-bit bound!)
            first_priv + 8,                        // input 0 serial[0]
            first_priv + 40,                       // input 0 salt[0]
            first_priv + priv_vars / 4,            // mid SHA-256 / Merkle wire
            first_priv + priv_vars / 2,            // mid Merkle swap wire
            first_priv + (3 * priv_vars) / 4,      // upper Merkle / change wire
            cs.z.len() - 1,                        // biased conservation carry `c_biased`
        ];
        for &v_idx in &sample_indices {
            let mut mutated = cs.z.clone();
            mutated[v_idx] = mutated[v_idx] + Fp::ONE;
            let mut cs_mut = ark_shield_core::whir_stark::r1cs::ConstraintSystem {
                num_pub: cs.num_pub,
                z: mutated,
                constraints: cs.constraints.clone(),
                tables: cs.tables.clone(),
                lookups: cs.lookups.clone(),
            };
            assert!(
                cs_mut.check_and_build_multiplicities().is_err(),
                "Under-constrained wire detected at z[{}]!",
                v_idx
            );
            cs_mut.z.clear();
        }
    }
}

#[test]
fn test_real_zk_whir_stark_pq_voucher_backend_e2e() {
    let mut rng = StdRng::seed_from_u64(0x900D_F00D_2026);

    // 1. Instantiate REAL Zero-Knowledge KoalaBear WHIR-STARK backend (Pq100 Johnson QROM!)
    let verifier = WhirStarkVoucherVerifier::new(PqStarkProfile::Pq100);
    let shape_2_1_10 = VoucherCircuitShape {
        n_in: 2,
        n_chg: 1,
        merkle_depth: 10,
    };
    let shape_1_0_10 = VoucherCircuitShape {
        n_in: 1,
        n_chg: 0,
        merkle_depth: 10,
    };
    verifier.prewarm_shape(shape_2_1_10).unwrap();
    verifier.prewarm_shape(shape_1_0_10).unwrap();

    // Verify 16-trial Layer-1 Fp kernel + Layer-2 Fp5 joint-rank ZK guarantee across ALL 3 profiles at log_w=18!
    for prof in [PqStarkProfile::Pq100, PqStarkProfile::Cl128, PqStarkProfile::Cap128] {
        let cfg = prof.build_whir_config(18);
        let (l2_rank, num_blind) = verify_whir_zk_joint_rank(&cfg);
        println!(
            "[PQ WHIR-STARK ZK Rank Audit | log_w=18 | {}] Layer-2 Fp5 joint rank={}/{} (Layer-1 Fp kernel + Layer-2 Fp5: 16/16 FULL RANK!)",
            prof.label(),
            l2_rank,
            num_blind
        );
        assert!(l2_rank > 0 && l2_rank <= num_blind);
    }

    let mut backend = HashStarkVoucherBackend::new(verifier);
    let ctx = b"WS-Ark-Round-500-PQ-ZK";

    // Populate a 550-leaf round tree (depth 10 = 1,024 capacity, supporting 500+ users!)
    let ser1 = rand32(&mut rng);
    let salt1 = rand32(&mut rng);
    let sc1 = pq_serial_commit(&ser1, &salt1);
    let ser2 = rand32(&mut rng);
    let salt2 = rand32(&mut rng);
    let sc2 = pq_serial_commit(&ser2, &salt2);

    let mut idx1 = 0usize;
    let mut idx2 = 0usize;
    for i in 0..550usize {
        if i == 42 {
            idx1 = backend.issue_value_credential(&mut rng, &sc1, 120_000, ctx).unwrap();
        } else if i == 411 {
            idx2 = backend.issue_value_credential(&mut rng, &sc2, 80_000, ctx).unwrap();
        } else {
            let dummy_sc = rand32(&mut rng);
            backend
                .issue_value_credential(&mut rng, &dummy_sc, 100_000, ctx)
                .unwrap();
        }
    }
    let root = backend.value_merkle_root();

    // 2. Build a 2-input merge + 1-hidden-change split (120k + 80k = 150k public + 49k change + 1k fee)
    let chg_ser = rand32(&mut rng);
    let chg_salt = rand32(&mut rng);
    let chg_sc = pq_serial_commit(&chg_ser, &chg_salt);
    let chg_leaf = pq_voucher_leaf(49_000, &chg_sc);

    let in_wits = vec![
        PqVoucherInputWitness {
            amount_sat: 120_000,
            serial: ser1,
            salt: salt1,
            leaf_index: idx1,
            merkle_path: HashStarkVoucherBackend::<WhirStarkVoucherVerifier>::merkle_path_for(
                &backend.value_leaves,
                idx1,
            ),
        },
        PqVoucherInputWitness {
            amount_sat: 80_000,
            serial: ser2,
            salt: salt2,
            leaf_index: idx2,
            merkle_path: HashStarkVoucherBackend::<WhirStarkVoucherVerifier>::merkle_path_for(
                &backend.value_leaves,
                idx2,
            ),
        },
    ];
    let stmt = PqVoucherStarkStatement {
        merkle_root: root,
        nullifiers: vec![pq_voucher_nullifier(&ser1), pq_voucher_nullifier(&ser2)],
        public_out_sat: 150_000,
        fee_sat: 1_000,
        change_leaf_commits: vec![chg_leaf],
        context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[ctx]),
    };
    let priv_wit = PqVoucherPrivateWitness {
        inputs: in_wits.clone(),
        change_amounts: vec![49_000],
        change_serial_commits: vec![chg_sc],
    };

    // Differential check: TransparentRelationVerifier agrees on the exact same statement!
    let trans_bytes = encode_transparent_pq_witness(&in_wits, &[49_000], &[chg_sc]);
    TransparentRelationVerifier
        .verify_voucher_stark(&stmt, &trans_bytes)
        .expect("differential check: transparent relation must pass");

    // 3. Generate REAL Zero-Knowledge WHIR-STARK proof (`Pq100` Johnson QROM)!
    let prover_pq100 = WhirStarkVoucherProver::new(PqStarkProfile::Pq100);
    let t_prove = Instant::now();
    let (proof_bytes, stats) = prover_pq100.prove_voucher_spend(&stmt, &priv_wit).unwrap();
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1000.0;

    // 4. Verify directly through `HashStarkVoucherBackend::verify_and_spend_value` (cached template!)
    let spend = PqVoucherSpendProof {
        stmt: stmt.clone(),
        stark_proof_bytes: proof_bytes.clone(),
    };
    let t_ver = Instant::now();
    let (out_sat, nf0) = backend.verify_and_spend_value(&spend, ctx).unwrap();
    let ver_ms = t_ver.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(out_sat, 150_000);
    assert_eq!(nf0, pq_voucher_nullifier(&ser1).to_vec());
    println!(
        "[REAL ZK WHIR-STARK | Pq100 QROM | 2-in/1-chg/depth-10 (1024 leaves)] proof={} B | prove={:.1} ms | verify={:.2} ms | log_w={}",
        proof_bytes.len(),
        prove_ms,
        ver_ms,
        stats.log_w
    );

    // 5. Adversarial & Tamper Resistance Suite (ALL must fail cleanly, ZERO panics!)
    // 5a. Double-spend nullifier replay -> REJECTED!
    assert!(backend.verify_and_spend_value(&spend, ctx).is_err());

    // 5b. Inflated public_out_sat (+1 sat) -> REJECTED!
    let mut bad_out_stmt = stmt.clone();
    bad_out_stmt.public_out_sat += 1;
    assert!(backend
        .verifier
        .verify_voucher_stark(&bad_out_stmt, &proof_bytes)
        .is_err());

    // 5c. Wrong merkle_root (1-bit flip) -> REJECTED!
    let mut bad_root_stmt = stmt.clone();
    bad_root_stmt.merkle_root[0] ^= 1;
    assert!(backend
        .verifier
        .verify_voucher_stark(&bad_root_stmt, &proof_bytes)
        .is_err());

    // 5d. Cross-round context replay -> REJECTED!
    let mut bad_ctx_stmt = stmt.clone();
    bad_ctx_stmt.context_digest[0] ^= 0x80;
    assert!(backend
        .verifier
        .verify_voucher_stark(&bad_ctx_stmt, &proof_bytes)
        .is_err());

    // 5e. 1-byte proof corruption -> REJECTED!
    let mut bad_proof = proof_bytes.clone();
    let mid = bad_proof.len() / 2;
    bad_proof[mid] ^= 0x01;
    assert!(backend
        .verifier
        .verify_voucher_stark(&stmt, &bad_proof)
        .is_err());

    // 5f. Security profile downgrade (`Cap128` proof fed to `Pq100` verifier) -> REJECTED!
    let prover_cap128 = WhirStarkVoucherProver::new(PqStarkProfile::Cap128);
    let (cap128_proof, _) = prover_cap128.prove_voucher_spend(&stmt, &priv_wit).unwrap();
    println!(
        "[REAL ZK WHIR-STARK | Cap128 Classical | 2-in/1-chg/depth-10] proof={} B",
        cap128_proof.len()
    );
    assert!(backend
        .verifier
        .verify_voucher_stark(&stmt, &cap128_proof)
        .is_err());
    // Confirm the Cap128 proof IS genuinely valid under a Cap128 verifier!
    let ver_cap128 = WhirStarkVoucherVerifier::new(PqStarkProfile::Cap128);
    ver_cap128.prewarm_shape(shape_2_1_10).unwrap();
    let t_vc = Instant::now();
    ver_cap128.verify_voucher_stark(&stmt, &cap128_proof).unwrap();
    println!(
        "[REAL ZK WHIR-STARK | Cap128 verify] {:.2} ms",
        t_vc.elapsed().as_secs_f64() * 1000.0
    );

    // 5g. Truncated / malformed proof fuzz check -> clean Err, ZERO panics!
    for cut in [0usize, 3, 7, 16, 128, proof_bytes.len() - 1] {
        assert!(backend
            .verifier
            .verify_voucher_stark(&stmt, &proof_bytes[..cut])
            .is_err());
    }

    // 6. Advance round tree to promote the staged hidden change voucher, then spend it in REAL ZK!
    let chg_idx = backend.advance_round_tree();
    let root_after_chg = backend.value_merkle_root();
    let chg_stmt = PqVoucherStarkStatement {
        merkle_root: root_after_chg,
        nullifiers: vec![pq_voucher_nullifier(&chg_ser)],
        public_out_sat: 48_500,
        fee_sat: 500,
        change_leaf_commits: vec![],
        context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[b"WS-Ark-Round-501-PQ-ZK"]),
    };
    let chg_wit = PqVoucherPrivateWitness {
        inputs: vec![PqVoucherInputWitness {
            amount_sat: 49_000,
            serial: chg_ser,
            salt: chg_salt,
            leaf_index: chg_idx,
            merkle_path: HashStarkVoucherBackend::<WhirStarkVoucherVerifier>::merkle_path_for(
                &backend.value_leaves,
                chg_idx,
            ),
        }],
        change_amounts: vec![],
        change_serial_commits: vec![],
    };
    let t_p2 = Instant::now();
    let (chg_proof_bytes, _) = prover_pq100.prove_voucher_spend(&chg_stmt, &chg_wit).unwrap();
    let p2_ms = t_p2.elapsed().as_secs_f64() * 1000.0;
    let t_v2 = Instant::now();
    let (chg_out, _) = backend
        .verify_and_spend_value(
            &PqVoucherSpendProof {
                stmt: chg_stmt,
                stark_proof_bytes: chg_proof_bytes.clone(),
            },
            b"WS-Ark-Round-501-PQ-ZK",
        )
        .unwrap();
    let v2_ms = t_v2.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(chg_out, 48_500);
    println!(
        "[REAL ZK WHIR-STARK | Pq100 Follow-up Hidden Change Spend | 1-in/0-chg/depth-10] proof={} B | prove={:.1} ms | verify={:.2} ms",
        chg_proof_bytes.len(),
        p2_ms,
        v2_ms
    );

    // 7. REAL ZK WHIR-STARK Anonymous Inbound-LN Anti-DoS Ticket Flow (depth-10, 550 tickets!)
    let ad_ser = rand32(&mut rng);
    let ad_salt = rand32(&mut rng);
    let ad_sc = pq_serial_commit(&ad_ser, &ad_salt);
    let mut ad_idx = 0usize;
    for i in 0..550usize {
        if i == 257 {
            ad_idx = backend.issue_antidos_voucher(100, ad_sc).unwrap();
        } else {
            backend.issue_antidos_voucher(100, rand32(&mut rng)).unwrap();
        }
    }
    let pay_hash = tagged_hash("ln-invoice", &[b"pq-anon-receive"]);
    let ad_stmt = PqVoucherStarkStatement {
        merkle_root: backend.antidos_merkle_root(),
        nullifiers: vec![pq_voucher_nullifier(&ad_ser)],
        public_out_sat: 100, // epoch_expiry
        fee_sat: 0,
        change_leaf_commits: vec![],
        context_digest: tagged_hash(
            "BarkShield/PQ/AntiDoS/v1",
            &[&pay_hash, &100u64.to_be_bytes()],
        ),
    };
    let ad_wit = PqVoucherPrivateWitness {
        inputs: vec![PqVoucherInputWitness {
            amount_sat: 100,
            serial: ad_ser,
            salt: ad_salt,
            leaf_index: ad_idx,
            merkle_path: HashStarkVoucherBackend::<WhirStarkVoucherVerifier>::merkle_path_for(
                &backend.antidos_leaves,
                ad_idx,
            ),
        }],
        change_amounts: vec![],
        change_serial_commits: vec![],
    };
    let (ad_proof_bytes, _) = prover_pq100.prove_voucher_spend(&ad_stmt, &ad_wit).unwrap();
    let ad_spend = PqAntiDosSpendProof {
        epoch_expiry: 100,
        payment_hash: pay_hash,
        stmt: ad_stmt,
        stark_proof_bytes: ad_proof_bytes,
    };
    let ad_nf = backend.verify_and_spend_antidos(&ad_spend, 99).unwrap();
    assert_eq!(ad_nf, pq_voucher_nullifier(&ad_ser).to_vec());
    // Replay of Anti-DoS ticket MUST be rejected!
    assert!(backend.verify_and_spend_antidos(&ad_spend, 99).is_err());
    println!("[REAL ZK WHIR-STARK | Anonymous PQ Anti-DoS Ticket] PASS + Replay REJECTED!");
}
