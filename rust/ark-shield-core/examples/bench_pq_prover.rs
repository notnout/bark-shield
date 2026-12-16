use std::time::Instant;

use rand::rngs::StdRng;
use rand::{RngCore, SeedableRng};

use ark_shield_core::cred_backend::{
    pq_serial_commit, pq_voucher_leaf, pq_voucher_nullifier, AnonCredentialBackend,
    HashStarkVoucherBackend, PqVoucherInputWitness, PqVoucherStarkStatement,
    TransparentRelationVerifier,
};
use ark_shield_core::secp_group::tagged_hash;
use ark_shield_core::whir_stark::voucher_circuit::{
    PqStarkProfile, PqVoucherPrivateWitness, WhirStarkVoucherProver,
};

fn rand32(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

/// Pure client-side single-proof PQ WHIR-STARK benchmark (isolates phone Peak RSS cleanly,
/// with zero verifier caches or Gaussian elimination rank tests in RAM!).
fn main() {
    let n_in: usize = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let mut rng = StdRng::seed_from_u64(0xB31C_2026);
    let mut backend = HashStarkVoucherBackend::new(TransparentRelationVerifier);
    let ctx = b"Mobile-Prover-Bench-Depth10";

    let mut chosen = Vec::new();
    for i in 0..550usize {
        let ser = rand32(&mut rng);
        let salt = rand32(&mut rng);
        let sc = pq_serial_commit(&ser, &salt);
        let amt = 100_000u64;
        let idx = backend
            .issue_value_credential(&mut rng, &sc, amt, ctx)
            .unwrap();
        if chosen.len() < n_in && (i == 42 || i == 411) {
            chosen.push((idx, amt, ser, salt));
        }
    }
    let root = backend.value_merkle_root();
    let total_in: u64 = chosen.iter().map(|x| x.1).sum();
    let pub_out = 50_000u64;
    let fee = 1_000u64;
    let chg_amt = total_in - pub_out - fee;
    let chg_sc = pq_serial_commit(&rand32(&mut rng), &rand32(&mut rng));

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
    let stmt = PqVoucherStarkStatement {
        merkle_root: root,
        nullifiers: chosen.iter().map(|x| pq_voucher_nullifier(&x.2)).collect(),
        public_out_sat: pub_out,
        fee_sat: fee,
        change_leaf_commits: vec![pq_voucher_leaf(chg_amt, &chg_sc)],
        context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[ctx]),
    };
    let wit = PqVoucherPrivateWitness {
        inputs,
        change_amounts: vec![chg_amt],
        change_serial_commits: vec![chg_sc],
    };
    drop(backend);

    let prover = WhirStarkVoucherProver::new(PqStarkProfile::Pq100);
    let t0 = Instant::now();
    let (proof, stats) = prover.prove_voucher_spend(&stmt, &wit).unwrap();
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[Pure Client Prover | n_in={}/n_chg=1/depth=10 | Pq100 QROM] log_w={} | proof={} B | prove={:.1} ms",
        n_in,
        stats.log_w,
        proof.len(),
        ms
    );
}
