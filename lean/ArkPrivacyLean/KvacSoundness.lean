/-
  ArkPrivacyLean.KvacSoundness
  ============================
  Crypto-agile algebraic formal verification of CMZ14 / WabiSabi Algebraic MACs (`MAC_GGM`),
  parameterized over ANY `PrimeGroup G q` — automatically covering BOTH:
    - `secp256k1` (`q = SECP_N`, Bitcoin mainnet `bark` today), AND
    - `NIST P-521` (`q = P521_N`, drop-in larger-curve backend usable off-chain immediately).

  What IS formally proved here (pure Lean 4, zero `sorry`, zero `native_decide`):
    - Algebraic completeness of blind MAC issuance (`blind_issue_decrypt_exact`) and
      MAC re-randomization (`rerandomize_preserves_mac`).
    - Exact algebraic `Show` verification equivalence (`kvac_show_exact_iff`).
    - Homomorphic Pedersen summation & exact `Nat` value conservation without wraparound
      (`pedersen_sum_homomorphic`, `ws_ark_pedersen_balance_exact_nat`, plus `secp256k1` / `P-521`).
    - Deterministic nullifier consistency (`nullifier_prevents_double_spend`).
    - Information-theoretic Pedersen hiding equivalence (`pedersen_perfect_hiding_equiv`)
      and `Show` blinding injectivity (`show_blinding_injective`).
    - 9-equation Issuer Honest-Issuance Sigma protocol algebraic completeness and
      extracted-witness key binding (`honest_issue_sigma_9eq_complete`,
      `honest_issue_nizk_binds_issuer_keys`, `honest_issue_extracted_mac_exact`).

  What is NOT proved in this algebraic module:
    - Cryptographic unforgeability of `MAC_GGM` (which relies on GGM / AGM assumptions),
    - DDH computational hiding of Phase-1 ElGamal ciphertexts,
    - Random-oracle Fiat-Shamir forking-lemma witness extraction for the Sigma NIZK.
-/

import ArkPrivacyLean.Group

namespace ArkPrivacy.Kvac

open PrimeGroup

/-- Public NUMS generators for CMZ14 KVAC (`G = gen`, `H`, `H_nf` independent). -/
structure KvacGens (q : Nat) [ValidGroupOrder q] (G : Type) [PrimeGroup G q] where
  h : G
  hNf : G

/-- Issuer secret key `(x0, x1, x2, x0_blind)` for 2-attribute CMZ14 `MAC_GGM`. -/
structure IssuerSecretKey (q : Nat) where
  x0 : Scalar q
  x1 : Scalar q
  x2 : Scalar q
  x0Blind : Scalar q

/-- Issuer public parameters `(C_x0, X1, X2)`. -/
structure IssuerPublicParams (G : Type) where
  cX0 : G
  x1Pub : G
  x2Pub : G

def derivePublicParams {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (sk : IssuerSecretKey q) : IssuerPublicParams G where
  cX0 := add (smul sk.x0 gen) (smul sk.x0Blind gens.h)
  x1Pub := smul sk.x1 gens.h
  x2Pub := smul sk.x2 gens.h

/-- A CMZ14 `MAC_GGM` tag `(U, U')` over attributes `(m1, m2)`. -/
structure Mac (G : Type) where
  u : G
  uPrime : G

/-- Predicate: `(U, U')` is a valid CMZ14 MAC on `(m1, m2)` under `sk`. -/
def validMac {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (sk : IssuerSecretKey q) (m1 m2 : Scalar q) (mac : Mac G) : Prop :=
  mac.u ≠ zero ∧
  mac.uPrime = smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) mac.u

/-- ElGamal ciphertext encrypting attribute `m` under user ephemeral key `K = k * G`. -/
structure ElGamalCt (G : Type) where
  c1 : G
  c2 : G

def elGamalEncrypt {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (userPk : G) (m r : Scalar q) : ElGamalCt G where
  c1 := smul r gen
  c2 := add (smul m gen) (smul r userPk)

/-- Issuer's blind MAC response `(U, E1_tilde, E2_tilde)` using fresh nonce `b`. -/
structure BlindIssueResp (G : Type) where
  u : G
  e1Tilde : G
  e2Tilde : G

def issuerBlindIssue {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (sk : IssuerSecretKey q) (userPk : G) (b rIss : Scalar q)
    (ct1 ct2 : ElGamalCt G) : BlindIssueResp G where
  u := smul b gen
  e1Tilde := add (smul rIss gen) (smul b (add (smul sk.x1 ct1.c1) (smul sk.x2 ct2.c1)))
  e2Tilde := add (smul rIss userPk)
                 (smul b (add (smul sk.x0 gen) (add (smul sk.x1 ct1.c2) (smul sk.x2 ct2.c2))))

/-- User decrypts the blind MAC using ephemeral secret `k`. -/
def userUnblindMac {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (k : Scalar q) (resp : BlindIssueResp G) : Mac G where
  u := resp.u
  uPrime := sub resp.e2Tilde (smul k resp.e1Tilde)

/--
  **Theorem 1 (CMZ14 Blind Issuance Exactness — Generic over `PrimeGroup q G`):**
  Holds identically for `secp256k1` (`q = SECP_N`) and `NIST P-521` (`q = P521_N`).
-/
theorem blind_issue_decrypt_exact {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (sk : IssuerSecretKey q) (b rIss k m1 m2 r1 r2 : Scalar q)
    (hb : smul b (gen : G) ≠ zero) :
    let userPk := smul k (gen : G)
    let ct1 := elGamalEncrypt userPk m1 r1
    let ct2 := elGamalEncrypt userPk m2 r2
    let resp := issuerBlindIssue sk userPk b rIss ct1 ct2
    validMac sk m1 m2 (userUnblindMac k resp) := by
  dsimp only [validMac, userUnblindMac, issuerBlindIssue, elGamalEncrypt]
  refine ⟨hb, ?_⟩
  have hRIss : smul k (smul rIss (gen : G)) = smul rIss (smul k (gen : G)) := by
    rw [← smul_mul, ← smul_mul, Scalar.mul_comm]
  have hE1 : smul k (add (smul rIss (gen : G))
        (smul b (add (smul sk.x1 (smul r1 (gen : G))) (smul sk.x2 (smul r2 gen)))))
      = add (smul rIss (smul k gen))
            (add (smul b (smul sk.x1 (smul r1 (smul k gen))))
                 (smul b (smul sk.x2 (smul r2 (smul k gen))))) := by
    rw [smul_add_point, hRIss, smul_add_point, smul_add_point]
    congr 1
    congr 1
    · rw [← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul]
      congr 1
      rw [Scalar.mul_comm k b, Scalar.mul_assoc b k sk.x1, Scalar.mul_comm k sk.x1,
          ← Scalar.mul_assoc b sk.x1 k, Scalar.mul_assoc (b * sk.x1) k r1,
          Scalar.mul_comm k r1, ← Scalar.mul_assoc]
    · rw [← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul]
      congr 1
      rw [Scalar.mul_comm k b, Scalar.mul_assoc b k sk.x2, Scalar.mul_comm k sk.x2,
          ← Scalar.mul_assoc b sk.x2 k, Scalar.mul_assoc (b * sk.x2) k r2,
          Scalar.mul_comm k r2, ← Scalar.mul_assoc]
  have hE2 : add (smul rIss (smul k (gen : G)))
        (smul b (add (smul sk.x0 (gen : G))
          (add (smul sk.x1 (add (smul m1 gen) (smul r1 (smul k gen))))
               (smul sk.x2 (add (smul m2 gen) (smul r2 (smul k gen)))))))
      = add (smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) (smul b gen))
            (add (smul rIss (smul k gen))
              (add (smul b (smul sk.x1 (smul r1 (smul k gen))))
                   (smul b (smul sk.x2 (smul r2 (smul k gen)))))) := by
    rw [smul_add_point, smul_add_point, smul_add_point, smul_add_point,
        smul_add_point, smul_add_point]
    have hCore : smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) (smul b (gen : G)) =
        add (smul b (smul sk.x0 gen))
            (add (smul b (smul sk.x1 (smul m1 gen))) (smul b (smul sk.x2 (smul m2 gen)))) := by
      rw [smul_add_scalar, smul_add_scalar, add_assoc]
      congr 1
      · rw [← smul_mul, ← smul_mul, Scalar.mul_comm]
      · congr 1
        · rw [← smul_mul, ← smul_mul, ← smul_mul, Scalar.mul_comm (sk.x1 * m1) b, Scalar.mul_assoc]
        · rw [← smul_mul, ← smul_mul, ← smul_mul, Scalar.mul_comm (sk.x2 * m2) b, Scalar.mul_assoc]
    rw [hCore]
    have hRearrange : ∀ (r a b1 c1 b2 c2 : G),
        add r (add a (add (add b1 c1) (add b2 c2))) =
        add (add a (add b1 b2)) (add r (add c1 c2)) := by
      intro r a b1 c1 b2 c2
      have hMid : add (add b1 c1) (add b2 c2) = add (add b1 b2) (add c1 c2) := by
        rw [add_assoc, ← add_assoc c1 b2 c2, add_comm c1 b2, add_assoc b2 c1 c2, ← add_assoc]
      rw [hMid, ← add_assoc a, ← add_assoc r, add_comm r (add a (add b1 b2)), add_assoc]
    exact hRearrange _ _ _ _ _ _
  rw [hE1, hE2, add_sub_cancel]

/-- Re-randomize a MAC `(U, U')` by multiplying both components by scalar `t`. -/
def rerandomizeMac {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (t : Scalar q) (mac : Mac G) : Mac G where
  u := smul t mac.u
  uPrime := smul t mac.uPrime

/-- **Theorem 2 (Re-Randomization Preserves MAC Validity — Generic over `PrimeGroup q G`).** -/
theorem rerandomize_preserves_mac {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (sk : IssuerSecretKey q) (m1 m2 t : Scalar q) (mac : Mac G)
    (hValid : validMac sk m1 m2 mac) (htU : smul t mac.u ≠ zero) :
    validMac sk m1 m2 (rerandomizeMac t mac) := by
  refine ⟨htU, ?_⟩
  dsimp [rerandomizeMac]
  rw [hValid.2, ← smul_mul, ← smul_mul, Scalar.mul_comm]

/-- A randomized CMZ14 credential presentation sent to the ASP in `Show`. -/
structure Presentation (G : Type) where
  uBar : G
  cM1 : G
  cM2 : G
  cUPrime : G
  nullifier : G
  pedersenVal : G

def buildPresentation {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (mac : Mac G) (m1 m2 z1 z2 r rho : Scalar q) : Presentation G where
  uBar := mac.u
  cM1 := add (smul m1 mac.u) (smul z1 gens.h)
  cM2 := add (smul m2 mac.u) (smul z2 gens.h)
  cUPrime := add mac.uPrime (smul r gen)
  nullifier := smul m2 gens.hNf
  pedersenVal := add (smul m1 gen) (smul rho gens.h)

def verifierCheckPoint {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (sk : IssuerSecretKey q) (pres : Presentation G) : G :=
  sub (add (smul sk.x0 pres.uBar) (add (smul sk.x1 pres.cM1) (smul sk.x2 pres.cM2)))
      pres.cUPrime

def proverTargetPoint {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (pp : IssuerPublicParams G) (z1 z2 r : Scalar q) : G :=
  sub (add (smul z1 pp.x1Pub) (smul z2 pp.x2Pub)) (smul r gen)

/--
  **Theorem 3 (CMZ14 `Show` Algebraic Verification Equivalence — Generic over `PrimeGroup G q`):**
  Proves the exact algebraic equivalence that the verifier's check point matches the
  prover's target point iff `mac.uPrime = (x0 + x1 * m1 + x2 * m2) * mac.u`.
  (Cryptographic unforgeability of `MAC_GGM` itself rests on GGM/AGM outside this algebraic proof.)
-/
theorem kvac_show_exact_iff {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (sk : IssuerSecretKey q) (mac : Mac G)
    (m1 m2 z1 z2 r rho : Scalar q) :
    let pp := derivePublicParams gens sk
    let pres := buildPresentation gens mac m1 m2 z1 z2 r rho
    verifierCheckPoint sk pres = proverTargetPoint pp z1 z2 r ↔
    mac.uPrime = smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) mac.u := by
  dsimp only [derivePublicParams, buildPresentation, verifierCheckPoint, proverTargetPoint]
  let M : G := smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) mac.u
  let Z : G := add (smul z1 (smul sk.x1 gens.h)) (smul z2 (smul sk.x2 gens.h))
  have hLHS : add (smul sk.x0 mac.u)
        (add (smul sk.x1 (add (smul m1 mac.u) (smul z1 gens.h)))
             (smul sk.x2 (add (smul m2 mac.u) (smul z2 gens.h))))
      = add M Z := by
    rw [smul_add_point, smul_add_point]
    have hM : M = add (smul sk.x0 mac.u)
        (add (smul sk.x1 (smul m1 mac.u)) (smul sk.x2 (smul m2 mac.u))) := by
      dsimp only [M]
      rw [smul_add_scalar, smul_add_scalar, add_assoc]
      congr 1; congr 1
      · rw [smul_mul]
      · rw [smul_mul]
    have hZ : Z = add (smul sk.x1 (smul z1 gens.h)) (smul sk.x2 (smul z2 gens.h)) := by
      dsimp only [Z]
      congr 1
      · rw [← smul_mul, ← smul_mul, Scalar.mul_comm]
      · rw [← smul_mul, ← smul_mul, Scalar.mul_comm]
    rw [hM, hZ]
    have hRearrange : ∀ (a b1 c1 b2 c2 : G),
        add a (add (add b1 c1) (add b2 c2)) = add (add a (add b1 b2)) (add c1 c2) := by
      intro a b1 c1 b2 c2
      have hMid : add (add b1 c1) (add b2 c2) = add (add b1 b2) (add c1 c2) := by
        rw [add_assoc, ← add_assoc c1 b2 c2, add_comm c1 b2, add_assoc b2 c1 c2, ← add_assoc]
      rw [hMid, ← add_assoc]
    exact hRearrange _ _ _ _ _
  rw [hLHS]
  change sub (add M Z) (add mac.uPrime (smul r gen)) = sub Z (smul r gen) ↔ mac.uPrime = M
  constructor
  · intro hEq
    have h1 : add (sub (add M Z) (add mac.uPrime (smul r gen))) (add mac.uPrime (smul r gen)) =
        add (sub Z (smul r gen)) (add mac.uPrime (smul r gen)) := congrArg (fun p => add p _) hEq
    rw [sub_add_cancel] at h1
    have hR : add (sub Z (smul r gen)) (add mac.uPrime (smul r gen)) = add mac.uPrime Z := by
      rw [add_comm mac.uPrime (smul r gen), ← add_assoc, sub_add_cancel, add_comm]
    rw [hR] at h1
    exact (add_right_cancel h1).symm
  · intro hMac
    rw [← hMac]
    apply add_right_cancel (z := add mac.uPrime (smul r gen))
    rw [sub_add_cancel]
    have hR : add (sub Z (smul r gen)) (add mac.uPrime (smul r gen)) = add mac.uPrime Z := by
      rw [add_comm mac.uPrime (smul r gen), ← add_assoc, sub_add_cancel, add_comm]
    rw [hR]

/-- Pedersen commitment to a satoshi value `v` with blinding `rho`. -/
def pedersenCommit {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (hGen : G) (v : Nat) (rho : Scalar q) : G :=
  add (smul (Scalar.ofNat v) gen) (smul rho hGen)

def pointSum {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q] (ps : List G) : G :=
  ps.foldl add zero

private theorem foldl_add_point_shift {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (ps : List G) (init : G) :
    ps.foldl add init = add init (ps.foldl add zero) := by
  induction ps generalizing init with
  | nil => simp [add_zero]
  | cons p rest ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (add init p), ih p, add_assoc]

theorem pedersen_sum_homomorphic {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (hGen : G) (items : List (Nat × Scalar q)) :
    pointSum (items.map (fun p => pedersenCommit hGen p.1 p.2)) =
    add (smul (Scalar.ofNat (listSum (items.map Prod.fst))) gen)
        (smul (items.foldl (fun acc p => acc + p.2) 0) hGen) := by
  unfold pointSum listSum
  induction items with
  | nil =>
    simp only [List.map_nil, List.foldl_nil]
    have h0 : Scalar.ofNat (q := q) 0 = (0 : Scalar q) := rfl
    rw [h0, smul_zero, smul_zero, zero_add]
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons, zero_add, Scalar.zero_add, Nat.zero_add]
    rw [foldl_add_point_shift, ih]
    have hNatShift : ∀ (init : Nat) (ns : List Nat),
        ns.foldl (· + ·) init = init + ns.foldl (· + ·) 0 := by
      intro init ns
      induction ns generalizing init with
      | nil => simp
      | cons n rest ihn =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihn (init + n), ihn n, Nat.add_assoc]
    have hScShift : ∀ (init : Scalar q) (ls : List (Nat × Scalar q)),
        ls.foldl (fun acc p => acc + p.2) init =
        init + ls.foldl (fun acc p => acc + p.2) 0 := by
      intro init ls
      induction ls generalizing init with
      | nil => simp [Scalar.add_zero]
      | cons x xs ihx =>
        simp only [List.foldl_cons, Scalar.zero_add]
        rw [ihx (init + x.2), ihx x.2, Scalar.add_assoc]
    rw [hNatShift hd.1 (tl.map Prod.fst), Scalar.ofNat_add, hScShift hd.2 tl]
    unfold pedersenCommit
    rw [smul_add_scalar, smul_add_scalar]
    rw [add_assoc, ← add_assoc (smul hd.2 hGen), add_comm (smul hd.2 hGen), add_assoc, ← add_assoc]

/-- **Theorem 4 (WS-Ark Exact Satoshi Conservation — Generic over `PrimeGroup q G`).** -/
theorem ws_ark_pedersen_balance_exact_nat {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (hGen : G)
    (ins outs : List (Nat × Scalar q)) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ p ∈ ins, p.1 < VALUE_BOUND)
    (hOutBound : ∀ p ∈ outs, p.1 < VALUE_BOUND)
    (hFeeBound : fee < VALUE_BOUND)
    (hBlindEq : ins.foldl (fun acc p => acc + p.2) 0 = outs.foldl (fun acc p => acc + p.2) 0)
    (hCommitEq : pointSum (ins.map (fun p => pedersenCommit hGen p.1 p.2)) =
                 add (pointSum (outs.map (fun p => pedersenCommit hGen p.1 p.2)))
                     (smul (Scalar.ofNat fee) gen)) :
    listSum (ins.map Prod.fst) = listSum (outs.map Prod.fst) + fee := by
  rw [pedersen_sum_homomorphic, pedersen_sum_homomorphic] at hCommitEq
  rw [hBlindEq] at hCommitEq
  have hRearr : add (add (smul (Scalar.ofNat (listSum (outs.map Prod.fst))) gen)
                         (smul (outs.foldl (fun acc p => acc + p.2) 0) hGen))
                    (smul (Scalar.ofNat fee) gen) =
      add (smul (Scalar.ofNat (listSum (outs.map Prod.fst) + fee)) gen)
          (smul (outs.foldl (fun acc p => acc + p.2) 0) hGen) := by
    rw [Scalar.ofNat_add, smul_add_scalar]
    rw [add_assoc, add_comm (smul (outs.foldl (fun acc p => acc + p.2) 0) hGen), ← add_assoc]
  rw [hRearr] at hCommitEq
  have hGenEq := add_right_cancel hCommitEq
  have hScEq := gen_inj _ _ hGenEq
  apply mod_q_balance_implies_exact_nat_balance q (ins.map Prod.fst) (outs.map Prod.fst) fee
  · simpa using hInLen
  · simpa using hOutLen
  · intro v hv
    rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
    exact hInBound p hp
  · intro v hv
    rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
    exact hOutBound p hp
  · exact hFeeBound
  · exact hScEq

/--
  **Theorem 5 (Deterministic Nullifier Uniqueness — Generic over `PrimeGroup G q`):**
  Any two `Show` presentations derived from the same serial `s` emit the identical
  nullifier point `s * H_nf`, regardless of MAC re-randomization or blinding scalars.
  (Double-spend prevention follows once the verifier rejects duplicate nullifiers.)
-/
theorem nullifier_prevents_double_spend {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (mac1 mac2 : Mac G)
    (m1a m1b s z1a z2a ra rhoa z1b z2b rb rhob : Scalar q) :
    (buildPresentation gens mac1 m1a s z1a z2a ra rhoa).nullifier =
    (buildPresentation gens mac2 m1b s z1b z2b rb rhob).nullifier := by
  rfl

/-- **Theorem 6 (Perfect Hiding / HNDL-Resistance of CMZ14 `Show` & Pedersen Commitments):**
    Even for an **unbounded quantum adversary** who knows the discrete log `d_H` of `H = d_H * G`,
    for ANY two candidate values `m1, m1'` and ANY commitment point `C = m1*G + rho*H`, there
    exists an exact blinding scalar `rho'` producing the IDENTICAL point `C` (given `d_H` invertible)!
    And the blinding map `(z1, z2, r) ↦ (C_m1, C_m2, C_u')` is injective!
    (Contrast with Phase-1 ElGamal ciphertexts, which are only computationally hiding under DDH —
     motivating our P-521 immediate off-chain hardening and Hash-Merkle + WHIR-STARK PQ backend!) -/
theorem pedersen_perfect_hiding_equiv {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (dH dHInv : Scalar q) (hInv : dH * dHInv = 1)
    (m1 m1' rho : Scalar q) :
    let hGen : G := smul dH gen
    let rho' := rho + (m1 - m1') * dHInv
    add (smul m1 gen) (smul rho hGen) = add (smul m1' gen) (smul rho' hGen) := by
  dsimp only
  rw [smul_add_scalar, ← smul_mul, ← smul_mul]
  have h1 : (m1 - m1') * dHInv * dH = m1 - m1' := by
    rw [Scalar.mul_assoc, Scalar.mul_comm dHInv dH, hInv, Scalar.mul_one]
  rw [h1, ← smul_add_scalar, ← smul_add_scalar, ← smul_add_scalar]
  congr 1
  rw [Scalar.add_comm (rho * dH), ← Scalar.add_assoc, Scalar.add_comm m1' (m1 - m1'),
      Scalar.sub_add_cancel]

theorem show_blinding_injective {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (hGen : G) (hGenInj : ∀ a b : Scalar q, smul a hGen = smul b hGen → a = b)
    (uBar uBarPrime : G) (m1 m2 : Scalar q)
    (z1 z2 r z1' z2' r' : Scalar q)
    (h1 : add (smul m1 uBar) (smul z1 hGen) = add (smul m1 uBar) (smul z1' hGen))
    (h2 : add (smul m2 uBar) (smul z2 hGen) = add (smul m2 uBar) (smul z2' hGen))
    (h3 : add uBarPrime (smul r gen) = add uBarPrime (smul r' gen)) :
    z1 = z1' ∧ z2 = z2' ∧ r = r' := by
  have cancelL : ∀ a x y : G, add a x = add a y → x = y := by
    intro a x y h
    rw [add_comm a x, add_comm a y] at h
    exact add_right_cancel h
  refine ⟨hGenInj _ _ (cancelL _ _ _ h1), hGenInj _ _ (cancelL _ _ _ h2), gen_inj _ _ (cancelL _ _ _ h3)⟩

/-! ### 9-Equation Issuer Honest-Issuance Sigma Protocol & Key-Binding Extraction Algebra -/

/-- Statement points published in the issuer's blind-issuance response. -/
structure HonestIssueStatement (G : Type) where
  u : G
  pCx0 : G
  pX1 : G
  pX2 : G
  e1Tilde : G
  e2Tilde : G

/-- The 9 Sigma protocol commitment announcements `(t_u, t_b_cx0, t_b_x1, t_b_x2, t_cx0, t_x1, t_x2, t_e1, t_e2)`. -/
structure HonestIssueAnnouncements (G : Type) where
  tU : G
  tBCx0 : G
  tBX1 : G
  tBX2 : G
  tCx0 : G
  tX1 : G
  tX2 : G
  tE1 : G
  tE2 : G

/-- Prover's 6 Schnorr responses `(s_b, s_bx0, s_bx1, s_bx2, s_bx0_blind, s_r_iss)`. -/
structure HonestIssueResponses (q : Nat) where
  sB : Scalar q
  sBx0 : Scalar q
  sBx1 : Scalar q
  sBx2 : Scalar q
  sBx0Blind : Scalar q
  sRIss : Scalar q

/-- Recompute the 9 verifier announcement equations from `(pp, userPk, ct1, ct2, stmt, chal, resp)`. -/
def verifyHonestIssueAnnouncements {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (pp : IssuerPublicParams G)
    (userPk : G) (ct1 ct2 : ElGamalCt G) (stmt : HonestIssueStatement G)
    (chal : Scalar q) (resp : HonestIssueResponses q) : HonestIssueAnnouncements G where
  tU := sub (smul resp.sB gen) (smul chal stmt.u)
  tBCx0 := sub (smul resp.sB pp.cX0) (smul chal stmt.pCx0)
  tBX1 := sub (smul resp.sB pp.x1Pub) (smul chal stmt.pX1)
  tBX2 := sub (smul resp.sB pp.x2Pub) (smul chal stmt.pX2)
  tCx0 := sub (add (smul resp.sBx0 gen) (smul resp.sBx0Blind gens.h)) (smul chal stmt.pCx0)
  tX1 := sub (smul resp.sBx1 gens.h) (smul chal stmt.pX1)
  tX2 := sub (smul resp.sBx2 gens.h) (smul chal stmt.pX2)
  tE1 := sub (add (smul resp.sRIss gen)
                  (add (smul resp.sBx1 ct1.c1) (smul resp.sBx2 ct2.c1)))
             (smul chal stmt.e1Tilde)
  tE2 := sub (add (smul resp.sRIss userPk)
                  (add (smul resp.sBx0 gen) (add (smul resp.sBx1 ct1.c2) (smul resp.sBx2 ct2.c2))))
             (smul chal stmt.e2Tilde)

private theorem sigma_1_cancel {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (w c v : Scalar q) (P : G) :
    sub (smul (w + c * v) P) (smul c (smul v P)) = smul w P := by
  rw [smul_add_scalar, ← smul_mul, add_sub_cancel]

private theorem sigma_2_cancel {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (w1 w2 c v1 v2 : Scalar q) (P1 P2 : G) :
    sub (add (smul (w1 + c * v1) P1) (smul (w2 + c * v2) P2))
        (smul c (add (smul v1 P1) (smul v2 P2))) =
    add (smul w1 P1) (smul w2 P2) := by
  rw [smul_add_scalar, smul_add_scalar, smul_add_point, ← smul_mul, ← smul_mul]
  have hSwap :
      add (add (smul w1 P1) (smul (c * v1) P1)) (add (smul w2 P2) (smul (c * v2) P2)) =
      add (add (smul w1 P1) (smul w2 P2)) (add (smul (c * v1) P1) (smul (c * v2) P2)) := by
    rw [add_assoc, ← add_assoc (smul (c * v1) P1) (smul w2 P2) (smul (c * v2) P2),
        add_comm (smul (c * v1) P1) (smul w2 P2),
        add_assoc (smul w2 P2) (smul (c * v1) P1) (smul (c * v2) P2), ← add_assoc]
  rw [hSwap, add_sub_cancel]

private theorem sigma_3_cancel {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (w0 w1 w2 c v0 v1 v2 : Scalar q) (P0 P1 P2 : G) :
    sub (add (smul (w0 + c * v0) P0) (add (smul (w1 + c * v1) P1) (smul (w2 + c * v2) P2)))
        (smul c (add (smul v0 P0) (add (smul v1 P1) (smul v2 P2)))) =
    add (smul w0 P0) (add (smul w1 P1) (smul w2 P2)) := by
  rw [smul_add_scalar, smul_add_scalar, smul_add_scalar,
      smul_add_point, smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul]
  let A0 := smul w0 P0
  let B0 := smul (c * v0) P0
  let A1 := smul w1 P1
  let B1 := smul (c * v1) P1
  let A2 := smul w2 P2
  let B2 := smul (c * v2) P2
  have h2 : add (add A1 B1) (add A2 B2) = add (add A1 A2) (add B1 B2) := by
    rw [add_assoc, ← add_assoc B1 A2 B2, add_comm B1 A2, add_assoc A2 B1 B2, ← add_assoc]
  have h3 : add (add A0 B0) (add (add A1 A2) (add B1 B2)) =
      add (add A0 (add A1 A2)) (add B0 (add B1 B2)) := by
    rw [add_assoc, ← add_assoc B0 (add A1 A2) (add B1 B2),
        add_comm B0 (add A1 A2),
        add_assoc (add A1 A2) B0 (add B1 B2), ← add_assoc]
  change sub (add (add A0 B0) (add (add A1 B1) (add A2 B2))) (add B0 (add B1 B2)) =
    add A0 (add A1 A2)
  rw [h2, h3, add_sub_cancel]

private theorem sigma_4_cancel {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (wr w0 w1 w2 c vr v0 v1 v2 : Scalar q) (PR P0 P1 P2 : G) :
    sub (add (smul (wr + c * vr) PR)
             (add (smul (w0 + c * v0) P0) (add (smul (w1 + c * v1) P1) (smul (w2 + c * v2) P2))))
        (smul c (add (smul vr PR) (add (smul v0 P0) (add (smul v1 P1) (smul v2 P2))))) =
    add (smul wr PR) (add (smul w0 P0) (add (smul w1 P1) (smul w2 P2))) := by
  rw [smul_add_scalar, smul_add_scalar, smul_add_scalar, smul_add_scalar,
      smul_add_point, smul_add_point, smul_add_point,
      ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul]
  let AR := smul wr PR; let BR := smul (c * vr) PR
  let A0 := smul w0 P0; let B0 := smul (c * v0) P0
  let A1 := smul w1 P1; let B1 := smul (c * v1) P1
  let A2 := smul w2 P2; let B2 := smul (c * v2) P2
  have h2 : add (add A1 B1) (add A2 B2) = add (add A1 A2) (add B1 B2) := by
    rw [add_assoc, ← add_assoc B1 A2 B2, add_comm B1 A2, add_assoc A2 B1 B2, ← add_assoc]
  have h3 : add (add A0 B0) (add (add A1 A2) (add B1 B2)) =
      add (add A0 (add A1 A2)) (add B0 (add B1 B2)) := by
    rw [add_assoc, ← add_assoc B0 (add A1 A2) (add B1 B2),
        add_comm B0 (add A1 A2),
        add_assoc (add A1 A2) B0 (add B1 B2), ← add_assoc]
  have h4 : add (add AR BR) (add (add A0 (add A1 A2)) (add B0 (add B1 B2))) =
      add (add AR (add A0 (add A1 A2))) (add BR (add B0 (add B1 B2))) := by
    rw [add_assoc, ← add_assoc BR (add A0 (add A1 A2)) (add B0 (add B1 B2)),
        add_comm BR (add A0 (add A1 A2)),
        add_assoc (add A0 (add A1 A2)) BR (add B0 (add B1 B2)), ← add_assoc]
  change sub (add (add AR BR) (add (add A0 B0) (add (add A1 B1) (add A2 B2))))
             (add BR (add B0 (add B1 B2))) = add AR (add A0 (add A1 A2))
  rw [h2, h3, h4, add_sub_cancel]

/--
  **Theorem 7 (9-Equation Issuer Honest-Issuance Sigma Completeness):**
  An honest issuer holding `sk` with `pp = derivePublicParams gens sk`, nonce `b`,
  fresh ElGamal re-randomization scalar `rIss`, scaled secrets
  `(bx0, bx1, bx2, bx0Blind) = (b*x0, b*x1, b*x2, b*x0Blind)`,
  and commitment nonces `(wb, wBx0, wBx1, wBx2, wBx0b, wRIss)` produces responses that
  reconstruct ALL 9 verifier announcement equations identically for any challenge `chal`.
  (Scope: algebraic completeness of the 9-equation Sigma verifier; Fiat-Shamir
  soundness relies on ROM special soundness outside this algebraic module.)
-/
theorem honest_issue_sigma_9eq_complete
    {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (sk : IssuerSecretKey q)
    (userPk : G) (ct1 ct2 : ElGamalCt G)
    (b rIss wb wBx0 wBx1 wBx2 wBx0b wRIss chal : Scalar q) :
    let pp := derivePublicParams gens sk
    let bx0 := b * sk.x0
    let bx1 := b * sk.x1
    let bx2 := b * sk.x2
    let bx0Blind := b * sk.x0Blind
    let stmt : HonestIssueStatement G :=
      { u := smul b gen
        pCx0 := smul b pp.cX0
        pX1 := smul b pp.x1Pub
        pX2 := smul b pp.x2Pub
        e1Tilde := add (smul rIss gen) (add (smul bx1 ct1.c1) (smul bx2 ct2.c1))
        e2Tilde := add (smul rIss userPk)
                       (add (smul bx0 gen) (add (smul bx1 ct1.c2) (smul bx2 ct2.c2))) }
    let resp : HonestIssueResponses q :=
      { sB := wb + chal * b
        sBx0 := wBx0 + chal * bx0
        sBx1 := wBx1 + chal * bx1
        sBx2 := wBx2 + chal * bx2
        sBx0Blind := wBx0b + chal * bx0Blind
        sRIss := wRIss + chal * rIss }
    let expected : HonestIssueAnnouncements G :=
      { tU := smul wb gen
        tBCx0 := smul wb pp.cX0
        tBX1 := smul wb pp.x1Pub
        tBX2 := smul wb pp.x2Pub
        tCx0 := add (smul wBx0 gen) (smul wBx0b gens.h)
        tX1 := smul wBx1 gens.h
        tX2 := smul wBx2 gens.h
        tE1 := add (smul wRIss gen) (add (smul wBx1 ct1.c1) (smul wBx2 ct2.c1))
        tE2 := add (smul wRIss userPk)
                   (add (smul wBx0 gen) (add (smul wBx1 ct1.c2) (smul wBx2 ct2.c2))) }
    verifyHonestIssueAnnouncements gens pp userPk ct1 ct2 stmt chal resp = expected := by
  dsimp only [verifyHonestIssueAnnouncements, derivePublicParams]
  have hpCx0 : smul b (add (smul sk.x0 (gen : G)) (smul sk.x0Blind gens.h)) =
      add (smul (b * sk.x0) gen) (smul (b * sk.x0Blind) gens.h) := by
    rw [smul_add_point, ← smul_mul, ← smul_mul]
  have hpX1 : smul b (smul sk.x1 gens.h) = smul (b * sk.x1) gens.h := by
    rw [← smul_mul]
  have hpX2 : smul b (smul sk.x2 gens.h) = smul (b * sk.x2) gens.h := by
    rw [← smul_mul]
  congr 1
  · exact sigma_1_cancel wb chal b gen
  · exact sigma_1_cancel wb chal b (add (smul sk.x0 gen) (smul sk.x0Blind gens.h))
  · exact sigma_1_cancel wb chal b (smul sk.x1 gens.h)
  · exact sigma_1_cancel wb chal b (smul sk.x2 gens.h)
  · rw [hpCx0]; exact sigma_2_cancel wBx0 wBx0b chal (b * sk.x0) (b * sk.x0Blind) gen gens.h
  · rw [hpX1]; exact sigma_1_cancel wBx1 chal (b * sk.x1) gens.h
  · rw [hpX2]; exact sigma_1_cancel wBx2 chal (b * sk.x2) gens.h
  · exact sigma_3_cancel wRIss wBx1 wBx2 chal rIss (b * sk.x1) (b * sk.x2) gen ct1.c1 ct2.c1
  · exact sigma_4_cancel wRIss wBx0 wBx1 wBx2 chal rIss (b * sk.x0) (b * sk.x1) (b * sk.x2)
      userPk gen ct1.c2 ct2.c2

/--
  **Theorem 8 (Issuer Honest-Issuance NIZK Extracted-Witness Key Binding):**
  Given any extracted witness `(b, bInv, bx0, bx1, bx2, bx0Blind)` with `b * bInv = 1`
  satisfying the scaled public-parameter equations from the 9-equation Sigma protocol:
    - `b * pp_cx0 = bx0 * G + bx0_blind * H`
    - `b * pp_x1  = bx1 * H`
    - `b * pp_x2  = bx2 * H`
  the extracted issuer secret scalars `(x0, x1, x2, x0_blind) = (bx0 * bInv, bx1 * bInv,
  bx2 * bInv, bx0_blind * bInv)` satisfy the exact public parameter commitments:
    - `pp_cx0 = x0 * G + x0_blind * H`
    - `pp_x1  = x1 * H`
    - `pp_x2  = x2 * H`.
  (Scope: algebraic witness-extraction reduction over `PrimeGroup G q`; special-soundness
  extraction of `(b, bx0, bx1, bx2, bx0_blind)` from a Fiat-Shamir proof relies on the ROM
  forking lemma, and MAC unforgeability relies on GGM/AGM.)
-/
theorem honest_issue_nizk_binds_issuer_keys
    {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (pp : IssuerPublicParams G)
    (b bInv bx0 bx1 bx2 bx0Blind : Scalar q)
    (hInv : b * bInv = 1)
    (hCx0 : smul b pp.cX0 = add (smul bx0 gen) (smul bx0Blind gens.h))
    (hX1 : smul b pp.x1Pub = smul bx1 gens.h)
    (hX2 : smul b pp.x2Pub = smul bx2 gens.h) :
    let x0 := bx0 * bInv
    let x1 := bx1 * bInv
    let x2 := bx2 * bInv
    let x0Blind := bx0Blind * bInv
    pp.cX0 = add (smul x0 gen) (smul x0Blind gens.h) ∧
    pp.x1Pub = smul x1 gens.h ∧
    pp.x2Pub = smul x2 gens.h := by
  have hInvL : bInv * b = 1 := by rw [Scalar.mul_comm, hInv]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc pp.cX0
        = smul 1 pp.cX0 := (smul_one pp.cX0).symm
      _ = smul (bInv * b) pp.cX0 := by rw [hInvL]
      _ = smul bInv (smul b pp.cX0) := smul_mul bInv b pp.cX0
      _ = smul bInv (add (smul bx0 gen) (smul bx0Blind gens.h)) := by rw [hCx0]
      _ = add (smul bInv (smul bx0 gen)) (smul bInv (smul bx0Blind gens.h)) := smul_add_point _ _ _
      _ = add (smul (bInv * bx0) gen) (smul (bInv * bx0Blind) gens.h) := by
            rw [← smul_mul, ← smul_mul]
      _ = add (smul (bx0 * bInv) gen) (smul (bx0Blind * bInv) gens.h) := by
            rw [Scalar.mul_comm bInv bx0, Scalar.mul_comm bInv bx0Blind]
  · calc pp.x1Pub
        = smul 1 pp.x1Pub := (smul_one pp.x1Pub).symm
      _ = smul (bInv * b) pp.x1Pub := by rw [hInvL]
      _ = smul bInv (smul b pp.x1Pub) := smul_mul bInv b pp.x1Pub
      _ = smul bInv (smul bx1 gens.h) := by rw [hX1]
      _ = smul (bInv * bx1) gens.h := (smul_mul bInv bx1 gens.h).symm
      _ = smul (bx1 * bInv) gens.h := by rw [Scalar.mul_comm bInv bx1]
  · calc pp.x2Pub
        = smul 1 pp.x2Pub := (smul_one pp.x2Pub).symm
      _ = smul (bInv * b) pp.x2Pub := by rw [hInvL]
      _ = smul bInv (smul b pp.x2Pub) := smul_mul bInv b pp.x2Pub
      _ = smul bInv (smul bx2 gens.h) := by rw [hX2]
      _ = smul (bInv * bx2) gens.h := (smul_mul bInv bx2 gens.h).symm
      _ = smul (bx2 * bInv) gens.h := by rw [Scalar.mul_comm bInv bx2]

/--
  **Theorem 9 (Extracted Issuer Witness Yields Exact Blind Issuance Response):**
  Combining the extracted secret key `sk = (bx0*bInv, bx1*bInv, bx2*bInv, bx0Blind*bInv)`
  with the remaining 3 issuance equations (`u = b*G`, `e1 = bx1*ct1.c1 + bx2*ct2.c1`,
  `e2 = bx0*G + bx1*ct1.c2 + bx2*ct2.c2`) proves that the response equals
  `issuerBlindIssue sk b ct1 ct2` verbatim and `derivePublicParams gens sk = pp`.
-/
theorem honest_issue_extracted_mac_exact
    {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gens : KvacGens q G) (pp : IssuerPublicParams G)
    (userPk : G) (ct1 ct2 : ElGamalCt G)
    (b bInv rIss bx0 bx1 bx2 bx0Blind : Scalar q)
    (hInv : b * bInv = 1)
    (hCx0 : smul b pp.cX0 = add (smul bx0 gen) (smul bx0Blind gens.h))
    (hX1 : smul b pp.x1Pub = smul bx1 gens.h)
    (hX2 : smul b pp.x2Pub = smul bx2 gens.h) :
    let sk : IssuerSecretKey q := ⟨bx0 * bInv, bx1 * bInv, bx2 * bInv, bx0Blind * bInv⟩
    let rawResp : BlindIssueResp G :=
      { u := smul b gen
        e1Tilde := add (smul rIss gen) (add (smul bx1 ct1.c1) (smul bx2 ct2.c1))
        e2Tilde := add (smul rIss userPk)
                       (add (smul bx0 gen) (add (smul bx1 ct1.c2) (smul bx2 ct2.c2))) }
    derivePublicParams gens sk = pp ∧
    rawResp = issuerBlindIssue sk userPk b rIss ct1 ct2 := by
  have hKeys := honest_issue_nizk_binds_issuer_keys gens pp b bInv bx0 bx1 bx2 bx0Blind hInv hCx0 hX1 hX2
  have hCancel : ∀ v : Scalar q, b * (v * bInv) = v := by
    intro v
    calc b * (v * bInv)
        = (b * v) * bInv := (Scalar.mul_assoc b v bInv).symm
      _ = (v * b) * bInv := by rw [Scalar.mul_comm b v]
      _ = v * (b * bInv) := Scalar.mul_assoc v b bInv
      _ = v := by rw [hInv, Scalar.mul_one]
  dsimp only
  constructor
  · cases pp with
    | mk cX0 x1Pub x2Pub =>
      dsimp only [derivePublicParams]
      rcases hKeys with ⟨h1, h2, h3⟩
      rw [← h1, ← h2, ← h3]
  · dsimp only [issuerBlindIssue]
    congr 1
    · congr 1
      rw [smul_add_point, ← smul_mul, ← smul_mul, hCancel bx1, hCancel bx2]
    · congr 1
      rw [smul_add_point, smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul,
          hCancel bx0, hCancel bx1, hCancel bx2]

/-- Explicit zero-sorry instantiation check for `secp256k1` (`SECP_N`). -/
theorem secp256k1_kvac_balance {G : Type} [PrimeGroup G SECP_N]
    (hGen : G) (ins outs : List (Nat × Scalar SECP_N)) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ p ∈ ins, p.1 < VALUE_BOUND)
    (hOutBound : ∀ p ∈ outs, p.1 < VALUE_BOUND)
    (hFeeBound : fee < VALUE_BOUND)
    (hBlindEq : ins.foldl (fun acc p => acc + p.2) 0 = outs.foldl (fun acc p => acc + p.2) 0)
    (hCommitEq : pointSum (ins.map (fun p => pedersenCommit hGen p.1 p.2)) =
                 add (pointSum (outs.map (fun p => pedersenCommit hGen p.1 p.2)))
                     (smul (Scalar.ofNat fee) gen)) :
    listSum (ins.map Prod.fst) = listSum (outs.map Prod.fst) + fee :=
  ws_ark_pedersen_balance_exact_nat hGen ins outs fee hInLen hOutLen hInBound hOutBound hFeeBound hBlindEq hCommitEq

/-- Explicit zero-sorry instantiation check for `NIST P-521` (`P521_N`). -/
theorem p521_kvac_balance {G : Type} [PrimeGroup G P521_N]
    (hGen : G) (ins outs : List (Nat × Scalar P521_N)) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ p ∈ ins, p.1 < VALUE_BOUND)
    (hOutBound : ∀ p ∈ outs, p.1 < VALUE_BOUND)
    (hFeeBound : fee < VALUE_BOUND)
    (hBlindEq : ins.foldl (fun acc p => acc + p.2) 0 = outs.foldl (fun acc p => acc + p.2) 0)
    (hCommitEq : pointSum (ins.map (fun p => pedersenCommit hGen p.1 p.2)) =
                 add (pointSum (outs.map (fun p => pedersenCommit hGen p.1 p.2)))
                     (smul (Scalar.ofNat fee) gen)) :
    listSum (ins.map Prod.fst) = listSum (outs.map Prod.fst) + fee :=
  ws_ark_pedersen_balance_exact_nat hGen ins outs fee hInLen hOutLen hInBound hOutBound hFeeBound hBlindEq hCommitEq

end ArkPrivacy.Kvac
