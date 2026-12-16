/-
  ArkPrivacyLean.CollisionReduction
  =================================
  Constructive, zero-`Classical.choice` Merkle-tree collision extraction and
  domain-separated multi-IV FIPS 180-4 SHA-256 compression reductions for the
  depth-10 Post-Quantum Voucher Merkle tree and 4-way domain-separated IVs
  from `ArkPrivacyLean.PqVoucherSoundness`.

  What IS formally proved here (pure Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`):
    1. Indexed binary `MerkleTree L d` (covering arbitrary depth `d`, including
       depth `10` = `1,024` leaves), computable `DecidableEq`, exact leaf count
       `2 ^ d`, and `merkleRoot`.
    2. Fully computable `extractTreeCollision` (ZERO `Classical.choice`) and theorem
       `merkle_root_collision_extracts_compress_collision`: any two distinct
       depth-`d` trees with identical roots constructively yield an explicit
       `HashCollision` (either a leaf collision or an internal-node collision).
    3. Domain-separated multi-IV compression reduction (`pq_voucher_collision_to_compress`
       and `pq_voucher_merkle_collision_reduces_to_sha256_compress`): any depth-10
       PQ voucher Merkle-root collision constructively yields an explicit same-IV
       compression collision `b1 ≠ b2 ∧ compress iv b1 = compress iv b2` on either
       `PQ_NODE_IV` or `SHA256_IV` (plus a concrete zero-assumption instantiation for
       `PqVoucherWitness` leaves and fixed-length 8-word digests).
    4. Cross-domain IV disjointness (`pq_cross_domain_iv_disjoint` and
       `pq_4way_cross_domain_disjoint`): using `pq_domain_ivs_4way_distinct`,
       any equality between outputs of `PQ_SER_IV` and `PQ_NODE_IV`, or `MERKLE_NODE_IV`
       and `SHA256_IV` (or any of the 6 distinct pairs among the 4 Bark-Shield IVs),
       constructively yields a distinct-IV collision on `compress`.
-/

import ArkPrivacyLean.PqVoucherSoundness

namespace ArkPrivacy.Collision

open ArkPrivacy.Pq

/-! ### 1. Indexed Binary Merkle Tree & Computable Collision Extractor -/

/-- Complete binary Merkle tree of fixed depth `d` with leaf type `L` (`2 ^ d` leaves). -/
inductive MerkleTree (L : Type) : Nat → Type where
  | leaf : L → MerkleTree L 0
  | node : {d : Nat} → MerkleTree L d → MerkleTree L d → MerkleTree L (d + 1)

/-- Computable equality decision procedure on `MerkleTree L d` (zero `Classical.choice`). -/
def merkleTreeDecEq {L : Type} [DecidableEq L] :
    {d : Nat} → (t1 t2 : MerkleTree L d) → Decidable (t1 = t2)
  | 0, .leaf x1, .leaf x2 =>
      match decEq x1 x2 with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun hEq => h (MerkleTree.leaf.inj hEq))
  | _ + 1, .node l1 r1, .node l2 r2 =>
      match merkleTreeDecEq l1 l2 with
      | isFalse hl =>
          isFalse (fun hEq => by
            cases hEq
            exact hl rfl)
      | isTrue hl =>
          match merkleTreeDecEq r1 r2 with
          | isFalse hr =>
              isFalse (fun hEq => by
                cases hEq
                exact hr rfl)
          | isTrue hr =>
              isTrue (by subst hl; subst hr; rfl)

instance instDecidableEqMerkleTree {L : Type} [DecidableEq L] {d : Nat} :
    DecidableEq (MerkleTree L d) :=
  merkleTreeDecEq

/-- Exact number of leaves in a depth-`d` `MerkleTree`. -/
def merkleLeafCount {L : Type} : {d : Nat} → MerkleTree L d → Nat
  | 0, .leaf _ => 1
  | _ + 1, .node l r => merkleLeafCount l + merkleLeafCount r

theorem merkleLeafCount_eq_pow {L : Type} :
    {d : Nat} → (t : MerkleTree L d) → merkleLeafCount t = 2 ^ d
  | 0, .leaf _ => rfl
  | d + 1, .node l r => by
      simp only [merkleLeafCount, merkleLeafCount_eq_pow l, merkleLeafCount_eq_pow r]
      rw [Nat.pow_succ, Nat.mul_two]

/-- Fixed depth of the Bark-Shield PQ voucher Merkle tree (`2 ^ 10 = 1,024` leaves). -/
def PQ_MERKLE_DEPTH : Nat := 10

theorem merkle_depth10_leaf_count {L : Type} (t : MerkleTree L PQ_MERKLE_DEPTH) :
    merkleLeafCount t = 1024 := by
  rw [merkleLeafCount_eq_pow]
  decide

/-- Compute the Merkle root digest from leaf hash `hLeaf` and internal-node hash `hNode`. -/
def merkleRoot {L D : Type} (hLeaf : L → D) (hNode : D → D → D) :
    {d : Nat} → MerkleTree L d → D
  | 0, .leaf x => hLeaf x
  | _ + 1, .node l r => hNode (merkleRoot hLeaf hNode l) (merkleRoot hLeaf hNode r)

/-- Explicit witness of a hash collision on either `hLeaf` or `hNode`. -/
inductive HashCollision {L D : Type} (hLeaf : L → D) (hNode : D → D → D) : Type where
  | leafCol (l1 l2 : L) (hne : l1 ≠ l2) (heq : hLeaf l1 = hLeaf l2)
  | nodeCol (a1 b1 a2 b2 : D) (hne : (a1, b1) ≠ (a2, b2)) (heq : hNode a1 b1 = hNode a2 b2)

/--
  **Computable Merkle-Tree Collision Extractor (Zero `Classical.choice`):**
  Given any depth `d` and two distinct trees `t1 ≠ t2 : MerkleTree L d` whose Merkle roots
  collide, structurally recurses down the differing branch to return an explicit
  `HashCollision hLeaf hNode` in at most `d + 1` steps.
-/
def extractTreeCollision {L D : Type} [DecidableEq L] [DecidableEq D]
    (hLeaf : L → D) (hNode : D → D → D) :
    {d : Nat} → (t1 t2 : MerkleTree L d) →
    t1 ≠ t2 →
    merkleRoot hLeaf hNode t1 = merkleRoot hLeaf hNode t2 →
    HashCollision hLeaf hNode
  | 0, .leaf x1, .leaf x2, hne, heq =>
      .leafCol x1 x2 (fun h => hne (congrArg MerkleTree.leaf h)) heq
  | _ + 1, .node l1 r1, .node l2 r2, hne, heq =>
      let dl1 := merkleRoot hLeaf hNode l1
      let dr1 := merkleRoot hLeaf hNode r1
      let dl2 := merkleRoot hLeaf hNode l2
      let dr2 := merkleRoot hLeaf hNode r2
      if hL : dl1 = dl2 then
        if hR : dr1 = dr2 then
          if hlEq : l1 = l2 then
            have hrNe : r1 ≠ r2 := fun hrEq => hne (by subst hlEq; subst hrEq; rfl)
            extractTreeCollision hLeaf hNode r1 r2 hrNe hR
          else
            extractTreeCollision hLeaf hNode l1 l2 hlEq hL
        else
          .nodeCol dl1 dr1 dl2 dr2 (fun h => hR (congrArg Prod.snd h)) heq
      else
        .nodeCol dl1 dr1 dl2 dr2 (fun h => hL (congrArg Prod.fst h)) heq

/--
  **Theorem 1 (Merkle Root Collision Extracts Underlying Hash Collision):**
  For ANY depth `d`, two distinct `MerkleTree L d` instances with equal Merkle roots
  constructively yield an explicit `HashCollision hLeaf hNode`.
-/
theorem merkle_root_collision_extracts_compress_collision
    {L D : Type} [DecidableEq L] [DecidableEq D]
    (hLeaf : L → D) (hNode : D → D → D) {d : Nat}
    (t1 t2 : MerkleTree L d)
    (hne : t1 ≠ t2)
    (heq : merkleRoot hLeaf hNode t1 = merkleRoot hLeaf hNode t2) :
    Nonempty (HashCollision hLeaf hNode) :=
  ⟨extractTreeCollision hLeaf hNode t1 t2 hne heq⟩

/-! ### 2. Domain-Separated Multi-IV FIPS 180-4 SHA-256 Compression Reduction -/

/-- Explicit same-IV compression collision `b1 ≠ b2 ∧ compress iv b1 = compress iv b2`. -/
structure SameIvCollision {D : Type} (compress : List Nat → List Nat → D) (iv : List Nat) : Type where
  b1 : List Nat
  b2 : List Nat
  hne : b1 ≠ b2
  heq : compress iv b1 = compress iv b2

/-- Explicit multi-IV compression collision `(iv1, b1) ≠ (iv2, b2) ∧ compress iv1 b1 = compress iv2 b2`. -/
structure CompressCollision {D : Type} (compress : List Nat → List Nat → D) : Type where
  iv1 : List Nat
  b1 : List Nat
  iv2 : List Nat
  b2 : List Nat
  hne : (iv1, b1) ≠ (iv2, b2)
  heq : compress iv1 b1 = compress iv2 b2

/-- Lift any same-IV collision into a general `CompressCollision`. -/
def SameIvCollision.toCompressCollision {D : Type}
    {compress : List Nat → List Nat → D} {iv : List Nat}
    (c : SameIvCollision compress iv) : CompressCollision compress where
  iv1 := iv
  b1 := c.b1
  iv2 := iv
  b2 := c.b2
  hne := fun h => c.hne (congrArg Prod.snd h)
  heq := c.heq

/-- PQ voucher leaf compression using standard FIPS 180-4 `SHA256_IV`. -/
def pqLeafHash {L D : Type}
    (compress : List Nat → List Nat → D)
    (encodeLeaf : L → List Nat) (l : L) : D :=
  compress SHA256_IV (encodeLeaf l)

/-- PQ voucher Merkle internal-node compression using domain-separated `PQ_NODE_IV`. -/
def pqNodeHash {D : Type}
    (compress : List Nat → List Nat → D)
    (encodeNode : D → D → List Nat) (a b : D) : D :=
  compress PQ_NODE_IV (encodeNode a b)

/--
  **Constructive Multi-IV Compression Collision Extractor (`pq_voucher_collision_to_compress`):**
  For any raw compression function `compress : List Nat → List Nat → D` and injective
  leaf/node block encoders, any Merkle-root collision at depth `d` constructively returns
  an explicit `SameIvCollision` on either `SHA256_IV` (leaf collision) or `PQ_NODE_IV`
  (internal-node collision), with ZERO `Classical.choice`.
-/
def pq_voucher_collision_to_compress
    {L D : Type} [DecidableEq L] [DecidableEq D]
    (compress : List Nat → List Nat → D)
    (encodeLeaf : L → List Nat)
    (encodeNode : D → D → List Nat)
    (hLeafInj : ∀ l1 l2 : L, encodeLeaf l1 = encodeLeaf l2 → l1 = l2)
    (hNodeInj : ∀ a1 b1 a2 b2 : D, encodeNode a1 b1 = encodeNode a2 b2 → (a1, b1) = (a2, b2))
    {d : Nat} (t1 t2 : MerkleTree L d)
    (hne : t1 ≠ t2)
    (heq : merkleRoot (pqLeafHash compress encodeLeaf) (pqNodeHash compress encodeNode) t1 =
           merkleRoot (pqLeafHash compress encodeLeaf) (pqNodeHash compress encodeNode) t2) :
    Sum (SameIvCollision compress SHA256_IV) (SameIvCollision compress PQ_NODE_IV) :=
  match extractTreeCollision (pqLeafHash compress encodeLeaf) (pqNodeHash compress encodeNode) t1 t2 hne heq with
  | .leafCol l1 l2 hLne hLeq =>
      Sum.inl
        { b1 := encodeLeaf l1
          b2 := encodeLeaf l2
          hne := fun h => hLne (hLeafInj l1 l2 h)
          heq := hLeq }
  | .nodeCol a1 b1 a2 b2 hNne hNeq =>
      Sum.inr
        { b1 := encodeNode a1 b1
          b2 := encodeNode a2 b2
          hne := fun h => hNne (hNodeInj a1 b1 a2 b2 h)
          heq := hNeq }

/-- Explicit tagged same-IV collision witnessing either `PQ_NODE_IV` or `SHA256_IV`. -/
structure PqVoucherCompressCollision {D : Type} (compress : List Nat → List Nat → D) : Type where
  iv : List Nat
  b1 : List Nat
  b2 : List Nat
  iv_mem : iv = PQ_NODE_IV ∨ iv = SHA256_IV
  hne : b1 ≠ b2
  heq : compress iv b1 = compress iv b2

/--
  **Computable Depth-10 PQ Voucher Merkle Collision Extractor:**
  Directly maps a depth-10 (`1,024`-leaf) PQ voucher Merkle-root collision to an
  explicit `(iv, b1, b2)` tuple with `iv ∈ {PQ_NODE_IV, SHA256_IV}`, `b1 ≠ b2`,
  and `compress iv b1 = compress iv b2`.
-/
def extractDepth10PqVoucherCollision
    {L D : Type} [DecidableEq L] [DecidableEq D]
    (compress : List Nat → List Nat → D)
    (encodeLeaf : L → List Nat)
    (encodeNode : D → D → List Nat)
    (hLeafInj : ∀ l1 l2 : L, encodeLeaf l1 = encodeLeaf l2 → l1 = l2)
    (hNodeInj : ∀ a1 b1 a2 b2 : D, encodeNode a1 b1 = encodeNode a2 b2 → (a1, b1) = (a2, b2))
    (t1 t2 : MerkleTree L PQ_MERKLE_DEPTH)
    (hne : t1 ≠ t2)
    (heq : merkleRoot (pqLeafHash compress encodeLeaf) (pqNodeHash compress encodeNode) t1 =
           merkleRoot (pqLeafHash compress encodeLeaf) (pqNodeHash compress encodeNode) t2) :
    PqVoucherCompressCollision compress :=
  match pq_voucher_collision_to_compress compress encodeLeaf encodeNode hLeafInj hNodeInj t1 t2 hne heq with
  | Sum.inl c =>
      { iv := SHA256_IV
        b1 := c.b1
        b2 := c.b2
        iv_mem := Or.inr rfl
        hne := c.hne
        heq := c.heq }
  | Sum.inr c =>
      { iv := PQ_NODE_IV
        b1 := c.b1
        b2 := c.b2
        iv_mem := Or.inl rfl
        hne := c.hne
        heq := c.heq }

/--
  **Theorem 2 (Depth-10 PQ Voucher Merkle Collision Reduces to SHA-256 Compression):**
  Any collision between two distinct depth-10 (`1,024`-leaf) PQ voucher Merkle trees
  constructively produces an explicit `(iv, b1, b2)` collision on `compress` with
  `iv = PQ_NODE_IV ∨ iv = SHA256_IV`, `b1 ≠ b2`, and `compress iv b1 = compress iv b2`.
-/
theorem pq_voucher_merkle_collision_reduces_to_sha256_compress
    {L D : Type} [DecidableEq L] [DecidableEq D]
    (compress : List Nat → List Nat → D)
    (encodeLeaf : L → List Nat)
    (encodeNode : D → D → List Nat)
    (hLeafInj : ∀ l1 l2 : L, encodeLeaf l1 = encodeLeaf l2 → l1 = l2)
    (hNodeInj : ∀ a1 b1 a2 b2 : D, encodeNode a1 b1 = encodeNode a2 b2 → (a1, b1) = (a2, b2))
    (t1 t2 : MerkleTree L 10)
    (hne : t1 ≠ t2)
    (heq : merkleRoot (pqLeafHash compress encodeLeaf) (pqNodeHash compress encodeNode) t1 =
           merkleRoot (pqLeafHash compress encodeLeaf) (pqNodeHash compress encodeNode) t2) :
    ∃ iv b1 b2, (iv = PQ_NODE_IV ∨ iv = SHA256_IV) ∧ b1 ≠ b2 ∧ compress iv b1 = compress iv b2 := by
  let col := extractDepth10PqVoucherCollision compress encodeLeaf encodeNode hLeafInj hNodeInj t1 t2 hne heq
  exact ⟨col.iv, col.b1, col.b2, col.iv_mem, col.hne, col.heq⟩

/-! ### 3. Concrete Fixed-Length Digest & `PqVoucherWitness` Instantiation -/

/-- A fixed 8-word (256-bit / 32-byte) SHA-256 digest state. -/
structure Sha256Digest where
  words : List Nat
  len_eq : words.length = 8
deriving DecidableEq, Repr

/-- Canonical injective encoding of a `PqVoucherWitness` into a `List Nat` block. -/
def encodeVoucherWitness (w : PqVoucherWitness) : List Nat :=
  [w.amount, w.serial, w.salt]

theorem encodeVoucherWitness_inj (w1 w2 : PqVoucherWitness)
    (h : encodeVoucherWitness w1 = encodeVoucherWitness w2) : w1 = w2 := by
  cases w1; cases w2
  simp only [encodeVoucherWitness, List.cons.injEq, and_true] at h
  rcases h with ⟨h1, h2, h3⟩
  subst h1; subst h2; subst h3; rfl

/-- Canonical 16-word (64-byte) concatenation of two 8-word SHA-256 digests. -/
def encodeDigestPair (a b : Sha256Digest) : List Nat :=
  a.words ++ b.words

private theorem list_append_inj_of_length_eq {α : Type} :
    ∀ {l1 l2 r1 r2 : List α}, l1.length = l2.length → l1 ++ r1 = l2 ++ r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => nomatch hlen
  | [], _ :: _, _, _, hlen, _ => nomatch hlen
  | a1 :: t1, a2 :: t2, r1, r2, hlen, h => by
      have hlen' : t1.length = t2.length := Nat.succ.inj hlen
      rcases List.cons.inj h with ⟨ha, ht⟩
      rcases list_append_inj_of_length_eq hlen' ht with ⟨htEq, hrEq⟩
      subst ha; subst htEq; subst hrEq
      exact ⟨rfl, rfl⟩

theorem encodeDigestPair_inj (a1 b1 a2 b2 : Sha256Digest)
    (h : encodeDigestPair a1 b1 = encodeDigestPair a2 b2) : (a1, b1) = (a2, b2) := by
  unfold encodeDigestPair at h
  have hLen : a1.words.length = a2.words.length := a1.len_eq.trans a2.len_eq.symm
  rcases list_append_inj_of_length_eq hLen h with ⟨ha, hb⟩
  cases a1; cases a2; cases b1; cases b2
  simp only at ha hb
  subst ha; subst hb
  rfl

/-- Concrete depth-10 reduction directly specialized to `PqVoucherWitness` and `Sha256Digest`. -/
theorem pq_voucher_witness_depth10_reduces_to_compress
    (compress : List Nat → List Nat → Sha256Digest)
    (t1 t2 : MerkleTree PqVoucherWitness 10)
    (hne : t1 ≠ t2)
    (heq : merkleRoot (pqLeafHash compress encodeVoucherWitness)
                      (pqNodeHash compress encodeDigestPair) t1 =
           merkleRoot (pqLeafHash compress encodeVoucherWitness)
                      (pqNodeHash compress encodeDigestPair) t2) :
    ∃ iv b1 b2, (iv = PQ_NODE_IV ∨ iv = SHA256_IV) ∧ b1 ≠ b2 ∧ compress iv b1 = compress iv b2 :=
  pq_voucher_merkle_collision_reduces_to_sha256_compress
    compress encodeVoucherWitness encodeDigestPair
    encodeVoucherWitness_inj encodeDigestPair_inj t1 t2 hne heq

/-! ### 4. Cross-Domain Multi-IV Disjointness Reductions -/

/-- The 4 domain-separated Bark-Shield SHA-256 initial vectors from `PqVoucherSoundness`. -/
inductive BarkDomainIv where
  | sha256
  | pqSer
  | pqNode
  | merkleNode
deriving DecidableEq, Repr

/-- Map each domain tag to its exact 8-word FIPS 180-4 / NUMS initial vector. -/
def BarkDomainIv.toIv : BarkDomainIv → List Nat
  | .sha256 => SHA256_IV
  | .pqSer => PQ_SER_IV
  | .pqNode => PQ_NODE_IV
  | .merkleNode => MERKLE_NODE_IV

/-- Injectivity of `BarkDomainIv.toIv`, directly certified by `pq_domain_ivs_4way_distinct`. -/
theorem BarkDomainIv.toIv_ne_of_ne {d1 d2 : BarkDomainIv} (hne : d1 ≠ d2) :
    d1.toIv ≠ d2.toIv := by
  rcases pq_domain_ivs_4way_distinct with ⟨hSerSha, hNodeSha, hMerkleSha, hSerNode, hSerMerkle, hNodeMerkle⟩
  cases d1 <;> cases d2
  · exact absurd rfl hne
  · exact hSerSha.symm
  · exact hNodeSha.symm
  · exact hMerkleSha.symm
  · exact hSerSha
  · exact absurd rfl hne
  · exact hSerNode
  · exact hSerMerkle
  · exact hNodeSha
  · exact hSerNode.symm
  · exact absurd rfl hne
  · exact hNodeMerkle
  · exact hMerkleSha
  · exact hSerMerkle.symm
  · exact hNodeMerkle.symm
  · exact absurd rfl hne

/-- Constructive extractor turning any cross-domain output equality across the 4 IVs into a `CompressCollision`. -/
def extractCrossDomainCollision {D : Type}
    (compress : List Nat → List Nat → D)
    (d1 d2 : BarkDomainIv) (hne : d1 ≠ d2)
    (b1 b2 : List Nat)
    (heq : compress d1.toIv b1 = compress d2.toIv b2) :
    CompressCollision compress where
  iv1 := d1.toIv
  b1 := b1
  iv2 := d2.toIv
  b2 := b2
  hne := fun h => BarkDomainIv.toIv_ne_of_ne hne (congrArg Prod.fst h)
  heq := heq

/--
  **Theorem 3 (4-Way Cross-Domain IV Disjointness):**
  For ANY two distinct Bark-Shield domains `d1 ≠ d2 ∈ {sha256, pqSer, pqNode, merkleNode}`
  and ANY input blocks `b1, b2`, an output collision `compress d1.toIv b1 = compress d2.toIv b2`
  constructively yields a distinct-IV compression collision `(d1.toIv, b1) ≠ (d2.toIv, b2)`.
-/
theorem pq_4way_cross_domain_disjoint {D : Type}
    (compress : List Nat → List Nat → D)
    (d1 d2 : BarkDomainIv) (hne : d1 ≠ d2)
    (b1 b2 : List Nat)
    (heq : compress d1.toIv b1 = compress d2.toIv b2) :
    (d1.toIv, b1) ≠ (d2.toIv, b2) ∧ compress d1.toIv b1 = compress d2.toIv b2 :=
  let col := extractCrossDomainCollision compress d1 d2 hne b1 b2 heq
  ⟨col.hne, col.heq⟩

/--
  **Theorem 4 (PQ Cross-Domain IV Disjointness — `PQ_SER_IV` vs `PQ_NODE_IV` & `MERKLE_NODE_IV` vs `SHA256_IV`):**
  Any equality between outputs compressed under `PQ_SER_IV` and `PQ_NODE_IV`, OR between
  `MERKLE_NODE_IV` and `SHA256_IV`, constructively yields an explicit distinct-IV collision
  `(iv1, b1) ≠ (iv2, b2) ∧ compress iv1 b1 = compress iv2 b2` on `compress`.
-/
theorem pq_cross_domain_iv_disjoint {D : Type}
    (compress : List Nat → List Nat → D) (b1 b2 : List Nat) :
    (compress PQ_SER_IV b1 = compress PQ_NODE_IV b2 →
      ∃ iv1 iv2, (iv1, b1) ≠ (iv2, b2) ∧ compress iv1 b1 = compress iv2 b2) ∧
    (compress MERKLE_NODE_IV b1 = compress SHA256_IV b2 →
      ∃ iv1 iv2, (iv1, b1) ≠ (iv2, b2) ∧ compress iv1 b1 = compress iv2 b2) := by
  constructor
  · intro heq
    have h := pq_4way_cross_domain_disjoint compress .pqSer .pqNode (by decide) b1 b2 heq
    exact ⟨PQ_SER_IV, PQ_NODE_IV, h.1, h.2⟩
  · intro heq
    have h := pq_4way_cross_domain_disjoint compress .merkleNode .sha256 (by decide) b1 b2 heq
    exact ⟨MERKLE_NODE_IV, SHA256_IV, h.1, h.2⟩

end ArkPrivacy.Collision
