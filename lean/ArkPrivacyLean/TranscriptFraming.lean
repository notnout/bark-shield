/-!
  ArkPrivacyLean.TranscriptFraming
  ================================
  Pure Lean 4 (zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]`)
  length-prefixed domain-separated transcript framing and XOF output-length binding ported
  from `Toolkit.TranscriptFraming` (`Roasbeef/libp521`'s `lean/SecurityTranscript.lean`).

  Proves:
  1. `num_be`: exact big-endian roundtrip for `< 256^k`.
  2. `drop_frame` & `frames_inj`: `U64_BE(|x|) || x` framing is prefix-free and injective
     on arbitrary lists of `< 2^64`-byte fields.
  3. `domain_inj` & `query_inj`: canonical XOF query construction
     `F(protocolId) || F(label) || U64_BE(outLen) || F(x_1) || ... || F(x_m)`
     is injective on `(label, outLen, inputs)` — ensuring extendable-output functions
     (SHAKE256 / counter-mode SHA-256 XOF) at different output lengths or domain labels
     map to strictly disjoint oracle addresses.
  4. `barkShield_domain_registry_pairwise_distinct`: kernel-checked pairwise distinctness
     of Bark-Shield's normative domain-separation tag registry.
-/

namespace ArkPrivacy.TranscriptFraming

abbrev Bytes := Array UInt8

/-- Big-endian `k`-byte encoding of a natural number `x` (mod `256^k`). -/
def be (k x : Nat) : Bytes :=
  (Array.range k).map fun i =>
    UInt8.ofNat ((x / (256 ^ (k - 1 - i))) % 256)

/-- Big-endian unsigned integer value of a byte array. -/
def num (bs : Bytes) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem size_be (k x : Nat) : (be k x).size = k := by
  simp [be]

private theorem foldl_num_append (xs ys : List UInt8) (init : Nat) :
    (xs ++ ys).foldl (fun acc b => acc * 256 + b.toNat) init =
      ys.foldl (fun acc b => acc * 256 + b.toNat)
        (xs.foldl (fun acc b => acc * 256 + b.toNat) init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih => simp [ih]

private theorem be_toList_succ (k x : Nat) :
    (be (k + 1) x).toList = (be k (x / 256)).toList ++ [UInt8.ofNat (x % 256)] := by
  apply List.ext_getElem
  · simp [be]
  · intro i h1 h2
    simp only [be, Array.toList_map, Array.toList_range, List.length_map, List.length_range] at h1
    rcases Nat.lt_or_ge i k with hi | hi
    · rw [List.getElem_append_left (by simp [be]; exact hi)]
      simp only [be, Array.toList_map, Array.toList_range, List.getElem_map, List.getElem_range]
      have hSub : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [hSub, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 256]
    · have hiEq : i = k := by omega
      subst hiEq
      rw [List.getElem_append_right (by simp [be])]
      simp [be]

/-- Exact roundtrip: `num (be k x) = x` whenever `x < 256 ^ k`. -/
theorem num_be : ∀ (k x : Nat), x < 256 ^ k → num (be k x) = x
  | 0, x, hx => by
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    unfold num
    rw [← Array.foldl_toList]
    simp [be]
  | k + 1, x, hx => by
    have hDiv : x / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at hx
      omega
    have ih := num_be k (x / 256) hDiv
    unfold num at ih ⊢
    rw [← Array.foldl_toList, be_toList_succ, foldl_num_append]
    rw [← Array.foldl_toList] at ih
    rw [ih]
    simp only [List.foldl_cons, List.foldl_nil]
    have hMod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 256))]
    rw [hMod]
    omega

/-- Helper: splitting equal concatenated arrays when their left prefixes have the same length. -/
theorem array_append_inj {α : Type} {a b c d : Array α}
    (h : a ++ c = b ++ d) (hlen : a.size = b.size) : a = b ∧ c = d := by
  have hList : a.toList ++ c.toList = b.toList ++ d.toList := by
    have := congrArg Array.toList h
    simpa [Array.toList_append] using this
  have hLenList : a.toList.length = b.toList.length := by
    simpa using hlen
  obtain ⟨hAB, hCD⟩ := List.append_inj hList hLenList
  exact ⟨Array.toList_inj.mp hAB, Array.toList_inj.mp hCD⟩

/-- Length-prefixed byte framing: `U64_BE(|x|) || x`. -/
def frame (x : Bytes) : Bytes :=
  be 8 x.size ++ x

/-- Framed concatenation of a list of byte fields. -/
def frames : List Bytes → Bytes
  | [] => #[]
  | x :: xs => frame x ++ frames xs

/-- UTF-8 byte representation of a string as `Array UInt8`. -/
def textBytes (s : String) : Bytes :=
  s.toUTF8.data

/-- Canonical domain-separated XOF input query:
    `F(protocolId) || F(label) || U64_BE(outLen) || F(x_1) || ... || F(x_m)`. -/
def query (protocolId : String) (outLen : Nat) (label : String) (inputs : List Bytes) : Bytes :=
  frame (textBytes protocolId) ++ frame (textBytes label) ++ be 8 outLen ++ frames inputs

/-- Prefix-free property of `frame`: matching `frame x ++ a = frame y ++ b` recovers `x = y` and `a = b`. -/
theorem drop_frame {x y a b : Bytes}
    (hx : x.size < 2 ^ 64) (hy : y.size < 2 ^ 64)
    (h : frame x ++ a = frame y ++ b) : x = y ∧ a = b := by
  unfold frame at h
  rw [Array.append_assoc, Array.append_assoc] at h
  obtain ⟨hLenBytes, hRest⟩ := array_append_inj h (by simp [size_be])
  have hPow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have hSize : x.size = y.size := by
    have hNum := congrArg num hLenBytes
    rw [num_be 8 x.size (hPow ▸ hx), num_be 8 y.size (hPow ▸ hy)] at hNum
    exact hNum
  exact array_append_inj hRest hSize

/-- Injectivity of `frames` on any lists of `< 2^64`-byte inputs. -/
theorem frames_inj : ∀ {xs ys : List Bytes},
    (∀ x ∈ xs, x.size < 2 ^ 64) →
    (∀ y ∈ ys, y.size < 2 ^ 64) →
    frames xs = frames ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by
    have hs := congrArg Array.size h
    simp [frames, frame, size_be] at hs
    omega
  | x :: xs, [], _, _, h => by
    have hs := congrArg Array.size h
    simp [frames, frame, size_be] at hs
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [frames] at h
    obtain ⟨rfl, hRest⟩ :=
      drop_frame (hx x (List.mem_cons_self ..)) (hy y (List.mem_cons_self ..)) h
    have hTail := frames_inj
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      hRest
    rw [hTail]

private theorem textBytes_inj {s t : String} (h : textBytes s = textBytes t) : s = t := by
  have hBA : s.toUTF8 = t.toUTF8 := ByteArray.ext h
  cases s; cases t; cases hBA; rfl

/-- Header separation: equal queries with the same `protocolId` force equal `(label, outLen, frames inputs)`. -/
theorem parse_header {protocolId l r : String} {w v : Nat} {xs ys : List Bytes}
    (hl : (textBytes l).size < 2 ^ 64) (hr : (textBytes r).size < 2 ^ 64)
    (hw : w < 2 ^ 64) (hv : v < 2 ^ 64)
    (h : query protocolId w l xs = query protocolId v r ys) :
    l = r ∧ w = v ∧ frames xs = frames ys := by
  unfold query at h
  rw [Array.append_assoc, Array.append_assoc, Array.append_assoc, Array.append_assoc] at h
  obtain ⟨_, h1⟩ := array_append_inj h rfl
  obtain ⟨hLblBytes, h2⟩ := drop_frame hl hr h1
  obtain ⟨hWidthBytes, hParts⟩ := array_append_inj h2 (by simp [size_be])
  have hPow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have hWidth : w = v := by
    have hNum := congrArg num hWidthBytes
    rw [num_be 8 w (hPow ▸ hw), num_be 8 v (hPow ▸ hv)] at hNum
    exact hNum
  exact ⟨textBytes_inj hLblBytes, hWidth, hParts⟩

/-- **Domain Separation Theorem:** Different labels or output lengths always yield distinct XOF inputs. -/
theorem domain_inj {protocolId l r : String} {w v : Nat} {xs ys : List Bytes}
    (hl : (textBytes l).size < 2 ^ 64) (hr : (textBytes r).size < 2 ^ 64)
    (hw : w < 2 ^ 64) (hv : v < 2 ^ 64)
    (h : query protocolId w l xs = query protocolId v r ys) :
    l = r ∧ w = v := by
  obtain ⟨hL, hW, _⟩ := parse_header hl hr hw hv h
  exact ⟨hL, hW⟩

/-- **Full Transcript Framing Injectivity:** Equal queries recover exact `(label, outLen, inputs)`. -/
theorem query_inj {protocolId l r : String} {w v : Nat} {xs ys : List Bytes}
    (hl : (textBytes l).size < 2 ^ 64) (hr : (textBytes r).size < 2 ^ 64)
    (hw : w < 2 ^ 64) (hv : v < 2 ^ 64)
    (hx : ∀ x ∈ xs, x.size < 2 ^ 64) (hy : ∀ y ∈ ys, y.size < 2 ^ 64)
    (h : query protocolId w l xs = query protocolId v r ys) :
    l = r ∧ w = v ∧ xs = ys := by
  obtain ⟨hL, hW, hParts⟩ := parse_header hl hr hw hv h
  exact ⟨hL, hW, frames_inj hx hy hParts⟩

/-! ### Bark-Shield Domain-Separation Registry Audit -/

/-- Canonical Bark-Shield protocol identifier for length-prefixed XOF framing. -/
def BARK_SHIELD_PROTOCOL_ID : String := "BarkShield/v1"

/-- Normative Bark-Shield domain-separation tags synced 1-to-1 with every live
    `"BarkShield/..."` literal in `rust/ark-shield-core/src/` (plus `BARK_SHIELD_PROTOCOL_ID =
    "BarkShield/v1"`, totaling 60 distinct tags). Verified automatically in `scripts/verify_all.sh`
    Step 5 and CI. -/
def barkShieldDomainTags : List String :=
  [ "BarkShield/Adaptor/Challenge/v2",
    "BarkShield/BP51/G/v1",
    "BarkShield/BP51/Gens/v2",
    "BarkShield/BP51/H/v1",
    "BarkShield/BP51/Transcript/Absorb/v2",
    "BarkShield/BP51/Transcript/Challenge/v2",
    "BarkShield/BP51/Transcript/Init/v2",
    "BarkShield/BP51/Transcript/Ratchet/v2",
    "BarkShield/KVAC/Balance/v3",
    "BarkShield/KVAC/BlindReq/v2",
    "BarkShield/KVAC/H/v1",
    "BarkShield/KVAC/H_nf/v1",
    "BarkShield/KVAC/HonestIssue/v3",
    "BarkShield/KVAC/OutEq/v2",
    "BarkShield/KVAC/Show/v2",
    "BarkShield/LN/AntiDoS/v1",
    "BarkShield/MuSig2Adaptor/noncecoef/v1",
    "BarkShield/OAFE/BatchId/v1",
    "BarkShield/OAFE/BlindReq/v1",
    "BarkShield/OAFE/HonestIssue/v1",
    "BarkShield/OAFE/MergeWeight/v1",
    "BarkShield/OAFE/Reissue/Bal/v1",
    "BarkShield/OAFE/Reissue/Ct1PedBind/v1",
    "BarkShield/OAFE/ShowDirect/v1",
    "BarkShield/OAFE/ShowHidden/v1",
    "BarkShield/P521Adaptor/Packed66/v1",
    "BarkShield/P521Schnorr/Packed66/v2",
    "BarkShield/PQ/AntiDoS/v1",
    "BarkShield/PQ/Ctx/v1",
    "BarkShield/PQ/Leaf/v1",
    "BarkShield/PQ/NF/v1",
    "BarkShield/PQ/Node/IV/v2",
    "BarkShield/PQ/Ser/IV/v2",
    "BarkShield/PQ/VoucherStmt/v1",
    "BarkShield/Range51/AOS/v2/0",
    "BarkShield/Range51/AOS/v2/1",
    "BarkShield/SHRINCS/CombinedPK/v2",
    "BarkShield/SHRINCS/FORS/Idx/v2",
    "BarkShield/SHRINCS/FORS/Node/v3",
    "BarkShield/SHRINCS/FORS/PK/v2",
    "BarkShield/SHRINCS/FORS/SK/v2",
    "BarkShield/SHRINCS/FallbackRoot/v2",
    "BarkShield/SHRINCS/FallbackSeed/v2",
    "BarkShield/SHRINCS/LeafPK/v2",
    "BarkShield/SHRINCS/Node/v3",
    "BarkShield/SHRINCS/PkSeed/v2",
    "BarkShield/SHRINCS/SK/v2",
    "BarkShield/SHRINCS/WOTS/v2",
    "BarkShield/Stealth/v2",
    "BarkShield/WHIR/MerkleNode/IV/v1",
    "BarkShield/WS-Ark/BlameAbort/v1",
    "BarkShield/WS-Ark/IdempotencyNfSet/v1",
    "BarkShield/WS-Ark/InputAttest/AntiDoS/v4",
    "BarkShield/WS-Ark/InputAttest/v4",
    "BarkShield/WS-Ark/OutputReceipt/v3",
    "BarkShield/WS-Ark/Proposal/v4",
    "BarkShield/WS-Ark/ReissueFp/v2",
    "BarkShield/WS-Ark/RoundParams/v5",
    "BarkShield/WakeupBucket/v1" ]

/-- Decidable pairwise-distinctness check on a list of strings. -/
def listNoDup : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNoDup xs

/-- **Kernel-Verified Domain-Tag Distinctness:**
    All 59 normative Bark-Shield domain-separation tags (60 including `BARK_SHIELD_PROTOCOL_ID`)
    are pairwise distinct (0 axioms!). -/
theorem barkShield_domain_registry_pairwise_distinct :
    listNoDup (BARK_SHIELD_PROTOCOL_ID :: barkShieldDomainTags) = true := by
  decide +kernel

/-- **XOF Output-Length Disjointness Corollary:**
    Framed Bark-Shield XOF queries requesting distinct output lengths (e.g. 32 B vs 66 B vs 98 B)
    never collide on oracle input even with identical labels and payloads. -/
theorem barkShield_xof_outlen_disjoint {l : String} {w v : Nat} {xs ys : List Bytes}
    (hl : (textBytes l).size < 2 ^ 64) (hw : w < 2 ^ 64) (hv : v < 2 ^ 64)
    (hne : w ≠ v) :
    query BARK_SHIELD_PROTOCOL_ID w l xs ≠ query BARK_SHIELD_PROTOCOL_ID v l ys := by
  intro hEq
  exact hne (domain_inj hl hl hw hv hEq).2

end ArkPrivacy.TranscriptFraming
