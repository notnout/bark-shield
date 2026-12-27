/-
  ArkPrivacyLean.SecpOrderPrimeCert
  =================================
  Standalone pure Lean 4 (zero Mathlib, zero `VCVio`, zero `sorry`, zero `native_decide`,
  zero `Classical.choice` — axioms `[propext, Quot.sound]` only) kernel-checked
  13-node Pratt/Lucas primality certificate for the Bitcoin `secp256k1` group order
  `ArkPrivacy.SECP_N`.

  Reuses `ArkPrivacy.P521Cert.IsPrime`, `smallPrimeOk`/`isPrime_of_smallPrimeOk`, and
  `prime_of_lucasPowOk` from `ArkPrivacyLean.P521OrderPrimeCert` so this module is a
  lightweight leaf importable by both `lean/` (v4.33.1) and `lean-vcv/` (v4.36.0).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.P521OrderPrimeCert

namespace ArkPrivacy.SecpCert

open ArkPrivacy.P521Cert

private theorem p_2     : IsPrime 2     := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_3     : IsPrime 3     := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_5     : IsPrime 5     := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_7     : IsPrime 7     := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_11    : IsPrime 11    := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_17    : IsPrime 17    := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_19    : IsPrime 19    := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_29    : IsPrime 29    := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_41    : IsPrime 41    := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_59    : IsPrime 59    := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_97    : IsPrime 97    := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_109   : IsPrime 109   := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_113   : IsPrime 113   := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_149   : IsPrime 149   := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_293   : IsPrime 293   := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_461   : IsPrime 461   := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_631   : IsPrime 631   := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_797   : IsPrime 797   := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_1871  : IsPrime 1871  := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_2011  : IsPrime 2011  := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_2731  : IsPrime 2731  := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_2861  : IsPrime 2861  := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_4051  : IsPrime 4051  := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_9349  : IsPrime 9349  := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_16699 : IsPrime 16699 := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)
private theorem p_28181 : IsPrime 28181 := isPrime_of_smallPrimeOk (bound := 170) (by decide +kernel)

private theorem node_85831 : IsPrime 85831 := by
  refine prime_of_lucasPowOk (fuel := 18) (a := 3)
    (qs := [(2, 1), (3, 1), (5, 1), (2861, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_3
  · exact p_5
  · exact p_2861

private theorem node_120233 : IsPrime 120233 := by
  refine prime_of_lucasPowOk (fuel := 18) (a := 3)
    (qs := [(2, 3), (7, 1), (19, 1), (113, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_7
  · exact p_19
  · exact p_113

private theorem node_305873 : IsPrime 305873 := by
  refine prime_of_lucasPowOk (fuel := 20) (a := 3)
    (qs := [(2, 4), (7, 1), (2731, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact p_2
  · exact p_7
  · exact p_2731

private theorem node_1627771 : IsPrime 1627771 := by
  refine prime_of_lucasPowOk (fuel := 22) (a := 3)
    (qs := [(2, 1), (3, 1), (5, 1), (29, 1), (1871, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_3
  · exact p_5
  · exact p_29
  · exact p_1871

private theorem node_4681609 : IsPrime 4681609 := by
  refine prime_of_lucasPowOk (fuel := 24) (a := 23)
    (qs := [(2, 3), (3, 1), (97, 1), (2011, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_3
  · exact p_97
  · exact p_2011

private theorem node_44706919 : IsPrime 44706919 := by
  refine prime_of_lucasPowOk (fuel := 27) (a := 6)
    (qs := [(2, 1), (3, 1), (797, 1), (9349, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_3
  · exact p_797
  · exact p_9349

private theorem node_545358713 : IsPrime 545358713 := by
  refine prime_of_lucasPowOk (fuel := 31) (a := 5)
    (qs := [(2, 3), (41, 1), (59, 1), (28181, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_41
  · exact p_59
  · exact p_28181

private theorem node_297159362677 : IsPrime 297159362677 := by
  refine prime_of_lucasPowOk (fuel := 40) (a := 2)
    (qs := [(2, 2), (3, 2), (11, 1), (461, 1), (1627771, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_3
  · exact p_11
  · exact p_461
  · exact node_1627771

private theorem node_107361793816595537 : IsPrime 107361793816595537 := by
  refine prime_of_lucasPowOk (fuel := 58) (a := 3)
    (qs := [(2, 4), (16699, 1), (85831, 1), (4681609, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_16699
  · exact node_85831
  · exact node_4681609

private theorem node_174723607534414371449 : IsPrime 174723607534414371449 := by
  refine prime_of_lucasPowOk (fuel := 69) (a := 3)
    (qs := [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1), (44706919, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_17
  · exact p_59
  · exact p_4051
  · exact node_120233
  · exact node_44706919

private theorem node_29047611873442575647497758179 :
    IsPrime 29047611873442575647497758179 := by
  refine prime_of_lucasPowOk (fuel := 96) (a := 2)
    (qs := [(2, 1), (293, 1), (305873, 1), (545358713, 1), (297159362677, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_293
  · exact node_305873
  · exact node_545358713
  · exact node_297159362677

private theorem node_341948486974166000522343609283189 :
    IsPrime 341948486974166000522343609283189 := by
  refine prime_of_lucasPowOk (fuel := 110) (a := 2)
    (qs := [(2, 2), (3, 3), (109, 1), (29047611873442575647497758179, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_3
  · exact p_109
  · exact node_29047611873442575647497758179

/-- **Theorem (Bitcoin `secp256k1` Group Order Primality — Zero Mathlib, Zero `Classical.choice`):**
    The 256-bit `secp256k1` group order `ArkPrivacy.SECP_N` is prime, certified in Lean's
    kernel via a complete 13-node Pratt/Lucas tree reusing `P521OrderPrimeCert`. -/
theorem secp_n_prime : IsPrime ArkPrivacy.SECP_N := by
  refine prime_of_lucasPowOk (fuel := 257) (a := 7)
    (qs := [(2, 6), (3, 1), (149, 1), (631, 1),
            (107361793816595537, 1), (174723607534414371449, 1),
            (341948486974166000522343609283189, 1)]) ?_ (by decide +kernel)
  intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_2
  · exact p_3
  · exact p_149
  · exact p_631
  · exact node_107361793816595537
  · exact node_174723607534414371449
  · exact node_341948486974166000522343609283189

end ArkPrivacy.SecpCert
