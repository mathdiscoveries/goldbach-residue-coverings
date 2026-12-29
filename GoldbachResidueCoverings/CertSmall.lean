/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import GoldbachResidueCoverings.CertKernel

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Small-Modulus Infeasibility Certificates (`y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37}`, Including
Strict `Z(7) ≤ 11`)

Zero-Mathlib (`Init`-only) pure-kernel infeasibility certificate(s) verified directly by
kernel reduction (`rfl` for `y ≤ 29` and strict `Z(7) ≤ 11`, `decide +kernel` for `y = 37`), with
zero `native_decide` and zero `sorry`.
-/

@[expose] public section

namespace GoldbachResidueCoverings.Cert


/-- Odd prime targets `3 ≤ p ≤ 5` (`2` primes). -/
def targets_y3_t5 : List Nat := [3, 5]

/-- Odd prime moduli `3 ≤ q ≤ 3` (`1` moduli), initially unbanned. -/
def free_y3_t5 : List (Nat × List Nat) := [(3, [])]

/-- Pure-kernel refutation certificate for `y = 3`, target `T = 5` (`strict = false`): `1` nodes (`1` uniform leaves, `0` Farkas weighted leaves). -/
def cert_y3_t5 : RefuteCert :=
  .leaf

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 3` covers all odd primes `≤ 5`. -/
theorem check_y3_t5 : checkRefute false targets_y3_t5 free_y3_t5 cert_y3_t5 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 7` (`3` primes). -/
def targets_y5_t7 : List Nat := [3, 5, 7]

/-- Odd prime moduli `3 ≤ q ≤ 5` (`2` moduli), initially unbanned. -/
def free_y5_t7 : List (Nat × List Nat) := [(3, []), (5, [])]

/-- Pure-kernel refutation certificate for `y = 5`, target `T = 7` (`strict = false`): `1` nodes (`1` uniform leaves, `0` Farkas weighted leaves). -/
def cert_y5_t7 : RefuteCert :=
  .leaf

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 5` covers all odd primes `≤ 7`. -/
theorem check_y5_t7 : checkRefute false targets_y5_t7 free_y5_t7 cert_y5_t7 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 13` (`5` primes). -/
def targets_y7_t13_strict : List Nat := [3, 5, 7, 11, 13]

/-- Odd prime moduli `3 ≤ q ≤ 7` (`3` moduli), initially unbanned. -/
def free_y7_t13_strict : List (Nat × List Nat) := [(3, []), (5, []), (7, [])]

/-- Pure-kernel refutation certificate for `y = 7`, target `T = 13` (`strict = true`): `1` nodes (`0` uniform leaves, `1` Farkas weighted leaves). -/
def cert_y7_t13_strict : RefuteCert :=
  .wleaf [(3, 2), (5, 2), (7, 3), (11, 2), (13, 1)]

/-- Pure-kernel check (`rfl`) certifying no strict covering for `y = 7` covers all odd primes `≤ 13`. -/
theorem check_y7_t13_strict : checkRefute true targets_y7_t13_strict free_y7_t13_strict cert_y7_t13_strict = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 19` (`7` primes). -/
def targets_y7_t19 : List Nat := [3, 5, 7, 11, 13, 17, 19]

/-- Odd prime moduli `3 ≤ q ≤ 7` (`3` moduli), initially unbanned. -/
def free_y7_t19 : List (Nat × List Nat) := [(3, []), (5, []), (7, [])]

/-- Pure-kernel refutation certificate for `y = 7`, target `T = 19` (`strict = false`): `1` nodes (`0` uniform leaves, `1` Farkas weighted leaves). -/
def cert_y7_t19 : RefuteCert :=
  .wleaf [(3, 2), (5, 1), (7, 2), (11, 2), (19, 1)]

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 7` covers all odd primes `≤ 19`. -/
theorem check_y7_t19 : checkRefute false targets_y7_t19 free_y7_t19 cert_y7_t19 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 31` (`10` primes). -/
def targets_y11_t31 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- Odd prime moduli `3 ≤ q ≤ 11` (`4` moduli), initially unbanned. -/
def free_y11_t31 : List (Nat × List Nat) := [(3, []), (5, []), (7, []), (11, [])]

/-- Pure-kernel refutation certificate for `y = 11`, target `T = 31` (`strict = false`): `4` nodes (`2` uniform leaves, `1` Farkas weighted leaves). -/
def cert_y11_t31 : RefuteCert :=
  .split 3 [
    (1, .leaf),
    (2, .wleaf [(7, 1), (13, 1), (19, 1), (31, 1)])
  ]
  (.leaf)

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 11` covers all odd primes `≤ 31`. -/
theorem check_y11_t31 : checkRefute false targets_y11_t31 free_y11_t31 cert_y11_t31 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 43` (`13` primes). -/
def targets_y13_t43 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

/-- Odd prime moduli `3 ≤ q ≤ 13` (`5` moduli), initially unbanned. -/
def free_y13_t43 : List (Nat × List Nat) := [(3, []), (5, []), (7, []), (11, []), (13, [])]

/-- Pure-kernel refutation certificate for `y = 13`, target `T = 43` (`strict = false`): `4` nodes (`1` uniform leaves, `2` Farkas weighted leaves). -/
def cert_y13_t43 : RefuteCert :=
  .split 3 [
    (1, .wleaf [(5, 1), (17, 1), (23, 1), (29, 1), (41, 1)]),
    (2, .wleaf [(7, 1), (13, 1), (19, 1), (31, 1), (37, 1), (43, 1)])
  ]
  (.leaf)

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 13` covers all odd primes `≤ 43`. -/
theorem check_y13_t43 : checkRefute false targets_y13_t43 free_y13_t43 cert_y13_t43 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 67` (`18` primes). -/
def targets_y17_t67 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

/-- Odd prime moduli `3 ≤ q ≤ 17` (`6` moduli), initially unbanned. -/
def free_y17_t67 : List (Nat × List Nat) := [(3, []), (5, []), (7, []), (11, []), (13, []), (17, [])]

/-- Pure-kernel refutation certificate for `y = 17`, target `T = 67` (`strict = false`): `4` nodes (`1` uniform leaves, `2` Farkas weighted leaves). -/
def cert_y17_t67 : RefuteCert :=
  .split 3 [
    (1, .wleaf [(5, 1), (11, 1), (17, 1), (23, 1), (29, 1), (41, 1), (47, 1), (53, 1), (59, 1)]),
    (2, .wleaf [(3, 1), (7, 2), (13, 2), (19, 1), (31, 2), (37, 1), (43, 2), (61, 2), (67, 2)])
  ]
  (.leaf)

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 17` covers all odd primes `≤ 67`. -/
theorem check_y17_t67 : checkRefute false targets_y17_t67 free_y17_t67 cert_y17_t67 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 103` (`26` primes). -/
def targets_y19_t103 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

/-- Odd prime moduli `3 ≤ q ≤ 19` (`7` moduli), initially unbanned. -/
def free_y19_t103 : List (Nat × List Nat) := [(3, []), (5, []), (7, []), (11, []), (13, []), (17, []), (19, [])]

/-- Pure-kernel refutation certificate for `y = 19`, target `T = 103` (`strict = false`): `9` nodes (`3` uniform leaves, `4` Farkas weighted leaves). -/
def cert_y19_t103 : RefuteCert :=
  .split 3 [
    (1, .wleaf [(5, 1), (11, 1), (17, 1), (23, 1), (29, 1), (41, 1), (47, 1), (53, 1), (59, 1)]),
    (2, .split 5 [
        (1, .leaf),
        (2, .wleaf [(3, 1), (13, 1), (19, 1), (31, 1), (43, 1), (61, 1), (73, 1), (103, 1)]),
        (3, .wleaf [(7, 1), (19, 1), (31, 1), (37, 1), (61, 1), (67, 1), (79, 1)]),
        (4, .leaf)
      ]
      (.leaf))
  ]
  (.wleaf [(5, 1), (7, 1), (11, 2), (13, 1), (17, 1), (19, 1), (23, 2), (29, 2), (31, 1), (37, 1), (41, 2), (43, 1), (47, 2), (53, 2), (59, 2), (61, 1), (67, 1), (71, 1), (79, 1), (83, 1), (97, 1), (101, 1)])

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 19` covers all odd primes `≤ 103`. -/
theorem check_y19_t103 : checkRefute false targets_y19_t103 free_y19_t103 cert_y19_t103 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 181` (`41` primes). -/
def targets_y29_t181 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

/-- Odd prime moduli `3 ≤ q ≤ 29` (`9` moduli), initially unbanned. -/
def free_y29_t181 : List (Nat × List Nat) := [(3, []), (5, []), (7, []), (11, []), (13, []), (17, []), (19, []), (23, []), (29, [])]

/-- Pure-kernel refutation certificate for `y = 29`, target `T = 181` (`strict = false`): `15` nodes (`4` uniform leaves, `8` Farkas weighted leaves). -/
def cert_y29_t181 : RefuteCert :=
  .split 3 [
    (1, .split 5 [
        (0, .leaf),
        (1, .wleaf [(3, 1), (17, 2), (23, 2), (29, 1), (47, 1), (53, 2), (59, 2), (83, 2), (89, 2), (107, 2), (113, 2), (137, 1), (149, 1), (167, 1), (173, 1), (179, 1)]),
        (2, .wleaf [(5, 1), (11, 1), (23, 1), (29, 1), (41, 2), (53, 2), (59, 2), (71, 2), (83, 2), (89, 2), (101, 2), (113, 1), (131, 1), (149, 1)]),
        (3, .wleaf [(11, 2), (17, 1), (29, 3), (41, 2), (47, 2), (59, 3), (71, 3), (89, 2), (101, 3), (107, 3), (131, 2), (137, 2), (149, 3), (167, 2), (179, 3)]),
        (4, .leaf)
      ]
      (.leaf)),
    (2, .split 5 [
        (1, .wleaf [(3, 1), (13, 1), (19, 1), (43, 1), (67, 1), (73, 1), (79, 1), (97, 1), (103, 1), (109, 1), (127, 1), (163, 1)]),
        (2, .wleaf [(3, 1), (13, 3), (19, 3), (31, 2), (43, 3), (73, 3), (79, 2), (103, 3), (109, 2), (139, 2), (151, 1), (163, 3), (181, 1)]),
        (3, .wleaf [(7, 2), (19, 1), (31, 2), (37, 1), (61, 2), (67, 2), (79, 2), (97, 2), (127, 2), (139, 1), (151, 1), (157, 1)]),
        (4, .wleaf [(7, 2), (13, 1), (31, 2), (37, 2), (43, 2), (61, 2), (67, 2), (73, 1), (97, 2), (103, 2), (127, 2), (151, 1), (157, 1)])
      ]
      (.leaf))
  ]
  (.wleaf [(5, 2), (7, 1), (11, 1), (13, 1), (17, 2), (23, 2), (29, 2), (31, 2), (37, 1), (41, 3), (43, 2), (47, 2), (53, 2), (59, 2), (61, 1), (67, 2), (71, 3), (73, 2), (79, 1), (83, 1), (89, 2), (97, 1), (101, 2), (103, 1), (107, 2), (109, 2), (113, 2), (127, 1), (131, 2), (137, 1), (139, 2), (149, 2), (151, 1), (163, 2), (167, 2), (179, 2)])

/-- Pure-kernel check (`rfl`) certifying no relaxed covering for `y = 29` covers all odd primes `≤ 181`. -/
theorem check_y29_t181 : checkRefute false targets_y29_t181 free_y29_t181 cert_y29_t181 = true := rfl

/-- Odd prime targets `3 ≤ p ≤ 271` (`57` primes). -/
def targets_y37_t271 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271]

/-- Odd prime moduli `3 ≤ q ≤ 37` (`11` moduli), initially unbanned. -/
def free_y37_t271 : List (Nat × List Nat) := [(3, []), (5, []), (7, []), (11, []), (13, []), (17, []), (19, []), (23, []), (29, []), (31, []), (37, [])]

/-- Pure-kernel refutation certificate for `y = 37`, target `T = 271` (`strict = false`): `29` nodes (`5` uniform leaves, `19` Farkas weighted leaves). -/
def cert_y37_t271 : RefuteCert :=
  .split 3 [
    (1, .split 5 [
        (1, .wleaf [(3, 1), (5, 2), (17, 3), (23, 2), (29, 2), (53, 3), (59, 1), (83, 2), (89, 3), (107, 3), (113, 4), (137, 4), (149, 4), (167, 3), (173, 4), (179, 3), (197, 3), (227, 2), (233, 4), (239, 1), (257, 3), (263, 2), (269, 2)]),
        (2, .wleaf [(3, 1), (5, 1), (11, 3), (23, 1), (29, 1), (41, 3), (53, 3), (59, 3), (71, 4), (83, 3), (89, 3), (101, 4), (113, 3), (131, 4), (149, 3), (173, 1), (179, 2), (191, 3), (233, 1), (239, 1), (251, 3), (263, 1), (269, 1)]),
        (3, .wleaf [(11, 2), (29, 3), (41, 3), (47, 3), (59, 4), (71, 3), (89, 3), (101, 4), (107, 4), (131, 4), (137, 4), (149, 4), (167, 4), (179, 4), (191, 4), (197, 3), (227, 2), (239, 2), (257, 1), (269, 1)]),
        (4, .wleaf [(3, 1), (11, 2), (17, 3), (23, 2), (41, 2), (47, 3), (53, 2), (71, 3), (83, 3), (101, 2), (107, 3), (113, 3), (131, 2), (137, 3), (167, 3), (173, 1), (191, 1), (197, 2), (227, 2), (233, 1), (257, 1), (263, 1)])
      ]
      (.leaf)),
    (2, .split 5 [
        (1, .wleaf [(3, 1), (7, 1), (13, 2), (19, 1), (37, 2), (43, 2), (67, 2), (73, 2), (79, 2), (97, 2), (103, 2), (109, 2), (127, 2), (157, 1), (163, 1), (193, 1), (199, 1), (223, 1), (229, 1)]),
        (2, .wleaf [(13, 1), (19, 2), (31, 5), (43, 4), (61, 3), (73, 2), (79, 5), (103, 4), (109, 3), (139, 5), (151, 5), (163, 5), (181, 3), (193, 3), (199, 4), (211, 5), (223, 5), (229, 1), (241, 3), (271, 4)]),
        (3, .split 7 [
            (1, .wleaf [(7, 1), (19, 2), (31, 2), (37, 1), (61, 2), (67, 2), (79, 2), (97, 1), (109, 2), (139, 2), (151, 2), (157, 2), (181, 1), (199, 2), (229, 1), (271, 1)]),
            (2, .wleaf [(19, 1), (31, 2), (61, 1), (67, 1), (97, 1), (109, 1), (127, 2), (139, 2), (151, 2), (157, 2), (181, 2), (199, 2), (211, 2), (229, 1), (241, 1), (271, 1)]),
            (3, .wleaf [(19, 1), (37, 1), (61, 1), (67, 1), (79, 1), (97, 1), (109, 1), (127, 1), (139, 1), (151, 1), (181, 1), (211, 1), (229, 1), (271, 1)]),
            (4, .wleaf [(7, 3), (19, 8), (31, 10), (37, 4), (61, 2), (79, 8), (97, 4), (127, 10), (139, 10), (157, 4), (181, 9), (199, 10), (211, 8), (229, 7), (241, 2), (271, 8)]),
            (5, .leaf),
            (6, .wleaf [(7, 1), (19, 1), (31, 2), (37, 1), (61, 1), (67, 1), (79, 2), (109, 1), (127, 2), (151, 2), (157, 1), (199, 2), (211, 1), (229, 1), (241, 1), (271, 2)])
          ]
          (.leaf)),
        (4, .split 7 [
            (0, .wleaf [(13, 1), (31, 1), (43, 1), (61, 1), (67, 1), (73, 1), (97, 1), (103, 1), (127, 1), (151, 1), (157, 1), (181, 1), (193, 1), (211, 1), (223, 1)]),
            (1, .wleaf [(7, 1), (13, 1), (31, 1), (37, 1), (61, 1), (67, 1), (73, 1), (97, 1), (103, 1), (157, 1), (193, 1), (223, 1)]),
            (2, .leaf),
            (3, .wleaf [(7, 2), (13, 1), (37, 1), (43, 3), (61, 1), (67, 3), (97, 2), (103, 3), (127, 3), (151, 3), (163, 3), (181, 1), (193, 1), (211, 2), (223, 2), (271, 1)]),
            (4, .wleaf [(7, 1), (13, 1), (31, 1), (43, 1), (61, 1), (73, 1), (97, 1), (103, 1), (127, 1), (157, 1), (223, 1)]),
            (5, .wleaf [(3, 1), (7, 1), (13, 2), (31, 2), (37, 1), (43, 1), (67, 2), (73, 2), (127, 2), (151, 1), (157, 2), (163, 2), (181, 1), (193, 2), (211, 1), (223, 1)]),
            (6, .wleaf [(3, 1), (7, 1), (31, 2), (37, 1), (43, 2), (61, 1), (67, 2), (73, 1), (103, 2), (127, 1), (151, 1), (163, 1), (193, 1), (211, 1)])
          ]
          (.leaf))
      ]
      (.wleaf [(7, 1), (13, 1), (19, 2), (31, 1), (37, 1), (43, 2), (61, 1), (67, 2), (73, 1), (79, 2), (97, 1), (103, 2), (109, 1), (127, 2), (139, 2), (151, 2), (157, 1), (163, 2), (181, 1), (199, 1), (211, 1), (223, 1)]))
  ]
  (.wleaf [(7, 3), (11, 2), (13, 2), (17, 3), (19, 3), (23, 3), (29, 2), (31, 3), (37, 3), (41, 2), (43, 4), (47, 5), (53, 4), (59, 3), (61, 2), (67, 4), (71, 4), (73, 4), (79, 5), (83, 5), (89, 3), (97, 3), (101, 4), (103, 3), (107, 5), (109, 2), (113, 3), (127, 3), (131, 4), (137, 3), (139, 4), (149, 3), (151, 3), (157, 2), (163, 4), (167, 2), (179, 4), (181, 2), (191, 3), (193, 1), (197, 2), (199, 3), (211, 4), (223, 4), (227, 1), (229, 2), (233, 1), (239, 4), (241, 1), (251, 2), (257, 1), (263, 3), (269, 2), (271, 4)])

/-- Pure-kernel check (`decide +kernel`) certifying no relaxed covering for `y = 37` covers all odd primes `≤ 271`. -/
theorem check_y37_t271 : checkRefute false targets_y37_t271 free_y37_t271 cert_y37_t271 = true := by
  decide +kernel

end GoldbachResidueCoverings.Cert
