/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.LSeries.PrimesInAP

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.GCD

/-!
# Goldbach: exact residue coverings for moduli up to 53 — Palomar Challenge Specification

Standalone, Mathlib-only specification of all 18 compared theorems (covering all 5 of 5 proved
main results, the `h₂(3) = 18` sanity witness, unconditional Dirichlet finiteness, brute-force
counts, compositeness of `n - p` for four explicit CRT lift values `n`, and the stated conclusions
of worked examples) from *Goldbach: exact residue coverings for moduli up to 53*. Range,
evenness and congruence checks of the CRT lifts, and the `y = 7` residue vector `wit7Rel` used in
the proof of `p(98) = 19`, live in the library and are not part of the compared statements. The
`y = 41` vectors `wit41Rel` and `wit41Str` of the relaxed-versus-strict worked example, like the
other headline witnesses, are defined in this file and are part of the comparison.

Every `sorry` below is discharged unconditionally in `Solution.lean` (pure-kernel Lean 4.35 +
Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace GoldbachResidueCoverings.Cert

/-- Pure-kernel deterministic witness lookup: `evalVec qa q` returns the second component of the
first pair with first component `q`, or `0` if there is no match. -/
def evalVec (qa : List (Nat × Nat)) (q : Nat) : Nat :=
  qa.foldr (fun x acc => if Nat.beq x.1 q then x.2 else acc) 0

end GoldbachResidueCoverings.Cert

namespace GoldbachResidueCoverings

open Finset
open GoldbachResidueCoverings.Cert

/-! ## Core Definitions (`GoldbachResidueCoverings.Defs`) -/

def oddPrimesUpTo (x : ℕ) : Finset ℕ :=
  (Finset.Icc 3 x).filter Nat.Prime

def oddPrimeCount (x : ℕ) : ℕ :=
  (oddPrimesUpTo x).card

def primorial (y : ℕ) : ℕ :=
  2 * ∏ q ∈ oddPrimesUpTo y, q

def RelaxedCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ q ∈ oddPrimesUpTo y, p ≡ a q [MOD q]

def StrictCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ q ∈ oddPrimesUpTo y, q ≠ p ∧ p ≡ a q [MOD q]

instance instDecidableRelaxedCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) :
    Decidable (RelaxedCovers y a p) :=
  inferInstanceAs (Decidable (∃ q ∈ oddPrimesUpTo y, p ≡ a q [MOD q]))

instance instDecidableStrictCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) :
    Decidable (StrictCovers y a p) :=
  inferInstanceAs (Decidable (∃ q ∈ oddPrimesUpTo y, q ≠ p ∧ p ≡ a q [MOD q]))

def RelaxedCoversUpTo (y : ℕ) (a : ℕ → ℕ) (z : ℕ) : Prop :=
  ∀ p ∈ oddPrimesUpTo z, RelaxedCovers y a p

def StrictCoversUpTo (y : ℕ) (a : ℕ → ℕ) (z : ℕ) : Prop :=
  ∀ p ∈ oddPrimesUpTo z, StrictCovers y a p

theorem exists_uncovered_odd_prime (y : ℕ) (a : ℕ → ℕ) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ ¬ RelaxedCovers y a p := by
  sorry

theorem exists_strictly_uncovered_odd_prime (y : ℕ) (a : ℕ → ℕ) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ ¬ StrictCovers y a p := by
  sorry

def prevOddPrime (m : ℕ) : ℕ :=
  ((Finset.Ico 3 m).filter Nat.Prime).sup id

noncomputable def leastUncoveredRelaxed (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  Nat.find (exists_uncovered_odd_prime y a)

noncomputable def leastUncoveredStrict (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  Nat.find (exists_strictly_uncovered_odd_prime y a)

noncomputable def relaxedReach (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  prevOddPrime (leastUncoveredRelaxed y a)

noncomputable def strictReach (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  prevOddPrime (leastUncoveredStrict y a)

def residueVectors (y : ℕ) : Finset (oddPrimesUpTo y → ℕ) :=
  Fintype.piFinset (fun q : oddPrimesUpTo y => Finset.range q.1)

def extendVec (y : ℕ) (v : oddPrimesUpTo y → ℕ) (q : ℕ) : ℕ :=
  if h : q ∈ oddPrimesUpTo y then v ⟨q, h⟩ else 0

noncomputable def zStar (y : ℕ) : ℕ :=
  (residueVectors y).sup (fun v => relaxedReach y (extendVec y v))

noncomputable def ZStrict (y : ℕ) : ℕ :=
  (residueVectors y).sup (fun v => strictReach y (extendVec y v))

def IsComposite (m : ℕ) : Prop :=
  4 ≤ m ∧ ¬ Nat.Prime m

def HasGoldbachRep (n : ℕ) : Prop :=
  ∃ p, Nat.Prime p ∧ Nat.Prime (n - p) ∧ p ≤ n

noncomputable def leastGoldbachPrime (n : ℕ) (h : HasGoldbachRep n) : ℕ :=
  Nat.find h

/-! ## Branch-and-Bound & Paired Jacobsthal Definitions (`GoldbachResidueCoverings.Structural`) -/

structure SearchState (y T : ℕ) where
  L : Finset ℕ
  D : Finset ℕ
  A : ℕ → ℕ
  B : ℕ → Finset ℕ
  hL : L ⊆ oddPrimesUpTo T
  hD : D ⊆ oddPrimesUpTo y

def SearchState.free {y T : ℕ} (s : SearchState y T) : Finset ℕ :=
  oddPrimesUpTo y \ s.D

def StateCompatible {y T : ℕ} (s : SearchState y T) (a : ℕ → ℕ) : Prop :=
  (∀ q ∈ s.D, a q % q = s.A q) ∧
  (∀ q ∈ s.free, a q % q ∉ s.B q) ∧
  (∀ p ∈ s.L, ∃ q ∈ s.free, p ≡ a q [MOD q])

def rootState (y T : ℕ) : SearchState y T where
  L := oddPrimesUpTo T
  D := ∅
  A := fun _ => 0
  B := fun _ => ∅
  hL := Subset.rfl
  hD := Finset.empty_subset _

def candidateModuli {y T : ℕ} (s : SearchState y T) (t : ℕ) : List ℕ :=
  (s.free.filter (fun q => t % q ∉ s.B q)).sort (· ≤ ·)

def partitionChild {y T : ℕ} (s : SearchState y T) (t : ℕ)
    (j : Fin (candidateModuli s t).length) : SearchState y T :=
  let cands := candidateModuli s t
  let qj := cands[j]'j.2
  { L := s.L.filter (fun p => p % qj ≠ t % qj)
    D := insert qj s.D
    A := Function.update s.A qj (t % qj)
    B := fun q =>
      if q ∈ cands.take j.1 then insert (t % q) (s.B q) else s.B q
    hL := Subset.trans (Finset.filter_subset _ _) s.hL
    hD := fun q hq =>
      Or.elim (Finset.mem_insert.mp hq)
        (fun h => h ▸ (Finset.mem_sdiff.mp
          ((Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.2))).1)).1)
        (fun h => s.hD h) }

def bestGain (q : ℕ) (L : Finset ℕ) (B : Finset ℕ) : ℕ :=
  ((Finset.range q).filter (fun a => a ∉ B)).sup (fun a => (L.filter (fun p => p % q = a)).card)

def capacitySum {y T : ℕ} (s : SearchState y T) : ℕ :=
  ∑ q ∈ s.free, bestGain q s.L (s.B q)

inductive BnBRefutation (y T : ℕ) : SearchState y T → Prop where
  | capacityPrune (s : SearchState y T) (hcap : capacitySum s < s.L.card) :
      BnBRefutation y T s
  | branch (s : SearchState y T) (hL : s.L.Nonempty)
      (hchildren : ∀ j : Fin (candidateModuli s (s.L.min' hL)).length,
        BnBRefutation y T (partitionChild s (s.L.min' hL) j)) :
      BnBRefutation y T s

noncomputable def nthPrime (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth Nat.Prime (n - 1)

def IsPairedCoprimeWindow (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ a b : ℤ, (2 : ℤ) ∣ (b - a) →
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧
      Int.gcd (a + i) (primorial (nthPrime n)) = 1 ∧
      Int.gcd (b + i) (primorial (nthPrime n)) = 1

theorem exists_pairedCoprimeWindow (n : ℕ) : ∃ m, IsPairedCoprimeWindow n m := by
  sorry

open Classical in
noncomputable def pairedJacobsthal (n : ℕ) : ℕ :=
  Nat.find (exists_pairedCoprimeWindow n)

/-! ## Explicit Headline Covering Witnesses (`GoldbachResidueCoverings.ExactValues`) -/

def wit41Rel : List (ℕ × ℕ) :=
  [(3, 2), (5, 3), (7, 3), (11, 6), (13, 8), (17, 7), (19, 10), (23, 1), (29, 10), (31, 19),
   (37, 0), (41, 38)]

def wit41Str : List (ℕ × ℕ) :=
  [(3, 2), (5, 3), (7, 3), (11, 6), (13, 8), (17, 7), (19, 10), (23, 1), (29, 10), (31, 6),
   (37, 19), (41, 38)]

def wit43Str : List (ℕ × ℕ) :=
  [(3, 1), (5, 3), (7, 1), (11, 4), (13, 11), (17, 13), (19, 17), (23, 18), (29, 21), (31, 14),
   (37, 5), (41, 19), (43, 11)]

def wit47Str : List (ℕ × ℕ) :=
  [(3, 2), (5, 2), (7, 5), (11, 2), (13, 4), (17, 3), (19, 14), (23, 7), (29, 2), (31, 8),
   (37, 3), (41, 29), (43, 30), (47, 40)]

def wit53Str : List (ℕ × ℕ) :=
  [(3, 2), (5, 2), (7, 6), (11, 10), (13, 8), (17, 11), (19, 8), (23, 18), (29, 19), (31, 3),
   (37, 14), (41, 31), (43, 34), (47, 23), (53, 8)]

/-! ## 18 Compared Theorems -/

/-- **Theorem 1 (`thm:exact-values`, complete bundle):** exact values, odd-prime counts, strict
witnesses `1 ≤ a_q < q`, strict coverage, least uncovered primes, and universal relaxed
infeasibility for `y ∈ {41, 43, 47, 53}`. -/
theorem paper_thm_exact_values :
    (zStar 41 = 317 ∧ ZStrict 41 = 317 ∧
     zStar 43 = 409 ∧ ZStrict 43 = 409 ∧
     zStar 47 = 491 ∧ ZStrict 47 = 491 ∧
     zStar 53 = 607 ∧ ZStrict 53 = 607) ∧
    (oddPrimeCount 317 = 65 ∧ oddPrimeCount 409 = 79 ∧
     oddPrimeCount 491 = 93 ∧ oddPrimeCount 607 = 110) ∧
    ((wit41Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true ∧
     (wit43Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true ∧
     (wit47Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true ∧
     (wit53Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true) ∧
    (StrictCoversUpTo 41 (evalVec wit41Str) 317 ∧
     StrictCoversUpTo 43 (evalVec wit43Str) 409 ∧
     StrictCoversUpTo 47 (evalVec wit47Str) 491 ∧
     StrictCoversUpTo 53 (evalVec wit53Str) 607) ∧
    (leastUncoveredStrict 41 (evalVec wit41Str) = 331 ∧
     leastUncoveredStrict 43 (evalVec wit43Str) = 419 ∧
     leastUncoveredStrict 47 (evalVec wit47Str) = 499 ∧
     leastUncoveredStrict 53 (evalVec wit53Str) = 613) ∧
    ((∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 41 a 331) ∧
     (∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 43 a 419) ∧
     (∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 47 a 499) ∧
     (∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 53 a 613)) := by
  sorry

/-- **Theorem 1 (`thm:exact-values`, headline equalities).** -/
theorem theorem1_exact_values :
    zStar 41 = 317 ∧ ZStrict 41 = 317 ∧
    zStar 43 = 409 ∧ ZStrict 43 = 409 ∧
    zStar 47 = 491 ∧ ZStrict 47 = 491 ∧
    zStar 53 = 607 ∧ ZStrict 53 = 607 := by
  sorry

/-- **Proposition 2 (`prop:small-values`):** exact `z*(y)` and `Z(y)` for
`y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37}` (not `y = 23` or `y = 31`). -/
theorem proposition1_small_values :
    zStar 3 = 3 ∧ ZStrict 3 = 0 ∧
    zStar 5 = 5 ∧ ZStrict 5 = 5 ∧
    zStar 7 = 17 ∧ ZStrict 7 = 11 ∧
    zStar 11 = 29 ∧ ZStrict 11 = 29 ∧
    zStar 13 = 41 ∧ ZStrict 13 = 41 ∧
    zStar 17 = 61 ∧ ZStrict 17 = 61 ∧
    zStar 19 = 101 ∧ ZStrict 19 = 101 ∧
    zStar 29 = 179 ∧ ZStrict 29 = 179 ∧
    zStar 37 = 269 ∧ ZStrict 37 = 269 := by
  sorry

theorem ZStrict_7_lt_zStar_7 : ZStrict 7 < zStar 7 := by
  sorry

theorem ZStrict_3_lt_zStar_3 : ZStrict 3 < zStar 3 := by
  sorry

theorem zStar_plateau_identities :
    zStar 20 = zStar 19 ∧ zStar 30 = zStar 29 ∧ zStar 40 = zStar 37 := by
  sorry

/-- **Proposition 3 (`prop:crt-lift`, complete bundle).** -/
theorem paper_prop_crt_lift (y z : ℕ) (a : ℕ → ℕ) :
    ZStrict y ≤ zStar y ∧
    (StrictCoversUpTo y a (zStar y) → ZStrict y = zStar y) ∧
    (RelaxedCoversUpTo y a (zStar y) → (∀ q ∈ oddPrimesUpTo y, a q % q ≠ 0) → ZStrict y = zStar y) ∧
    (∃! n : ℕ, z + y < n ∧ n ≤ z + y + primorial y ∧
      n ≡ 0 [MOD 2] ∧ ∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q]) ∧
    (RelaxedCoversUpTo y a z → ∀ n, z + y < n → n ≡ 0 [MOD 2] →
      (∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q]) →
      (∀ p ∈ oddPrimesUpTo z, IsComposite (n - p)) ∧
      (3 ≤ y → ∀ hgb : HasGoldbachRep n, z < leastGoldbachPrime n hgb)) := by
  sorry

/-- **Lemma 4 (`lem:bnb-soundness`, complete bundle).** -/
theorem paper_lem_bnb_soundness :
    (∀ {y T : ℕ} (s : SearchState y T) {t : ℕ}, t ∈ s.L →
      (∀ a : ℕ → ℕ, StateCompatible s a ↔ ∃ j, StateCompatible (partitionChild s t j) a) ∧
      (∀ j₁ j₂ : Fin (candidateModuli s t).length, j₁ ≠ j₂ →
        ∀ a : ℕ → ℕ, ¬ (StateCompatible (partitionChild s t j₁) a ∧
          StateCompatible (partitionChild s t j₂) a)) ∧
      ((candidateModuli s t).length = 0 → ∀ a : ℕ → ℕ, ¬ StateCompatible s a)) ∧
    (∀ {y T : ℕ} (s : SearchState y T), capacitySum s < s.L.card →
      ∀ a : ℕ → ℕ, ¬ StateCompatible s a) ∧
    (∀ {y T : ℕ} {s : SearchState y T}, BnBRefutation y T s →
      ∀ a : ℕ → ℕ, ¬ StateCompatible s a) ∧
    (∀ {y T : ℕ}, Nat.Prime T → 3 ≤ T → BnBRefutation y T (rootState y T) →
      (∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo y a T) ∧ zStar y < T) := by
  sorry

/-- **Proposition 5 (`prop:h2-bound`):** paired-Jacobsthal upper bound `z*(p_n) < h₂(n)`. -/
theorem paired_jacobsthal_upper_bound {n : ℕ} (hn : 3 ≤ n)
    (heven : Even (pairedJacobsthal n))
    (hlt : pairedJacobsthal n + 1 < (nthPrime (n + 1)) ^ 2) :
    zStar (nthPrime n) < pairedJacobsthal n := by
  sorry

/-- Exact sanity witness: `h₂(3) = 18` (`p_3 = 5`, `p_3# = 30`). -/
theorem pairedJacobsthal_three : pairedJacobsthal 3 = 18 := by
  sorry

theorem brute_force_vector_counts :
    (residueVectors 3).card = 3 ∧
    (residueVectors 5).card = 15 ∧
    (residueVectors 7).card = 105 ∧
    (residueVectors 11).card = 1155 ∧
    (residueVectors 13).card = 15015 ∧
    (residueVectors 17).card = 255255 := by
  sorry

theorem worked_example_y3 :
    primorial 3 = 6 ∧ (12 : ℕ) % 2 = 0 ∧ (12 : ℕ) % 3 = 0 ∧ IsComposite (12 - 3) := by
  sorry

theorem worked_example_y7_goldbach_98 :
    ∃ hgb : HasGoldbachRep 98, leastGoldbachPrime 98 hgb = 19 := by
  sorry

theorem worked_example_y41_relaxed_vs_strict :
    relaxedReach 41 (evalVec wit41Rel) = 317 ∧
    strictReach 41 (evalVec wit41Rel) = 31 ∧
    strictReach 41 (evalVec wit41Str) = 317 := by
  sorry

theorem headline_crt_lifts_composite :
    (∀ p ∈ oddPrimesUpTo 317, IsComposite (144519147931868 - p)) ∧
    (∀ p ∈ oddPrimesUpTo 409, IsComposite (6814588972726858 - p)) ∧
    (∀ p ∈ oddPrimesUpTo 491, IsComposite (566671167283642412 - p)) ∧
    (∀ p ∈ oddPrimesUpTo 607, IsComposite (20515530269698679522 - p)) := by
  sorry

end GoldbachResidueCoverings
