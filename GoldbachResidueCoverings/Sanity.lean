/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GoldbachResidueCoverings
import Mathlib.Tactic.Linarith

/-!
# Definition Sanity and Outer-Binder Checks for `GoldbachResidueCoverings`

Named `theorem` declarations only (no `example`), zero `sorry`, zero `native_decide`,
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
Covers:
* Five `*_nonvacuous` declarations (each `∃ binders, True`) covering the outer binders of the
  five compared theorems in `Challenge.lean` that have them. Only the one for
  `paired_jacobsthal_upper_bound` tests hypotheses (`n = 3` meets `3 ≤ n`, evenness of `h₂(3)`
  and `h₂(3) + 1 < p₄²`). The other four (`exists_uncovered_odd_prime`,
  `exists_strictly_uncovered_odd_prime`, `exists_pairedCoprimeWindow`, `paper_prop_crt_lift`)
  only show that the outer binder types are inhabited; they do not test premises nested inside
  the statement, such as the relaxed-coverage premise of `paper_prop_crt_lift`. Premises nested
  inside conjunctions of the other compared theorems (for example the search-state hypotheses
  of `paper_lem_bnb_soundness`) are not witnessed here.
* Affirmative and negative calibration tests (one `_ground` and one `_mutant` theorem each)
  for the definitions they name: `evalVec`, `oddPrimesUpTo`, `oddPrimeCount`, `primorial`, the
  covering predicates, `prevOddPrime`, the least-uncovered, reach and extremal functions,
  `residueVectors`, `extendVec`, `IsComposite`, the Goldbach definitions, the branch-and-bound
  search definitions, `nthPrime`, the paired-Jacobsthal definitions, and the five headline
  witness vectors. The covering decidability instances `instDecidableRelaxedCovers` and
  `instDecidableStrictCovers` on the Trusted Definition Surface have no dedicated test here.
-/

@[expose] public section

namespace GoldbachResidueCoverings

open Finset
open GoldbachResidueCoverings.Cert

/-! ## Outer-Binder Checks for the Five Compared Theorems with Outer Binders -/

theorem exists_uncovered_odd_prime_nonvacuous :
    ∃ (_y : ℕ) (_a : ℕ → ℕ), True :=
  ⟨3, fun _ => 0, trivial⟩

theorem exists_strictly_uncovered_odd_prime_nonvacuous :
    ∃ (_y : ℕ) (_a : ℕ → ℕ), True :=
  ⟨3, fun _ => 0, trivial⟩

theorem exists_pairedCoprimeWindow_nonvacuous :
    ∃ (_n : ℕ), True :=
  ⟨3, trivial⟩

theorem paper_prop_crt_lift_nonvacuous :
    ∃ (_y _z : ℕ) (_a : ℕ → ℕ), True :=
  ⟨3, 3, fun _ => 0, trivial⟩

theorem paired_jacobsthal_upper_bound_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : Even (pairedJacobsthal n))
      (_ : pairedJacobsthal n + 1 < (nthPrime (n + 1)) ^ 2), True := by
  have h18 : pairedJacobsthal 3 = 18 := pairedJacobsthal_three
  have hev : Even (pairedJacobsthal 3) := by rw [h18]; exact ⟨9, rfl⟩
  have h5 : 5 < nthPrime 4 := by
    rw [← nthPrime_three]
    exact nthPrime_strictMono (by omega) (by omega)
  have hlt : pairedJacobsthal 3 + 1 < (nthPrime (3 + 1)) ^ 2 := by
    rw [h18]; nlinarith
  exact ⟨3, le_rfl, hev, hlt, trivial⟩

/-! ## Affirmative and Negative Definition Calibration Tests -/

theorem evalVec_ground : evalVec [(3, 2), (5, 1)] 3 = 2 := rfl
theorem evalVec_mutant : evalVec [(3, 2), (5, 1)] 7 ≠ 2 := by decide

theorem oddPrimesUpTo_ground : 3 ∈ oddPrimesUpTo 5 := by decide
theorem oddPrimesUpTo_mutant : 2 ∉ oddPrimesUpTo 5 := by decide

theorem oddPrimeCount_ground : oddPrimeCount 7 = 3 := by decide
theorem oddPrimeCount_mutant : oddPrimeCount 7 ≠ 4 := by decide

theorem primorial_ground : primorial 5 = 30 := by decide
theorem primorial_mutant : primorial 5 ≠ 15 := by decide

theorem relaxedCovers_ground : RelaxedCovers 3 (fun _ => 0) 3 :=
  ⟨3, by decide, rfl⟩
theorem relaxedCovers_mutant : ¬ RelaxedCovers 3 (fun _ => 0) 5 := by
  rintro ⟨q, hq, hmod⟩
  have hq3 : q = 3 := by
    have : oddPrimesUpTo 3 = {3} := by decide
    rw [this, Finset.mem_singleton] at hq
    exact hq
  subst hq3
  exact absurd hmod (by decide)

theorem strictCovers_ground : StrictCovers 3 (fun _ => 2) 5 :=
  ⟨3, by decide, by decide, rfl⟩
theorem strictCovers_mutant : ¬ StrictCovers 3 (fun _ => 0) 3 := by
  rintro ⟨q, hq, hne, _⟩
  have hq3 : q = 3 := by
    have : oddPrimesUpTo 3 = {3} := by decide
    rw [this, Finset.mem_singleton] at hq
    exact hq
  exact hne hq3

theorem relaxedCoversUpTo_ground : RelaxedCoversUpTo 3 (fun _ => 0) 3 := by
  intro p hp
  have hp3 : p = 3 := by
    have : oddPrimesUpTo 3 = {3} := by decide
    rw [this, Finset.mem_singleton] at hp
    exact hp
  subst hp3
  exact relaxedCovers_ground
theorem relaxedCoversUpTo_mutant : ¬ RelaxedCoversUpTo 3 (fun _ => 0) 5 := fun h =>
  relaxedCovers_mutant (h 5 (by decide))

theorem strictCoversUpTo_ground : StrictCoversUpTo 5 (evalVec [(3, 2), (5, 3)]) 5 := by
  intro p hp
  have hset : oddPrimesUpTo 5 = {3, 5} := by decide
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨5, by decide, by decide, by decide⟩
  · exact ⟨3, by decide, by decide, by decide⟩
theorem strictCoversUpTo_mutant : ¬ StrictCoversUpTo 3 (fun _ => 0) 3 := fun h =>
  strictCovers_mutant (h 3 (by decide))

theorem prevOddPrime_ground : prevOddPrime 7 = 5 := by decide
theorem prevOddPrime_mutant : prevOddPrime 7 ≠ 7 := by decide

theorem leastUncoveredRelaxed_ground : leastUncoveredRelaxed 3 (fun _ => 0) = 5 := by
  have hspec := leastUncoveredRelaxed_spec 3 (fun _ => 0)
  have hle : leastUncoveredRelaxed 3 (fun _ => 0) ≤ 5 :=
    Nat.find_min' (exists_uncovered_odd_prime 3 (fun _ => 0))
      ⟨by decide, by omega, relaxedCovers_mutant⟩
  have hne3 : leastUncoveredRelaxed 3 (fun _ => 0) ≠ 3 := by
    intro h; rw [h] at hspec; exact hspec.2.2 relaxedCovers_ground
  have hne4 : leastUncoveredRelaxed 3 (fun _ => 0) ≠ 4 := by
    intro h; rw [h] at hspec; exact absurd hspec.1 (by decide)
  omega
theorem leastUncoveredRelaxed_mutant : leastUncoveredRelaxed 3 (fun _ => 0) ≠ 3 := by
  rw [leastUncoveredRelaxed_ground]; decide

theorem leastUncoveredStrict_ground : leastUncoveredStrict 3 (fun _ => 0) = 3 := by
  have hspec := leastUncoveredStrict_spec 3 (fun _ => 0)
  have hle : leastUncoveredStrict 3 (fun _ => 0) ≤ 3 :=
    Nat.find_min' (exists_strictly_uncovered_odd_prime 3 (fun _ => 0))
      ⟨by decide, by omega, strictCovers_mutant⟩
  omega
theorem leastUncoveredStrict_mutant : leastUncoveredStrict 3 (fun _ => 0) ≠ 5 := by
  rw [leastUncoveredStrict_ground]; decide

theorem relaxedReach_ground : relaxedReach 3 (fun _ => 0) = 3 := by
  unfold relaxedReach
  rw [leastUncoveredRelaxed_ground]
  decide
theorem relaxedReach_mutant : relaxedReach 3 (fun _ => 0) ≠ 5 := by
  rw [relaxedReach_ground]; decide

theorem strictReach_ground : strictReach 3 (fun _ => 0) = 0 := by
  unfold strictReach
  rw [leastUncoveredStrict_ground]
  decide
theorem strictReach_mutant : strictReach 3 (fun _ => 0) ≠ 3 := by
  rw [strictReach_ground]; decide

theorem residueVectors_ground : (residueVectors 3).card = 3 :=
  brute_force_vector_counts.1
theorem residueVectors_mutant : (residueVectors 3).card ≠ 0 := by
  rw [residueVectors_ground]; decide

theorem extendVec_ground : extendVec 3 (fun _ => 2) 3 = 2 := by
  have h3 : 3 ∈ oddPrimesUpTo 3 := by decide
  simp [extendVec, h3]
theorem extendVec_mutant : extendVec 3 (fun _ => 2) 5 ≠ 2 := by
  have h5 : 5 ∉ oddPrimesUpTo 3 := by decide
  simp [extendVec, h5]

theorem zStar_ground : zStar 3 = 3 := proposition1_small_values.1
theorem zStar_mutant : zStar 3 ≠ 0 := by rw [zStar_ground]; decide

theorem ZStrict_ground : ZStrict 3 = 0 := proposition1_small_values.2.1
theorem ZStrict_mutant : ZStrict 3 ≠ 3 := by rw [ZStrict_ground]; decide

theorem isComposite_ground : IsComposite 9 := ⟨by omega, by decide⟩
theorem isComposite_mutant : ¬ IsComposite 7 := fun h => h.2 (by decide)

theorem hasGoldbachRep_ground : HasGoldbachRep 6 :=
  ⟨3, by decide, by decide, by omega⟩
theorem hasGoldbachRep_mutant : ¬ HasGoldbachRep 3 := by
  rintro ⟨p, hp, hnp, hle⟩
  have h2 : 2 ≤ p := hp.two_le
  have : p = 2 ∨ p = 3 := by omega
  rcases this with rfl | rfl <;> exact absurd hnp (by decide)

theorem leastGoldbachPrime_ground : leastGoldbachPrime 6 hasGoldbachRep_ground = 3 := by
  have hspec := Nat.find_spec hasGoldbachRep_ground
  have hle : leastGoldbachPrime 6 hasGoldbachRep_ground ≤ 3 :=
    Nat.find_min' hasGoldbachRep_ground ⟨by decide, by decide, by omega⟩
  have h2 : 2 ≤ leastGoldbachPrime 6 hasGoldbachRep_ground := hspec.1.two_le
  have hne2 : leastGoldbachPrime 6 hasGoldbachRep_ground ≠ 2 := by
    intro h
    unfold leastGoldbachPrime at h
    rw [h] at hspec
    exact absurd hspec.2.1 (by decide)
  omega
theorem leastGoldbachPrime_mutant : leastGoldbachPrime 6 hasGoldbachRep_ground ≠ 2 := by
  rw [leastGoldbachPrime_ground]; decide

theorem searchStateFree_ground : SearchState.free (rootState 3 3) = oddPrimesUpTo 3 := by
  simp [SearchState.free, rootState]
theorem searchStateFree_mutant : 5 ∉ SearchState.free (rootState 3 3) := by
  rw [searchStateFree_ground]; decide

theorem rootState_ground : (rootState 3 3).L = oddPrimesUpTo 3 := rfl
theorem rootState_mutant : (rootState 3 3).D ≠ oddPrimesUpTo 3 := by
  simp only [rootState]
  intro h
  have h3 : (3 : ℕ) ∈ (∅ : Finset ℕ) := h ▸ (by decide : 3 ∈ oddPrimesUpTo 3)
  exact Finset.notMem_empty 3 h3

theorem stateCompatible_ground : StateCompatible (rootState 3 3) (fun _ => 0) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _),
          fun _ _ => Finset.notMem_empty _, ?_⟩
  intro p hp
  have hp3 : p = 3 := by
    have : oddPrimesUpTo 3 = {3} := by decide
    rw [rootState_ground, this, Finset.mem_singleton] at hp
    exact hp
  subst hp3
  exact ⟨3, by rw [searchStateFree_ground]; decide, rfl⟩
theorem stateCompatible_mutant : ¬ StateCompatible (rootState 3 5) (fun _ => 0) := by
  rintro ⟨_, _, hcov⟩
  rcases hcov 5 (by simp [rootState]; decide) with ⟨q, hq, hmod⟩
  rw [SearchState.free] at hq
  simp only [rootState, Finset.sdiff_empty] at hq
  exact relaxedCovers_mutant ⟨q, hq, hmod⟩

theorem candidateModuli_ground : candidateModuli (rootState 3 3) 3 = [3] := by
  have hfree : (rootState 3 3).free = {3} := by
    rw [searchStateFree_ground]; decide
  unfold candidateModuli
  rw [hfree]
  simp [rootState]
theorem candidateModuli_mutant : candidateModuli (rootState 3 3) 3 ≠ [] := by
  rw [candidateModuli_ground]; decide

theorem partitionChild_ground :
    (partitionChild (rootState 3 3) 3 ⟨0, by rw [candidateModuli_ground]; decide⟩).D = {3} := by
  unfold partitionChild
  simp only [candidateModuli_ground]
  simp [rootState]
theorem partitionChild_mutant :
    (partitionChild (rootState 3 3) 3 ⟨0, by rw [candidateModuli_ground]; decide⟩).L ≠ {3} := by
  have hL : (partitionChild (rootState 3 3) 3
      ⟨0, by rw [candidateModuli_ground]; decide⟩).L = ∅ := by
    simp only [partitionChild, candidateModuli_ground]
    have h3 : (rootState 3 3).L = {3} := by rw [rootState_ground]; decide
    rw [h3]
    decide
  rw [hL]
  decide

theorem bestGain_ground : bestGain 3 {3, 5} ∅ = 1 := by decide
theorem bestGain_mutant : bestGain 3 {3, 5} ∅ ≠ 2 := by decide

theorem capacitySum_ground : capacitySum (rootState 3 5) = 1 := by
  have hfree : (rootState 3 5).free = {3} := by
    simp [SearchState.free, rootState]; decide
  have hL : (rootState 3 5).L = {3, 5} := by
    simp [rootState]; decide
  unfold capacitySum
  rw [hfree, hL]
  simp [rootState, bestGain_ground]
theorem capacitySum_mutant : capacitySum (rootState 3 5) ≠ 2 := by
  rw [capacitySum_ground]; decide

theorem bnbRefutation_ground : BnBRefutation 3 5 (rootState 3 5) := by
  apply BnBRefutation.capacityPrune
  rw [capacitySum_ground]
  have hL : (rootState 3 5).L.card = 2 := by simp [rootState]; decide
  omega
theorem bnbRefutation_mutant : ¬ BnBRefutation 3 3 (rootState 3 3) := fun h =>
  paper_lem_bnb_soundness.2.2.1 h (fun _ => 0) stateCompatible_ground

theorem nthPrime_ground : nthPrime 3 = 5 := nthPrime_three
theorem nthPrime_mutant : nthPrime 3 ≠ 3 := by rw [nthPrime_ground]; decide

theorem isPairedCoprimeWindow_ground : IsPairedCoprimeWindow 3 18 := by
  rw [← pairedJacobsthal_three]
  exact pairedJacobsthal_spec 3
theorem isPairedCoprimeWindow_mutant : ¬ IsPairedCoprimeWindow 3 0 := fun h => by
  have := h.1; omega

theorem pairedJacobsthal_ground : pairedJacobsthal 3 = 18 := pairedJacobsthal_three
theorem pairedJacobsthal_mutant : pairedJacobsthal 3 ≠ 0 := by
  rw [pairedJacobsthal_ground]; decide

theorem wit41Rel_ground : wit41Rel.length = 12 := rfl
theorem wit41Rel_mutant : wit41Rel ≠ [] := by decide

theorem wit41Str_ground : wit41Str.length = 12 := rfl
theorem wit41Str_mutant : wit41Str ≠ wit41Rel := by decide

theorem wit43Str_ground : wit43Str.length = 13 := rfl
theorem wit43Str_mutant : wit43Str ≠ [] := by decide

theorem wit47Str_ground : wit47Str.length = 14 := rfl
theorem wit47Str_mutant : wit47Str ≠ [] := by decide

theorem wit53Str_ground : wit53Str.length = 15 := rfl
theorem wit53Str_mutant : wit53Str ≠ [] := by decide

end GoldbachResidueCoverings
