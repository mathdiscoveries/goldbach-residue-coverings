/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import GoldbachResidueCoverings.CertKernel
public import GoldbachResidueCoverings.CertSmall
public import GoldbachResidueCoverings.Cert41
public import GoldbachResidueCoverings.Cert43
public import GoldbachResidueCoverings.Cert47
public import GoldbachResidueCoverings.Cert53
public import GoldbachResidueCoverings.Defs
public import GoldbachResidueCoverings.Structural
public import GoldbachResidueCoverings.ExactValues

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Draft 2 Paper Statement Wrappers & `h₂(3) = 18` Sanity Witness (`GoldbachResidueCoverings.PaperDraft2`)

Provides single-declaration wrappers matching every numbered theorem, proposition,
and lemma of Draft 2 of *Exact Residue Coverings of the Odd Primes for Moduli up to 53*:
- `paper_thm_exact_values` (`thm:exact-values`, Theorem 1),
- `proposition1_small_values` (`prop:small-values`, Proposition 2; already in `ExactValues.lean`),
- `paper_prop_crt_lift` (`prop:crt-lift`, Proposition 3),
- `paper_lem_bnb_soundness` (`lem:bnb-soundness`, Lemma 4),
- `paired_jacobsthal_upper_bound` (`prop:h2-bound`, Proposition 5; already in `Structural.lean`),
together with the exact pure-kernel sanity witness `pairedJacobsthal_three : pairedJacobsthal 3 = 18`
confirming alignment of `pairedJacobsthal` with Ziller–Morack / OEIS A288815 at `p_3 = 5` (`p_3# = 30`).
-/

@[expose] public section

namespace GoldbachResidueCoverings

open Finset
open GoldbachResidueCoverings.Cert

/-! ## 1. Theorem 1 (`thm:exact-values`): Complete Bundled Statement -/

/-- **Theorem 1 (`thm:exact-values`)**: Complete bundled pure-kernel statement for
`y ∈ {41, 43, 47, 53}`, including exact relaxed/strict maxima, covered odd-prime counts
`(65, 79, 93, 110)`, explicit strict witnesses with `1 ≤ a_q < q`, exact least uncovered
primes `(331, 419, 499, 613)`, and universal relaxed infeasibility at each `p^+`. -/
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
  have hcov41 : StrictCoversUpTo 41 (evalVec wit41Str) 317 :=
    strictCoversUpTo_of_checkWitness (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  have hcov43 : StrictCoversUpTo 43 (evalVec wit43Str) 409 :=
    strictCoversUpTo_of_checkWitness (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  have hcov47 : StrictCoversUpTo 47 (evalVec wit47Str) 491 :=
    strictCoversUpTo_of_checkWitness (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  have hcov53 : StrictCoversUpTo 53 (evalVec wit53Str) 607 :=
    strictCoversUpTo_of_checkWitness (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  have hinf41 : ∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 41 a 331 := by
    intro a hc
    have hp := prime_and_ge3_of_fast (n := 331) (by omega) rfl
    have hle := le_zStar_of_covers hp.1 hp.2 hc
    rw [zStar_41] at hle; omega
  have hinf43 : ∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 43 a 419 := by
    intro a hc
    have hp := prime_and_ge3_of_fast (n := 419) (by omega) rfl
    have hle := le_zStar_of_covers hp.1 hp.2 hc
    rw [zStar_43] at hle; omega
  have hinf47 : ∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 47 a 499 := by
    intro a hc
    have hp := prime_and_ge3_of_fast (n := 499) (by omega) rfl
    have hle := le_zStar_of_covers hp.1 hp.2 hc
    rw [zStar_47] at hle; omega
  have hinf53 : ∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo 53 a 613 := by
    intro a hc
    have hp := prime_and_ge3_of_fast (n := 613) (by omega) rfl
    have hle := le_zStar_of_covers hp.1 hp.2 hc
    rw [zStar_53] at hle; omega
  exact ⟨theorem1_exact_values,
    ⟨headline_counts.2.2.2.2.1, headline_counts.2.2.2.2.2.1,
     headline_counts.2.2.2.2.2.2.1, headline_counts.2.2.2.2.2.2.2.1⟩,
    ⟨headline_witnesses_strict_and_details.1, headline_witnesses_strict_and_details.2.1,
     headline_witnesses_strict_and_details.2.2.1, headline_witnesses_strict_and_details.2.2.2.1⟩,
    ⟨hcov41, hcov43, hcov47, hcov53⟩,
    headline_least_uncovered,
    ⟨hinf41, hinf43, hinf47, hinf53⟩⟩

/-! ## 2. Proposition 3 (`prop:crt-lift`): Complete Bundled Statement -/

/-- **Proposition 3 (`prop:crt-lift`)**: Complete bundled statement of strict–relaxed
monotonicity, equality under a strict maximizer (and in particular under a nonzero maximizer
`a_q ≢ 0 (mod q)`), CRT lift existence-and-uniqueness in `(z + y, z + y + Q(y)]` for any
residue assignment `a`; and, when `a` is a relaxed covering through `z`, compositeness of
`n - p` for all odd primes `p ≤ z` for every even lift `n > z + y`, together with
`p(n) > z` when additionally `y ≥ 3` and `n` admits a Goldbach representation. -/
theorem paper_prop_crt_lift (y z : ℕ) (a : ℕ → ℕ) :
    ZStrict y ≤ zStar y ∧
    (StrictCoversUpTo y a (zStar y) → ZStrict y = zStar y) ∧
    (RelaxedCoversUpTo y a (zStar y) → (∀ q ∈ oddPrimesUpTo y, a q % q ≠ 0) → ZStrict y = zStar y) ∧
    (∃! n : ℕ, z + y < n ∧ n ≤ z + y + primorial y ∧
      n ≡ 0 [MOD 2] ∧ ∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q]) ∧
    (RelaxedCoversUpTo y a z → ∀ n, z + y < n → n ≡ 0 [MOD 2] →
      (∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q]) →
      (∀ p ∈ oddPrimesUpTo z, IsComposite (n - p)) ∧
      (3 ≤ y → ∀ hgb : HasGoldbachRep n, z < leastGoldbachPrime n hgb)) :=
  let h := proposition2_crt_lift y z a
  ⟨h.1, h.2.1, fun hmax hnz => ZStrict_eq_zStar_of_nonzero_maximizer hmax hnz, h.2.2.1, h.2.2.2⟩

/-! ## 3. Lemma 4 (`lem:bnb-soundness`): Complete Bundled Statement -/

/-- **Lemma 4 (`lem:bnb-soundness`)**: Complete bundled soundness of smallest-uncovered
partition branching (disjoint union + zero-candidate infeasibility), capacity-sum pruning,
inductive refutation soundness, and root-level infeasibility (`∀ a, ¬ RelaxedCoversUpTo y a T`
and `z*(y) < T`). -/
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
  refine ⟨?_, fun s hcap => bnb_capacity_pruning s hcap, fun h => bnb_refutation_sound h, ?_⟩
  · intro y T s t ht
    have hpb := bnb_partition_branching s ht
    exact ⟨hpb.1, hpb.2, fun h0 => bnb_no_candidates_infeasible s ht h0⟩
  · intro y T hT h3 hroot
    refine ⟨fun a hcov => ?_, bnb_root_refutation_implies_zStar_lt hT h3 hroot⟩
    exact bnb_refutation_sound hroot a (stateCompatible_root_iff.mpr hcov)

/-! ## 4. Exact Pure-Kernel Sanity Witness `pairedJacobsthal 3 = 18` -/

private def checkH2Three : Bool :=
  (List.range 30).all fun a =>
    (List.range 30).all fun b =>
      (a % 2 != b % 2) ||
      (List.range 18).any fun k =>
        Nat.gcd (a + (k + 1)) 30 == 1 && Nat.gcd (b + (k + 1)) 30 == 1

private theorem checkH2Three_ok : checkH2Three = true := by rfl

private theorem cop30_of_mod (x : ℤ) (r : ℕ) (hmod : x % 30 = (r : ℤ) % 30)
    (hgcd : Nat.gcd r 30 = 1) : Int.gcd x 30 = 1 := by
  have hcop_nat : Nat.Coprime x.natAbs 30 := by
    have h30 : (30 : ℕ) = 2 * (3 * 5) := rfl
    rw [h30]
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.mul_right ?_ ?_)
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
        have hd' : (2 : ℤ) ∣ x := Int.natCast_dvd.mpr hd
        have hx2 : x % 2 = 0 := Int.emod_eq_zero_of_dvd hd'
        have hr2 : 2 ∣ r := by omega
        have := Nat.dvd_gcd hr2 (show 2 ∣ 30 by decide)
        omega).symm
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => by
        have hd' : (3 : ℤ) ∣ x := Int.natCast_dvd.mpr hd
        have hx3 : x % 3 = 0 := Int.emod_eq_zero_of_dvd hd'
        have hr3 : 3 ∣ r := by omega
        have := Nat.dvd_gcd hr3 (show 3 ∣ 30 by decide)
        omega).symm
    · exact ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => by
        have hd' : (5 : ℤ) ∣ x := Int.natCast_dvd.mpr hd
        have hx5 : x % 5 = 0 := Int.emod_eq_zero_of_dvd hd'
        have hr5 : 5 ∣ r := by omega
        have := Nat.dvd_gcd hr5 (show 5 ∣ 30 by decide)
        omega).symm
  exact hcop_nat

open Classical in
/-- Exact sanity witness: `h₂(3) = 18` (`p_3 = 5`, `p_3# = 30`), matching Table 3 at `y = 5`.
Upper bound verified across all `30 × 30` residue pairs mod `30` by kernel `rfl`; lower bound
witnessed by the extremal same-parity pair `(a, b) = (13, 29)` having no coprime shift in `1..17`. -/
theorem pairedJacobsthal_three : pairedJacobsthal 3 = 18 := by
  have hQ : primorial (nthPrime 3) = 30 := by
    rw [nthPrime_three]
    unfold primorial
    have hprod : ∏ q ∈ oddPrimesUpTo 5, q = (oddPrimesFastList 5).prod := by
      rw [oddPrimesUpTo_eq_toFinset (by omega),
        List.prod_toFinset (fun q => q) (nodup_oddPrimesFastList 5)]
      simp
    rw [hprod]
    rfl
  have h18 : IsPairedCoprimeWindow 3 18 := by
    refine ⟨by omega, ?_⟩
    intro a b heven
    rw [hQ]
    let a0 : ℕ := (a % 30).toNat
    let b0 : ℕ := (b % 30).toNat
    have ha0_lt : a0 < 30 := by
      have h1 : 0 ≤ a % 30 := Int.emod_nonneg a (by norm_num)
      have h2 : a % 30 < 30 := Int.emod_lt_of_pos a (by norm_num)
      omega
    have hb0_lt : b0 < 30 := by
      have h1 : 0 ≤ b % 30 := Int.emod_nonneg b (by norm_num)
      have h2 : b % 30 < 30 := Int.emod_lt_of_pos b (by norm_num)
      omega
    have ha0_cast : (a0 : ℤ) = a % 30 := Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))
    have hb0_cast : (b0 : ℤ) = b % 30 := Int.toNat_of_nonneg (Int.emod_nonneg b (by norm_num))
    have hpar : a0 % 2 = b0 % 2 := by
      rcases heven with ⟨q, hq⟩
      omega
    have hrow := List.all_eq_true.mp checkH2Three_ok a0 (List.mem_range.mpr ha0_lt)
    have hcell := List.all_eq_true.mp hrow b0 (List.mem_range.mpr hb0_lt)
    have hpar_false : (a0 % 2 != b0 % 2) = false := by simp [hpar]
    rw [hpar_false, Bool.false_or] at hcell
    obtain ⟨k, hk_mem, hk_ok⟩ := List.any_eq_true.mp hcell
    have hk_lt : k < 18 := List.mem_range.mp hk_mem
    have hga_nat : Nat.gcd (a0 + (k + 1)) 30 = 1 := by
      have := (Bool.and_eq_true _ _).mp hk_ok
      exact beq_iff_eq.mp this.1
    have hgb_nat : Nat.gcd (b0 + (k + 1)) 30 = 1 := by
      have := (Bool.and_eq_true _ _).mp hk_ok
      exact beq_iff_eq.mp this.2
    refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
    · exact cop30_of_mod (a + ((k + 1 : ℕ) : ℤ)) (a0 + (k + 1)) (by omega) hga_nat
    · exact cop30_of_mod (b + ((k + 1 : ℕ) : ℤ)) (b0 + (k + 1)) (by omega) hgb_nat
  have hle : pairedJacobsthal 3 ≤ 18 := Nat.find_min' (exists_pairedCoprimeWindow 3) h18
  have hge : 18 ≤ pairedJacobsthal 3 := by
    by_contra hlt
    push Not at hlt
    have hspec := pairedJacobsthal_spec 3
    have heven : (2 : ℤ) ∣ (29 : ℤ) - (13 : ℤ) := ⟨8, by norm_num⟩
    obtain ⟨i, hi1, him, hga, hgb⟩ := hspec.2 13 29 heven
    rw [hQ] at hga hgb
    have hi17 : i ≤ 17 := by omega
    interval_cases i <;> first | (norm_num at hga; done) | (norm_num at hgb; done)
  omega

end GoldbachResidueCoverings
