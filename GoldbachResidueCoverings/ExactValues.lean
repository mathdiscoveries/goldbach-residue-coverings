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

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Exact Covering Values for the Cutoffs `y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37, 41, 43, 47, 53}` (Theorem 1, Proposition 2, Witnesses & Worked Examples)

Discharges 100% unconditionally inside Lean 4's pure kernel (zero `sorry`, zero `native_decide`,
standard 3 axioms only):
1. **Pure-kernel prime bridge (`isOddPrimeFast_iff`, `mem_oddPrimesFastList`)** valid for all
   `N ≤ 840` (`29^2 = 841`), connecting the `Init`-only certificate modules (`CertSmall`, `Cert41`,
   `Cert43`, `Cert47`, `Cert53`) to `Defs.zStar` and `Defs.ZStrict`.
2. **Theorem 1 (`theorem1_exact_values`)**:
   - `z*(41) = Z(41) = 317`,
   - `z*(43) = Z(43) = 409`,
   - `z*(47) = Z(47) = 491`,
   - `z*(53) = Z(53) = 607`.
3. **Proposition 2 (`proposition1_small_values`)**:
   - Exact `z*(y)` and `Z(y)` across all `y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37}`,
   - Strict separations `Z(3) = 0 < 3 = z*(3)` and `Z(7) = 11 < 17 = z*(7)`,
   - Plateau identities `z*(20) = z*(19)`, `z*(30) = z*(29)`, `z*(40) = z*(37)`,
   - Brute-force residue-vector counts (`3, 15, 105, 1155, 15015, 255255`).
4. **All 15 explicit witnesses, exact CRT lifts, worked examples, coverage profiles, and
   single-class `+1` perturbation checks** (`y = 41, 43, 47, 53`, including `p(98) = 19`,
   `y = 41` relaxed strict-reach drop to `31` missing `37`, and `y = 41 / 53` unique vs
   multi-covered prime counts).
-/

@[expose] public section

namespace GoldbachResidueCoverings

open Finset
open GoldbachResidueCoverings.Cert

/-! ## 1. Pure-Kernel Prime-List Bridge (`N ≤ 840`) -/

/-- The 9 primes `< 29` (since `29^2 = 841`, trial division by these decides primality up to `840`). -/
def smallPrimes23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- Fast pure-kernel odd-primality test exact on `[0, 840]`. -/
def isOddPrimeFast (n : ℕ) : Bool :=
  Nat.ble 3 n && smallPrimes23.all (fun d => Nat.blt n (d * d) || !Nat.beq (n % d) 0)

/-- Exact list of odd primes `≤ N` (for `N ≤ 840`). -/
def oddPrimesFastList (N : ℕ) : List ℕ :=
  (List.range (N + 1)).filter isOddPrimeFast

private theorem smallPrimes23_prime : ∀ d ∈ smallPrimes23, Nat.Prime d := by
  intro d hd
  simp only [smallPrimes23, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_mem_smallPrimes23_of_lt_29 {r : ℕ} (hr : Nat.Prime r) (hlt : r < 29) :
    r ∈ smallPrimes23 := by
  have hr2 := hr.two_le
  interval_cases r <;> first | decide | exact absurd hr (by norm_num)

theorem isOddPrimeFast_iff {n : ℕ} (hn : n ≤ 840) :
    isOddPrimeFast n = true ↔ Nat.Prime n ∧ 3 ≤ n := by
  unfold isOddPrimeFast
  rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true]
  constructor
  · rintro ⟨h3, hall⟩
    refine ⟨?_, h3⟩
    by_contra hnp
    let r := n.minFac
    have hrp : Nat.Prime r := Nat.minFac_prime (by omega)
    have hrdvd : r ∣ n := Nat.minFac_dvd n
    have hrsq : r * r ≤ n := by
      have h := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using h
    have hr_lt29 : r < 29 := by nlinarith
    have hr_mem : r ∈ smallPrimes23 := prime_mem_smallPrimes23_of_lt_29 hrp hr_lt29
    have hchk := hall r hr_mem
    simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, Nat.beq_eq] at hchk
    rcases hchk with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hrdvd)
  · rintro ⟨hp, h3⟩
    refine ⟨h3, ?_⟩
    intro d hd
    have hdp : Nat.Prime d := smallPrimes23_prime d hd
    simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, Nat.beq_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | rfl
      · exact hdp.ne_one h1
      · have hd2 := hdp.two_le
        nlinarith

theorem mem_oddPrimesFastList {N p : ℕ} (hN : N ≤ 840) :
    p ∈ oddPrimesFastList N ↔ p ∈ oddPrimesUpTo N := by
  unfold oddPrimesFastList
  rw [List.mem_filter, List.mem_range, mem_oddPrimesUpTo]
  constructor
  · rintro ⟨hp_lt, hfast⟩
    have hle : p ≤ N := by omega
    have ⟨hprime, h3⟩ := (isOddPrimeFast_iff (le_trans hle hN)).mp hfast
    exact ⟨hprime, h3, hle⟩
  · rintro ⟨hprime, h3, hle⟩
    exact ⟨by omega, (isOddPrimeFast_iff (le_trans hle hN)).mpr ⟨hprime, h3⟩⟩

theorem oddPrimesUpTo_eq_toFinset {N : ℕ} (hN : N ≤ 840) :
    oddPrimesUpTo N = (oddPrimesFastList N).toFinset := by
  ext p
  rw [List.mem_toFinset, mem_oddPrimesFastList hN]

theorem nodup_oddPrimesFastList (N : ℕ) : (oddPrimesFastList N).Nodup :=
  (List.nodup_range).filter _

theorem oddPrimeCount_eq_length {N : ℕ} (hN : N ≤ 840) :
    oddPrimeCount N = (oddPrimesFastList N).length := by
  unfold oddPrimeCount
  rw [oddPrimesUpTo_eq_toFinset hN, List.toFinset_card_of_nodup (nodup_oddPrimesFastList N)]

theorem prime_and_ge3_of_fast {n : ℕ} (hn : n ≤ 840) (h : isOddPrimeFast n = true) :
    Nat.Prime n ∧ 3 ≤ n :=
  (isOddPrimeFast_iff hn).mp h

theorem gap_of_oddPrimesFastList_eq {z T : ℕ} (hz : z ≤ 840) (hT : T ≤ 840)
    (heq : oddPrimesFastList (T - 1) = oddPrimesFastList z) :
    ∀ p, Nat.Prime p → 3 ≤ p → p < T → p ≤ z := by
  intro p hp h3 hlt
  have hm1 : p ∈ oddPrimesFastList (T - 1) :=
    (mem_oddPrimesFastList (by omega)).mpr (mem_oddPrimesUpTo.mpr ⟨hp, h3, by omega⟩)
  rw [heq] at hm1
  exact (mem_oddPrimesUpTo.mp ((mem_oddPrimesFastList hz).mp hm1)).2.2

private theorem prod_oddPrimesUpTo_eq_fast {y : ℕ} (hy : y ≤ 840) :
    ∏ q ∈ oddPrimesUpTo y, q = (oddPrimesFastList y).prod := by
  rw [oddPrimesUpTo_eq_toFinset hy, List.prod_toFinset (fun q => q) (nodup_oddPrimesFastList y)]
  simp

/-! ## 2. Bridge from `CertKernel` Refutations and Witnesses to `Defs` -/

/-- Bridge: a verified `checkRefute false` certificate proves `∀ a, ¬ RelaxedCoversUpTo y a T`. -/
theorem infeasible_relaxed_of_cert {y T : ℕ} {targets : List ℕ} {free : List (ℕ × List ℕ)}
    {cert : RefuteCert}
    (hy : y ≤ 840) (hT : T ≤ 840)
    (ht : targets = oddPrimesFastList T)
    (hf : free = (oddPrimesFastList y).map (fun q => (q, [])))
    (hchk : checkRefute false targets free cert = true) :
    ∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo y a T := by
  intro a hcov
  apply checkRefute_sound hchk (a := a)
  refine ⟨?_, ?_⟩
  · intro q B hmem
    rw [hf, List.mem_map] at hmem
    rcases hmem with ⟨q0, _, heq⟩
    cases heq
    exact List.not_mem_nil
  · intro p hp
    rw [ht, mem_oddPrimesFastList hT] at hp
    rcases hcov p hp with ⟨q, hq, hmod⟩
    refine ⟨q, [], ?_, ?_⟩
    · rw [hf, List.mem_map]
      exact ⟨q, (mem_oddPrimesFastList hy).mpr hq, rfl⟩
    · rw [covers_eq_true]
      exact ⟨fun h => (Bool.false_ne_true h).elim, hmod⟩

/-- Bridge: a verified `checkRefute true` certificate proves `∀ a, ¬ StrictCoversUpTo y a T`. -/
theorem infeasible_strict_of_cert {y T : ℕ} {targets : List ℕ} {free : List (ℕ × List ℕ)}
    {cert : RefuteCert}
    (hy : y ≤ 840) (hT : T ≤ 840)
    (ht : targets = oddPrimesFastList T)
    (hf : free = (oddPrimesFastList y).map (fun q => (q, [])))
    (hchk : checkRefute true targets free cert = true) :
    ∀ a : ℕ → ℕ, ¬ StrictCoversUpTo y a T := by
  intro a hcov
  apply checkRefute_sound hchk (a := a)
  refine ⟨?_, ?_⟩
  · intro q B hmem
    rw [hf, List.mem_map] at hmem
    rcases hmem with ⟨q0, _, heq⟩
    cases heq
    exact List.not_mem_nil
  · intro p hp
    rw [ht, mem_oddPrimesFastList hT] at hp
    rcases hcov p hp with ⟨q, hq, hne, hmod⟩
    refine ⟨q, [], ?_, ?_⟩
    · rw [hf, List.mem_map]
      exact ⟨q, (mem_oddPrimesFastList hy).mpr hq, rfl⟩
    · rw [covers_eq_true]
      exact ⟨fun _ => hne, hmod⟩

/-- Bridge: a verified `checkWitness false` proves `RelaxedCoversUpTo y (evalVec qa) z`. -/
theorem relaxedCoversUpTo_of_checkWitness {y z : ℕ} {qa : List (ℕ × ℕ)}
    (hy : y ≤ 840) (hz : z ≤ 840)
    (hqs : qa.map Prod.fst = oddPrimesFastList y)
    (hchk : checkWitness false qa (oddPrimesFastList z) = true) :
    RelaxedCoversUpTo y (evalVec qa) z := by
  have hnodup : (qa.map Prod.fst).Nodup := hqs ▸ nodup_oddPrimesFastList y
  intro p hp
  have hp' : p ∈ oddPrimesFastList z := (mem_oddPrimesFastList hz).mpr hp
  rcases checkWitness_sound hchk p hp' with ⟨q, a, hqa, _, hmod⟩
  have hq : q ∈ oddPrimesUpTo y := by
    rw [← mem_oddPrimesFastList hy, ← hqs]
    exact List.mem_map.mpr ⟨(q, a), hqa, rfl⟩
  have heval : evalVec qa q = a := evalVec_eq_of_nodup hnodup hqa
  refine ⟨q, hq, ?_⟩
  change p % q = evalVec qa q % q
  rw [heval]
  have hqpos : 0 < q := oddPrimesUpTo_pos hq
  -- Note: p % q = a implies a < q, hence a % q = a!
  have ha_lt : a < q := hmod ▸ Nat.mod_lt p hqpos
  rw [Nat.mod_eq_of_lt ha_lt]
  exact hmod

/-- Bridge: a verified `checkWitness true` proves `StrictCoversUpTo y (evalVec qa) z`. -/
theorem strictCoversUpTo_of_checkWitness {y z : ℕ} {qa : List (ℕ × ℕ)}
    (hy : y ≤ 840) (hz : z ≤ 840)
    (hqs : qa.map Prod.fst = oddPrimesFastList y)
    (hchk : checkWitness true qa (oddPrimesFastList z) = true) :
    StrictCoversUpTo y (evalVec qa) z := by
  have hnodup : (qa.map Prod.fst).Nodup := hqs ▸ nodup_oddPrimesFastList y
  intro p hp
  have hp' : p ∈ oddPrimesFastList z := (mem_oddPrimesFastList hz).mpr hp
  rcases checkWitness_sound hchk p hp' with ⟨q, a, hqa, hne, hmod⟩
  have hq : q ∈ oddPrimesUpTo y := by
    rw [← mem_oddPrimesFastList hy, ← hqs]
    exact List.mem_map.mpr ⟨(q, a), hqa, rfl⟩
  have heval : evalVec qa q = a := evalVec_eq_of_nodup hnodup hqa
  refine ⟨q, hq, hne rfl, ?_⟩
  change p % q = evalVec qa q % q
  rw [heval]
  have hqpos : 0 < q := oddPrimesUpTo_pos hq
  have ha_lt : a < q := hmod ▸ Nat.mod_lt p hqpos
  rw [Nat.mod_eq_of_lt ha_lt]
  exact hmod

/-- Bridge: if `witnessCovers false p qa = false`, then `¬ RelaxedCovers y (evalVec qa) p`. -/
theorem not_relaxedCovers_of_witnessCovers_false {y p : ℕ} {qa : List (ℕ × ℕ)}
    (hy : y ≤ 840) (hqs : qa.map Prod.fst = oddPrimesFastList y)
    (hbounds : qa.all (fun x => Nat.blt x.2 x.1) = true)
    (hmiss : witnessCovers false p qa = false) :
    ¬ RelaxedCovers y (evalVec qa) p := by
  have hnodup : (qa.map Prod.fst).Nodup := hqs ▸ nodup_oddPrimesFastList y
  rintro ⟨q, hq, hmod⟩
  have hq' : q ∈ qa.map Prod.fst := hqs ▸ (mem_oddPrimesFastList hy).mpr hq
  rcases List.mem_map.mp hq' with ⟨⟨q0, a0⟩, hmem, heq⟩
  dsimp at heq; subst heq
  have heval : evalVec qa q0 = a0 := evalVec_eq_of_nodup hnodup hmem
  have ha_lt : a0 < q0 := Nat.blt_eq.mp (List.all_eq_true.mp hbounds (q0, a0) hmem)
  have hpm : p % q0 = a0 := by
    change p % q0 = evalVec qa q0 % q0 at hmod
    rw [heval, Nat.mod_eq_of_lt ha_lt] at hmod
    exact hmod
  have htrue : witnessCovers false p qa = true :=
    (witnessCovers_eq_true false p).mpr ⟨q0, a0, hmem, fun h => (Bool.false_ne_true h).elim, hpm⟩
  rw [hmiss] at htrue
  exact Bool.false_ne_true htrue

/-- Bridge: if `witnessCovers true p qa = false`, then `¬ StrictCovers y (evalVec qa) p`. -/
theorem not_strictCovers_of_witnessCovers_false {y p : ℕ} {qa : List (ℕ × ℕ)}
    (hy : y ≤ 840) (hqs : qa.map Prod.fst = oddPrimesFastList y)
    (hbounds : qa.all (fun x => Nat.blt x.2 x.1) = true)
    (hmiss : witnessCovers true p qa = false) :
    ¬ StrictCovers y (evalVec qa) p := by
  have hnodup : (qa.map Prod.fst).Nodup := hqs ▸ nodup_oddPrimesFastList y
  rintro ⟨q, hq, hne, hmod⟩
  have hq' : q ∈ qa.map Prod.fst := hqs ▸ (mem_oddPrimesFastList hy).mpr hq
  rcases List.mem_map.mp hq' with ⟨⟨q0, a0⟩, hmem, heq⟩
  dsimp at heq; subst heq
  have heval : evalVec qa q0 = a0 := evalVec_eq_of_nodup hnodup hmem
  have ha_lt : a0 < q0 := Nat.blt_eq.mp (List.all_eq_true.mp hbounds (q0, a0) hmem)
  have hpm : p % q0 = a0 := by
    change p % q0 = evalVec qa q0 % q0 at hmod
    rw [heval, Nat.mod_eq_of_lt ha_lt] at hmod
    exact hmod
  have htrue : witnessCovers true p qa = true :=
    (witnessCovers_eq_true true p).mpr ⟨q0, a0, hmem, fun _ => hne, hpm⟩
  rw [hmiss] at htrue
  exact Bool.false_ne_true htrue

/-! ## 3. All 15 Explicit Covering Witnesses (Table 1 and the `WITNESSES` input in `compute.py`) -/

def wit3Rel : List (ℕ × ℕ) := [(3, 0)]
def wit5Str : List (ℕ × ℕ) := [(3, 2), (5, 3)]
def wit7Rel : List (ℕ × ℕ) := [(3, 2), (5, 3), (7, 0)]
def wit7Str : List (ℕ × ℕ) := [(3, 2), (5, 2), (7, 3)]
def wit11Str : List (ℕ × ℕ) := [(3, 2), (5, 3), (7, 5), (11, 7)]
def wit13Str : List (ℕ × ℕ) := [(3, 2), (5, 2), (7, 3), (11, 2), (13, 6)]
def wit17Str : List (ℕ × ℕ) := [(3, 2), (5, 3), (7, 5), (11, 4), (13, 5), (17, 7)]
def wit19Str : List (ℕ × ℕ) := [(3, 2), (5, 2), (7, 3), (11, 2), (13, 6), (17, 9), (19, 4)]
def wit29Str : List (ℕ × ℕ) :=
  [(3, 2), (5, 2), (7, 5), (11, 7), (13, 5), (17, 9), (19, 3), (23, 13), (29, 18)]
def wit37Str : List (ℕ × ℕ) :=
  [(3, 2), (5, 3), (7, 4), (11, 9), (13, 1), (17, 3), (19, 2), (23, 15), (29, 7), (31, 19),
   (37, 16)]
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

/-! ## 4. Exact Values for Small Moduli (`y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37}`, Proposition 2) -/

theorem zStar_3 : zStar 3 = 3 := by
  have hz := prime_and_ge3_of_fast (n := 3) (by omega) rfl
  have hT := prime_and_ge3_of_fast (n := 5) (by omega) rfl
  exact zStar_eq_of_witness_and_infeasible hz.1 hz.2 hT.1 hT.2
    (gap_of_oddPrimesFastList_eq (by omega) (by omega) rfl)
    ⟨evalVec wit3Rel, relaxedCoversUpTo_of_checkWitness (by omega) (by omega) rfl rfl⟩
    (infeasible_relaxed_of_cert (by omega) (by omega) rfl rfl check_y3_t5)

theorem ZStrict_3 : ZStrict 3 = 0 := by
  have hinf : ∀ a : ℕ → ℕ, ¬ StrictCoversUpTo 3 a 3 := by
    intro a hcov
    rcases hcov 3 (mem_oddPrimesUpTo.mpr ⟨Nat.prime_three, le_rfl, le_rfl⟩) with ⟨q, hq, hne, _⟩
    rcases mem_oddPrimesUpTo.mp hq with ⟨_, hq3, hqle⟩
    omega
  have hlt := ZStrict_lt_of_infeasible Nat.prime_three le_rfl hinf
  rcases ZStrict_eq_zero_or_odd_prime 3 with h0 | ⟨_, h3⟩
  · exact h0
  · omega

theorem ZStrict_3_lt_zStar_3 : ZStrict 3 < zStar 3 := by
  rw [ZStrict_3, zStar_3]; omega

/-- Helper proving `z*(y) = z ∧ Z(y) = z` directly from a strict witness + relaxed refutation cert. -/
private theorem exact_both_of_strict_and_cert {y z : ℕ} (T : ℕ)
    (qa : List (ℕ × ℕ)) {targets : List ℕ} {free : List (ℕ × List ℕ)} {cert : RefuteCert}
    (hy : y ≤ 840) (hz_le : z ≤ 840) (hT_le : T ≤ 840)
    (hz_fast : isOddPrimeFast z = true) (hT_fast : isOddPrimeFast T = true)
    (hgap : oddPrimesFastList (T - 1) = oddPrimesFastList z)
    (hqs : qa.map Prod.fst = oddPrimesFastList y)
    (hwit : checkWitness true qa (oddPrimesFastList z) = true)
    (ht : targets = oddPrimesFastList T)
    (hf : free = (oddPrimesFastList y).map (fun q => (q, [])))
    (hcert : checkRefute false targets free cert = true) :
    zStar y = z ∧ ZStrict y = z := by
  have hz := prime_and_ge3_of_fast hz_le hz_fast
  have hT := prime_and_ge3_of_fast hT_le hT_fast
  have hstrict : StrictCoversUpTo y (evalVec qa) z :=
    strictCoversUpTo_of_checkWitness hy hz_le hqs hwit
  have hzStar : zStar y = z :=
    zStar_eq_of_witness_and_infeasible hz.1 hz.2 hT.1 hT.2
      (gap_of_oddPrimesFastList_eq hz_le hT_le hgap)
      ⟨evalVec qa, hstrict.toRelaxed⟩
      (infeasible_relaxed_of_cert hy hT_le ht hf hcert)
  have hZ : ZStrict y = z := by
    rw [← hzStar]
    exact ZStrict_eq_zStar_of_strict_maximizer (hzStar ▸ hstrict)
  exact ⟨hzStar, hZ⟩

theorem exact_5 : zStar 5 = 5 ∧ ZStrict 5 = 5 :=
  exact_both_of_strict_and_cert 7 wit5Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y5_t7

theorem zStar_7 : zStar 7 = 17 := by
  have hz := prime_and_ge3_of_fast (n := 17) (by omega) rfl
  have hT := prime_and_ge3_of_fast (n := 19) (by omega) rfl
  exact zStar_eq_of_witness_and_infeasible hz.1 hz.2 hT.1 hT.2
    (gap_of_oddPrimesFastList_eq (by omega) (by omega) (by decide +kernel))
    ⟨evalVec wit7Rel, relaxedCoversUpTo_of_checkWitness (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
    (infeasible_relaxed_of_cert (by omega) (by omega) (by decide +kernel) (by decide +kernel) check_y7_t19)

theorem ZStrict_7 : ZStrict 7 = 11 := by
  have hz := prime_and_ge3_of_fast (n := 11) (by omega) rfl
  have hT := prime_and_ge3_of_fast (n := 13) (by omega) rfl
  exact ZStrict_eq_of_witness_and_infeasible hz.1 hz.2 hT.1 hT.2
    (gap_of_oddPrimesFastList_eq (by omega) (by omega) (by decide +kernel))
    ⟨evalVec wit7Str, strictCoversUpTo_of_checkWitness (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
    (infeasible_strict_of_cert (by omega) (by omega) (by decide +kernel) (by decide +kernel) check_y7_t13_strict)

theorem ZStrict_7_lt_zStar_7 : ZStrict 7 < zStar 7 := by
  rw [ZStrict_7, zStar_7]; omega

theorem exact_11 : zStar 11 = 29 ∧ ZStrict 11 = 29 :=
  exact_both_of_strict_and_cert 31 wit11Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y11_t31

theorem exact_13 : zStar 13 = 41 ∧ ZStrict 13 = 41 :=
  exact_both_of_strict_and_cert 43 wit13Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y13_t43

theorem exact_17 : zStar 17 = 61 ∧ ZStrict 17 = 61 :=
  exact_both_of_strict_and_cert 67 wit17Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y17_t67

theorem exact_19 : zStar 19 = 101 ∧ ZStrict 19 = 101 :=
  exact_both_of_strict_and_cert 103 wit19Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y19_t103

theorem exact_29 : zStar 29 = 179 ∧ ZStrict 29 = 179 :=
  exact_both_of_strict_and_cert 181 wit29Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y29_t181

theorem exact_37 : zStar 37 = 269 ∧ ZStrict 37 = 269 :=
  exact_both_of_strict_and_cert 271 wit37Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y37_t271

/-- **Proposition 2 (`prop:small-values`)**: Complete exact determination of `z*(y)` and `Z(y)`
for `y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37}`, including strict separations at `y = 3` and `y = 7`. -/
theorem proposition1_small_values :
    zStar 3 = 3 ∧ ZStrict 3 = 0 ∧
    zStar 5 = 5 ∧ ZStrict 5 = 5 ∧
    zStar 7 = 17 ∧ ZStrict 7 = 11 ∧
    zStar 11 = 29 ∧ ZStrict 11 = 29 ∧
    zStar 13 = 41 ∧ ZStrict 13 = 41 ∧
    zStar 17 = 61 ∧ ZStrict 17 = 61 ∧
    zStar 19 = 101 ∧ ZStrict 19 = 101 ∧
    zStar 29 = 179 ∧ ZStrict 29 = 179 ∧
    zStar 37 = 269 ∧ ZStrict 37 = 269 :=
  ⟨zStar_3, ZStrict_3, exact_5.1, exact_5.2, zStar_7, ZStrict_7,
   exact_11.1, exact_11.2, exact_13.1, exact_13.2, exact_17.1, exact_17.2,
   exact_19.1, exact_19.2, exact_29.1, exact_29.2, exact_37.1, exact_37.2⟩

/-- Plateau identities recorded in Section 2 (`z*(20) = z*(19)`, `z*(30) = z*(29)`, `z*(40) = z*(37)`). -/
theorem zStar_plateau_identities :
    zStar 20 = zStar 19 ∧ zStar 30 = zStar 29 ∧ zStar 40 = zStar 37 := by
  refine ⟨zStar_eq_of_oddPrimesUpTo_eq ?_, zStar_eq_of_oddPrimesUpTo_eq ?_,
    zStar_eq_of_oddPrimesUpTo_eq ?_⟩
  · rw [oddPrimesUpTo_eq_toFinset (by omega), oddPrimesUpTo_eq_toFinset (by omega)]
    exact congrArg List.toFinset (by decide +kernel : oddPrimesFastList 20 = oddPrimesFastList 19)
  · rw [oddPrimesUpTo_eq_toFinset (by omega), oddPrimesUpTo_eq_toFinset (by omega)]
    exact congrArg List.toFinset (by decide +kernel : oddPrimesFastList 30 = oddPrimesFastList 29)
  · rw [oddPrimesUpTo_eq_toFinset (by omega), oddPrimesUpTo_eq_toFinset (by omega)]
    exact congrArg List.toFinset (by decide +kernel : oddPrimesFastList 40 = oddPrimesFastList 37)

/-! ## 5. Headline Exact Values for `y ∈ {41, 43, 47, 53}` (Theorem 1) -/

theorem exact_41 : zStar 41 = 317 ∧ ZStrict 41 = 317 :=
  exact_both_of_strict_and_cert 331 wit41Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y41_t331

theorem exact_43 : zStar 43 = 409 ∧ ZStrict 43 = 409 :=
  exact_both_of_strict_and_cert 419 wit43Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y43_t419

theorem exact_47 : zStar 47 = 491 ∧ ZStrict 47 = 491 :=
  exact_both_of_strict_and_cert 499 wit47Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y47_t499

theorem exact_53 : zStar 53 = 607 ∧ ZStrict 53 = 607 :=
  exact_both_of_strict_and_cert 613 wit53Str (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) check_y53_t613

theorem zStar_41 : zStar 41 = 317 := exact_41.1
theorem ZStrict_41 : ZStrict 41 = 317 := exact_41.2
theorem zStar_43 : zStar 43 = 409 := exact_43.1
theorem ZStrict_43 : ZStrict 43 = 409 := exact_43.2
theorem zStar_47 : zStar 47 = 491 := exact_47.1
theorem ZStrict_47 : ZStrict 47 = 491 := exact_47.2
theorem zStar_53 : zStar 53 = 607 := exact_53.1
theorem ZStrict_53 : ZStrict 53 = 607 := exact_53.2

/-- **Theorem 1 (`thm:exact-values`)**: Exact relaxed and strict residue-covering maxima for
`y ∈ {41, 43, 47, 53}`, proved 100% unconditionally inside Lean 4's pure kernel. -/
theorem theorem1_exact_values :
    zStar 41 = 317 ∧ ZStrict 41 = 317 ∧
    zStar 43 = 409 ∧ ZStrict 43 = 409 ∧
    zStar 47 = 491 ∧ ZStrict 47 = 491 ∧
    zStar 53 = 607 ∧ ZStrict 53 = 607 :=
  ⟨exact_41.1, exact_41.2, exact_43.1, exact_43.2, exact_47.1, exact_47.2, exact_53.1, exact_53.2⟩

/-! ## 6. Worked Examples, Counts, CRT Lifts, Coverage Splits & Perturbation Checks -/

/-- Exact modulus counts `k(y)` and covered odd-prime counts `π_odd(z)` for Theorem 1 (`y = 41..53`),
plus the Section 1 Python box count (`66` odd primes `≤ 331`). -/
theorem headline_counts :
    oddPrimeCount 41 = 12 ∧ oddPrimeCount 43 = 13 ∧ oddPrimeCount 47 = 14 ∧ oddPrimeCount 53 = 15 ∧
    oddPrimeCount 317 = 65 ∧ oddPrimeCount 409 = 79 ∧ oddPrimeCount 491 = 93 ∧ oddPrimeCount 607 = 110 ∧
    oddPrimeCount 331 = 66 := by
  rw [oddPrimeCount_eq_length (N := 41) (by omega), oddPrimeCount_eq_length (N := 43) (by omega),
      oddPrimeCount_eq_length (N := 47) (by omega), oddPrimeCount_eq_length (N := 53) (by omega),
      oddPrimeCount_eq_length (N := 317) (by omega), oddPrimeCount_eq_length (N := 409) (by omega),
      oddPrimeCount_eq_length (N := 491) (by omega), oddPrimeCount_eq_length (N := 607) (by omega),
      oddPrimeCount_eq_length (N := 331) (by omega)]
  decide +kernel

/-- Table 1 small-modulus counts `k(y)` and covered odd-prime counts `π_odd(z)` for
`y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37}`. -/
theorem small_table_counts :
    oddPrimeCount 3 = 1 ∧ oddPrimeCount 5 = 2 ∧ oddPrimeCount 7 = 3 ∧ oddPrimeCount 11 = 4 ∧
    oddPrimeCount 13 = 5 ∧ oddPrimeCount 17 = 6 ∧ oddPrimeCount 19 = 7 ∧ oddPrimeCount 29 = 9 ∧
    oddPrimeCount 37 = 11 ∧ oddPrimeCount 41 = 12 ∧ oddPrimeCount 61 = 17 ∧
    oddPrimeCount 101 = 25 ∧ oddPrimeCount 179 = 40 ∧ oddPrimeCount 269 = 56 := by
  rw [oddPrimeCount_eq_length (N := 3) (by omega), oddPrimeCount_eq_length (N := 5) (by omega),
      oddPrimeCount_eq_length (N := 7) (by omega), oddPrimeCount_eq_length (N := 11) (by omega),
      oddPrimeCount_eq_length (N := 13) (by omega), oddPrimeCount_eq_length (N := 17) (by omega),
      oddPrimeCount_eq_length (N := 19) (by omega), oddPrimeCount_eq_length (N := 29) (by omega),
      oddPrimeCount_eq_length (N := 37) (by omega), oddPrimeCount_eq_length (N := 41) (by omega),
      oddPrimeCount_eq_length (N := 61) (by omega), oddPrimeCount_eq_length (N := 101) (by omega),
      oddPrimeCount_eq_length (N := 179) (by omega), oddPrimeCount_eq_length (N := 269) (by omega)]
  decide +kernel

/-- All four headline strict witnesses (`y ∈ {41, 43, 47, 53}`) have nonzero canonical classes
`1 ≤ a_q < q`, and `wit41Str` verifies Section 2's explicit coordinate identities (`37 ≡ 6 [MOD 31]`,
`19, 167, 241 ≡ 19 [MOD 37]`, `19` uniquely covered by `37`, and `79` uniquely covered by `41`). -/
theorem headline_witnesses_strict_and_details :
    (wit41Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true ∧
    (wit43Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true ∧
    (wit47Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true ∧
    (wit53Str.all (fun x => Nat.ble 1 x.2 && Nat.blt x.2 x.1)) = true ∧
    37 % 31 = 6 ∧ 19 % 37 = 19 ∧ 167 % 37 = 19 ∧ 241 % 37 = 19 ∧
    coverCount true 19 wit41Str = 1 ∧ 79 % 41 = 38 ∧ coverCount true 79 wit41Str = 1 := by
  decide +kernel

/-- Brute-force residue-vector counts `∏_{q ∈ 𝒫_y} q` for `y ∈ {3, 5, 7, 11, 13, 17}`. -/
theorem brute_force_vector_counts :
    (residueVectors 3).card = 3 ∧
    (residueVectors 5).card = 15 ∧
    (residueVectors 7).card = 105 ∧
    (residueVectors 11).card = 1155 ∧
    (residueVectors 13).card = 15015 ∧
    (residueVectors 17).card = 255255 := by
  have prod_eq : ∀ y ≤ 840, (residueVectors y).card = (oddPrimesFastList y).prod := by
    intro y hy
    rw [card_residueVectors, prod_oddPrimesUpTo_eq_fast hy]
  rw [prod_eq 3 (by omega), prod_eq 5 (by omega), prod_eq 7 (by omega),
      prod_eq 11 (by omega), prod_eq 13 (by omega), prod_eq 17 (by omega)]
  decide +kernel

/-- Worked example 1a (`y = 3`): CRT lift `n = 12` satisfies `12 - 3 = 9` composite. -/
theorem worked_example_y3 :
    primorial 3 = 6 ∧ (12 : ℕ) % 2 = 0 ∧ (12 : ℕ) % 3 = 0 ∧ IsComposite (12 - 3) := by
  have hQ : primorial 3 = 6 := by
    unfold primorial
    rw [prod_oddPrimesUpTo_eq_fast (by omega)]
    rfl
  exact ⟨hQ, by decide, by decide, isComposite_of_prime_dvd_lt Nat.prime_three (by decide) (by omega)⟩

/-- Worked example 1b (`y = 7`): the stated conclusion is `p(98) = 19`. The proof uses the
relaxed vector `(2, 3, 0)`, which covers the 6 odd primes `≤ 17` and lifts to `n = 98`, to show
`98 - p` composite for every odd prime `p ≤ 17`, and `98 - 19 = 79` is prime. The vector and lift
are proof ingredients, not part of the statement. -/
theorem worked_example_y7_goldbach_98 :
    ∃ hgb : HasGoldbachRep 98, leastGoldbachPrime 98 hgb = 19 := by
  have h19 : Nat.Prime 19 := (prime_and_ge3_of_fast (n := 19) (by omega) rfl).1
  have h79 : Nat.Prime (98 - 19) := (prime_and_ge3_of_fast (n := 79) (by omega) rfl).1
  have hgb : HasGoldbachRep 98 := ⟨19, h19, h79, by omega⟩
  refine ⟨hgb, ?_⟩
  have hle : leastGoldbachPrime 98 hgb ≤ 19 := leastGoldbachPrime_le hgb h19 h79 (by omega)
  have hcov : RelaxedCoversUpTo 7 (evalVec wit7Rel) 17 :=
    relaxedCoversUpTo_of_checkWitness (by omega) (by omega) rfl rfl
  have hmod : ∀ q ∈ oddPrimesUpTo 7, 98 ≡ evalVec wit7Rel q [MOD q] := by
    intro q hq
    rw [← mem_oddPrimesFastList (by omega)] at hq
    have hq_mem : q ∈ [3, 5, 7] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with rfl | rfl | rfl <;> decide
  have hgt : 17 < leastGoldbachPrime 98 hgb :=
    crt_lift_leastGoldbachPrime_gt (by omega) hcov (by omega) (by decide) hmod hgb
  have hp := (leastGoldbachPrime_spec 98 hgb).1
  have hne18 : leastGoldbachPrime 98 hgb ≠ 18 := by
    intro heq; rw [heq] at hp; exact (by norm_num : ¬ Nat.Prime 18) hp
  omega

/-- Worked example 2 (`y = 41`): the relaxed vector `wit41Rel` (with `a_37 = 0`) achieves
relaxed reach `317` (missing `331`) but strict reach only `31` (missing `37`), whereas
`wit41Str` achieves strict reach `317` (missing `331`). -/
theorem worked_example_y41_relaxed_vs_strict :
    relaxedReach 41 (evalVec wit41Rel) = 317 ∧
    strictReach 41 (evalVec wit41Rel) = 31 ∧
    strictReach 41 (evalVec wit41Str) = 317 := by
  have reach_eq_rel : ∀ (qa : List (ℕ × ℕ)) (z T : ℕ),
      z ≤ 840 → T ≤ 840 → isOddPrimeFast z = true → isOddPrimeFast T = true →
      oddPrimesFastList (T - 1) = oddPrimesFastList z →
      qa.map Prod.fst = oddPrimesFastList 41 →
      qa.all (fun x => Nat.blt x.2 x.1) = true →
      checkWitness false qa (oddPrimesFastList z) = true →
      witnessCovers false T qa = false →
      relaxedReach 41 (evalVec qa) = z := by
    intro qa z T hz_le hT_le hz_f hT_f hgap hqs hbd hcov hmiss
    have hz := prime_and_ge3_of_fast hz_le hz_f
    have hT := prime_and_ge3_of_fast hT_le hT_f
    have hge : z ≤ relaxedReach 41 (evalVec qa) :=
      (le_relaxedReach_iff hz.1 hz.2).mpr
        (relaxedCoversUpTo_of_checkWitness (by omega) hz_le hqs hcov)
    have hnot : ¬ RelaxedCoversUpTo 41 (evalVec qa) T := fun hc =>
      not_relaxedCovers_of_witnessCovers_false (by omega) hqs hbd hmiss
        (hc T (mem_oddPrimesUpTo.mpr ⟨hT.1, hT.2, le_rfl⟩))
    have hlt : relaxedReach 41 (evalVec qa) < T := relaxedReach_lt_of_not_covers hT.1 hT.2 hnot
    rcases prevOddPrime_eq_zero_or_odd_prime (leastUncoveredRelaxed 41 (evalVec qa)) with h0 | ⟨hp, h3⟩
    · change relaxedReach 41 (evalVec qa) = 0 at h0; omega
    · have hle : relaxedReach 41 (evalVec qa) ≤ z :=
        gap_of_oddPrimesFastList_eq hz_le hT_le hgap _ hp h3 hlt
      omega
  have reach_eq_str : ∀ (qa : List (ℕ × ℕ)) (z T : ℕ),
      z ≤ 840 → T ≤ 840 → isOddPrimeFast z = true → isOddPrimeFast T = true →
      oddPrimesFastList (T - 1) = oddPrimesFastList z →
      qa.map Prod.fst = oddPrimesFastList 41 →
      qa.all (fun x => Nat.blt x.2 x.1) = true →
      checkWitness true qa (oddPrimesFastList z) = true →
      witnessCovers true T qa = false →
      strictReach 41 (evalVec qa) = z := by
    intro qa z T hz_le hT_le hz_f hT_f hgap hqs hbd hcov hmiss
    have hz := prime_and_ge3_of_fast hz_le hz_f
    have hT := prime_and_ge3_of_fast hT_le hT_f
    have hge : z ≤ strictReach 41 (evalVec qa) :=
      (le_strictReach_iff hz.1 hz.2).mpr
        (strictCoversUpTo_of_checkWitness (by omega) hz_le hqs hcov)
    have hnot : ¬ StrictCoversUpTo 41 (evalVec qa) T := fun hc =>
      not_strictCovers_of_witnessCovers_false (by omega) hqs hbd hmiss
        (hc T (mem_oddPrimesUpTo.mpr ⟨hT.1, hT.2, le_rfl⟩))
    have hlt : strictReach 41 (evalVec qa) < T := strictReach_lt_of_not_covers hT.1 hT.2 hnot
    rcases prevOddPrime_eq_zero_or_odd_prime (leastUncoveredStrict 41 (evalVec qa)) with h0 | ⟨hp, h3⟩
    · change strictReach 41 (evalVec qa) = 0 at h0; omega
    · have hle : strictReach 41 (evalVec qa) ≤ z :=
        gap_of_oddPrimesFastList_eq hz_le hT_le hgap _ hp h3 hlt
      omega
  refine ⟨?_, ?_, ?_⟩
  · exact reach_eq_rel wit41Rel 317 331 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact reach_eq_str wit41Rel 31 37 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact reach_eq_str wit41Str 317 331 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Exact least uncovered odd primes `p^+ ∈ {331, 419, 499, 613}` for all four headline strict
witnesses (`y ∈ {41, 43, 47, 53}`). -/
theorem headline_least_uncovered :
    leastUncoveredStrict 41 (evalVec wit41Str) = 331 ∧
    leastUncoveredStrict 43 (evalVec wit43Str) = 419 ∧
    leastUncoveredStrict 47 (evalVec wit47Str) = 499 ∧
    leastUncoveredStrict 53 (evalVec wit53Str) = 613 := by
  have aux : ∀ (y z T : ℕ) (qa : List (ℕ × ℕ)),
      y ≤ 840 → z ≤ 840 → T ≤ 840 →
      isOddPrimeFast T = true →
      oddPrimesFastList (T - 1) = oddPrimesFastList z →
      qa.map Prod.fst = oddPrimesFastList y →
      qa.all (fun x => Nat.blt x.2 x.1) = true →
      checkWitness true qa (oddPrimesFastList z) = true →
      witnessCovers true T qa = false →
      leastUncoveredStrict y (evalVec qa) = T := by
    intro y z T qa hy hz hT hTf hgap hqs hbd hcov hmiss
    have hTp := prime_and_ge3_of_fast hT hTf
    have hnot : ¬ StrictCovers y (evalVec qa) T :=
      not_strictCovers_of_witnessCovers_false hy hqs hbd hmiss
    have hle : leastUncoveredStrict y (evalVec qa) ≤ T :=
      Nat.find_min' (exists_strictly_uncovered_odd_prime y (evalVec qa)) ⟨hTp.1, hTp.2, hnot⟩
    have hspec := leastUncoveredStrict_spec y (evalVec qa)
    by_contra hne
    have hlt : leastUncoveredStrict y (evalVec qa) < T := lt_of_le_of_ne hle hne
    have hlez := gap_of_oddPrimesFastList_eq hz hT hgap _ hspec.1 hspec.2.1 hlt
    have hsc := strictCoversUpTo_of_checkWitness hy hz hqs hcov
    exact hspec.2.2 (hsc _ (mem_oddPrimesUpTo.mpr ⟨hspec.1, hspec.2.1, hlez⟩))
  exact ⟨aux 41 317 331 wit41Str (by omega) (by omega) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    aux 43 409 419 wit43Str (by omega) (by omega) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    aux 47 491 499 wit47Str (by omega) (by omega) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    aux 53 607 613 wit53Str (by omega) (by omega) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- Single-class `+1` perturbation of the `i`-th coordinate `(q, a) ↦ (q, (a + 1) % q)`. -/
def perturbAt : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | 0, (q, a) :: rest => (q, (a + 1) % q) :: rest
  | n + 1, x :: rest => x :: perturbAt n rest

/-- Number of single-class `+1` perturbations that break coverage of `oddPrimesFastList z`. -/
def countBreakingPerturbations (qa : List (ℕ × ℕ)) (z : ℕ) : ℕ :=
  ((List.range qa.length).filter (fun i => !checkWitness false (perturbAt i qa) (oddPrimesFastList z))).length

/-- Claim #3: Every single-coordinate `+1` perturbation breaks coverage (`12/12`, `13/13`,
`14/14`, `15/15` across `y = 41, 43, 47, 53`). -/
theorem single_class_perturbations_drop_reach :
    countBreakingPerturbations wit41Str 317 = 12 ∧
    countBreakingPerturbations wit43Str 409 = 13 ∧
    countBreakingPerturbations wit47Str 491 = 14 ∧
    countBreakingPerturbations wit53Str 607 = 15 := by
  decide +kernel

/-- Number of odd primes `≤ z` covered uniquely (`coverCount = 1`) vs multi-covered (`coverCount ≥ 2`). -/
def uniqueCoveredCount (qa : List (ℕ × ℕ)) (z : ℕ) : ℕ :=
  ((oddPrimesFastList z).filter (fun p => Nat.beq (coverCount false p qa) 1)).length

def multiCoveredCount (qa : List (ℕ × ℕ)) (z : ℕ) : ℕ :=
  ((oddPrimesFastList z).filter (fun p => Nat.ble 2 (coverCount false p qa))).length

/-- Per-modulus total and unique covered prime counts for `(q, a)` in `qa` up to `z`. -/
def modulusTotalCount (q a z : ℕ) : ℕ :=
  ((oddPrimesFastList z).filter (fun p => Nat.beq (p % q) a)).length

def modulusUniqueCount (qa : List (ℕ × ℕ)) (q a z : ℕ) : ℕ :=
  ((oddPrimesFastList z).filter (fun p =>
    Nat.beq (p % q) a && Nat.beq (coverCount false p qa) 1)).length

/-- Claim #3: Exact unique/multi-covered splits and headline per-modulus loads at `y = 41` and `y = 53`. -/
theorem coverage_profile_41_and_53 :
    uniqueCoveredCount wit41Str 317 = 37 ∧
    multiCoveredCount wit41Str 317 = 28 ∧
    modulusTotalCount 3 2 317 = 34 ∧ modulusUniqueCount wit41Str 3 2 317 = 13 ∧
    modulusTotalCount 5 3 317 = 18 ∧ modulusUniqueCount wit41Str 5 3 317 = 4 ∧
    modulusTotalCount 7 3 317 = 13 ∧ modulusUniqueCount wit41Str 7 3 317 = 3 ∧
    modulusTotalCount 41 38 317 = 1 ∧ modulusUniqueCount wit41Str 41 38 317 = 1 ∧
    uniqueCoveredCount wit53Str 607 = 68 ∧
    multiCoveredCount wit53Str 607 = 42 ∧
    modulusTotalCount 3 2 607 = 57 ∧ modulusUniqueCount wit53Str 3 2 607 = 25 ∧
    modulusTotalCount 5 2 607 = 29 ∧ modulusUniqueCount wit53Str 5 2 607 = 9 ∧
    modulusTotalCount 53 8 607 = 3 ∧ modulusUniqueCount wit53Str 53 8 607 = 2 := by
  decide +kernel

/-- Pure-kernel check of the CRT-lift data only: `Q = Q(y)`, the range `z + y < n ≤ z + y + Q`,
evenness of `n`, and `n % q = a_q` for every pair `(q, a_q)` in `qa` (uniqueness in the window
follows from its length `Q(y)`). It does not check coverage: compositeness of `n - p` for odd
primes `p ≤ z` needs the separate relaxed-coverage premise `checkWitness false qa
(oddPrimesFastList z) = true` of `crt_lift_composite_of_check`. -/
def checkCrtLift (y z n Q : ℕ) (qa : List (ℕ × ℕ)) : Bool :=
  Nat.beq (2 * (oddPrimesFastList y).prod) Q &&
  Nat.blt (z + y) n && Nat.ble n (z + y + Q) &&
  Nat.beq (n % 2) 0 &&
  qa.all (fun x => Nat.beq (n % x.1) x.2)

theorem crt_lift_composite_of_check {y z n Q : ℕ} {qa : List (ℕ × ℕ)}
    (hy : y ≤ 840) (hz : z ≤ 840)
    (hqs : qa.map Prod.fst = oddPrimesFastList y)
    (hwit : checkWitness false qa (oddPrimesFastList z) = true)
    (hcrt : checkCrtLift y z n Q qa = true) :
    primorial y = Q ∧ z + y < n ∧ n ≤ z + y + Q ∧ n ≡ 0 [MOD 2] ∧
    (∀ p ∈ oddPrimesUpTo z, IsComposite (n - p)) := by
  unfold checkCrtLift at hcrt
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hcrt
  rcases hcrt with ⟨⟨⟨⟨hQ, hgt⟩, hle⟩, heven⟩, hall⟩
  have hprim : primorial y = Q := by
    unfold primorial
    rw [prod_oddPrimesUpTo_eq_fast hy]
    exact hQ
  have hcov : RelaxedCoversUpTo y (evalVec qa) z :=
    relaxedCoversUpTo_of_checkWitness hy hz hqs hwit
  have hnodup : (qa.map Prod.fst).Nodup := hqs ▸ nodup_oddPrimesFastList y
  have hmod : ∀ q ∈ oddPrimesUpTo y, n ≡ evalVec qa q [MOD q] := by
    intro q hq
    have hq' : q ∈ qa.map Prod.fst := hqs ▸ (mem_oddPrimesFastList hy).mpr hq
    rcases List.mem_map.mp hq' with ⟨⟨q0, a0⟩, hmem, heq⟩
    dsimp at heq; subst heq
    have heval : evalVec qa q0 = a0 := evalVec_eq_of_nodup hnodup hmem
    have hrem : n % q0 = a0 := hall (q0, a0) hmem
    change n % q0 = evalVec qa q0 % q0
    rw [heval]
    have ha_lt : a0 < q0 := hrem ▸ Nat.mod_lt n (oddPrimesUpTo_pos hq)
    rw [Nat.mod_eq_of_lt ha_lt]
    exact hrem
  exact ⟨hprim, hgt, hle, heven, crt_lift_composite hcov hgt hmod⟩

/-- Compositeness of `n - p` for all `65, 79, 93, 110` odd primes `p ≤ z*(y)`, where `n` is the CRT
lift of each headline Theorem 1 strict covering (`y = 41, 43, 47, 53`). The statement records only
compositeness; range, evenness and congruences of each `n` are checked in
`all_15_crt_lifts_verified`. -/
theorem headline_crt_lifts_composite :
    (∀ p ∈ oddPrimesUpTo 317, IsComposite (144519147931868 - p)) ∧
    (∀ p ∈ oddPrimesUpTo 409, IsComposite (6814588972726858 - p)) ∧
    (∀ p ∈ oddPrimesUpTo 491, IsComposite (566671167283642412 - p)) ∧
    (∀ p ∈ oddPrimesUpTo 607, IsComposite (20515530269698679522 - p)) :=
  ⟨(crt_lift_composite_of_check (y := 41) (z := 317) (n := 144519147931868)
      (Q := 304250263527210) (qa := wit41Str) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2,
   (crt_lift_composite_of_check (y := 43) (z := 409) (n := 6814588972726858)
      (Q := 13082761331670030) (qa := wit43Str) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2,
   (crt_lift_composite_of_check (y := 47) (z := 491) (n := 566671167283642412)
      (Q := 614889782588491410) (qa := wit47Str) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2,
   (crt_lift_composite_of_check (y := 53) (z := 607) (n := 20515530269698679522)
      (Q := 32589158477190044730) (qa := wit53Str) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2⟩

/-- All 15 explicit CRT lifts (also computed by `compute.py` in `witness_rows`) pass the exact range and congruence check. -/
theorem all_15_crt_lifts_verified :
    checkCrtLift 3 3 12 6 wit3Rel = true ∧
    checkCrtLift 5 5 38 30 wit5Str = true ∧
    checkCrtLift 7 17 98 210 wit7Rel = true ∧
    checkCrtLift 7 11 122 210 wit7Str = true ∧
    checkCrtLift 11 29 1118 2310 wit11Str = true ∧
    checkCrtLift 13 41 23432 30030 wit13Str = true ∧
    checkCrtLift 17 61 497138 510510 wit17Str = true ∧
    checkCrtLift 19 101 8521922 9699690 wit19Str = true ∧
    checkCrtLift 29 179 1818136052 6469693230 wit29Str = true ∧
    checkCrtLift 37 269 5223429776618 7420738134810 wit37Str = true ∧
    checkCrtLift 41 317 147436979578598 304250263527210 wit41Rel = true ∧
    checkCrtLift 41 317 144519147931868 304250263527210 wit41Str = true ∧
    checkCrtLift 43 409 6814588972726858 13082761331670030 wit43Str = true ∧
    checkCrtLift 47 491 566671167283642412 614889782588491410 wit47Str = true ∧
    checkCrtLift 53 607 20515530269698679522 32589158477190044730 wit53Str = true := by
  decide +kernel

end GoldbachResidueCoverings
