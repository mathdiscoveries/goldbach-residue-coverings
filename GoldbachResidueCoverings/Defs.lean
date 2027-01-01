/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import GoldbachResidueCoverings.Cert53

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Core Definitions for Goldbach Residue Coverings (`z*(y)`, `Z(y)`, and `p(n)`)

Formalizes the standing definitions of Section 2 of
*Goldbach: exact residue coverings for moduli up to 53*:
- `oddPrimesUpTo x`: the set `𝒫_x = {q odd prime : q ≤ x}` and cardinality `k(x) = |𝒫_x|`;
- `primorial y`: `Q(y) = 2 * ∏_{q ∈ 𝒫_y} q`, the product over the odd primes `q ≤ y`;
- `RelaxedCovers`, `StrictCovers`, `RelaxedCoversUpTo`, `StrictCoversUpTo`;
- Unconditional finiteness via Dirichlet's theorem (`exists_uncovered_odd_prime`);
- Exact reach functions `relaxedReach` (`ρ*(a)`) and `strictReach` (`ρ(a)`), and the finite maxima
  `zStar y` (`z*(y)`) and `ZStrict y` (`Z(y)`) over all `∏_{q ∈ 𝒫_y} q` residue vectors;
- Reusable finite-set Chinese Remainder Theorem (`finset_crt`, `finset_crt_unique`);
- Least Goldbach prime `leastGoldbachPrime n` (`p(n)`).
-/

@[expose] public section

namespace GoldbachResidueCoverings

open Finset

/-! ## 1. Odd Primes, Primorials, and Multi-Modulus CRT -/

/-- The finite set `𝒫_x` of odd primes `≤ x`. -/
def oddPrimesUpTo (x : ℕ) : Finset ℕ :=
  (Finset.Icc 3 x).filter Nat.Prime

/-- Number of odd primes `≤ x`, `k(x) = |𝒫_x|`, which is `π(x) - 1` for `x ≥ 2`. -/
def oddPrimeCount (x : ℕ) : ℕ :=
  (oddPrimesUpTo x).card

/-- The primorial `Q(y) = 2 ∏_{q ∈ 𝒫_y} q`. -/
def primorial (y : ℕ) : ℕ :=
  2 * ∏ q ∈ oddPrimesUpTo y, q

theorem mem_oddPrimesUpTo {x p : ℕ} :
    p ∈ oddPrimesUpTo x ↔ Nat.Prime p ∧ 3 ≤ p ∧ p ≤ x := by
  unfold oddPrimesUpTo
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem oddPrimesUpTo_mono {x y : ℕ} (h : x ≤ y) :
    oddPrimesUpTo x ⊆ oddPrimesUpTo y := by
  intro p hp
  rw [mem_oddPrimesUpTo] at hp ⊢
  exact ⟨hp.1, hp.2.1, le_trans hp.2.2 h⟩

theorem oddPrimesUpTo_pos {x q : ℕ} (hq : q ∈ oddPrimesUpTo x) : 0 < q :=
  (mem_oddPrimesUpTo.mp hq).1.pos

theorem oddPrimesUpTo_pairwise_coprime (x : ℕ) :
    ((oddPrimesUpTo x : Set ℕ)).Pairwise Nat.Coprime := by
  intro p hp q hq hne
  exact (Nat.coprime_primes (mem_oddPrimesUpTo.mp hp).1 (mem_oddPrimesUpTo.mp hq).1).mpr hne

theorem two_coprime_prod_oddPrimesUpTo (y : ℕ) :
    Nat.Coprime 2 (∏ q ∈ oddPrimesUpTo y, q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  rcases mem_oddPrimesUpTo.mp hq with ⟨hqp, hq3, _⟩
  exact (Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)

theorem prod_oddPrimesUpTo_pos (y : ℕ) : 0 < ∏ q ∈ oddPrimesUpTo y, q := by
  apply Finset.prod_pos
  intro q hq
  exact oddPrimesUpTo_pos hq

theorem primorial_pos (y : ℕ) : 0 < primorial y := by
  unfold primorial
  have h := prod_oddPrimesUpTo_pos y
  omega

theorem two_dvd_primorial (y : ℕ) : 2 ∣ primorial y :=
  dvd_mul_right 2 _

theorem dvd_primorial_of_mem {y q : ℕ} (hq : q ∈ oddPrimesUpTo y) : q ∣ primorial y :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) 2

/-- Finite-set Chinese Remainder Theorem over pairwise coprime positive moduli. -/
theorem finset_crt (s : Finset ℕ) (hpos : ∀ q ∈ s, 0 < q)
    (hcop : (s : Set ℕ).Pairwise Nat.Coprime) (a : ℕ → ℕ) :
    ∃ n < ∏ q ∈ s, q, ∀ q ∈ s, n ≡ a q [MOD q] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, fun q hq => nomatch hq⟩
  | @insert q s hqs ih =>
    have hpos_s : ∀ r ∈ s, 0 < r := fun r hr => hpos r (Finset.mem_insert_of_mem hr)
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨n', hn'_lt, hn'_mod⟩ := ih hpos_s hcop_s
    have hcop_q : q.Coprime (∏ r ∈ s, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact hcop (Finset.mem_insert_self q s) (Finset.mem_insert_of_mem hr)
        (fun heq => hqs (heq ▸ hr))
    let k := Nat.chineseRemainder hcop_q (a q) n'
    have hprod_pos : 0 < ∏ r ∈ s, r := Finset.prod_pos hpos_s
    have hq_pos : 0 < q := hpos q (Finset.mem_insert_self q s)
    have hmul_pos : 0 < q * ∏ r ∈ s, r := Nat.mul_pos hq_pos hprod_pos
    refine ⟨k.1 % (q * ∏ r ∈ s, r), ?_, ?_⟩
    · rw [Finset.prod_insert hqs]
      exact Nat.mod_lt _ hmul_pos
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · have h1 : k.1 % (r * ∏ r' ∈ s, r') ≡ k.1 [MOD r] :=
          (Nat.mod_modEq k.1 (r * ∏ r' ∈ s, r')).of_dvd (dvd_mul_right r _)
        exact h1.trans k.2.1
      · have h1 : k.1 % (q * ∏ r' ∈ s, r') ≡ k.1 [MOD ∏ r' ∈ s, r'] :=
          (Nat.mod_modEq k.1 (q * ∏ r' ∈ s, r')).of_dvd (dvd_mul_left _ q)
        have h2 : k.1 % (q * ∏ r' ∈ s, r') ≡ n' [MOD ∏ r' ∈ s, r'] := h1.trans k.2.2
        have h3 : k.1 % (q * ∏ r' ∈ s, r') ≡ n' [MOD r] :=
          h2.of_dvd (Finset.dvd_prod_of_mem _ hrs)
        exact h3.trans (hn'_mod r hrs)

/-- Uniqueness modulo the product of pairwise coprime moduli. -/
theorem finset_crt_unique {s : Finset ℕ} (hcop : (s : Set ℕ).Pairwise Nat.Coprime)
    {n₁ n₂ : ℕ} (h : ∀ q ∈ s, n₁ ≡ n₂ [MOD q]) :
    n₁ ≡ n₂ [MOD ∏ q ∈ s, q] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hcop_q : q.Coprime (∏ r ∈ s, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact hcop (Finset.mem_insert_self q s) (Finset.mem_insert_of_mem hr)
        (fun heq => hqs (heq ▸ hr))
    have h1 : n₁ ≡ n₂ [MOD q] := h q (Finset.mem_insert_self q s)
    have h2 : n₁ ≡ n₂ [MOD ∏ r ∈ s, r] :=
      ih hcop_s (fun r hr => h r (Finset.mem_insert_of_mem hr))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_q).mp ⟨h1, h2⟩

/-! ## 2. Relaxed and Strict Residue Coverings -/

/-- Under the relaxed covering rule, odd prime `p` is covered by residue vector `a` at bound `y`
if `∃ q ∈ 𝒫_y` with `p ≡ a q [MOD q]`. -/
def RelaxedCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ q ∈ oddPrimesUpTo y, p ≡ a q [MOD q]

/-- Under the strict covering rule, odd prime `p` is strictly covered by `a` at bound `y`
if `∃ q ∈ 𝒫_y` with `q ≠ p` and `p ≡ a q [MOD q]`. -/
def StrictCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ q ∈ oddPrimesUpTo y, q ≠ p ∧ p ≡ a q [MOD q]

instance instDecidableRelaxedCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) :
    Decidable (RelaxedCovers y a p) :=
  inferInstanceAs (Decidable (∃ q ∈ oddPrimesUpTo y, p ≡ a q [MOD q]))

instance instDecidableStrictCovers (y : ℕ) (a : ℕ → ℕ) (p : ℕ) :
    Decidable (StrictCovers y a p) :=
  inferInstanceAs (Decidable (∃ q ∈ oddPrimesUpTo y, q ≠ p ∧ p ≡ a q [MOD q]))

/-- Every odd prime `p ≤ z` is covered (relaxed) by `a` at bound `y`. -/
def RelaxedCoversUpTo (y : ℕ) (a : ℕ → ℕ) (z : ℕ) : Prop :=
  ∀ p ∈ oddPrimesUpTo z, RelaxedCovers y a p

/-- Every odd prime `p ≤ z` is strictly covered by `a` at bound `y`. -/
def StrictCoversUpTo (y : ℕ) (a : ℕ → ℕ) (z : ℕ) : Prop :=
  ∀ p ∈ oddPrimesUpTo z, StrictCovers y a p

theorem StrictCovers.toRelaxed {y : ℕ} {a : ℕ → ℕ} {p : ℕ} (h : StrictCovers y a p) :
    RelaxedCovers y a p :=
  let ⟨q, hq, _, hmod⟩ := h; ⟨q, hq, hmod⟩

theorem StrictCoversUpTo.toRelaxed {y : ℕ} {a : ℕ → ℕ} {z : ℕ} (h : StrictCoversUpTo y a z) :
    RelaxedCoversUpTo y a z :=
  fun p hp => (h p hp).toRelaxed

theorem RelaxedCoversUpTo.mono {y : ℕ} {a : ℕ → ℕ} {z₁ z₂ : ℕ}
    (h : RelaxedCoversUpTo y a z₂) (hle : z₁ ≤ z₂) :
    RelaxedCoversUpTo y a z₁ :=
  fun p hp => h p (oddPrimesUpTo_mono hle hp)

theorem StrictCoversUpTo.mono {y : ℕ} {a : ℕ → ℕ} {z₁ z₂ : ℕ}
    (h : StrictCoversUpTo y a z₂) (hle : z₁ ≤ z₂) :
    StrictCoversUpTo y a z₁ :=
  fun p hp => h p (oddPrimesUpTo_mono hle hp)

/-- If `a q % q ≠ 0` for every `q ∈ 𝒫_y`, then relaxed coverage of any prime implies strict
coverage (no prime can cover itself). -/
theorem relaxedCovers_to_strict_of_nonzero {y : ℕ} {a : ℕ → ℕ} {p : ℕ}
    (hnz : ∀ q ∈ oddPrimesUpTo y, a q % q ≠ 0) (h : RelaxedCovers y a p) :
    StrictCovers y a p := by
  rcases h with ⟨q, hq, hmod⟩
  refine ⟨q, hq, ?_, hmod⟩
  intro heq
  subst heq
  have : q % q = a q % q := hmod
  rw [Nat.mod_self] at this
  exact hnz q hq this.symm

/-! ## 3. Unconditional Finiteness of Reach via Dirichlet's Theorem -/

/-- Every residue vector `a` at any modulus bound `y` leaves some odd prime uncovered
(proved unconditionally from Dirichlet's theorem on primes in arithmetic progressions). -/
theorem exists_uncovered_odd_prime (y : ℕ) (a : ℕ → ℕ) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ ¬ RelaxedCovers y a p := by
  let b : ℕ → ℕ := fun q => if a q % q = 1 then 2 else 1
  obtain ⟨B, _, hBmod⟩ := finset_crt (oddPrimesUpTo y)
    (fun q hq => oddPrimesUpTo_pos hq) (oddPrimesUpTo_pairwise_coprime y) b
  have hQpos : 0 < ∏ q ∈ oddPrimesUpTo y, q := prod_oddPrimesUpTo_pos y
  have hBcop : B.Coprime (∏ q ∈ oddPrimesUpTo y, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    rcases mem_oddPrimesUpTo.mp hq with ⟨hqp, hq3, _⟩
    have hb_pos : 1 ≤ b q := by dsimp [b]; split_ifs <;> omega
    have hb_lt : b q < q := by dsimp [b]; split_ifs <;> omega
    have hb_cop : (b q).Coprime q :=
      (hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hb_lt)).symm
    have hgcd : Nat.gcd B q = Nat.gcd (b q) q := by
      rw [Nat.gcd_comm B q, Nat.gcd_rec, hBmod q hq, ← Nat.gcd_rec, Nat.gcd_comm]
    change Nat.gcd B q = 1
    rw [hgcd]
    exact hb_cop
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max y 2) hQpos.ne' hBcop
  refine ⟨p, hp_prime, by omega, ?_⟩
  rintro ⟨q, hq, hpq⟩
  rcases mem_oddPrimesUpTo.mp hq with ⟨_, hq3, _⟩
  have h1 : p ≡ B [MOD q] := hp_mod.of_dvd (Finset.dvd_prod_of_mem _ hq)
  have h2 : p ≡ b q [MOD q] := h1.trans (hBmod q hq)
  have h3 : b q ≡ a q [MOD q] := h2.symm.trans hpq
  have h4 : b q % q = a q % q := h3
  have hb_lt : b q < q := by dsimp [b]; split_ifs <;> omega
  rw [Nat.mod_eq_of_lt hb_lt] at h4
  dsimp [b] at h4
  split_ifs at h4 with h1eq <;> omega

theorem exists_strictly_uncovered_odd_prime (y : ℕ) (a : ℕ → ℕ) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ ¬ StrictCovers y a p := by
  obtain ⟨p, hp, h3, hnot⟩ := exists_uncovered_odd_prime y a
  exact ⟨p, hp, h3, fun hs => hnot hs.toRelaxed⟩

/-! ## 4. Reach Functions `ρ*(a)`, `ρ(a)` and Maxima `z*(y)`, `Z(y)` -/

/-- The largest odd prime strictly less than `m`, or `0` if `m ≤ 3`. -/
def prevOddPrime (m : ℕ) : ℕ :=
  ((Finset.Ico 3 m).filter Nat.Prime).sup id

theorem prevOddPrime_eq_zero_or_odd_prime (m : ℕ) :
    prevOddPrime m = 0 ∨ (Nat.Prime (prevOddPrime m) ∧ 3 ≤ prevOddPrime m) := by
  unfold prevOddPrime
  set s := (Finset.Ico 3 m).filter Nat.Prime
  by_cases hs : s.Nonempty
  · right
    obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup s hs id
    rw [hmax]
    simp only [s, Finset.mem_filter, Finset.mem_Ico] at hp
    exact ⟨hp.2, hp.1.1⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

theorem prevOddPrime_lt {m : ℕ} (hm : 3 ≤ m) : prevOddPrime m < m := by
  unfold prevOddPrime
  set s := (Finset.Ico 3 m).filter Nat.Prime
  by_cases hs : s.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup s hs id
    rw [hmax]
    simp only [s, Finset.mem_filter, Finset.mem_Ico] at hp
    exact hp.1.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp; omega

theorem le_prevOddPrime_of_lt {m p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) (hlt : p < m) :
    p ≤ prevOddPrime m := by
  unfold prevOddPrime
  have hmem : p ∈ (Finset.Ico 3 m).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨h3, hlt⟩, hp⟩
  exact Finset.le_sup (f := id) hmem

/-- Least odd prime not covered (relaxed) by `a` at modulus bound `y`. -/
noncomputable def leastUncoveredRelaxed (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  Nat.find (exists_uncovered_odd_prime y a)

/-- Least odd prime not strictly covered by `a` at modulus bound `y`. -/
noncomputable def leastUncoveredStrict (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  Nat.find (exists_strictly_uncovered_odd_prime y a)

/-- Relaxed reach `ρ*(a)`: largest odd prime `z` such that all odd primes `p ≤ z` are covered
(or `0` if `3` is uncovered). -/
noncomputable def relaxedReach (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  prevOddPrime (leastUncoveredRelaxed y a)

/-- Strict reach `ρ(a)`: largest odd prime `z` such that all odd primes `p ≤ z` are strictly
covered (or `0` if `3` is uncovered). -/
noncomputable def strictReach (y : ℕ) (a : ℕ → ℕ) : ℕ :=
  prevOddPrime (leastUncoveredStrict y a)

theorem leastUncoveredRelaxed_spec (y : ℕ) (a : ℕ → ℕ) :
    Nat.Prime (leastUncoveredRelaxed y a) ∧ 3 ≤ leastUncoveredRelaxed y a ∧
    ¬ RelaxedCovers y a (leastUncoveredRelaxed y a) :=
  Nat.find_spec (exists_uncovered_odd_prime y a)

theorem leastUncoveredStrict_spec (y : ℕ) (a : ℕ → ℕ) :
    Nat.Prime (leastUncoveredStrict y a) ∧ 3 ≤ leastUncoveredStrict y a ∧
    ¬ StrictCovers y a (leastUncoveredStrict y a) :=
  Nat.find_spec (exists_strictly_uncovered_odd_prime y a)

theorem relaxedCovers_of_lt_leastUncovered {y : ℕ} {a : ℕ → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (h3 : 3 ≤ p) (hlt : p < leastUncoveredRelaxed y a) :
    RelaxedCovers y a p := by
  by_contra hnot
  exact Nat.find_min (exists_uncovered_odd_prime y a) hlt ⟨hp, h3, hnot⟩

theorem strictCovers_of_lt_leastUncovered {y : ℕ} {a : ℕ → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (h3 : 3 ≤ p) (hlt : p < leastUncoveredStrict y a) :
    StrictCovers y a p := by
  by_contra hnot
  exact Nat.find_min (exists_strictly_uncovered_odd_prime y a) hlt ⟨hp, h3, hnot⟩

theorem relaxedReach_covers (y : ℕ) (a : ℕ → ℕ) :
    RelaxedCoversUpTo y a (relaxedReach y a) := by
  intro p hp
  rcases mem_oddPrimesUpTo.mp hp with ⟨hprime, h3, hle⟩
  have hlt : relaxedReach y a < leastUncoveredRelaxed y a :=
    prevOddPrime_lt (leastUncoveredRelaxed_spec y a).2.1
  exact relaxedCovers_of_lt_leastUncovered hprime h3 (lt_of_le_of_lt hle hlt)

theorem strictReach_covers (y : ℕ) (a : ℕ → ℕ) :
    StrictCoversUpTo y a (strictReach y a) := by
  intro p hp
  rcases mem_oddPrimesUpTo.mp hp with ⟨hprime, h3, hle⟩
  have hlt : strictReach y a < leastUncoveredStrict y a :=
    prevOddPrime_lt (leastUncoveredStrict_spec y a).2.1
  exact strictCovers_of_lt_leastUncovered hprime h3 (lt_of_le_of_lt hle hlt)

theorem le_relaxedReach_iff {y : ℕ} {a : ℕ → ℕ} {z : ℕ} (hz : Nat.Prime z) (h3 : 3 ≤ z) :
    z ≤ relaxedReach y a ↔ RelaxedCoversUpTo y a z := by
  constructor
  · intro hle
    exact (relaxedReach_covers y a).mono hle
  · intro hcov
    have hlt : z < leastUncoveredRelaxed y a := by
      by_contra hge
      push Not at hge
      have hspec := leastUncoveredRelaxed_spec y a
      exact hspec.2.2 (hcov _ (mem_oddPrimesUpTo.mpr ⟨hspec.1, hspec.2.1, hge⟩))
    exact le_prevOddPrime_of_lt hz h3 hlt

theorem le_strictReach_iff {y : ℕ} {a : ℕ → ℕ} {z : ℕ} (hz : Nat.Prime z) (h3 : 3 ≤ z) :
    z ≤ strictReach y a ↔ StrictCoversUpTo y a z := by
  constructor
  · intro hle
    exact (strictReach_covers y a).mono hle
  · intro hcov
    have hlt : z < leastUncoveredStrict y a := by
      by_contra hge
      push Not at hge
      have hspec := leastUncoveredStrict_spec y a
      exact hspec.2.2 (hcov _ (mem_oddPrimesUpTo.mpr ⟨hspec.1, hspec.2.1, hge⟩))
    exact le_prevOddPrime_of_lt hz h3 hlt

theorem relaxedReach_lt_of_not_covers {y : ℕ} {a : ℕ → ℕ} {T : ℕ}
    (hT : Nat.Prime T) (h3 : 3 ≤ T) (hnot : ¬ RelaxedCoversUpTo y a T) :
    relaxedReach y a < T := by
  by_contra hge
  push Not at hge
  exact hnot ((le_relaxedReach_iff hT h3).mp hge)

theorem strictReach_lt_of_not_covers {y : ℕ} {a : ℕ → ℕ} {T : ℕ}
    (hT : Nat.Prime T) (h3 : 3 ≤ T) (hnot : ¬ StrictCoversUpTo y a T) :
    strictReach y a < T := by
  by_contra hge
  push Not at hge
  exact hnot ((le_strictReach_iff hT h3).mp hge)

theorem strictReach_le_relaxedReach (y : ℕ) (a : ℕ → ℕ) :
    strictReach y a ≤ relaxedReach y a := by
  rcases prevOddPrime_eq_zero_or_odd_prime (leastUncoveredStrict y a) with h0 | ⟨hp, h3⟩
  · change strictReach y a = 0 at h0
    rw [h0]; exact Nat.zero_le _
  · exact (le_relaxedReach_iff hp h3).mpr (strictReach_covers y a).toRelaxed

/-- The finite set of all `∏_{q ∈ 𝒫_y} q` canonical residue vectors `(a_q)_{q ∈ 𝒫_y}`
with `0 ≤ a_q < q`. -/
def residueVectors (y : ℕ) : Finset (oddPrimesUpTo y → ℕ) :=
  Fintype.piFinset (fun q : oddPrimesUpTo y => Finset.range q.1)

theorem card_residueVectors (y : ℕ) :
    (residueVectors y).card = ∏ q ∈ oddPrimesUpTo y, q := by
  unfold residueVectors
  rw [Fintype.card_piFinset]
  simp only [Finset.card_range]
  exact Finset.prod_coe_sort (oddPrimesUpTo y) id

theorem residueVectors_nonempty (y : ℕ) : (residueVectors y).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  simp only [residueVectors, Fintype.mem_piFinset, Finset.mem_range]
  intro q
  exact oddPrimesUpTo_pos q.2

/-- Extend a canonical residue vector on `𝒫_y` to `ℕ → ℕ`. -/
def extendVec (y : ℕ) (v : oddPrimesUpTo y → ℕ) (q : ℕ) : ℕ :=
  if h : q ∈ oddPrimesUpTo y then v ⟨q, h⟩ else 0

/-- Restrict any function `a : ℕ → ℕ` to its canonical residue vector modulo each `q ∈ 𝒫_y`. -/
def restrictMod (y : ℕ) (a : ℕ → ℕ) (q : oddPrimesUpTo y) : ℕ :=
  a q.1 % q.1

theorem restrictMod_mem (y : ℕ) (a : ℕ → ℕ) : restrictMod y a ∈ residueVectors y := by
  simp only [residueVectors, Fintype.mem_piFinset, Finset.mem_range, restrictMod]
  intro q
  exact Nat.mod_lt _ (oddPrimesUpTo_pos q.2)

theorem relaxedCovers_extend_restrict (y : ℕ) (a : ℕ → ℕ) (p : ℕ) :
    RelaxedCovers y (extendVec y (restrictMod y a)) p ↔ RelaxedCovers y a p := by
  constructor <;> rintro ⟨q, hq, hmod⟩ <;> refine ⟨q, hq, ?_⟩
  · simp only [extendVec, hq, ↓reduceDIte, restrictMod] at hmod
    exact hmod.trans (Nat.mod_modEq _ _)
  · simp only [extendVec, hq, ↓reduceDIte, restrictMod]
    exact hmod.trans (Nat.mod_modEq _ _).symm

theorem strictCovers_extend_restrict (y : ℕ) (a : ℕ → ℕ) (p : ℕ) :
    StrictCovers y (extendVec y (restrictMod y a)) p ↔ StrictCovers y a p := by
  constructor <;> rintro ⟨q, hq, hne, hmod⟩ <;> refine ⟨q, hq, hne, ?_⟩
  · simp only [extendVec, hq, ↓reduceDIte, restrictMod] at hmod
    exact hmod.trans (Nat.mod_modEq _ _)
  · simp only [extendVec, hq, ↓reduceDIte, restrictMod]
    exact hmod.trans (Nat.mod_modEq _ _).symm

theorem relaxedReach_extend_restrict (y : ℕ) (a : ℕ → ℕ) :
    relaxedReach y (extendVec y (restrictMod y a)) = relaxedReach y a := by
  unfold relaxedReach leastUncoveredRelaxed
  congr 1
  apply Nat.find_congr'
  intro p
  simp [relaxedCovers_extend_restrict]

theorem strictReach_extend_restrict (y : ℕ) (a : ℕ → ℕ) :
    strictReach y (extendVec y (restrictMod y a)) = strictReach y a := by
  unfold strictReach leastUncoveredStrict
  congr 1
  apply Nat.find_congr'
  intro p
  simp [strictCovers_extend_restrict]

/-- Maximum relaxed covering reach `z*(y) := max_{a} ρ*(a)` over all residue vectors at bound `y`. -/
noncomputable def zStar (y : ℕ) : ℕ :=
  (residueVectors y).sup (fun v => relaxedReach y (extendVec y v))

/-- Maximum strict covering reach `Z(y) := max_{a} ρ(a)` over all residue vectors at bound `y`. -/
noncomputable def ZStrict (y : ℕ) : ℕ :=
  (residueVectors y).sup (fun v => strictReach y (extendVec y v))

theorem relaxedReach_le_zStar (y : ℕ) (a : ℕ → ℕ) :
    relaxedReach y a ≤ zStar y := by
  rw [← relaxedReach_extend_restrict y a]
  exact Finset.le_sup (f := fun v => relaxedReach y (extendVec y v)) (restrictMod_mem y a)

theorem strictReach_le_ZStrict (y : ℕ) (a : ℕ → ℕ) :
    strictReach y a ≤ ZStrict y := by
  rw [← strictReach_extend_restrict y a]
  exact Finset.le_sup (f := fun v => strictReach y (extendVec y v)) (restrictMod_mem y a)

theorem exists_zStar_maximizer (y : ℕ) :
    ∃ v ∈ residueVectors y, relaxedReach y (extendVec y v) = zStar y := by
  obtain ⟨v, hv, hmax⟩ :=
    Finset.exists_mem_eq_sup (residueVectors y) (residueVectors_nonempty y)
      (fun v => relaxedReach y (extendVec y v))
  exact ⟨v, hv, hmax.symm⟩

theorem exists_ZStrict_maximizer (y : ℕ) :
    ∃ v ∈ residueVectors y, strictReach y (extendVec y v) = ZStrict y := by
  obtain ⟨v, hv, hmax⟩ :=
    Finset.exists_mem_eq_sup (residueVectors y) (residueVectors_nonempty y)
      (fun v => strictReach y (extendVec y v))
  exact ⟨v, hv, hmax.symm⟩

theorem zStar_eq_zero_or_odd_prime (y : ℕ) :
    zStar y = 0 ∨ (Nat.Prime (zStar y) ∧ 3 ≤ zStar y) := by
  obtain ⟨v, _, hv⟩ := exists_zStar_maximizer y
  rw [← hv]
  exact prevOddPrime_eq_zero_or_odd_prime _

theorem ZStrict_eq_zero_or_odd_prime (y : ℕ) :
    ZStrict y = 0 ∨ (Nat.Prime (ZStrict y) ∧ 3 ≤ ZStrict y) := by
  obtain ⟨v, _, hv⟩ := exists_ZStrict_maximizer y
  rw [← hv]
  exact prevOddPrime_eq_zero_or_odd_prime _

theorem le_zStar_of_covers {y z : ℕ} {a : ℕ → ℕ}
    (hz : Nat.Prime z) (h3 : 3 ≤ z) (hcov : RelaxedCoversUpTo y a z) :
    z ≤ zStar y :=
  le_trans ((le_relaxedReach_iff hz h3).mpr hcov) (relaxedReach_le_zStar y a)

theorem le_ZStrict_of_covers {y z : ℕ} {a : ℕ → ℕ}
    (hz : Nat.Prime z) (h3 : 3 ≤ z) (hcov : StrictCoversUpTo y a z) :
    z ≤ ZStrict y :=
  le_trans ((le_strictReach_iff hz h3).mpr hcov) (strictReach_le_ZStrict y a)

theorem zStar_lt_of_infeasible {y T : ℕ}
    (hT : Nat.Prime T) (h3 : 3 ≤ T) (hinf : ∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo y a T) :
    zStar y < T := by
  obtain ⟨v, _, hv⟩ := exists_zStar_maximizer y
  rw [← hv]
  exact relaxedReach_lt_of_not_covers hT h3 (hinf (extendVec y v))

theorem ZStrict_lt_of_infeasible {y T : ℕ}
    (hT : Nat.Prime T) (h3 : 3 ≤ T) (hinf : ∀ a : ℕ → ℕ, ¬ StrictCoversUpTo y a T) :
    ZStrict y < T := by
  obtain ⟨v, _, hv⟩ := exists_ZStrict_maximizer y
  rw [← hv]
  exact strictReach_lt_of_not_covers hT h3 (hinf (extendVec y v))

/-- Exact determination criterion for `z*(y)`: if `z` is an odd prime and some vector covers every
odd prime `p ≤ z`, `T` is an odd prime with no odd prime strictly between `z` and `T`, and no vector
covers every odd prime `p ≤ T`, then `z*(y) = z`. -/
theorem zStar_eq_of_witness_and_infeasible {y z T : ℕ}
    (hz : Nat.Prime z) (hz3 : 3 ≤ z) (hT : Nat.Prime T) (hT3 : 3 ≤ T)
    (hgap : ∀ p, Nat.Prime p → 3 ≤ p → p < T → p ≤ z)
    (hwit : ∃ a : ℕ → ℕ, RelaxedCoversUpTo y a z)
    (hinf : ∀ a : ℕ → ℕ, ¬ RelaxedCoversUpTo y a T) :
    zStar y = z := by
  obtain ⟨a, ha⟩ := hwit
  have hge : z ≤ zStar y := le_zStar_of_covers hz hz3 ha
  have hlt : zStar y < T := zStar_lt_of_infeasible hT hT3 hinf
  rcases zStar_eq_zero_or_odd_prime y with h0 | ⟨hp, h3⟩
  · omega
  · have hle : zStar y ≤ z := hgap (zStar y) hp h3 hlt
    omega

/-- Exact determination criterion for `Z(y)`. -/
theorem ZStrict_eq_of_witness_and_infeasible {y z T : ℕ}
    (hz : Nat.Prime z) (hz3 : 3 ≤ z) (hT : Nat.Prime T) (hT3 : 3 ≤ T)
    (hgap : ∀ p, Nat.Prime p → 3 ≤ p → p < T → p ≤ z)
    (hwit : ∃ a : ℕ → ℕ, StrictCoversUpTo y a z)
    (hinf : ∀ a : ℕ → ℕ, ¬ StrictCoversUpTo y a T) :
    ZStrict y = z := by
  obtain ⟨a, ha⟩ := hwit
  have hge : z ≤ ZStrict y := le_ZStrict_of_covers hz hz3 ha
  have hlt : ZStrict y < T := ZStrict_lt_of_infeasible hT hT3 hinf
  rcases ZStrict_eq_zero_or_odd_prime y with h0 | ⟨hp, h3⟩
  · omega
  · have hle : ZStrict y ≤ z := hgap (ZStrict y) hp h3 hlt
    omega

/-- `z*(y)` depends only on `𝒫_y`; `ZStrict_eq_of_oddPrimesUpTo_eq` below is the same for `Z(y)`. -/
theorem zStar_eq_of_oddPrimesUpTo_eq {y₁ y₂ : ℕ}
    (heq : oddPrimesUpTo y₁ = oddPrimesUpTo y₂) : zStar y₁ = zStar y₂ := by
  have hcov : ∀ a p, RelaxedCovers y₁ a p ↔ RelaxedCovers y₂ a p := by
    intro a p; simp [RelaxedCovers, heq]
  have hreach : ∀ a, relaxedReach y₁ a = relaxedReach y₂ a := by
    intro a
    unfold relaxedReach leastUncoveredRelaxed
    congr 1; apply Nat.find_congr'; intro p; simp [hcov]
  apply le_antisymm
  · obtain ⟨v, _, hv⟩ := exists_zStar_maximizer y₁
    rw [← hv, hreach]
    exact relaxedReach_le_zStar y₂ _
  · obtain ⟨v, _, hv⟩ := exists_zStar_maximizer y₂
    rw [← hv, ← hreach]
    exact relaxedReach_le_zStar y₁ _

theorem ZStrict_eq_of_oddPrimesUpTo_eq {y₁ y₂ : ℕ}
    (heq : oddPrimesUpTo y₁ = oddPrimesUpTo y₂) : ZStrict y₁ = ZStrict y₂ := by
  have hcov : ∀ a p, StrictCovers y₁ a p ↔ StrictCovers y₂ a p := by
    intro a p; simp [StrictCovers, heq]
  have hreach : ∀ a, strictReach y₁ a = strictReach y₂ a := by
    intro a
    unfold strictReach leastUncoveredStrict
    congr 1; apply Nat.find_congr'; intro p; simp [hcov]
  apply le_antisymm
  · obtain ⟨v, _, hv⟩ := exists_ZStrict_maximizer y₁
    rw [← hv, hreach]
    exact strictReach_le_ZStrict y₂ _
  · obtain ⟨v, _, hv⟩ := exists_ZStrict_maximizer y₂
    rw [← hv, ← hreach]
    exact strictReach_le_ZStrict y₁ _

/-! ## 5. Composite Integers and Least Goldbach Prime `p(n)` -/

/-- A natural number `m` is composite iff `4 ≤ m` and `¬ m.Prime`. -/
def IsComposite (m : ℕ) : Prop :=
  4 ≤ m ∧ ¬ Nat.Prime m

theorem isComposite_of_prime_dvd_lt {q m : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ m) (hlt : q < m) :
    IsComposite m := by
  refine ⟨?_, ?_⟩
  · have hq2 := hq.two_le
    rcases hdvd with ⟨k, rfl⟩
    have hk : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hlt
      · simp at hlt
      · omega
    nlinarith
  · intro hm
    rcases hm.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · exact hq.ne_one h1
    · omega

/-- An even integer `n` admits a binary Goldbach representation if `∃ p` prime with `n - p` prime
and `p ≤ n` (equivalently `n = p + p'` with `p, p'` prime). -/
def HasGoldbachRep (n : ℕ) : Prop :=
  ∃ p, Nat.Prime p ∧ Nat.Prime (n - p) ∧ p ≤ n

/-- The least Goldbach prime `p(n)` of `n` (defined whenever `n` admits a Goldbach representation). -/
noncomputable def leastGoldbachPrime (n : ℕ) (h : HasGoldbachRep n) : ℕ :=
  Nat.find h

theorem leastGoldbachPrime_spec (n : ℕ) (h : HasGoldbachRep n) :
    Nat.Prime (leastGoldbachPrime n h) ∧
    Nat.Prime (n - leastGoldbachPrime n h) ∧
    leastGoldbachPrime n h ≤ n :=
  Nat.find_spec h

theorem leastGoldbachPrime_le {n p : ℕ} (h : HasGoldbachRep n)
    (hp : Nat.Prime p) (hnp : Nat.Prime (n - p)) (hle : p ≤ n) :
    leastGoldbachPrime n h ≤ p :=
  Nat.find_min' h ⟨hp, hnp, hle⟩

end GoldbachResidueCoverings
