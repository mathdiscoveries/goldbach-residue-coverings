/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import GoldbachResidueCoverings.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.WLOG

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Structural Proofs: CRT Lifting, Branch-and-Bound Soundness, and Paired-Jacobsthal Bound

Formalizes all three written structural results of Section 3 of
*Goldbach: exact residue coverings for moduli up to 53*:
1. **Proposition 3 (`prop:crt-lift`)**: Strict–relaxed monotonicity (`Z(y) ≤ z*(y)`, with equality
   under a strict or nonzero maximizer); Chinese Remainder Theorem lifting of any residue
   assignment `a` to a unique even integer `n ∈ (z + y, z + y + Q(y)]`; if `a` is a relaxed
   covering through `z`, then every even `n > z + y` with `n ≡ a q (mod q)` for all odd primes
   `q ≤ y` has `n - p` composite for every odd prime `p ≤ z`; and if additionally `y ≥ 3` and
   `n` admits a Goldbach representation, then `p(n) > z`.
2. **Lemma 4 (`lem:bnb-soundness`)**: Exact soundness of the paper's smallest-uncovered
   partitioned branch-and-bound formulation `(L, A, B)` — pairwise disjoint child solution sets,
   admissible capacity-sum pruning `∑_{q ∈ F} best(q; L, B) < |L|`, and, for an odd prime `T`,
   a finite-tree refutation of the root state for `(y, T)` implying `z*(y) < T`.
3. **Proposition 5 (`prop:h2-bound`)**: Unconditional existence of Ziller and Morack's paired
   Jacobsthal function `h₂(n)` and proof that `z*(p_n) < h₂(n)` for every `n ≥ 3` whenever
   `h₂(n)` is even and `h₂(n) + 1 < p_{n+1}^2`.
-/

@[expose] public section

namespace GoldbachResidueCoverings

open Finset

/-! ## 1. Proposition 3 (`prop:crt-lift`): Strict–Relaxed Monotonicity & CRT Lifting -/

/-- **Proposition 3(1), part A**: `Z(y) ≤ z*(y)` for every `y`. -/
theorem ZStrict_le_zStar (y : ℕ) : ZStrict y ≤ zStar y := by
  obtain ⟨v, _, hv⟩ := exists_ZStrict_maximizer y
  rw [← hv]
  exact le_trans (strictReach_le_relaxedReach y _) (relaxedReach_le_zStar y _)

/-- **Proposition 3(1), part B**: `Z(y) = z*(y)` whenever some maximizing relaxed covering
strictly covers every odd prime `p ≤ z*(y)`. -/
theorem ZStrict_eq_zStar_of_strict_maximizer {y : ℕ} {a : ℕ → ℕ}
    (hstrict : StrictCoversUpTo y a (zStar y)) :
    ZStrict y = zStar y := by
  apply le_antisymm (ZStrict_le_zStar y)
  rcases zStar_eq_zero_or_odd_prime y with h0 | ⟨hp, h3⟩
  · rw [h0]; exact Nat.zero_le _
  · exact le_ZStrict_of_covers hp h3 hstrict

/-- **Proposition 3(1), corollary**: `Z(y) = z*(y)` whenever some maximizing relaxed covering
has `a q % q ≠ 0` for every odd prime `q ≤ y`. -/
theorem ZStrict_eq_zStar_of_nonzero_maximizer {y : ℕ} {a : ℕ → ℕ}
    (hmax : RelaxedCoversUpTo y a (zStar y))
    (hnz : ∀ q ∈ oddPrimesUpTo y, a q % q ≠ 0) :
    ZStrict y = zStar y :=
  ZStrict_eq_zStar_of_strict_maximizer
    (fun p hp => relaxedCovers_to_strict_of_nonzero hnz (hmax p hp))

/-- **Proposition 3(2), compositeness**: if `a` covers every odd prime `p ≤ z` (even relaxed),
then for every even `n > z + y` satisfying `n ≡ a q [MOD q]` for all `q ∈ 𝒫_y`, the difference
`n - p` is composite for every odd prime `p ≤ z`. -/
theorem crt_lift_composite {y z n : ℕ} {a : ℕ → ℕ}
    (hcov : RelaxedCoversUpTo y a z)
    (hn_gt : z + y < n)
    (hmod : ∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q]) :
    ∀ p ∈ oddPrimesUpTo z, IsComposite (n - p) := by
  intro p hp
  rcases mem_oddPrimesUpTo.mp hp with ⟨_, _, hpz⟩
  rcases hcov p hp with ⟨q, hq, hpq⟩
  rcases mem_oddPrimesUpTo.mp hq with ⟨hqp, _, hqy⟩
  have hnp_mod : n ≡ p [MOD q] := (hmod q hq).trans hpq.symm
  have hdvd : q ∣ n - p := by
    have hle : p ≤ n := by omega
    exact (Nat.modEq_iff_dvd' hle).mp hnp_mod.symm
  have hlt : q < n - p := by omega
  exact isComposite_of_prime_dvd_lt hqp hdvd hlt

/-- **Proposition 3(2), unique CRT lift in `(z + y, z + y + Q(y)]`**:
for any `y` and `z` and any residue vector `a`, there is a unique integer `n` in
`(z + y, z + y + Q(y)]` satisfying `n ≡ 0 [MOD 2]` and `∀ q ∈ 𝒫_y, n ≡ a q [MOD q]`. -/
theorem crt_lift_exists_unique (y z : ℕ) (a : ℕ → ℕ) :
    ∃! n : ℕ, z + y < n ∧ n ≤ z + y + primorial y ∧
      n ≡ 0 [MOD 2] ∧ ∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q] := by
  obtain ⟨r, _, hrmod⟩ := finset_crt (oddPrimesUpTo y)
    (fun q hq => oddPrimesUpTo_pos hq) (oddPrimesUpTo_pairwise_coprime y) a
  have hcop2 : Nat.Coprime 2 (∏ q ∈ oddPrimesUpTo y, q) := two_coprime_prod_oddPrimesUpTo y
  let k := Nat.chineseRemainder hcop2 0 r
  let Q := primorial y
  have hQpos : 0 < Q := primorial_pos y
  -- Shift n0 = k.1 % Q by multiples of Q into (z + y, z + y + Q].
  let n0 := k.1 % Q
  have hn0_lt : n0 < Q := Nat.mod_lt _ hQpos
  let t := (z + y + Q - n0) / Q
  let n := n0 + t * Q
  have hn_gt : z + y < n := by
    have hdiv := Nat.div_add_mod (z + y + Q - n0) Q
    have hmod_lt : (z + y + Q - n0) % Q < Q := Nat.mod_lt _ hQpos
    dsimp only [n, t]
    have hmul : t * Q = Q * t := Nat.mul_comm t Q
    dsimp only [t] at hmul
    omega
  have hn_le : n ≤ z + y + Q := by
    have hdiv := Nat.div_add_mod (z + y + Q - n0) Q
    dsimp only [n, t]
    have hmul : t * Q = Q * t := Nat.mul_comm t Q
    dsimp only [t] at hmul
    omega
  have hn_mod_k : n ≡ k.1 [MOD Q] := by
    have h1 : n0 + t * Q ≡ n0 [MOD Q] := by
      simp [Nat.ModEq]
    exact h1.trans (Nat.mod_modEq k.1 Q)
  have hn_even : n ≡ 0 [MOD 2] :=
    (hn_mod_k.of_dvd (two_dvd_primorial y)).trans k.2.1
  have hn_odd : ∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q] := by
    intro q hq
    have h1 : n ≡ k.1 [MOD ∏ q ∈ oddPrimesUpTo y, q] :=
      hn_mod_k.of_dvd (dvd_mul_left _ 2)
    have h2 : n ≡ r [MOD ∏ q ∈ oddPrimesUpTo y, q] := h1.trans k.2.2
    exact (h2.of_dvd (Finset.dvd_prod_of_mem _ hq)).trans (hrmod q hq)
  refine ⟨n, ⟨hn_gt, hn_le, hn_even, hn_odd⟩, ?_⟩
  intro n' ⟨hn'_gt, hn'_le, hn'_even, hn'_odd⟩
  have hprod_eq : n' ≡ n [MOD ∏ q ∈ oddPrimesUpTo y, q] :=
    finset_crt_unique (oddPrimesUpTo_pairwise_coprime y)
      (fun q hq => (hn'_odd q hq).trans (hn_odd q hq).symm)
  have hQ_eq : n' ≡ n [MOD Q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨hn'_even.trans hn_even.symm, hprod_eq⟩
  rcases le_or_gt n' n with hle | hlt
  · have hdvd : Q ∣ n - n' := (Nat.modEq_iff_dvd' hle).mp hQ_eq
    have hltQ : n - n' < Q := by omega
    have hzero : n - n' = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hltQ
    omega
  · have hdvd : Q ∣ n' - n := (Nat.modEq_iff_dvd' hlt.le).mp hQ_eq.symm
    have hltQ : n' - n < Q := by omega
    have hzero : n' - n = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hltQ
    omega

/-- **Proposition 3(2), least Goldbach prime lower bound**: for any even `n > z + y` (with `y ≥ 3`)
lifted from a covering `a` reaching `z`, every Goldbach prime `p` with `n - p` prime satisfies
`z < p`, and hence `z < leastGoldbachPrime n h`. -/
theorem crt_lift_leastGoldbachPrime_gt {y z n : ℕ} {a : ℕ → ℕ}
    (hy : 3 ≤ y)
    (hcov : RelaxedCoversUpTo y a z)
    (hn_gt : z + y < n)
    (hn_even : n ≡ 0 [MOD 2])
    (hmod : ∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q])
    (hgb : HasGoldbachRep n) :
    z < leastGoldbachPrime n hgb := by
  have hspec := leastGoldbachPrime_spec n hgb
  set p := leastGoldbachPrime n hgb
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hspec.1.two_le with hp2 | hp3
  · -- Case p = 2: n - 2 is even and > 2 (since n > z + y ≥ 0 + 3, even => n ≥ 4; if n = 4 then z = 0, contradiction with p = 2 ≤ z!)
    have hn2_even : 2 ∣ n - 2 := by
      have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn_even
      omega
    have hn2_gt : 2 < n - 2 := by omega
    exact (isComposite_of_prime_dvd_lt Nat.prime_two hn2_even hn2_gt).2 (hp2 ▸ hspec.2.1)
  · have hp_mem : p ∈ oddPrimesUpTo z := mem_oddPrimesUpTo.mpr ⟨hspec.1, hp3, hle⟩
    exact (crt_lift_composite hcov hn_gt hmod p hp_mem).2 hspec.2.1

/-- **Proposition 3 (`prop:crt-lift`, bundled statement)**:
(1) `Z(y) ≤ z*(y)` with equality whenever some maximizing relaxed covering strictly covers up to `z*(y)` (the case of nonzero residues is the separate theorem `ZStrict_eq_zStar_of_nonzero_maximizer`);
(2) any covering reaching `z` lifts to a unique even `n ∈ (z + y, z + y + Q(y)]` with `n - p` composite for all odd primes `p ≤ z` and `z < leastGoldbachPrime n hgb` whenever `y ≥ 3` and `n` admits a Goldbach representation. -/
theorem proposition2_crt_lift (y z : ℕ) (a : ℕ → ℕ) :
    ZStrict y ≤ zStar y ∧
    (StrictCoversUpTo y a (zStar y) → ZStrict y = zStar y) ∧
    (∃! n : ℕ, z + y < n ∧ n ≤ z + y + primorial y ∧
      n ≡ 0 [MOD 2] ∧ ∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q]) ∧
    (RelaxedCoversUpTo y a z → ∀ n, z + y < n → n ≡ 0 [MOD 2] →
      (∀ q ∈ oddPrimesUpTo y, n ≡ a q [MOD q]) →
      (∀ p ∈ oddPrimesUpTo z, IsComposite (n - p)) ∧
      (3 ≤ y → ∀ hgb : HasGoldbachRep n, z < leastGoldbachPrime n hgb)) :=
  ⟨ZStrict_le_zStar y,
   fun hs => ZStrict_eq_zStar_of_strict_maximizer hs,
   crt_lift_exists_unique y z a,
   fun hcov _ hgt heven hmod =>
     ⟨crt_lift_composite hcov hgt hmod,
      fun hy hgb => crt_lift_leastGoldbachPrime_gt hy hcov hgt heven hmod hgb⟩⟩

/-! ## 2. Lemma 4 (`lem:bnb-soundness`): Partitioned Branch-and-Bound Soundness -/

/-- Search state `(L, A, B)` for `(y, T)` in Section 3:
- `L ⊆ 𝒫_T` is the set of currently uncovered odd-prime targets;
- `D ⊆ 𝒫_y` is the set of assigned moduli with assignment `A : ℕ → ℕ`;
- `B : ℕ → Finset ℕ` gives the forbidden residue classes for each free modulus `q ∈ 𝒫_y \ D`. -/
structure SearchState (y T : ℕ) where
  L : Finset ℕ
  D : Finset ℕ
  A : ℕ → ℕ
  B : ℕ → Finset ℕ
  hL : L ⊆ oddPrimesUpTo T
  hD : D ⊆ oddPrimesUpTo y

/-- Free moduli `F = 𝒫_y \ D` of a search state. -/
def SearchState.free {y T : ℕ} (s : SearchState y T) : Finset ℕ :=
  oddPrimesUpTo y \ s.D

/-- A residue vector `a : ℕ → ℕ` (evaluated modulo `q`) is compatible with search state `s` if:
- `a q % q = s.A q` for all `q ∈ s.D`, comparing against the raw stored residue (a state with
  some `s.A q ≥ q` therefore admits no compatible vector on that coordinate; the search stores
  canonical residues `s.A q < q`);
- `a q % q ∉ s.B q` for all `q ∈ s.free`;
- every `p ∈ s.L` is covered by some free modulus `q ∈ s.free` (`p % q = a q % q`). -/
def StateCompatible {y T : ℕ} (s : SearchState y T) (a : ℕ → ℕ) : Prop :=
  (∀ q ∈ s.D, a q % q = s.A q) ∧
  (∀ q ∈ s.free, a q % q ∉ s.B q) ∧
  (∀ p ∈ s.L, ∃ q ∈ s.free, p ≡ a q [MOD q])

/-- Root search state `(𝒫_T, ∅, 0, ∅)`. -/
def rootState (y T : ℕ) : SearchState y T where
  L := oddPrimesUpTo T
  D := ∅
  A := fun _ => 0
  B := fun _ => ∅
  hL := Subset.rfl
  hD := Finset.empty_subset _

theorem stateCompatible_root_iff {y T : ℕ} {a : ℕ → ℕ} :
    StateCompatible (rootState y T) a ↔ RelaxedCoversUpTo y a T := by
  simp only [StateCompatible, rootState, SearchState.free, Finset.sdiff_empty,
    Finset.notMem_empty, not_false_eq_true, IsEmpty.forall_iff, implies_true, true_and,
    RelaxedCoversUpTo, RelaxedCovers]

/-- Candidate free moduli whose residue `t % q` is not forbidden, sorted in increasing order
`q_{i_1} < q_{i_2} < ... < q_{i_r}`. -/
def candidateModuli {y T : ℕ} (s : SearchState y T) (t : ℕ) : List ℕ :=
  (s.free.filter (fun q => t % q ∉ s.B q)).sort (· ≤ ·)

theorem mem_candidateModuli {y T : ℕ} {s : SearchState y T} {t q : ℕ} :
    q ∈ candidateModuli s t ↔ q ∈ s.free ∧ t % q ∉ s.B q := by
  simp [candidateModuli]

theorem nodup_candidateModuli {y T : ℕ} (s : SearchState y T) (t : ℕ) :
    (candidateModuli s t).Nodup :=
  Finset.sort_nodup _ _

/-- The `j`-th child state `(L_j, A_j, B_j)` (for `j < (candidateModuli s t).length`):
assigns `q_j := (candidateModuli s t)[j]` to `t % q_j`, removes all `p ∈ L` with `p % q_j = t % q_j`,
and forbids `t % q_ℓ` for every earlier candidate modulus `ℓ < j`. -/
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

/-- **Lemma 4(1) (`lem:bnb-soundness`, Partition Branching)**:
for `t ∈ s.L` (in particular `t = min s.L`), the set of compatible vectors of `s` is the
**disjoint union** of the compatible sets of `partitionChild s t j` over `j : Fin r`. -/
theorem bnb_partition_branching {y T : ℕ} (s : SearchState y T) {t : ℕ} (ht : t ∈ s.L) :
    (∀ a : ℕ → ℕ, StateCompatible s a ↔ ∃ j, StateCompatible (partitionChild s t j) a) ∧
    (∀ j₁ j₂ : Fin (candidateModuli s t).length, j₁ ≠ j₂ →
      ∀ a : ℕ → ℕ, ¬ (StateCompatible (partitionChild s t j₁) a ∧
        StateCompatible (partitionChild s t j₂) a)) := by
  set cands := candidateModuli s t
  have hnodup : cands.Nodup := nodup_candidateModuli s t
  constructor
  · intro a
    constructor
    · rintro ⟨hD, hB, hL⟩
      -- Find some j with a q_j % q_j = t % q_j
      have hex : ∃ j : Fin cands.length, a cands[j] % cands[j] = t % cands[j] := by
        rcases hL t ht with ⟨q, hqfree, htq⟩
        have hqc : q ∈ cands := mem_candidateModuli.mpr ⟨hqfree, by
          have : t % q = a q % q := htq
          rw [this]; exact hB q hqfree⟩
        rcases List.getElem_of_mem hqc with ⟨idx, hidx, rfl⟩
        exact ⟨⟨idx, hidx⟩, htq.symm⟩
      -- Pick the LEAST such index j*
      classical
      let P : ℕ → Prop := fun idx => ∃ h : idx < cands.length, a cands[idx] % cands[idx] = t % cands[idx]
      have hP : ∃ idx, P idx := let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩
      let idxStar := Nat.find hP
      obtain ⟨hidxStar_lt, hidxStar_eq⟩ := Nat.find_spec hP
      let jStar : Fin cands.length := ⟨idxStar, hidxStar_lt⟩
      refine ⟨jStar, ?_, ?_, ?_⟩
      · -- D condition
        intro q hq
        simp only [partitionChild, Finset.mem_insert] at hq
        rcases hq with rfl | hqD
        · change a cands[jStar] % cands[jStar] =
            Function.update s.A cands[jStar] (t % cands[jStar]) cands[jStar]
          rw [Function.update_self]
          exact hidxStar_eq
        · have hne : q ≠ cands[jStar] := by
            intro heq; subst heq
            have hm : cands[jStar] ∈ cands := List.getElem_mem jStar.2
            exact (Finset.mem_sdiff.mp (mem_candidateModuli.mp hm).1).2 hqD
          change a q % q = Function.update s.A cands[jStar] (t % cands[jStar]) q
          rw [Function.update_of_ne hne]
          exact hD q hqD
      · -- B condition
        intro q hqfree'
        simp only [partitionChild, SearchState.free, Finset.mem_sdiff, Finset.mem_insert,
          not_or] at hqfree' ⊢
        have hqfree : q ∈ s.free := Finset.mem_sdiff.mpr ⟨hqfree'.1, hqfree'.2.2⟩
        split_ifs with htake
        · rw [Finset.mem_insert]; push Not
          refine ⟨?_, hB q hqfree⟩
          rw [List.mem_iff_getElem] at htake
          rcases htake with ⟨ℓ, hℓ_len, hℓ_eq⟩
          rw [List.length_take] at hℓ_len
          have hℓ_lt_j : ℓ < idxStar := lt_of_lt_of_le hℓ_len (Nat.min_le_left _ _)
          have hℓ_lt_c : ℓ < cands.length := lt_trans hℓ_lt_j hidxStar_lt
          rw [List.getElem_take] at hℓ_eq
          intro heq
          exact Nat.find_min hP hℓ_lt_j ⟨hℓ_lt_c, by rwa [hℓ_eq]⟩
        · exact hB q hqfree
      · -- L condition
        intro p hp
        simp only [partitionChild, Finset.mem_filter] at hp
        rcases hL p hp.1 with ⟨q, hqfree, hpq⟩
        have hqne : q ≠ cands[jStar] := by
          intro heq; subst heq
          have : p % cands[jStar] = t % cands[jStar] := hpq.trans hidxStar_eq
          exact hp.2 this
        refine ⟨q, ?_, hpq⟩
        simp only [partitionChild, SearchState.free, Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨(Finset.mem_sdiff.mp hqfree).1, hqne, (Finset.mem_sdiff.mp hqfree).2⟩
    · -- Converse: any compatible vector for child j is compatible with s
      rintro ⟨j, hD', hB', hL'⟩
      have hqj_mem : cands[j] ∈ cands := List.getElem_mem j.2
      have hqj_free : cands[j] ∈ s.free := (mem_candidateModuli.mp hqj_mem).1
      have hqj_notB : t % cands[j] ∉ s.B cands[j] := (mem_candidateModuli.mp hqj_mem).2
      have hqj_notD : cands[j] ∉ s.D := (Finset.mem_sdiff.mp hqj_free).2
      have ha_qj : a cands[j] % cands[j] = t % cands[j] := by
        have h2 := hD' cands[j] (Finset.mem_insert_self _ _)
        change a cands[j] % cands[j] = Function.update s.A cands[j] (t % cands[j]) cands[j] at h2
        rwa [Function.update_self] at h2
      refine ⟨?_, ?_, ?_⟩
      · intro q hqD
        have hne : q ≠ cands[j] := fun heq => hqj_notD (heq ▸ hqD)
        have h2 := hD' q (Finset.mem_insert_of_mem hqD)
        change a q % q = Function.update s.A cands[j] (t % cands[j]) q at h2
        rwa [Function.update_of_ne hne] at h2
      · intro q hqfree
        by_cases heq : q = cands[j]
        · subst heq; rwa [ha_qj]
        · have hqfree' : q ∈ (partitionChild s t j).free := by
            simp only [partitionChild, SearchState.free, Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨(Finset.mem_sdiff.mp hqfree).1, heq, (Finset.mem_sdiff.mp hqfree).2⟩
          have h := hB' q hqfree'
          simp only [partitionChild] at h
          split_ifs at h
          · exact fun hm => h (Finset.mem_insert_of_mem hm)
          · exact h
      · intro p hpL
        by_cases hmod : p % cands[j] = t % cands[j]
        · refine ⟨cands[j], hqj_free, ?_⟩
          change p % cands[j] = a cands[j] % cands[j]
          rw [hmod, ha_qj]
        · have hpL' : p ∈ (partitionChild s t j).L := Finset.mem_filter.mpr ⟨hpL, hmod⟩
          rcases hL' p hpL' with ⟨q, hqfree', hpq⟩
          refine ⟨q, ?_, hpq⟩
          simp only [partitionChild, SearchState.free, Finset.mem_sdiff, Finset.mem_insert,
            not_or] at hqfree'
          exact Finset.mem_sdiff.mpr ⟨hqfree'.1, hqfree'.2.2⟩
  · -- Pairwise disjointness across j₁ ≠ j₂
    intro j₁ j₂ hne a ⟨hc₁, hc₂⟩
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂ hc₁ hc₂
    · exact this j₂ j₁ hne.symm hc₂ hc₁ (by omega)
    have ha1 : a cands[j₁] % cands[j₁] = t % cands[j₁] := by
      have h2 := hc₁.1 cands[j₁] (Finset.mem_insert_self _ _)
      change a cands[j₁] % cands[j₁] = Function.update s.A cands[j₁] (t % cands[j₁]) cands[j₁] at h2
      rwa [Function.update_self] at h2
    have hq1_ne_q2 : cands[j₁] ≠ cands[j₂] := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    have hq1_free2 : cands[j₁] ∈ (partitionChild s t j₂).free := by
      have hm1 : cands[j₁] ∈ s.free := (mem_candidateModuli.mp (List.getElem_mem j₁.2)).1
      simp only [partitionChild, SearchState.free, Finset.mem_sdiff, Finset.mem_insert, not_or]
      exact ⟨(Finset.mem_sdiff.mp hm1).1, hq1_ne_q2, (Finset.mem_sdiff.mp hm1).2⟩
    have hq1_take : cands[j₁] ∈ cands.take j₂.1 := by
      rw [List.mem_iff_getElem]
      refine ⟨j₁.1, ?_, ?_⟩
      · rw [List.length_take]; exact Nat.lt_min.mpr ⟨hlt, j₁.2⟩
      · rw [List.getElem_take]; rfl
    have hban := hc₂.2.1 cands[j₁] hq1_free2
    change a cands[j₁] % cands[j₁] ∉
      (if cands[j₁] ∈ cands.take j₂.1 then insert (t % cands[j₁]) (s.B cands[j₁])
       else s.B cands[j₁]) at hban
    simp only [hq1_take, ↓reduceIte, Finset.mem_insert, not_or] at hban
    exact hban.1 ha1

/-- **Lemma 4(1), empty-candidates corollary**: if `t ∈ s.L` has no non-forbidden candidate
modulus (`(candidateModuli s t).length = 0`), then no vector is compatible with `s`. -/
theorem bnb_no_candidates_infeasible {y T : ℕ} (s : SearchState y T) {t : ℕ} (ht : t ∈ s.L)
    (hzero : (candidateModuli s t).length = 0) :
    ∀ a : ℕ → ℕ, ¬ StateCompatible s a := by
  intro a hcomp
  obtain ⟨j, _⟩ := ((bnb_partition_branching s ht).1 a).mp hcomp
  exact absurd j.2 (by omega)

/-- Maximum number of targets in `L` covered by a single non-forbidden class modulo `q`. -/
def bestGain (q : ℕ) (L : Finset ℕ) (B : Finset ℕ) : ℕ :=
  ((Finset.range q).filter (fun a => a ∉ B)).sup (fun a => (L.filter (fun p => p % q = a)).card)

/-- Capacity sum `∑_{q ∈ F} best(q; L, B)`. -/
def capacitySum {y T : ℕ} (s : SearchState y T) : ℕ :=
  ∑ q ∈ s.free, bestGain q s.L (s.B q)

/-- **Lemma 4(2) (`lem:bnb-soundness`, Admissible Capacity Pruning)**:
if `∑_{q ∈ F} best(q; L, B) < |L|`, then no vector is compatible with `s`. -/
theorem bnb_capacity_pruning {y T : ℕ} (s : SearchState y T)
    (hcap : capacitySum s < s.L.card) :
    ∀ a : ℕ → ℕ, ¬ StateCompatible s a := by
  intro a ⟨_, hB, hL⟩
  have hsub : s.L ⊆ s.free.biUnion (fun q => s.L.filter (fun p => p % q = a q % q)) := by
    intro p hp
    rcases hL p hp with ⟨q, hqfree, hpq⟩
    exact Finset.mem_biUnion.mpr ⟨q, hqfree, Finset.mem_filter.mpr ⟨hp, hpq⟩⟩
  have hcard1 : s.L.card ≤ ∑ q ∈ s.free, (s.L.filter (fun p => p % q = a q % q)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard2 : ∑ q ∈ s.free, (s.L.filter (fun p => p % q = a q % q)).card ≤ capacitySum s := by
    apply Finset.sum_le_sum
    intro q hqfree
    have hqpos : 0 < q := oddPrimesUpTo_pos (Finset.mem_sdiff.mp hqfree).1
    have hmem : a q % q ∈ (Finset.range q).filter (fun r => r ∉ s.B q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hqpos), hB q hqfree⟩
    exact Finset.le_sup (f := fun r => (s.L.filter (fun p => p % q = r)).card) hmem
  omega

/-- Valid finite refutation tree for the paper's partitioned branch-and-bound search on `(y, T)`. -/
inductive BnBRefutation (y T : ℕ) : SearchState y T → Prop where
  | capacityPrune (s : SearchState y T) (hcap : capacitySum s < s.L.card) :
      BnBRefutation y T s
  | branch (s : SearchState y T) (hL : s.L.Nonempty)
      (hchildren : ∀ j : Fin (candidateModuli s (s.L.min' hL)).length,
        BnBRefutation y T (partitionChild s (s.L.min' hL) j)) :
      BnBRefutation y T s

/-- **Lemma 4 (Global Soundness)**: if a finite B&B refutation tree refutes state `s`, then
no vector is compatible with `s`. -/
theorem bnb_refutation_sound {y T : ℕ} {s : SearchState y T} (h : BnBRefutation y T s) :
    ∀ a : ℕ → ℕ, ¬ StateCompatible s a := by
  induction h with
  | capacityPrune s hcap => exact bnb_capacity_pruning s hcap
  | branch s hL _ ih =>
    intro a hcomp
    have hmin_mem : s.L.min' hL ∈ s.L := Finset.min'_mem s.L hL
    obtain ⟨j, hj⟩ := ((bnb_partition_branching s hmin_mem).1 a).mp hcomp
    exact ih j a hj

/-- **Lemma 4 (Corollary for `z*(y)`)**: a finite B&B refutation tree at the root `(𝒫_T, ∅, ∅)`
proves `z*(y) < T`. -/
theorem bnb_root_refutation_implies_zStar_lt {y T : ℕ} (hT : Nat.Prime T) (h3 : 3 ≤ T)
    (h : BnBRefutation y T (rootState y T)) :
    zStar y < T := by
  apply zStar_lt_of_infeasible hT h3
  intro a hcov
  exact bnb_refutation_sound h a (stateCompatible_root_iff.mpr hcov)

/-! ## 3. Proposition 5 (`prop:h2-bound`): Conditional Paired-Jacobsthal Bound `z*(p_n) < h₂(n)` -/

/-- The 1-indexed `n`-th prime (`p_1 = 2, p_2 = 3, p_3 = 5, ...`), with `nthPrime 0 = 0`. -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth Nat.Prime (n - 1)

theorem nthPrime_one : nthPrime 1 = 2 := by
  simp [nthPrime, Nat.nth_prime_zero_eq_two]

theorem nthPrime_two : nthPrime 2 = 3 := by
  simp [nthPrime, Nat.nth_prime_one_eq_three]

theorem nthPrime_three : nthPrime 3 = 5 := by
  simp [nthPrime, Nat.nth_prime_two_eq_five]

theorem nthPrime_prime {n : ℕ} (hn : 1 ≤ n) : Nat.Prime (nthPrime n) := by
  have hne : n ≠ 0 := by omega
  simp only [nthPrime, hne, ↓reduceIte]
  exact Nat.prime_nth_prime (n - 1)

theorem nthPrime_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    nthPrime m < nthPrime n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  simp only [nthPrime, hm0, hn0, ↓reduceIte]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

theorem prime_le_nthPrime_of_lt_succ {n r : ℕ} (hn : 1 ≤ n) (hr : Nat.Prime r)
    (hlt : r < nthPrime (n + 1)) : r ≤ nthPrime n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n + 1 ≠ 0 := by omega
  simp only [nthPrime, hn0, hn1, ↓reduceIte, Nat.add_sub_cancel] at hlt ⊢
  have hcnt : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  have hlt_idx : Nat.count Nat.Prime r < n := by
    by_contra hge
    push Not at hge
    have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hge
    rw [hcnt] at hmono
    omega
  have hle_idx : Nat.count Nat.Prime r ≤ n - 1 := by omega
  have hmono : Nat.nth Nat.Prime (Nat.count Nat.Prime r) ≤ Nat.nth Nat.Prime (n - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle_idx
  rwa [hcnt] at hmono

/-- A positive window length `m` satisfies the paired-Jacobsthal coprimality property at `p_n#`
if for every integer pair `(a, b)` with `2 ∣ (b - a)`, some `i ∈ {1, ..., m}` makes both
`a + i` and `b + i` coprime to `Q(p_n)`. -/
def IsPairedCoprimeWindow (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ a b : ℤ, (2 : ℤ) ∣ (b - a) →
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧
      Int.gcd (a + i) (primorial (nthPrime n)) = 1 ∧
      Int.gcd (b + i) (primorial (nthPrime n)) = 1

/-- Unconditional existence of a paired coprime window (the proof uses the length `m = Q(p_n)`). -/
theorem exists_pairedCoprimeWindow (n : ℕ) : ∃ m, IsPairedCoprimeWindow n m := by
  let Q := primorial (nthPrime n)
  have hQpos : 0 < Q := primorial_pos _
  refine ⟨Q, hQpos, ?_⟩
  intro a b heven
  -- For each odd prime q ≤ p_n, q ≥ 3, so there exists c_q ∈ {0, 1, 2} avoiding -a and -b mod q
  let choose : ℕ → ℕ := fun q =>
    if (a + 0) % (q : ℤ) ≠ 0 ∧ (b + 0) % (q : ℤ) ≠ 0 then 0
    else if (a + 1) % (q : ℤ) ≠ 0 ∧ (b + 1) % (q : ℤ) ≠ 0 then 1
    else 2
  have hchoose_ok : ∀ q ∈ oddPrimesUpTo (nthPrime n),
      (a + (choose q : ℤ)) % (q : ℤ) ≠ 0 ∧ (b + (choose q : ℤ)) % (q : ℤ) ≠ 0 := by
    intro q hq
    rcases mem_oddPrimesUpTo.mp hq with ⟨_, hq3, _⟩
    have hqZ : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
    dsimp [choose]
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · -- Neither 0 nor 1 works; by pigeonhole among 3 residues {0,1,2} mod q (q ≥ 3), 2 must avoid both!
      push Not at h0 h1
      have hne_mod : ∀ x : ℤ, ∀ c₁ c₂ : ℤ, 0 ≤ c₁ → c₁ < c₂ → c₂ < (q : ℤ) →
          (x + c₁) % (q : ℤ) = 0 → (x + c₂) % (q : ℤ) ≠ 0 := by
        intro x c₁ c₂ hc1 hc12 hc2 h1z h2z
        have hd1 : (q : ℤ) ∣ x + c₁ := Int.dvd_of_emod_eq_zero h1z
        have hd2 : (q : ℤ) ∣ x + c₂ := Int.dvd_of_emod_eq_zero h2z
        have hdiff : (q : ℤ) ∣ c₂ - c₁ := by
          have := dvd_sub hd2 hd1
          rwa [show x + c₂ - (x + c₁) = c₂ - c₁ by ring] at this
        have hpos_d : 0 < c₂ - c₁ := by omega
        have hlt_d : c₂ - c₁ < (q : ℤ) := by omega
        have hle_d := Int.le_of_dvd hpos_d hdiff
        omega
      constructor
      · by_contra ha2
        by_cases ha0 : (a + 0) % (q : ℤ) = 0
        · exact hne_mod a 0 2 (by omega) (by omega) (by omega) ha0 ha2
        · have hb0 : (b + 0) % (q : ℤ) = 0 := h0 ha0
          by_cases ha1 : (a + 1) % (q : ℤ) = 0
          · exact hne_mod a 1 2 (by omega) (by omega) (by omega) ha1 ha2
          · have hb1 : (b + 1) % (q : ℤ) = 0 := h1 ha1
            exact hne_mod b 0 1 (by omega) (by omega) (by omega) hb0 hb1
      · by_contra hb2
        by_cases hb0 : (b + 0) % (q : ℤ) = 0
        · exact hne_mod b 0 2 (by omega) (by omega) (by omega) hb0 hb2
        · by_cases ha0 : (a + 0) % (q : ℤ) = 0
          · by_cases hb1 : (b + 1) % (q : ℤ) = 0
            · exact hne_mod b 1 2 (by omega) (by omega) (by omega) hb1 hb2
            · have ha1 : (a + 1) % (q : ℤ) = 0 := by
                by_contra hna1; exact hb1 (h1 hna1)
              exact hne_mod a 0 1 (by omega) (by omega) (by omega) ha0 ha1
          · exact hb0 (h0 ha0)
  -- Solve CRT modulo odd primes and modulo 2
  obtain ⟨r, _, hrmod⟩ := finset_crt (oddPrimesUpTo (nthPrime n))
    (fun q hq => oddPrimesUpTo_pos hq) (oddPrimesUpTo_pairwise_coprime _) choose
  let c2 : ℕ := if a % 2 = 0 then 1 else 0
  have hcop2 := two_coprime_prod_oddPrimesUpTo (nthPrime n)
  let k := Nat.chineseRemainder hcop2 c2 r
  let i0 := k.1 % Q
  let i := if i0 = 0 then Q else i0
  have hi_ge : 1 ≤ i := by
    dsimp [i, i0]; split_ifs <;> omega
  have hi_le : i ≤ Q := by
    have hlt : i0 < Q := Nat.mod_lt _ hQpos
    dsimp [i]; split_ifs <;> omega
  have hi_modQ : i ≡ k.1 [MOD Q] := by
    dsimp [i]
    split_ifs with h0
    · have h1 : Q ≡ 0 [MOD Q] := Nat.mod_self Q
      have h2 : 0 ≡ k.1 [MOD Q] := by
        change 0 % Q = k.1 % Q; rw [Nat.zero_mod]; exact h0.symm
      exact h1.trans h2
    · exact Nat.mod_modEq k.1 Q
  have hi_mod2 : i ≡ c2 [MOD 2] :=
    (hi_modQ.of_dvd (two_dvd_primorial _)).trans k.2.1
  have hi_mod_odd : ∀ q ∈ oddPrimesUpTo (nthPrime n), i ≡ choose q [MOD q] := by
    intro q hq
    have h1 : i ≡ k.1 [MOD ∏ q ∈ oddPrimesUpTo (nthPrime n), q] :=
      hi_modQ.of_dvd (dvd_mul_left _ 2)
    exact ((h1.trans k.2.2).of_dvd (Finset.dvd_prod_of_mem _ hq)).trans (hrmod q hq)
  -- Helper: Int.gcd x Q = 1 if no prime factor of Q divides x
  have cop_of_not_dvd : ∀ x : ℤ, ¬ ((2 : ℤ) ∣ x) →
      (∀ q ∈ oddPrimesUpTo (nthPrime n), ¬ ((q : ℤ) ∣ x)) → Int.gcd x Q = 1 := by
    intro x h2 hodd
    have hcop_nat : Nat.Coprime x.natAbs Q := by
      unfold Q primorial
      apply Nat.Coprime.mul_right
      · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
          h2 (Int.natCast_dvd.mpr hd))).symm
      · apply Nat.Coprime.prod_right
        intro q hq
        have hqp := (mem_oddPrimesUpTo.mp hq).1
        exact (hqp.coprime_iff_not_dvd.mpr (fun hd =>
          hodd q hq (Int.natCast_dvd.mpr hd))).symm
    exact hcop_nat
  have h2_ai : ¬ ((2 : ℤ) ∣ a + (i : ℤ)) := by
    intro hd
    have h1 : ((i : ℤ) % 2) = (c2 : ℤ) % 2 := by exact_mod_cast hi_mod2
    have h2 : (a + (i : ℤ)) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    dsimp [c2] at h1
    split_ifs at h1 with ha0 <;> omega
  have h2_bi : ¬ ((2 : ℤ) ∣ b + (i : ℤ)) := by
    intro hd
    have := dvd_sub hd heven
    rw [show b + (i : ℤ) - (b - a) = a + (i : ℤ) by ring] at this
    exact h2_ai this
  have hodd_ai : ∀ q ∈ oddPrimesUpTo (nthPrime n), ¬ ((q : ℤ) ∣ a + (i : ℤ)) := by
    intro q hq hd
    have h1 : ((i : ℤ) % (q : ℤ)) = (choose q : ℤ) % (q : ℤ) := by
      exact_mod_cast hi_mod_odd q hq
    have h2 : (a + (i : ℤ)) % (q : ℤ) = (a + (choose q : ℤ)) % (q : ℤ) := by
      rw [Int.add_emod, h1, ← Int.add_emod]
    exact (hchoose_ok q hq).1 (h2 ▸ Int.emod_eq_zero_of_dvd hd)
  have hodd_bi : ∀ q ∈ oddPrimesUpTo (nthPrime n), ¬ ((q : ℤ) ∣ b + (i : ℤ)) := by
    intro q hq hd
    have h1 : ((i : ℤ) % (q : ℤ)) = (choose q : ℤ) % (q : ℤ) := by
      exact_mod_cast hi_mod_odd q hq
    have h2 : (b + (i : ℤ)) % (q : ℤ) = (b + (choose q : ℤ)) % (q : ℤ) := by
      rw [Int.add_emod, h1, ← Int.add_emod]
    exact (hchoose_ok q hq).2 (h2 ▸ Int.emod_eq_zero_of_dvd hd)
  exact ⟨i, hi_ge, hi_le, cop_of_not_dvd _ h2_ai hodd_ai, cop_of_not_dvd _ h2_bi hodd_bi⟩

open Classical in
/-- Ziller and Morack's paired Jacobsthal function `h₂(n)` (OEIS A288815). -/
noncomputable def pairedJacobsthal (n : ℕ) : ℕ :=
  Nat.find (exists_pairedCoprimeWindow n)

open Classical in
theorem pairedJacobsthal_spec (n : ℕ) : IsPairedCoprimeWindow n (pairedJacobsthal n) :=
  Nat.find_spec (exists_pairedCoprimeWindow n)

/-- **Proposition 5 (`prop:h2-bound`)**:
Let `n ≥ 3` (so `p_n ≥ 5`). If `h₂(n)` is even and `h₂(n) + 1 < p_{n+1}^2`, then
`z*(p_n) < h₂(n)`. -/
theorem paired_jacobsthal_upper_bound {n : ℕ} (hn : 3 ≤ n)
    (heven : Even (pairedJacobsthal n))
    (hlt : pairedJacobsthal n + 1 < (nthPrime (n + 1)) ^ 2) :
    zStar (nthPrime n) < pairedJacobsthal n := by
  by_contra hge
  push Not at hge
  have hspec := pairedJacobsthal_spec n
  have hh2_pos : 1 ≤ pairedJacobsthal n := hspec.1
  rcases zStar_eq_zero_or_odd_prime (nthPrime n) with h0 | ⟨hz_prime, hz_ge3⟩
  · omega
  -- Since h₂(n) is even and z*(p_n) is an odd prime, z*(p_n) ≥ h₂(n) + 1
  have hz_ge : pairedJacobsthal n + 1 ≤ zStar (nthPrime n) := by
    rcases heven with ⟨k, hk⟩
    have hne : zStar (nthPrime n) ≠ pairedJacobsthal n := by
      intro heq
      rw [heq, hk] at hz_prime
      have h2dvd : 2 ∣ k + k := ⟨k, by ring⟩
      rcases hz_prime.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
      · omega
      · omega
    omega
  -- Take a maximizing relaxed covering a for p_n and CRT-lift it to an even N
  obtain ⟨v, _, hv⟩ := exists_zStar_maximizer (nthPrime n)
  let a := extendVec (nthPrime n) v
  have hcov : RelaxedCoversUpTo (nthPrime n) a (zStar (nthPrime n)) := by
    rw [← hv]; exact relaxedReach_covers (nthPrime n) a
  obtain ⟨N, ⟨_, _, hN_even, hN_odd⟩, _⟩ := crt_lift_exists_unique (nthPrime n) 0 a
  -- Apply h₂(n) to (a₀, b₀) = (1, 1 - N)
  have hdiff_even : (2 : ℤ) ∣ ((1 : ℤ) - (N : ℤ)) - (1 : ℤ) := by
    have h2N : 2 ∣ N := Nat.dvd_of_mod_eq_zero hN_even
    rcases h2N with ⟨m, rfl⟩
    refine ⟨-(m : ℤ), ?_⟩
    push_cast; ring
  obtain ⟨i, hi1, him, hgcd1, hgcd2⟩ := hspec.2 1 (1 - (N : ℤ)) hdiff_even
  set x : ℕ := 1 + i
  have hx2 : 2 ≤ x := by omega
  have hx_le : x ≤ pairedJacobsthal n + 1 := by omega
  have hgcd1' : Int.gcd (x : ℤ) (primorial (nthPrime n)) = 1 := by
    have : (1 : ℤ) + (i : ℤ) = (x : ℤ) := by simp [x]
    rwa [← this]
  have hgcd2' : Int.gcd ((x : ℤ) - (N : ℤ)) (primorial (nthPrime n)) = 1 := by
    have : (1 : ℤ) - (N : ℤ) + (i : ℤ) = (x : ℤ) - (N : ℤ) := by simp [x]; ring
    rwa [← this]
  -- Helper: any prime factor r of Q dividing m contradicts Int.gcd m Q = 1
  have not_common_prime : ∀ (r : ℕ) (m : ℤ), Nat.Prime r →
      (r : ℤ) ∣ m → r ∣ primorial (nthPrime n) → Int.gcd m (primorial (nthPrime n)) ≠ 1 := by
    intro r m hr hdm hdQ h1
    have hd1 : r ∣ m.natAbs := Int.natCast_dvd.mp hdm
    have hd_gcd : r ∣ Nat.gcd m.natAbs (primorial (nthPrime n)) := Nat.dvd_gcd hd1 hdQ
    change Nat.gcd m.natAbs (primorial (nthPrime n)) = 1 at h1
    rw [h1] at hd_gcd
    exact hr.not_dvd_one hd_gcd
  -- Case 1: x is even
  by_cases hx_even : 2 ∣ x
  · exact not_common_prime 2 (x : ℤ) Nat.prime_two (Int.natCast_dvd_natCast.mpr hx_even)
      (two_dvd_primorial _) hgcd1'
  · -- Case 2: x is odd
    by_cases hx_prime : Nat.Prime x
    · have hx3 : 3 ≤ x := by
        rcases eq_or_lt_of_le hx_prime.two_le with h2 | hgt
        · exact absurd (h2 ▸ dvd_refl 2) hx_even
        · exact hgt
      by_cases hx_le_pn : x ≤ nthPrime n
      · -- Subcase 2a: x is an odd prime ≤ p_n
        have hx_mem : x ∈ oddPrimesUpTo (nthPrime n) :=
          mem_oddPrimesUpTo.mpr ⟨hx_prime, hx3, hx_le_pn⟩
        exact not_common_prime x (x : ℤ) hx_prime (dvd_refl _)
          (dvd_primorial_of_mem hx_mem) hgcd1'
      · -- Subcase 2b: p_n < x ≤ h₂(n) + 1 ≤ z*(p_n)
        have hx_mem_z : x ∈ oddPrimesUpTo (zStar (nthPrime n)) :=
          mem_oddPrimesUpTo.mpr ⟨hx_prime, hx3, le_trans hx_le hz_ge⟩
        rcases hcov x hx_mem_z with ⟨q, hq, hxq⟩
        have hqp := (mem_oddPrimesUpTo.mp hq).1
        have hmod_xN : x ≡ N [MOD q] := hxq.trans (hN_odd q hq).symm
        have hzdvd : (q : ℤ) ∣ (x : ℤ) - (N : ℤ) := by
          have : ((x : ℤ) ≡ (N : ℤ) [ZMOD (q : ℤ)]) := by exact_mod_cast hmod_xN
          exact (Int.modEq_iff_dvd.mp this.symm)
        exact not_common_prime q ((x : ℤ) - (N : ℤ)) hqp hzdvd
          (dvd_primorial_of_mem hq) hgcd2'
    · -- Case 3: x is odd and composite; its least prime factor r satisfies r^2 ≤ x < p_{n+1}^2
      let r := x.minFac
      have hr_prime : Nat.Prime r := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ x := Nat.minFac_dvd x
      have hr_sq : r * r ≤ x := by
        have h := Nat.minFac_sq_le_self (by omega) hx_prime
        simpa [sq] using h
      have hr_lt : r < nthPrime (n + 1) := by
        nlinarith [hlt, hx_le]
      have hr_le : r ≤ nthPrime n := prime_le_nthPrime_of_lt_succ (by omega) hr_prime hr_lt
      have hr_dvd_Q : r ∣ primorial (nthPrime n) := by
        rcases eq_or_lt_of_le hr_prime.two_le with h2 | h3
        · exact h2 ▸ two_dvd_primorial _
        · exact dvd_primorial_of_mem (mem_oddPrimesUpTo.mpr ⟨hr_prime, h3, hr_le⟩)
      exact not_common_prime r (x : ℤ) hr_prime (Int.natCast_dvd_natCast.mpr hr_dvd)
        hr_dvd_Q hgcd1'

end GoldbachResidueCoverings
