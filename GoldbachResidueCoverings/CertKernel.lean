module

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Pure-Kernel Refutation & Witness Certificate Engine (`Init`-Only, Zero Mathlib)

Provides a minimal, zero-Mathlib (`Init`-only) pure-kernel verifier for:
1. **Infeasibility certificates (`RefuteCert`)**: three constructors (`leaf`, `wleaf`, `split`)
   combining modulus residue-class splitting with nonnegative integer Farkas (LP dual) weighted
   capacity pruning, supporting both relaxed (`strict = false`) and strict (`strict = true`)
   odd-prime residue coverings.
2. **Explicit covering witness verification (`checkWitness`)**, with `strict = true` for strict
   coverings. The odd-prime target lists these checkers are run against in the shipped proofs
   come from the bounded trial-division bridge `oddPrimesFastList` in `ExactValues` (exact for
   `N ≤ 840`), not from this module.

Every certificate in `CertSmall`, `Cert41`, `Cert43`, `Cert47`, and `Cert53` is discharged by
kernel reduction (`rfl` for `y ≤ 29` and strict `Z(7) ≤ 11`; `decide +kernel` for `y = 37` and
`y = 41, 43, 47, 53`), with zero `native_decide` and zero Mathlib load.
-/

@[expose] public section

namespace GoldbachResidueCoverings.Cert

/-! ## 1. Fast Kernel Arithmetic & List Helpers -/

/-- Whether residue class `r` modulo `q` covers target `p` under relaxed (`strict = false`)
or strict (`strict = true`, requiring `q ≠ p`) rules. -/
@[inline] def covers (strict : Bool) (q r p : Nat) : Bool :=
  (if strict then !Nat.beq q p else true) && Nat.beq (p % q) r

theorem covers_eq_true (strict : Bool) (q r p : Nat) :
    covers strict q r p = true ↔ (strict = true → q ≠ p) ∧ p % q = r := by
  unfold covers
  cases strict
  · simp [Nat.beq_eq]
  · simp [Nat.beq_eq, Bool.eq_false_iff]

/-- Membership test for `Nat` lists using kernel `Nat.beq`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

theorem memNat_eq_true {x : Nat} : ∀ {l : List Nat}, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | y :: ys => by
    simp only [memNat, Bool.or_eq_true, Nat.beq_eq, memNat_eq_true, List.mem_cons]

theorem memNat_eq_false {x : Nat} {l : List Nat} : memNat x l = false ↔ x ∉ l := by
  rw [Bool.eq_false_iff, ne_eq, memNat_eq_true]

/-- Check whether every pair `(p, _)` in `W` has `p ∈ live`. -/
def allInLive (live : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (p, _) :: rest => memNat p live && allInLive live rest

theorem allInLive_sound {live : List Nat} :
    ∀ {W : List (Nat × Nat)}, allInLive live W = true → ∀ p w, (p, w) ∈ W → p ∈ live
  | [], _, _, _, h => nomatch h
  | (p0, w0) :: rest, h, p, w, hmem => by
    simp only [allInLive, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      exact memNat_eq_true.mp h.1
    · exact allInLive_sound h.2 p w hrest

/-- Total weight of a weighted target list. -/
def sumWeights : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + sumWeights rest

/-- Precompute `(p % q, w)` for those `(p, w) ∈ W` eligible to be covered by `q`. -/
def projMod (strict : Bool) (q : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (p, w) :: rest =>
    if strict && Nat.beq q p then projMod strict q rest
    else (p % q, w) :: projMod strict q rest

/-- Sum of weights of entries in a projected list matching residue `r`. -/
def hitWeightProj (r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (r', w) :: rest => (if Nat.beq r' r then w else 0) + hitWeightProj r rest

/-- Sum of weights of entries `(p, w) ∈ W` covered by `(q, r)`. -/
def hitWeight (strict : Bool) (q r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p, w) :: rest => (if covers strict q r p then w else 0) + hitWeight strict q r rest

theorem hitWeightProj_eq_hitWeight (strict : Bool) (q r : Nat) :
    ∀ W : List (Nat × Nat), hitWeightProj r (projMod strict q W) = hitWeight strict q r W
  | [] => rfl
  | (p, w) :: rest => by
    unfold projMod hitWeight
    cases strict
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hitWeightProj, covers,
        Bool.true_and, hitWeightProj_eq_hitWeight]
    · by_cases hqp : Nat.beq q p = true
      · simp only [Bool.true_and, hqp, ↓reduceIte, covers, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, Nat.zero_add, hitWeightProj_eq_hitWeight]
      · have hqp' : Nat.beq q p = false := Bool.eq_false_iff.mpr hqp
        simp only [Bool.true_and, hqp', Bool.false_eq_true, ↓reduceIte, hitWeightProj, covers,
          Bool.not_false, hitWeightProj_eq_hitWeight]

/-- Maximum weighted hit count over all non-banned residues appearing in `proj`. -/
def maxHitProjAux (banned : List Nat) (proj : List (Nat × Nat)) : List (Nat × Nat) → Nat
  | [] => 0
  | (r, _) :: rest =>
    let v := if memNat r banned then 0 else hitWeightProj r proj
    Nat.max v (maxHitProjAux banned proj rest)

def maxHitW (strict : Bool) (q : Nat) (banned : List Nat) (W : List (Nat × Nat)) : Nat :=
  let proj := projMod strict q W
  maxHitProjAux banned proj proj

/-- Sum of maximum weighted capacities over all free moduli `(q, banned)`. -/
def sumMaxHitW (strict : Bool) (W : List (Nat × Nat)) : List (Nat × List Nat) → Nat
  | [] => 0
  | (q, banned) :: rest => maxHitW strict q banned W + sumMaxHitW strict W rest

/-! ## 2. Uniform Weight Projection (for Unweighted `leaf`) -/

def projModUnif (strict : Bool) (q : Nat) : List Nat → List Nat
  | [] => []
  | p :: rest =>
    if strict && Nat.beq q p then projModUnif strict q rest
    else (p % q) :: projModUnif strict q rest

def hitCountProj (r : Nat) : List Nat → Nat
  | [] => 0
  | r' :: rest => (if Nat.beq r' r then 1 else 0) + hitCountProj r rest

def maxHitUnifAux (banned : List Nat) (proj : List Nat) : List Nat → Nat
  | [] => 0
  | r :: rest =>
    let v := if memNat r banned then 0 else hitCountProj r proj
    Nat.max v (maxHitUnifAux banned proj rest)

def maxHitUnif (strict : Bool) (q : Nat) (banned : List Nat) (live : List Nat) : Nat :=
  let proj := projModUnif strict q live
  maxHitUnifAux banned proj proj

def sumMaxHitUnif (strict : Bool) (live : List Nat) : List (Nat × List Nat) → Nat
  | [] => 0
  | (q, banned) :: rest => maxHitUnif strict q banned live + sumMaxHitUnif strict live rest

theorem projMod_map_one (strict : Bool) (q : Nat) :
    ∀ live : List Nat,
      projMod strict q (live.map (fun p => (p, 1))) = (projModUnif strict q live).map (fun r => (r, 1))
  | [] => rfl
  | p :: rest => by
    unfold projMod projModUnif
    by_cases h : (strict && Nat.beq q p) = true
    · simp only [List.map_cons, h, ↓reduceIte, projMod_map_one]
    · have h' : (strict && Nat.beq q p) = false := Bool.eq_false_iff.mpr h
      simp only [List.map_cons, h', Bool.false_eq_true, ↓reduceIte, projMod_map_one]

theorem hitWeightProj_map_one (r : Nat) :
    ∀ proj : List Nat, hitWeightProj r (proj.map (fun x => (x, 1))) = hitCountProj r proj
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, hitWeightProj, hitCountProj, hitWeightProj_map_one]

theorem maxHitProjAux_map_one (banned : List Nat) (proj : List Nat) :
    ∀ xs : List Nat,
      maxHitProjAux banned (proj.map (fun x => (x, 1))) (xs.map (fun x => (x, 1))) =
        maxHitUnifAux banned proj xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, maxHitProjAux, maxHitUnifAux, hitWeightProj_map_one,
      maxHitProjAux_map_one]

theorem maxHitUnif_eq_maxHitW (strict : Bool) (q : Nat) (banned : List Nat) (live : List Nat) :
    maxHitUnif strict q banned live = maxHitW strict q banned (live.map (fun p => (p, 1))) := by
  unfold maxHitUnif maxHitW
  rw [projMod_map_one, maxHitProjAux_map_one]

theorem sumMaxHitUnif_eq_sumMaxHitW (strict : Bool) (live : List Nat) :
    ∀ free : List (Nat × List Nat),
      sumMaxHitUnif strict live free = sumMaxHitW strict (live.map (fun p => (p, 1))) free
  | [] => rfl
  | (q, banned) :: rest => by
    simp only [sumMaxHitUnif, sumMaxHitW, maxHitUnif_eq_maxHitW, sumMaxHitUnif_eq_sumMaxHitW]

theorem sumWeights_map_one : ∀ live : List Nat, sumWeights (live.map (fun p => (p, 1))) = live.length
  | [] => rfl
  | _ :: xs => by
    simp only [List.map_cons, sumWeights, List.length_cons, sumWeights_map_one]
    omega

/-! ## 3. Refutation Certificate Inductive Type & Pure-Kernel Verifier -/

/-- Three-constructor pure-kernel refutation certificate:
- `leaf`: uniform capacity bound `sumMaxHitUnif < live.length`;
- `wleaf W`: sparse Farkas (LP dual) weighted capacity bound `sumMaxHitW W < sumWeights W`
  with all `(p, w) ∈ W` satisfying `p ∈ live`;
- `split q cases rest`: partition on `a q % q` into explicit residue cases `(r, sub)`
  (removing `q` and filtering out primes covered by `(q, r)`) and the complement `rest`
  (banning all residues in `cases` from `q`). -/
inductive RefuteCert where
  | leaf
  | wleaf (weights : List (Nat × Nat))
  | split (q : Nat) (cases : List (Nat × RefuteCert)) (rest : RefuteCert)

/-- Remove all entries for modulus `q` from `free`. -/
def eraseMod (q : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (q', B) :: rest => if Nat.beq q q' then eraseMod q rest else (q', B) :: eraseMod q rest

/-- Append `added` to the banned residue list of modulus `q` in `free`. -/
def banMod (q : Nat) (added : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (q', B) :: rest =>
    (q', if Nat.beq q q' then added ++ B else B) :: banMod q added rest

/-- Extract the list of residue keys from `cases`. -/
def caseKeys : List (Nat × RefuteCert) → List Nat
  | [] => []
  | (r, _) :: rest => r :: caseKeys rest

/-- Pure-kernel verifier for `RefuteCert`. -/
def checkRefute (strict : Bool) (live : List Nat) (free : List (Nat × List Nat)) :
    RefuteCert → Bool
  | .leaf => Nat.blt (sumMaxHitUnif strict live free) live.length
  | .wleaf W => allInLive live W && Nat.blt (sumMaxHitW strict W free) (sumWeights W)
  | .split q cases rest =>
    let freeNoQ := eraseMod q free
    let freeBan := banMod q (caseKeys cases) free
    checkCases strict q live freeNoQ cases && checkRefute strict live freeBan rest
where
  checkCases (strict : Bool) (q : Nat) (live : List Nat) (freeNoQ : List (Nat × List Nat)) :
      List (Nat × RefuteCert) → Bool
    | [] => true
    | (r, sub) :: cs =>
      checkRefute strict (live.filter (fun p => !covers strict q r p)) freeNoQ sub &&
      checkCases strict q live freeNoQ cs

/-! ## 4. Complete Soundness Proof of `checkRefute` -/

/-- Compatibility of a full residue function `a : Nat → Nat` with search state `(live, free)`. -/
def Compatible (strict : Bool) (live : List Nat) (free : List (Nat × List Nat)) (a : Nat → Nat) :
    Prop :=
  (∀ q B, (q, B) ∈ free → a q % q ∉ B) ∧
  (∀ p, p ∈ live → ∃ q B, (q, B) ∈ free ∧ covers strict q (a q % q) p = true)

private theorem hitWeightProj_le_maxHitProjAux {banned : List Nat} {proj : List (Nat × Nat)}
    {r : Nat} (hr : r ∉ banned) :
    ∀ {xs : List (Nat × Nat)}, (∃ w, (r, w) ∈ xs) →
      hitWeightProj r proj ≤ maxHitProjAux banned proj xs
  | [], ⟨_, h⟩ => nomatch h
  | (r0, w0) :: rest, ⟨w, hmem⟩ => by
    unfold maxHitProjAux
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      have hnb : memNat r banned = false := memNat_eq_false.mpr hr
      rw [hnb]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (hitWeightProj_le_maxHitProjAux hr ⟨w, hrest⟩) (Nat.le_max_right _ _)

private theorem hitWeightProj_eq_zero_of_not_mem (r : Nat) :
    ∀ {proj : List (Nat × Nat)}, (∀ w, (r, w) ∉ proj) → hitWeightProj r proj = 0
  | [], _ => rfl
  | (r0, w0) :: rest, h => by
    unfold hitWeightProj
    have hne : r0 ≠ r := fun heq => by
      subst heq
      exact h w0 List.mem_cons_self
    have hbeq : Nat.beq r0 r = false := Bool.eq_false_iff.mpr (fun hb => hne (Nat.beq_eq.mp hb))
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact hitWeightProj_eq_zero_of_not_mem r (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem hitWeight_le_maxHitW (strict : Bool) (q : Nat) (banned : List Nat)
    (W : List (Nat × Nat)) {r : Nat} (hr : r ∉ banned) :
    hitWeight strict q r W ≤ maxHitW strict q banned W := by
  unfold maxHitW
  rw [← hitWeightProj_eq_hitWeight]
  generalize hproj : projMod strict q W = proj
  by_cases hex : ∃ w, (r, w) ∈ proj
  · exact hitWeightProj_le_maxHitProjAux hr hex
  · have hzero : hitWeightProj r proj = 0 :=
      hitWeightProj_eq_zero_of_not_mem r (fun w hw => hex ⟨w, hw⟩)
    rw [hzero]
    exact Nat.zero_le _

/-- Sum of `hitWeight` across all moduli in `free` using residues `a q % q`. -/
def sumActualHitW (strict : Bool) (a : Nat → Nat) (W : List (Nat × Nat)) :
    List (Nat × List Nat) → Nat
  | [] => 0
  | (q, _) :: rest => hitWeight strict q (a q % q) W + sumActualHitW strict a W rest

private theorem sumActualHitW_le_sumMaxHitW (strict : Bool) (a : Nat → Nat) (W : List (Nat × Nat)) :
    ∀ {free : List (Nat × List Nat)},
      (∀ q B, (q, B) ∈ free → a q % q ∉ B) →
      sumActualHitW strict a W free ≤ sumMaxHitW strict W free
  | [], _ => Nat.le_refl 0
  | (q, B) :: rest, hban => by
    unfold sumActualHitW sumMaxHitW
    have h1 := hitWeight_le_maxHitW strict q B W (hban q B List.mem_cons_self)
    have h2 := sumActualHitW_le_sumMaxHitW strict a W (fun q' B' hm =>
      hban q' B' (List.mem_cons_of_mem _ hm))
    exact Nat.add_le_add h1 h2

private theorem sumActualHitW_cons_mono (strict : Bool) (a : Nat → Nat)
    (p w : Nat) (rest : List (Nat × Nat)) :
    ∀ frest : List (Nat × List Nat),
      sumActualHitW strict a rest frest ≤ sumActualHitW strict a ((p, w) :: rest) frest
  | [] => Nat.le_refl 0
  | (q, _) :: tl => by
    have ih := sumActualHitW_cons_mono strict a p w rest tl
    show hitWeight strict q (a q % q) rest + sumActualHitW strict a rest tl ≤
      ((if covers strict q (a q % q) p then w else 0) + hitWeight strict q (a q % q) rest) +
        sumActualHitW strict a ((p, w) :: rest) tl
    omega

private theorem sumActualHitW_cons_ge (strict : Bool) (a : Nat → Nat)
    (p w : Nat) (rest : List (Nat × Nat)) :
    ∀ {free : List (Nat × List Nat)},
      (∃ q B, (q, B) ∈ free ∧ covers strict q (a q % q) p = true) →
      w + sumActualHitW strict a rest free ≤ sumActualHitW strict a ((p, w) :: rest) free
  | [], ⟨_, _, h, _⟩ => nomatch h
  | (q, B) :: frest, ⟨q0, B0, hmem, hcov⟩ => by
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      have hge := sumActualHitW_cons_mono strict a p w rest frest
      show w + (hitWeight strict q (a q % q) rest + sumActualHitW strict a rest frest) ≤
        ((if covers strict q (a q % q) p then w else 0) + hitWeight strict q (a q % q) rest) +
          sumActualHitW strict a ((p, w) :: rest) frest
      rw [hcov]
      simp only [↓reduceIte]
      omega
    · have ih := sumActualHitW_cons_ge strict a p w rest ⟨q0, B0, htail, hcov⟩
      show w + (hitWeight strict q (a q % q) rest + sumActualHitW strict a rest frest) ≤
        ((if covers strict q (a q % q) p then w else 0) + hitWeight strict q (a q % q) rest) +
          sumActualHitW strict a ((p, w) :: rest) frest
      omega

private theorem sumWeights_le_sumActualHitW (strict : Bool) (a : Nat → Nat)
    (free : List (Nat × List Nat)) :
    ∀ {W : List (Nat × Nat)},
      (∀ p w, (p, w) ∈ W → ∃ q B, (q, B) ∈ free ∧ covers strict q (a q % q) p = true) →
      sumWeights W ≤ sumActualHitW strict a W free
  | [], _ => Nat.zero_le _
  | (p, w) :: rest, hcov => by
    unfold sumWeights
    have hhead := hcov p w List.mem_cons_self
    have htail := sumWeights_le_sumActualHitW strict a free (fun p' w' hm =>
      hcov p' w' (List.mem_cons_of_mem _ hm))
    have hstep := sumActualHitW_cons_ge strict a p w rest hhead
    omega

private theorem mem_eraseMod {q q' : Nat} {B : List Nat} :
    ∀ {free : List (Nat × List Nat)},
      (q', B) ∈ eraseMod q free ↔ (q', B) ∈ free ∧ q' ≠ q
  | [] => by simp [eraseMod]
  | (q0, B0) :: rest => by
    unfold eraseMod
    by_cases hqq0 : Nat.beq q q0 = true
    · rw [hqq0]; simp only [↓reduceIte, mem_eraseMod, List.mem_cons]
      have heq : q = q0 := Nat.beq_eq.mp hqq0
      subst heq
      constructor
      · rintro ⟨hm, hne⟩; exact ⟨Or.inr hm, hne⟩
      · rintro ⟨he | hm, hne⟩
        · cases he; exact absurd rfl hne
        · exact ⟨hm, hne⟩
    · have hqq0' : Nat.beq q q0 = false := Bool.eq_false_iff.mpr hqq0
      have hne0 : q ≠ q0 := fun heq => hqq0 (Nat.beq_eq.mpr heq)
      rw [hqq0']; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_eraseMod]
      constructor
      · rintro (he | ⟨hm, hne⟩)
        · cases he; exact ⟨Or.inl rfl, hne0.symm⟩
        · exact ⟨Or.inr hm, hne⟩
      · rintro ⟨he | hm, hne⟩
        · exact Or.inl he
        · exact Or.inr ⟨hm, hne⟩

private theorem mem_banMod_iff {q : Nat} {added : List Nat} {q' : Nat} {B' : List Nat} :
    ∀ {free : List (Nat × List Nat)},
      (q', B') ∈ banMod q added free ↔
      ∃ B, (q', B) ∈ free ∧ B' = (if q = q' then added ++ B else B)
  | [] => by simp [banMod]
  | (q0, B0) :: rest => by
    unfold banMod
    simp only [List.mem_cons, mem_banMod_iff]
    constructor
    · rintro (he | ⟨B, hm, rfl⟩)
      · cases he
        refine ⟨B0, Or.inl rfl, ?_⟩
        by_cases h : q = q'
        · subst h; simp
        · have hb : Nat.beq q q' = false := Bool.eq_false_iff.mpr (fun e => h (Nat.beq_eq.mp e))
          simp only [h, ↓reduceIte, hb, Bool.false_eq_true]
      · exact ⟨B, Or.inr hm, rfl⟩
    · rintro ⟨B, he | hm, rfl⟩
      · cases he
        left
        by_cases h : q = q'
        · subst h; simp
        · have hb : Nat.beq q q' = false := Bool.eq_false_iff.mpr (fun e => h (Nat.beq_eq.mp e))
          simp [h, hb]
      · exact Or.inr ⟨B, hm, rfl⟩

private theorem lookup_cases {r : Nat} :
    ∀ {cases : List (Nat × RefuteCert)},
      r ∈ caseKeys cases → ∃ sub, (r, sub) ∈ cases
  | [], h => nomatch h
  | (r0, c0) :: rest, h => by
    unfold caseKeys at h
    rcases List.mem_cons.mp h with rfl | htail
    · exact ⟨c0, List.mem_cons_self⟩
    · rcases lookup_cases htail with ⟨sub, hm⟩
      exact ⟨sub, List.mem_cons_of_mem _ hm⟩

private theorem checkCases_mem {strict : Bool} {q : Nat} {live : List Nat}
    {freeNoQ : List (Nat × List Nat)} {r : Nat} {sub : RefuteCert} :
    ∀ {cases : List (Nat × RefuteCert)},
      checkRefute.checkCases strict q live freeNoQ cases = true →
      (r, sub) ∈ cases →
      checkRefute strict (live.filter (fun p => !covers strict q r p)) freeNoQ sub = true
  | [], _, h => nomatch h
  | (r0, c0) :: rest, hchk, hmem => by
    unfold checkRefute.checkCases at hchk
    rw [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; exact hchk.1
    · exact checkCases_mem hchk.2 htail

private theorem sizeOf_lt_of_mem_cases {r : Nat} {sub : RefuteCert} :
    ∀ {cases : List (Nat × RefuteCert)}, (r, sub) ∈ cases → sizeOf sub < sizeOf cases
  | [], h => nomatch h
  | (r0, c0) :: rest, h => by
    rcases List.mem_cons.mp h with heq | htail
    · cases heq; simp; omega
    · have ih := sizeOf_lt_of_mem_cases htail
      simp; omega

/-- **Main Pure-Kernel Soundness Theorem**: if `checkRefute strict live free cert = true`, then
no residue vector `a : Nat → Nat` is compatible with `(live, free)`. -/
theorem checkRefute_sound {strict : Bool} :
    ∀ {cert : RefuteCert} {live : List Nat} {free : List (Nat × List Nat)} {a : Nat → Nat},
      checkRefute strict live free cert = true →
      ¬ Compatible strict live free a
  | .leaf, live, free, a, hchk, ⟨hban, hcov⟩ => by
    unfold checkRefute at hchk
    rw [Nat.blt_eq, sumMaxHitUnif_eq_sumMaxHitW, ← sumWeights_map_one] at hchk
    have h1 : sumWeights (live.map (fun p => (p, 1))) ≤
        sumActualHitW strict a (live.map (fun p => (p, 1))) free := by
      apply sumWeights_le_sumActualHitW
      intro p w hm
      rcases List.mem_map.mp hm with ⟨p0, hp0, heq⟩
      cases heq
      exact hcov p hp0
    have h2 : sumActualHitW strict a (live.map (fun p => (p, 1))) free ≤
        sumMaxHitW strict (live.map (fun p => (p, 1))) free :=
      sumActualHitW_le_sumMaxHitW strict a _ hban
    omega
  | .wleaf W, live, free, a, hchk, ⟨hban, hcov⟩ => by
    unfold checkRefute at hchk
    rw [Bool.and_eq_true, Nat.blt_eq] at hchk
    have h1 : sumWeights W ≤ sumActualHitW strict a W free := by
      apply sumWeights_le_sumActualHitW
      intro p w hm
      exact hcov p (allInLive_sound hchk.1 p w hm)
    have h2 : sumActualHitW strict a W free ≤ sumMaxHitW strict W free :=
      sumActualHitW_le_sumMaxHitW strict a W hban
    omega
  | .split q cases rest, live, free, a, hchk, ⟨hban, hcov⟩ => by
    unfold checkRefute at hchk
    rw [Bool.and_eq_true] at hchk
    by_cases hr : a q % q ∈ caseKeys cases
    · rcases lookup_cases hr with ⟨sub, hsub_mem⟩
      have hsub_chk := checkCases_mem hchk.1 hsub_mem
      have hcomp_sub : Compatible strict
          (live.filter (fun p => !covers strict q (a q % q) p)) (eraseMod q free) a := by
        refine ⟨?_, ?_⟩
        · intro q' B' hm
          exact hban q' B' (mem_eraseMod.mp hm).1
        · intro p hp
          rw [List.mem_filter] at hp
          rcases hcov p hp.1 with ⟨q', B', hq'm, hq'c⟩
          have hq'ne : q' ≠ q := by
            intro heq
            subst heq
            rw [hq'c] at hp
            exact Bool.false_ne_true hp.2
          exact ⟨q', B', mem_eraseMod.mpr ⟨hq'm, hq'ne⟩, hq'c⟩
      have hlt_sub : sizeOf sub < sizeOf (RefuteCert.split q cases rest) := by
        have := sizeOf_lt_of_mem_cases hsub_mem
        simp; omega
      exact checkRefute_sound hsub_chk hcomp_sub
    · have hcomp_rest : Compatible strict live (banMod q (caseKeys cases) free) a := by
        refine ⟨?_, ?_⟩
        · intro q' B' hm
          rcases mem_banMod_iff.mp hm with ⟨B, hBm, rfl⟩
          split
          · rename_i heq
            subst heq
            intro hmem_app
            rcases List.mem_append.mp hmem_app with h1 | h2
            · exact hr h1
            · exact hban q B hBm h2
          · exact hban q' B hBm
        · intro p hp
          rcases hcov p hp with ⟨q', B, hBm, hcovp⟩
          refine ⟨q', if q = q' then caseKeys cases ++ B else B, ?_, hcovp⟩
          exact mem_banMod_iff.mpr ⟨B, hBm, rfl⟩
      have hlt_rest : sizeOf rest < sizeOf (RefuteCert.split q cases rest) := by
        simp; omega
      exact checkRefute_sound hchk.2 hcomp_rest
termination_by cert => sizeOf cert
decreasing_by
  · exact hlt_sub
  · exact hlt_rest

/-! ## 5. Pure-Kernel Witness Verification -/

/-- Whether residue pairs `qa = [(q, a_q), ...]` cover target `p`. -/
def witnessCovers (strict : Bool) (p : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (q, a) :: rest => covers strict q a p || witnessCovers strict p rest

theorem witnessCovers_eq_true (strict : Bool) (p : Nat) :
    ∀ {qa : List (Nat × Nat)},
      witnessCovers strict p qa = true ↔
      ∃ q a, (q, a) ∈ qa ∧ (strict = true → q ≠ p) ∧ p % q = a
  | [] => by simp [witnessCovers]
  | (q, a) :: rest => by
    simp only [witnessCovers, Bool.or_eq_true, covers_eq_true, witnessCovers_eq_true, List.mem_cons]
    constructor
    · rintro (h | ⟨q', a', hm, hst, hmod⟩)
      · exact ⟨q, a, Or.inl rfl, h.1, h.2⟩
      · exact ⟨q', a', Or.inr hm, hst, hmod⟩
    · rintro ⟨q', a', heq | hm, hst, hmod⟩
      · cases heq; exact Or.inl ⟨hst, hmod⟩
      · exact Or.inr ⟨q', a', hm, hst, hmod⟩

/-- Check that every `p ∈ targets` is covered by `qa`. -/
def checkWitness (strict : Bool) (qa : List (Nat × Nat)) : List Nat → Bool
  | [] => true
  | p :: rest => witnessCovers strict p qa && checkWitness strict qa rest

theorem checkWitness_sound {strict : Bool} {qa : List (Nat × Nat)} :
    ∀ {targets : List Nat}, checkWitness strict qa targets = true →
      ∀ p ∈ targets, ∃ q a, (q, a) ∈ qa ∧ (strict = true → q ≠ p) ∧ p % q = a
  | [], _, _, h => nomatch h
  | p0 :: rest, hchk, p, hmem => by
    simp only [checkWitness, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact (witnessCovers_eq_true strict p).mp hchk.1
    · exact checkWitness_sound hchk.2 p htail

/-- Pure-kernel deterministic witness lookup: `evalVec qa q` returns the second component of the
first pair with first component `q`, or `0` if there is no match. -/
def evalVec (qa : List (Nat × Nat)) (q : Nat) : Nat :=
  qa.foldr (fun x acc => if Nat.beq x.1 q then x.2 else acc) 0

theorem evalVec_eq_of_nodup {qa : List (Nat × Nat)} {q a : Nat}
    (hnodup : (qa.map Prod.fst).Nodup) (hmem : (q, a) ∈ qa) :
    evalVec qa q = a := by
  induction qa with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨q0, a0⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp [evalVec]
    · have hne : q0 ≠ q := by
        intro heq
        subst heq
        exact hnodup.1 (List.mem_map.mpr ⟨(q0, a), htail, rfl⟩)
      have hb : Nat.beq q0 q = false := Bool.eq_false_iff.mpr (fun e => hne (Nat.beq_eq.mp e))
      change (if Nat.beq q0 q then a0 else evalVec tl q) = a
      rw [hb]
      exact ih hnodup.2 htail

/-- Count how many pairs `(q, a) ∈ qa` cover `p` (for unique vs multi-covered analysis). -/
def coverCount (strict : Bool) (p : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (q, a) :: rest => (if covers strict q a p then 1 else 0) + coverCount strict p rest

end GoldbachResidueCoverings.Cert
