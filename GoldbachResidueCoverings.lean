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
public import GoldbachResidueCoverings.PaperDraft2

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Goldbach Residue Coverings (`y ≤ 53`): 100% Pure-Kernel Lean 4 Formalization

Umbrella module re-exporting the complete pure-kernel formalization of
*Goldbach: exact residue coverings for moduli up to 53*:
- `GoldbachResidueCoverings.CertKernel`: zero-Mathlib (`Init`-only) pure-kernel refutation
  and witness verifier (`RefuteCert`) with complete soundness proof (`checkRefute_sound`);
- `GoldbachResidueCoverings.CertSmall`, `Cert41`, `Cert43`, `Cert47`, `Cert53`: compact
  pure-kernel Farkas + modulus-splitting infeasibility certificates for the 13 moduli
  `y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37, 41, 43, 47, 53}` (not `y = 23` or `y = 31`; including
  strict `Z(7) ≤ 11`), all checked by kernel reduction: `rfl` for `y ≤ 29` and strict
  `Z(7) ≤ 11`, `decide +kernel` for `y = 37` and the four headline certificates;
- `GoldbachResidueCoverings.Defs`: exact mathematical definitions of `oddPrimesUpTo`, `primorial`,
  `RelaxedCovers`, `StrictCovers`, unconditional finiteness via Dirichlet's theorem, `relaxedReach`,
  `strictReach`, `zStar`, `ZStrict`, and `leastGoldbachPrime`;
- `GoldbachResidueCoverings.Structural`: Proposition 3 (strict–relaxed monotonicity & CRT lifting),
  Lemma 4 (partitioned branch-and-bound soundness), and Proposition 5 (`z*(p_n) < h₂(n)` for every
  `n ≥ 3` such that `h₂(n)` is even and `h₂(n) + 1 < p_{n+1}^2`);
- `GoldbachResidueCoverings.ExactValues`: Theorem 1 (`y ∈ {41, 43, 47, 53}`), Proposition 2
  (`y ∈ {3, 5, 7, 11, 13, 17, 19, 29, 37}` and `Z(7) = 11 < 17 = z*(7)`), all 15 explicit
  witnesses, CRT lifts, worked examples,
  coverage profiles, and single-class `+1` perturbation checks.
-/
