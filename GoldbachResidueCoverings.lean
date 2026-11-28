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
*Exact Residue Coverings of the Odd Primes for Moduli up to 53*:
- `GoldbachResidueCoverings.CertKernel`: zero-Mathlib (`Init`-only) pure-kernel refutation
  and witness verifier (`RefuteCert`) with complete soundness proof (`checkRefute_sound`);
- `GoldbachResidueCoverings.CertSmall`, `Cert41`, `Cert43`, `Cert47`, `Cert53`: compact
  pure-kernel Farkas + modulus-splitting infeasibility certificates for all 12 moduli `y ≤ 53`
  (including strict `Z(7) ≤ 11`), all verified by `rfl`;
- `GoldbachResidueCoverings.Defs`: exact mathematical definitions of `oddPrimesUpTo`, `primorial`,
  `RelaxedCovers`, `StrictCovers`, unconditional finiteness via Dirichlet's theorem, `relaxedReach`,
  `strictReach`, `zStar`, `ZStrict`, and `leastGoldbachPrime`;
- `GoldbachResidueCoverings.Structural`: Proposition 2 (strict–relaxed monotonicity & CRT lifting),
  Lemma 1 (partitioned branch-and-bound soundness), and Proposition 3 (`z*(p_n) < h₂(n)`);
- `GoldbachResidueCoverings.ExactValues`: Theorem 1 (`y ∈ {41, 43, 47, 53}`), Proposition 1
  (`y ≤ 37` and `Z(7) = 11 < 17 = z*(7)`), all 15 explicit witnesses, CRT lifts, worked examples,
  coverage profiles, and single-class `+1` perturbation checks.
-/
