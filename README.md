# Exact Residue Coverings of the Odd Primes for Moduli up to 53

Pure-kernel Lean 4.35 + Mathlib formalization of **all 5 of 5 proved main results** (`18` compared theorems stated in `Challenge.lean` with intentional Palomar Comparator `sorry` placeholders and proved in `Solution.lean`, prepared for post-submission Palomar Comparator verification; `168` public theorems and lemmas explicitly listed in `GoldbachResidueCoverings/VerifyDraft2.lean` axiom-audited with zero `sorry` in `Solution.lean` and the audited library modules, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/goldbach-residue-coverings
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Summary of Formalized Theorems

1. **Theorem 1 (`paper_thm_exact_values`, `theorem1_exact_values`):** Exact relaxed and strict odd-prime residue-covering maxima $z^*(41) = Z(41) = 317$, $z^*(43) = Z(43) = 409$, $z^*(47) = Z(47) = 491$, and $z^*(53) = Z(53) = 607$ ($65, 79, 93, 110$ odd primes covered; explicit strict witnesses with $1 \le a_q < q$; universal relaxed infeasibility at $331, 419, 499, 613$ proved unconditionally inside Lean's kernel via compact `RefuteCert` Farkas/modulus-splitting trees).
2. **Proposition 2 (`proposition1_small_values`, `ZStrict_7_lt_zStar_7`, `ZStrict_3_lt_zStar_3`, `zStar_plateau_identities`):** Exact $z^*(y)$ and $Z(y)$ for all $y \in \{3, 5, 7, 11, 13, 17, 19, 29, 37\}$, including the strict separations $Z(3) = 0 < 3 = z^*(3)$ and $Z(7) = 11 < 17 = z^*(7)$.
3. **Proposition 3 (`paper_prop_crt_lift`):** Monotonicity $Z(y) \le z^*(y)$, equality under strict/nonzero maximizers, a unique even CRT lift $n \in (z + y, z + y + Q(y)]$ of any residue assignment $(a_q)$; if $(a_q)$ is a relaxed covering through $z$, then every even $n > z + y$ with $n \equiv a_q \pmod q$ for all odd primes $q \le y$ has $n - p$ composite for all odd primes $p \le z$, and, if additionally $y \ge 3$ and $n$ admits a Goldbach representation, $p(n) > z$.
4. **Lemma 4 (`paper_lem_bnb_soundness`):** Disjoint-union partition branching, zero-candidate infeasibility, admissible capacity-sum pruning, inductive refutation soundness, and root-level infeasibility ($z^*(y) < T$).
5. **Proposition 5 (`paired_jacobsthal_upper_bound`, `pairedJacobsthal_three`):** $z^*(p_n) < h_2(n)$ for every $n \ge 3$ such that $h_2(n)$ is even and $h_2(n) + 1 < p_{n+1}^2$, plus exact pure-kernel sanity witness $h_2(3) = 18$.

## Verification

```sh
lake build Challenge Solution
```

These finite-$y$ covering results do not move asymptotic bounds on Goldbach's conjecture. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Mario Ziller and John F. Morack**, *"Divisibility in paired progressions, Goldbach's conjecture, and the infinitude of prime pairs"* (`arXiv:1706.00317`) — Paired-progression divisibility framework behind the residue coverings.
- **OEIS Foundation Inc.**, *"OEIS A048670"* (`https://oeis.org/A048670`) — Jacobsthal function of the primorials, for comparison.
- **Thomas R. Hagedorn**, *"Computation of Jacobsthal's function h(n) for n < 50"* (`https://doi.org/10.1090/S0025-5718-08-02166-2`, *Mathematics of Computation* 78 (2009), no. 266, 1073–1087) — Primorial Jacobsthal values used for comparison (bibliographic record, abstract, and OEIS A048670 verified; AMS PDF gated).
- **Kevin Ford, Ben Green, Sergei Konyagin, James Maynard, and Terence Tao**, *"Long gaps between primes"* (`https://doi.org/10.1090/jams/876`, `https://arxiv.org/abs/1412.5029`, *Journal of the American Mathematical Society* 31 (2018), no. 1, 65–105) — Background reference on large prime gaps cited in the companion paper.
- **Andrew Granville and Carl Pomerance**, *"On the least prime in certain arithmetic progressions"* (`https://doi.org/10.1112/jlms/s2-41.2.193`, *Journal of the London Mathematical Society* s2-41 (1990), no. 2, 193–200) — Full text read (author PDF scan); background covering bounds cited in the companion paper.
- **Helmut Maier and Carl Pomerance**, *"Unusually large gaps between consecutive primes"* (`https://doi.org/10.1090/S0002-9947-1990-0972703-X`, *Transactions of the American Mathematical Society* 322 (1990), no. 1, 201–237) — Partial full text read (pp. 201–213 and 236–237 via author PDF scan); background reference on large prime gaps cited in the companion paper.
- **Tomás Oliveira e Silva, Siegfried Herzog, and Silvio Pardi**, *"Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4 · 10^18"* (`https://doi.org/10.1090/S0025-5718-2013-02787-1`, *Mathematics of Computation* 83 (2014), no. 288, 2033–2060) — Publisher PDF gated and not read (scope verified via author project page, bibliographic record, and OEIS A025018/A025019); background empirical Goldbach verification cited in the companion paper.
- **Carl Pomerance**, *"A note on the least prime in an arithmetic progression"* (`https://doi.org/10.1016/0022-314X(80)90056-6`, *Journal of Number Theory* 12 (1980), no. 2, 218–223) — Full text read (author PDF scan); classical Jacobsthal-type residue-covering method cited as background in the companion paper.
- **Artyom Radomskii**, *"Additive complements to the primes and large gaps between Romanoff numbers"* (`arXiv:2610.14127`, preprint, 2026) — Statements read (arXiv v3, abstract and Section 1); for every set $B$ of nonnegative integers and sufficiently large $X$, a block of $\lfloor c \log X \log\log X / (B(X) + 1)\rfloor$ consecutive integers in $[X/2, X]$ outside the sums of a prime and an element of $B$ whenever this length is positive (Theorem 1.1, with $c > 0$ absolute and $B(X) = |B \cap [0, X]|$), cited in Section 6 of the companion paper.
- **Mario Ziller and John F. Morack**, *"A short note on the computation of the generalised Jacobsthal function for paired progressions"* (`https://arxiv.org/abs/1706.03668`, preprint, 2017) — Full text read (arXiv v1 PDF). C13 (`pairedJacobsthal_three`) independently proves the paired Jacobsthal value $h_2(3) = 18$ reported in Table 1 of this note.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
