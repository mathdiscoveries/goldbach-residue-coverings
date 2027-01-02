# Goldbach: exact residue coverings for moduli up to 53

For a natural number $x$, let $\mathcal P_x$ be the set of odd primes at
most $x$. Write $Q(y)=2\prod_{q\in\mathcal P_y}q$. For any natural number
$y$, an assignment $a\colon\mathbb N\to\mathbb N$ selects the residue
$a_q=a(q)\bmod q$ for each $q\in\mathcal P_y$.

An odd prime $p$ is covered if $p\equiv a_q\pmod q$ for some
$q\in\mathcal P_y$. Strict coverage requires such a $q$ with $q\ne p$.
Under each rule every assignment leaves some odd prime uncovered. Its
reach is the largest odd prime below the first uncovered odd prime, or
zero if the first miss is $3$. Write $z^*(y)$ and $Z(y)$ for the maxima
of the relaxed and strict reaches, respectively, over all vectors with
$0\le a_q<q$.

## Exact values

For each row below, the indicated vector from Table 1 of the paper has
$1\le a_q<q$ at every modulus. It strictly covers all $|\mathcal P_z|$
odd primes through $z$, and its first strict miss is $p^+$. No assignment
covers all odd primes through $p^+$ even under the relaxed rule.
For the indicated even lift $n$, every $n-p$ with $p\in\mathcal P_z$ is
composite.

| $y$ | $z=z^*(y)=Z(y)$ | Odd primes through $z$ | $p^+$ | Strict vector | $n$ |
|---:|---:|---:|---:|:---|---:|
| 41 | 317 | 65 | 331 | wit41Str | 144519147931868 |
| 43 | 409 | 79 | 419 | wit43Str | 6814588972726858 |
| 47 | 491 | 93 | 499 | wit47Str | 566671167283642412 |
| 53 | 607 | 110 | 613 | wit53Str | 20515530269698679522 |

The smaller bounds give the following values.

| $y$ | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 29 | 37 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $z^*(y)$ | 3 | 5 | 17 | 29 | 41 | 61 | 101 | 179 | 269 |
| $Z(y)$ | 0 | 5 | 11 | 29 | 41 | 61 | 101 | 179 | 269 |

Thus $Z(y)<z^*(y)$ at $3$ and $7$. The relaxed maxima also satisfy
$z^*(20)=z^*(19)$, $z^*(30)=z^*(29)$ and $z^*(40)=z^*(37)$.
For $y=3,5,7,11,13,17$ the numbers of residue vectors are respectively
$3,15,105,1155,15015,255255$.

## Comparison and Chinese remainder lifting

For every $y$, $Z(y)\le z^*(y)$. Equality holds if an assignment strictly
covers $\mathcal P_{z^*(y)}$. In particular, it holds if an assignment
covers this set under the relaxed rule and all its selected residues are
nonzero.

For all natural numbers $y,z$ and every assignment, there is exactly one
even $n$ in $(z+y,z+y+Q(y)]$ satisfying $n\equiv a_q\pmod q$ for every
$q\in\mathcal P_y$. If the assignment covers $\mathcal P_z$ under the
relaxed rule, then for **every** even $n>z+y$ satisfying these congruences,
$n-p$ is composite for each $p\in\mathcal P_z$. If also $y\ge3$ and $n$
is a sum of two primes, the least prime $p$ for which $n-p$ is prime
exceeds $z$.

At $y=3$, $Q(3)=6$, and $12$ is divisible by both $2$ and $3$ with
$12-3$ composite. At $y=7$, $98$ has a Goldbach representation and its
least Goldbach prime is $19$. At $y=41$, the vector wit41Rel has relaxed
reach $317$ and strict reach $31$. Changing its residues at $31$ and
$37$ from $(19,0)$ to $(6,19)$ gives wit41Str with strict reach $317$.

## Soundness of branch-and-bound

For natural numbers $y,T$, a state specifies remaining targets
$L\subseteq\mathcal P_T$, assigned moduli $D\subseteq\mathcal P_y$ with
values $A(q)$, and forbidden sets $B(q)$ of natural numbers for the free
moduli $F=\mathcal P_y\setminus D$. A compatible assignment has
$a_q=A(q)$ on $D$, avoids $B(q)$ on $F$, and covers every target in $L$
using free moduli under the relaxed rule.

For any $t\in L$, list in increasing order the free moduli $q$ with
$t\bmod q\notin B(q)$. Each candidate gives a child that assigns
$t\bmod q$ at $q$, removes the targets congruent to $t$ modulo $q$, and
forbids $t\bmod r$ at each earlier candidate $r$. The compatible
assignments of the children form a disjoint union equal to the compatible
assignments of the parent. With no candidates there is no compatible
assignment.

For each free modulus take the largest number of targets in $L$ hit by
one allowed residue, taking zero if there are no allowed residues. If the
sum over free moduli is strictly less than $|L|$, no compatible assignment
exists. A finite refutation either uses this inequality or takes the
least target of a nonempty $L$ and refutes every child. Any such refutation
excludes all compatible assignments. At the root, $L=\mathcal P_T$,
$D=\varnothing$ and all forbidden sets are empty. For an odd prime $T$,
a root refutation rules out every relaxed covering through $T$ and gives
$z^*(y)<T$.

## Paired Jacobsthal bound

Let $p_n$ be the $n$th prime for $n\ge1$, with $p_1=2$, and set $p_0=0$.
For every natural number $n$ there exists a positive integer $m$ such
that for every pair of integers $a,b$ with $b-a$ even, some integer
$1\le i\le m$ makes both $a+i$ and $b+i$ coprime to $Q(p_n)$.
Write $h_2(n)$ for the least such $m$. Then $h_2(3)=18$. For every
$n\ge3$ with $h_2(n)$ even and $h_2(n)+1<p_{n+1}^2$, we have
$z^*(p_n)<h_2(n)$.
