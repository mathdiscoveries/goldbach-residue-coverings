"""Hermetic exact computation for goldbach-residue-coverings.

Checks the supplied covering witnesses and computes, from the definitions
of Section 2, the values of Sections 2 and 4 that the manuscript marks as
computed:

* for the explicit covering witnesses for y <= 53 (supplied as literals in
  WITNESSES), their reach, least uncovered prime, covered odd-prime count,
  strictness and CRT lift;
* single-class +1 perturbations and the per-modulus coverage profiles of the
  y = 41 strict witness and the y = 53 maximizing covering;
* unpruned brute force over every residue vector for y <= 17;
* exact branch-and-bound infeasibility (Lemma 4): unpartitioned for
  y in {19, 29, 37}, and a depth-3 partitioned frontier followed by
  depth-first search of every frontier task for y in {41, 43, 47, 53};
* planted solver-fault negative controls;
* the bodies of Tables 1, 2 and 3 and the Box 1 witness check.

Single-threaded and deterministic; no wall-clock timings are recorded.
The values h(Q(y)), h_2(n) and the least-Goldbach-prime records are cited
inputs (OEIS A048670, A288815, A025018/A025019), stored below as literals
and not computed here; those printed in Table 3 and the text of Section 4
pass through numbers.json (Figure 2's plotting script holds its own copy);
the node counts of the Lean certificates (69, 71, 81, 85, 111) are counted
in the certificate modules, which this script does not read.
"""

# Standard Library
from itertools import product
import math

# First Party
from ouropen_emit import Emitter

# Explicit residue vectors (a_3, a_5, ..., a_y), one class per odd prime q <= y.
# The y = 41 relaxed vector is the maximizer returned by the original search
# (a_37 = 0); every other vector marked 'strict' has 1 <= a_q <= q - 1.
WITNESSES = (
    ('rel', 3, (0,)),
    ('str', 5, (2, 3)),
    ('rel', 7, (2, 3, 0)),
    ('str', 7, (2, 2, 3)),
    ('str', 11, (2, 3, 5, 7)),
    ('str', 13, (2, 2, 3, 2, 6)),
    ('str', 17, (2, 3, 5, 4, 5, 7)),
    ('str', 19, (2, 2, 3, 2, 6, 9, 4)),
    ('str', 29, (2, 2, 5, 7, 5, 9, 3, 13, 18)),
    ('str', 37, (2, 3, 4, 9, 1, 3, 2, 15, 7, 19, 16)),
    ('rel', 41, (2, 3, 3, 6, 8, 7, 10, 1, 10, 19, 0, 38)),
    ('str', 41, (2, 3, 3, 6, 8, 7, 10, 1, 10, 6, 19, 38)),
    ('str', 43, (1, 3, 1, 4, 11, 13, 17, 18, 21, 14, 5, 19, 11)),
    ('str', 47, (2, 2, 5, 2, 4, 3, 14, 7, 2, 8, 3, 29, 30, 40)),
    ('str', 53, (2, 2, 6, 10, 8, 11, 8, 18, 19, 3, 14, 31, 34, 23, 8)),
)

# Cited inputs. OEIS A048670: Jacobsthal h(Q(y)) (Hagedorn 2009).
JACOBSTHAL_H = {
    5: 6, 7: 10, 11: 14, 13: 22, 17: 26, 19: 34, 29: 46, 37: 66, 41: 74,
    43: 90, 47: 100, 53: 106,
}
# OEIS A288815: paired Jacobsthal h_2(n) at p_n = y (Ziller-Morack Table 1).
PAIRED_H2 = {
    5: 18, 7: 30, 11: 66, 13: 150, 17: 192, 19: 258, 29: 450, 37: 708,
    41: 894, 43: 1044, 47: 1284, 53: 1422,
}
# OEIS A025018/A025019: records (n, p(n)) of the least Goldbach prime.
GOLDBACH_RECORDS = (
    (4, 2), (6, 3), (12, 5), (30, 7), (98, 19), (220, 23), (308, 31),
    (556, 47), (992, 73), (2642, 103), (5372, 139), (7426, 173),
    (43532, 211), (54244, 233), (63274, 293), (113672, 313),
    (128168, 331), (194428, 359), (194470, 383), (413572, 389),
    (503222, 523), (1077422, 601), (3526958, 727), (3807404, 751),
)

HEADLINE = (41, 43, 47, 53)
SMALL = (5, 7, 11, 13, 17, 19, 29, 37)
BRUTE = (3, 5, 7, 11, 13, 17)
UNPARTITIONED = (19, 29, 37)
FRONTIER_DEPTH = 3


def odd_primes_upto(limit):
    """Return every odd prime <= limit (sieve of Eratosthenes)."""
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(range(p * p, limit + 1, p)))
    return [p for p in range(3, limit + 1, 2) if sieve[p]]


PRIMES = odd_primes_upto(2000)


def moduli(y):
    """Odd primes q <= y, the moduli of a residue covering vector."""
    return [q for q in PRIMES if q <= y]


def evaluate(y, classes, strict=False):
    """Return (reach, least uncovered prime, covered count) of a vector."""
    qs = moduli(y)
    assert len(qs) == len(classes)
    covered, last = 0, 0
    for p in PRIMES:
        hit = any(p % q == a and not (strict and q == p)
                  for q, a in zip(qs, classes))
        if not hit:
            return last, p, covered
        covered, last = covered + 1, p
    raise RuntimeError('prime table too small')


def crt_lift(y, classes, z):
    """Least even n > z + y with n = a_q (mod q); checks n - p composite."""
    qs = moduli(y)
    n, mod = 0, 2
    for q, a in zip(qs, classes):
        n += mod * (((a - n) * pow(mod, -1, q)) % q)
        mod *= q
    threshold = z + y
    if n <= threshold:
        n += mod * ((threshold - n) // mod + 1)
    assert n % 2 == 0 and all(n % q == a for q, a in zip(qs, classes))
    for p in PRIMES:
        if p > z:
            break
        q0 = next(q for q in qs if (n - p) % q == 0)
        assert n - p > q0
    return n, mod


def fmt_vec(classes):
    """Render a residue vector as a LaTeX tuple."""
    return '(' + ', '.join(str(a) for a in classes) + ')'


def brute_force(y, strict=False):
    """Unpruned enumeration of every residue vector; returns (reach, miss, n)."""
    qs = moduli(y)
    targets = [p for p in PRIMES if p < 100]
    cov = [[0] * q for q in qs]
    for i, p in enumerate(targets):
        for j, q in enumerate(qs):
            if not (strict and p == q):
                cov[j][p % q] |= 1 << i
    best, total = 0, 0
    for masks in product(*cov):
        total += 1
        mask = 0
        for m in masks:
            mask |= m
        first_zero = (~mask & (mask + 1)).bit_length() - 1
        if first_zero > best:
            best = first_zero
    reach = targets[best - 1] if best else 0
    return reach, targets[best], total


class Search:
    """Exact branch-and-bound of Lemma 4 on integer bitmasks.

    A state is (live, assigned, banned): `live` marks uncovered targets,
    `assigned` marks fixed moduli by index, and `banned[j]` marks forbidden
    residues of modulus j. Children branch on the least live target over the
    free moduli in increasing order; capacity pruning compares the sum of the
    per-modulus best live coverage with the number of live targets.
    `bad_prune` and `drop_last` plant the two solver faults of Section 4.
    """

    def __init__(self, y, top, bad_prune=False, drop_last=False):
        self.qs = moduli(y)
        targets = [p for p in PRIMES if p <= top]
        self.k = len(self.qs)
        self.cov = [[0] * q for q in self.qs]
        for i, p in enumerate(targets):
            for j, q in enumerate(self.qs):
                self.cov[j][p % q] |= 1 << i
        self.res = [[p % q for q in self.qs] for p in targets]
        self.root = ((1 << len(targets)) - 1, 0, (0,) * self.k)
        self.bad_prune = bad_prune
        self.drop_last = drop_last
        self.nodes = 0
        self.rows = {}
        # cap[j] bounds the best live coverage of moduli j, j + 1, ...;
        # used only to stop summing once the prune decision is settled.
        sizes = [max(c.bit_count() for c in row) for row in self.cov]
        self.cap = [sum(sizes[j:]) for j in range(self.k + 1)]

    def allowed(self, j, banned_j):
        """Coverage masks of the residues of modulus j not in banned_j."""
        row = self.rows.get((j, banned_j))
        if row is None:
            row = tuple(c for a, c in enumerate(self.cov[j])
                        if not banned_j >> a & 1) or (0,)
            self.rows[j, banned_j] = row
        return row

    def prune(self, live, assigned, banned):
        """Capacity test of Lemma 4(2): sum of per-modulus bests < |L|.

        The planted `bad_prune` fault also cuts nodes with room == need
        when need > 1. Summation stops as soon as the decision is fixed.
        """
        need = live.bit_count()
        if self.bad_prune and need <= 1:
            return False
        limit = need + 1 if self.bad_prune else need
        room = 0
        for j in range(self.k):
            if assigned >> j & 1:
                continue
            room += max(map(int.bit_count,
                            map(live.__and__, self.allowed(j, banned[j]))))
            if room >= limit:
                return False
            if room + self.cap[j + 1] < limit:
                return True
        return True

    def children(self, live, assigned, banned):
        res_t = self.res[(live & -live).bit_length() - 1]
        nb = list(banned)
        out = []
        for j in range(self.k):
            if assigned >> j & 1:
                continue
            a = res_t[j]
            if nb[j] >> a & 1:
                continue
            out.append((live & ~self.cov[j][a], assigned | 1 << j, tuple(nb)))
            nb[j] |= 1 << a
        return out[:-1] if self.drop_last else out

    def dfs(self, state):
        """Depth-first search; returns True if a full covering is found."""
        self.nodes += 1
        if not state[0]:
            return True
        if self.prune(*state):
            return False
        return any(self.dfs(child) for child in self.children(*state))

    def solve(self):
        return self.dfs(self.root)

    def partitioned(self, depth):
        """Depth-`depth` frontier, then DFS of every frontier task."""
        level, done = [self.root], 0
        for _ in range(depth):
            nxt = []
            for state in level:
                done += 1
                if not state[0]:
                    return True, len(level), 0, done
                if self.prune(*state):
                    continue
                nxt.extend(self.children(*state))
            level = nxt
        self.nodes = done
        finished = 0
        feasible = False
        for task in level:
            feasible = self.dfs(task) or feasible
            finished += 1
        return feasible, len(level), len(level) - finished, self.nodes


def witness_rows():
    """Evaluate every witness; returns one record per vector."""
    rows = []
    for kind, y, classes in WITNESSES:
        reach, miss, count = evaluate(y, classes)
        s_reach, s_miss, _ = evaluate(y, classes, strict=True)
        n, mod = crt_lift(y, classes, reach)
        rows.append({
            'kind': kind, 'y': y, 'classes': classes, 'k': len(classes),
            'z': reach, 'miss': miss, 'count': count, 's_reach': s_reach,
            's_miss': s_miss, 'nonzero': all(classes), 'n': n, 'Q': mod,
        })
    return rows


def coverage_profile(y, classes, z):
    """Unique and multiple coverage counts plus per-modulus loads."""
    qs = moduli(y)
    targets = [p for p in PRIMES if p <= z]
    hits = {p: [q for q, a in zip(qs, classes) if p % q == a] for p in targets}
    unique = sum(1 for p in targets if len(hits[p]) == 1)
    loads = {}
    for q, a in zip(qs, classes):
        cov_q = [p for p in targets if p % q == a]
        loads[q] = (len(cov_q), sum(1 for p in cov_q if len(hits[p]) == 1))
    return unique, len(targets) - unique, loads, hits


def perturbations_dropped(y, classes, z):
    """Count coordinates whose +1 shift drops the relaxed reach below z."""
    qs = moduli(y)
    dropped = 0
    for i, q in enumerate(qs):
        mut = list(classes)
        mut[i] = (mut[i] + 1) % q
        if evaluate(y, mut)[0] < z:
            dropped += 1
    return dropped, len(qs)


def box1_check():
    """Box 1 of the manuscript, run verbatim; returns (#primes, misses)."""
    qs = [3,5,7,11,13,17,19,23,29,31,37,41]
    aq = [2,3,3, 6, 8, 7,10, 1,10, 6,19,38]
    ps = [p for p in range(3, 332, 2)
          if all(p % d for d in range(3, int(p**0.5)+1, 2))]
    miss = [p for p in ps if not any(p%q == a and p != q
                                     for q, a in zip(qs, aq))]
    assert len(ps) == 66 and miss == [331]  # 65 primes <= 317
    return len(ps), miss


def tex_int(n):
    """Integer with LaTeX thousands grouping."""
    return f'{n:,}'.replace(',', '{,}')


def main():
    e = Emitter()
    rows = witness_rows()
    by_key = {(r['kind'], r['y']): r for r in rows}
    strict_rows = [r for r in rows if r['kind'] == 'str']

    # --- Witness checks ------------------------------------------------------
    for r in strict_rows:
        e.check(f'strict_{r["y"]}_nonzero_and_strict',
                r['nonzero'] and r['s_reach'] == r['z'])
    rel3, rel7, rel41 = by_key['rel', 3], by_key['rel', 7], by_key['rel', 41]
    e.check('rel41_same_reach_as_strict41', rel41['z'] == by_key['str', 41]['z'])
    e.emit('n_witnesses', len(rows), note='explicit witness vectors checked')
    e.emit('n_crt_lifts', len(rows), auxiliary=True,
           note='CRT lifts verified (one per witness)')

    # --- Brute force y <= 17 -----------------------------------------------------
    brute = {}
    for y in BRUTE:
        z_rel, m_rel, total = brute_force(y)
        z_str, m_str, _ = brute_force(y, strict=True)
        brute[y] = (z_rel, m_rel, z_str, m_str, total)
        e.emit(f'bf_vectors_{y}', total, note=f'residue vectors at y = {y}')
        wit = by_key.get(('str', y)) or by_key.get(('rel', y))
        e.check(f'bf_matches_witness_{y}', z_rel == max(
            r['z'] for r in rows if r['y'] == y))
        e.check(f'bf_strict_vs_relaxed_{y}', z_str <= z_rel and wit is not None)
    zstar = {y: max(r['z'] for r in rows if r['y'] == y)
             for y in sorted({r['y'] for r in rows})}
    pplus = {y: min(r['miss'] for r in rows if r['y'] == y and
                    r['z'] == zstar[y]) for y in zstar}
    zstrict = {y: max(r['s_reach'] for r in rows if r['y'] == y)
               for y in zstar}
    for y in BRUTE:
        e.check(f'bf_strict_value_{y}', brute[y][2] == zstrict[y])
    e.check('separation_y7', zstrict[7] < zstar[7])
    e.check('separation_y3', zstrict[3] < zstar[3] and zstrict[3] == 0)
    sep_ys = [y for y in zstar if zstrict[y] < zstar[y]]
    e.emit('Z7', zstrict[7], auxiliary=True, note='strict Z(7)')
    e.emit('n_sep_moduli', len(sep_ys), auxiliary=True,
           note='moduli with Z(y) < z*(y) among tabulated y')

    # --- Worked example y = 7 -------------------------------------------------
    e.emit('cov7', rel7['count'], note='odd primes covered by (2,3,0) at y=7')
    e.emit('crt7', rel7['n'], note='CRT lift of (2,3,0) at y = 7')
    e.emit('crt7_threshold', rel7['z'] + 7, note='z + y at y = 7')
    diffs = [rel7['n'] - p for p in PRIMES if p <= rel7['z']]
    e.check('crt7_diffs_composite', all(
        any(d % f == 0 for f in range(2, d)) for d in diffs))
    e.emit('crt7_diffs', ', '.join(str(d) for d in diffs),
           note='n - p for odd primes p <= 17 at n = 98 (all composite)')
    partner = rel7['n'] - rel7['miss']
    e.check('crt7_partner_prime', partner in PRIMES)
    e.emit('crt7_partner', partner, note='98 - 19, a prime')
    rec7 = next(rec for rec in GOLDBACH_RECORDS if rec[0] == rel7['n'])
    e.check('crt7_is_record', rec7[1] == rel7['miss'])
    e.emit('vectors7', math.prod(moduli(7)),
           note='3 * 5 * 7 residue vectors at y = 7')
    s7 = by_key['str', 7]
    e.emit('vec7_rel', fmt_vec(rel7['classes']),
           note='relaxed maximizer at y = 7')
    e.emit('vec7_str', fmt_vec(s7['classes']),
           note='strict maximizer at y = 7')
    e.emit('cov7_str', s7['count'], note='odd primes strictly covered at y=7')
    e.emit('crt3', rel3['n'], note='CRT lift of (0) at y = 3')

    # --- Worked example y = 41 ------------------------------------------------
    s41 = by_key['str', 41]
    qs41 = moduli(41)
    e.emit('k41', len(qs41), note='odd prime moduli q <= 41')
    e.emit('vec41_rel', fmt_vec(rel41['classes']), note='relaxed y=41 vector')
    e.emit('vec41_str', fmt_vec(s41['classes']), note='strict y=41 vector')
    diff_idx = [i for i in range(len(qs41))
                if rel41['classes'][i] != s41['classes'][i]]
    e.check('vec41_differ_in_two', len(diff_idx) == 2)
    e.emit('n_vec41_diff', len(diff_idx), auxiliary=True,
           note='coordinates changed between relaxed and strict y=41')
    e.emit('rel41_strict_reach', rel41['s_reach'],
           note='strict reach of the relaxed y=41 vector')
    e.emit('rel41_strict_miss', rel41['s_miss'], auxiliary=True,
           note='least strictly uncovered prime of the relaxed y=41 vector')
    e.emit('vec41_old_pair', fmt_vec([rel41['classes'][i] for i in diff_idx]),
           note='(a_31, a_37) in the relaxed vector')
    e.emit('vec41_new_pair', fmt_vec([s41['classes'][i] for i in diff_idx]),
           note='(a_31, a_37) in the strict vector')
    q31, q37 = (qs41[i] for i in diff_idx)
    a31, a37 = (s41['classes'][i] for i in diff_idx)
    e.check('a31_covers_37', q37 % q31 == a31)
    e.emit('a31_str', a31, auxiliary=True, note='strict a_31')
    e.emit('a37_str', a37, auxiliary=True, note='strict a_37')
    uniq41, multi41, loads41, hits41 = coverage_profile(41, s41['classes'],
                                                        s41['z'])
    by37 = [p for p in PRIMES if p <= s41['z'] and p % q37 == a37]
    e.emit('a37_covers', ', '.join(str(p) for p in by37),
           note='odd primes <= 317 covered by a_37 = 19')
    e.check('a37_unique_19', hits41[a37] == [q37])
    e.emit('uniq41', uniq41, note='uniquely covered primes, y = 41 strict')
    e.emit('multi41', multi41, note='multiply covered primes, y = 41 strict')
    for q in (3, 5, 7):
        e.emit(f'load41_{q}', loads41[q][0], note=f'primes covered by q={q}')
        e.emit(f'uniq41_{q}', loads41[q][1], note=f'unique covers by q={q}')
    top41 = qs41[-1]
    e.emit('load41_top', loads41[top41][0], auxiliary=True,
           note='primes covered by q = 41')
    only41 = [p for p in PRIMES if p <= s41['z'] and hits41[p] == [top41]]
    e.check('q41_single_unique', len(only41) == 1 and loads41[top41] == (1, 1))
    e.emit('q41_prime', only41[0], note='the single prime covered by q = 41')
    e.emit('a41_str', s41['classes'][-1], note='strict a_41')

    s53 = by_key['str', 53]
    uniq53, multi53, loads53, _ = coverage_profile(53, s53['classes'],
                                                   s53['z'])
    e.emit('uniq53', uniq53, note='uniquely covered primes, y = 53')
    e.emit('multi53', multi53, auxiliary=True,
           note='multiply covered primes, y = 53')
    e.check('profile53_total', uniq53 + multi53 == s53['count'] == 110)
    for q in (3, 5, 53):
        e.emit(f'load53_{q}', loads53[q][0], auxiliary=q != 53,
               note=f'primes covered by q={q}')
        e.emit(f'uniq53_{q}', loads53[q][1], auxiliary=True,
               note=f'unique covers by q={q}')

    # --- Single-class perturbations -----------------------------------------
    for y in HEADLINE:
        r = by_key['str', y]
        dropped, total = perturbations_dropped(y, r['classes'], r['z'])
        e.check(f'perturb_{y}_all_drop', dropped == total)
        e.emit_ratio(f'perturb_{y}', dropped, total, sep='/',
                     note=f'+1 perturbations dropping reach at y = {y}')

    # --- Branch-and-bound -------------------------------------------------------
    search_stats = {}
    for y in UNPARTITIONED:
        feas = Search(y, zstar[y]).solve()
        srch = Search(y, pplus[y])
        infeas = not srch.solve()
        e.check(f'bnb_{y}', feas and infeas)
        search_stats[y] = (0, srch.nodes, 0)
        e.emit(f'bnb_nodes_{y}', srch.nodes, auxiliary=True,
               note=f'unpartitioned B&B nodes at y = {y}, T = p+ (Table 2)')
    for y in HEADLINE:
        feasible, tasks, unfinished, nodes = Search(
            y, pplus[y]).partitioned(FRONTIER_DEPTH)
        e.check(f'bnb_{y}_infeasible', not feasible and unfinished == 0)
        search_stats[y] = (tasks, nodes, unfinished)
        e.emit(f'bnb_tasks_{y}', tasks, auxiliary=True,
               note=f'depth-3 tasks at y = {y} (Table 2)')
        e.emit(f'bnb_nodes_{y}', nodes, auxiliary=y not in (41, 53),
               note=f'partitioned nodes at y = {y} (Table 2)')
        e.emit(f'bnb_unfinished_{y}', unfinished, auxiliary=True,
               note=f'unfinished tasks at y = {y}')
    e.emit('frontier_depth', FRONTIER_DEPTH, note='frontier split depth')

    # --- Planted solver faults ------------------------------------------------
    caught_prune = sum(not Search(y, zstar[y], bad_prune=True).solve()
                       for y in SMALL)
    caught_drop = sum(not Search(y, zstar[y], drop_last=True).solve()
                      for y in SMALL)
    e.check('faults_caught', caught_prune == caught_drop == len(SMALL))
    e.check('faults_baseline', all(Search(y, zstar[y]).solve() for y in SMALL))
    e.emit_ratio('faults_prune', caught_prune, len(SMALL), sep='/',
                 note='bad_prune fault caught')
    e.emit_ratio('faults_drop', caught_drop, len(SMALL), sep='/',
                 note='drop_last_branch fault caught')

    # --- Table 1: witnesses ------------------------------------------------------
    t1 = []
    for r in rows:
        y = r['y']
        if r['kind'] == 'str' and y == 7:
            continue
        if r['kind'] == 'rel' and y == 41:
            strict_txt = 'No ($a_{37}=0$)'
        elif r['kind'] == 'rel':
            strict_txt = f'No ($Z={zstrict[y]}$)'
        else:
            strict_txt = r'\textbf{Yes}' if y in HEADLINE else 'Yes'
        vec = '$' + fmt_vec(r['classes']) + '$'
        if y == 7:
            vec += (r' \ [strict max: $' + fmt_vec(s7['classes'])
                    + rf' \to {s7["z"]}$]')
        t1.append(f'{y} & {r["k"]} & {r["z"]} & {r["count"]} & {r["miss"]}'
                  f' & {strict_txt} & {vec} \\\\')
    e.emit_table('tab_witnesses', '\n'.join(t1))

    # --- Table 2: infeasibility receipts --------------------------------------
    t2 = []
    for y in UNPARTITIONED + HEADLINE:
        tasks, nodes, unfinished = search_stats[y]
        tasks_txt = tex_int(tasks) if y in HEADLINE else '---'
        t2.append(f'{y} & {zstar[y]} & {pplus[y]} & {tasks_txt}'
                  f' & {tex_int(nodes)} & {unfinished} \\\\')
    e.emit_table('tab_infeas', '\n'.join(t2))

    # --- Table 3: summary and comparison -------------------------------------
    t3 = []
    h2_ratios = []
    lny_ratios, ln2y_ratios = [], []
    for y in (5,) + SMALL[1:] + HEADLINE:
        qs = moduli(y)
        z = zstar[y]
        lny = math.log(y)
        theta = math.log(2 * math.prod(qs))
        h2 = PAIRED_H2[y]
        nxt = next(p for p in PRIMES if p > y)
        e.check(f'h2_hyp_{y}', h2 % 2 == 0 and h2 + 1 < nxt * nxt and z < h2)
        if y >= 13:
            h2_ratios.append(h2 / z)
        r1, r2 = z / (y * lny), z / (y * lny * lny)
        lny_ratios.append(r1)
        ln2y_ratios.append(r2)
        rec_n, rec_p = next(rec for rec in GOLDBACH_RECORDS if rec[1] > z)
        t3.append(
            f'{y} & {len(qs)} & {z} & {zstrict[y]} & {pplus[y]} & {r1:.3f}'
            f' & {r2:.3f} & {theta:.2f} & {JACOBSTHAL_H[y]} & {tex_int(h2)}'
            f' & $n = {tex_int(rec_n)}$ ($p = {rec_p}$) \\\\')
    e.emit_table('tab_summary', '\n'.join(t3))
    e.emit('n_summary_rows', len(t3), note='rows of Table 3')
    e.emit('h2_ratio_min', round(min(h2_ratios), 1), fmt='.1f',
           note='min h_2/z*, Table 3 rows 13 <= y <= 53')
    e.emit('h2_ratio_max', round(max(h2_ratios), 1), fmt='.1f',
           note='max h_2/z*, Table 3 rows 13 <= y <= 53')
    e.emit('ratio_lny_first', round(lny_ratios[0], 3), fmt='.3f',
           note='z*/(y ln y) at y = 5')
    e.emit('ratio_lny_last', round(lny_ratios[-1], 3), fmt='.3f',
           note='z*/(y ln y) at y = 53')
    e.emit('ratio_ln2y_min', round(min(ln2y_ratios), 3), fmt='.3f',
           note='min z*/(y ln^2 y)')
    e.emit('ratio_ln2y_max', round(max(ln2y_ratios), 3), fmt='.3f',
           note='max z*/(y ln^2 y)')
    e.check('ln2y_max_at_53', max(ln2y_ratios) == ln2y_ratios[-1])
    q53 = 2 * math.prod(moduli(53))
    mant, expo = f'{q53:.2e}'.split('e')
    e.emit('Q53_sci', q53, tex=f'{mant} \\times 10^{{{int(expo)}}}',
           note='primorial Q(53)')
    e.emit('theta53', round(math.log(q53), 2), fmt='.2f', note='ln Q(53)')
    jac53 = JACOBSTHAL_H[53]
    e.check('zstar_exceeds_h', all(zstar[y] > JACOBSTHAL_H[y]
                                    for y in zstar if y >= 7))
    e.emit('jac53', jac53, note='input_param:OEIS A048670 h(Q(53))')
    rec_n53, rec_p53 = next(rec for rec in GOLDBACH_RECORDS
                            if rec[1] > zstar[53])
    e.emit('rec53_n', rec_n53, note='input_param:OEIS A025018 record n')
    e.emit('rec53_p', rec_p53, note='input_param:OEIS A025019 record p(n)')

    # --- Box 1 ------------------------------------------------------------------
    n_ps, miss = box1_check()
    e.check('box1', n_ps == s41['count'] + 1 and miss == [s41['miss']])
    e.emit('box1_nps', n_ps, note='odd primes 3..331 in Box 1')
    e.save()


if __name__ == '__main__':
    main()
