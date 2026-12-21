"""Adversarial audit of solve_deg7.py (delta>=7, n=14..17) before certifying.

Fragment tests (replicated encoding tied verbatim to real build()):
1. Constants/coverage arithmetic for all four n.
2. Common-neighbour fragment per n, exhaustive subsets k<=6:
   SAT iff (edge and k>=4) or (non-edge and k>=pigeon), pigeon =
   2,1,0,0 for n=14,15,16,17; slack count 4-pigeon.
3. Real builds (alpha_min, deg3=7) per n: claw units, centre prefix
   (neighbours exactly 4..7), common y-defs + sel clauses for ALL
   pairs verbatim, Prop. 3.10 clauses for t=3 and t=alpha present
   verbatim (t=3 is the new delta=7 clause: deg(v)=7 => alpha(N)<=2).
4. Degree-indicator DP extracted from real n=14 build: ind[v][t]
   forced iff t<=deg, all deg/t; ind[v][alpha_max+5] exists per n.
5. Pattern lex clauses <=> bits_v>=bits_w, all 256 pairs.
6. Class-size slack fragment per n at alpha_min and alpha_max:
   edge => class<=alpha, non-edge unrestricted.
7. Symmetry compatibility, constructive: random graphs with fixed
   claw; permute leaves by degree desc, then sort rest by pattern
   desc; result satisfies leaf order + pattern order + centre
   prefix for its deg(3).  (The compatibility that failed in the
   first n=14 delta>=8 encoding when degree order of the rest was
   also imposed -- here it is not.)
8. Source checks: degree atleast bound=7 (not 8), atmost n-3,
   t-range range(3, alpha_max+1), no degree order of the rest.
"""
import itertools, random, sys
sys.path.insert(0, '.')
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195
import solve_deg7 as sd

fails = []
def check(name, cond, extra=''):
    print(('OK  ' if cond else 'FAIL'), name, extra)
    if not cond:
        fails.append(name)

# ---------- 1. constants ----------
expect = {14: (3, 7, 7, 11, 2, 73, 25), 15: (4, 8, 7, 12, 1, 84, 30),
          16: (4, 9, 7, 13, 0, 96, 42), 17: (4, 10, 7, 14, 0, 108, 56)}
total = 0
for n, (amin, amax, dmin, dmax, pig, tur, ncases) in expect.items():
    total += ncases
    check(f'n={n} CASES/turan/pigeon/count',
          sd.CASES[n] == (amin, amax, dmin, dmax)
          and sd.turan(n) == tur and sd.pigeon_common(n) == pig
          and (amax - amin + 1) * (dmax - dmin + 1) == ncases,
          f'alpha={amin}..{amax} deg3={dmin}..{dmax} pig={pig} '
          f'T={tur} cases={ncases}')
    check(f'n={n} alpha bounds arithmetic',
          amax == n - 7                       # delta>=7 outside indep set
          and amin == -(-(n - 2) // 4)        # ceil((n-2)/4) pigeonhole
          and dmin == 7 and dmax == n - 3)
    check(f'n={n} gv/c class capacity at alpha_min',
          5 * amin >= n - 1 and 4 * amin >= n - 2,
          f'5a={5*amin} vs {n-1}, 4a={4*amin} vs {n-2}')
check('total cases 153', total == 153, f'total={total}')
# pigeonhole derivation: non-edge, deg>=7 each inside n-2 others
for n in expect:
    check(f'n={n} pigeon = max(0,7+7-(n-2))',
          sd.pigeon_common(n) == max(0, 14 - (n - 2)))

# ---------- 2. common-neighbour fragment per n ----------
for n, (_, _, _, _, pig, _, _) in expect.items():
    a, b = 4, 5
    pool = IDPool()
    def x(u, v, pool=pool):
        if u > v: u, v = v, u
        return pool.id(('x', u, v))
    clauses, ys = [], []
    for w in range(n):
        if w in (a, b):
            continue
        y = pool.id(('common', a, b, w))
        clauses.append([-y, x(a, w)])
        clauses.append([-y, x(b, w)])
        clauses.append([y, -x(a, w), -x(b, w)])
        ys.append(y)
    if pig > 0:
        clauses += CardEnc.atleast(lits=ys, bound=pig, vpool=pool,
                                   encoding=EncType.seqcounter).clauses
    sels = [pool.id(('common4sel', a, b, i)) for i in range(4 - pig)]
    for sel in sels:
        clauses.append([-sel, -x(a, b)])
    clauses += CardEnc.atleast(lits=ys + sels, bound=4, vpool=pool,
                               encoding=EncType.seqcounter).clauses
    solver = Cadical195(bootstrap_with=clauses)
    bad = tested = 0
    m = len(ys)
    for edge in (0, 1):
        for k in range(0, m + 1):
            subsets = (itertools.combinations(range(m), k) if k <= 6
                       else [tuple(range(k))])
            for S in subsets:
                assum = [x(a, b) if edge else -x(a, b)]
                assum += [ys[i] if i in S else -ys[i] for i in range(m)]
                expect_sat = (k >= 4) if edge else (k >= pig)
                tested += 1
                if solver.solve(assumptions=assum) != expect_sat:
                    bad += 1
    solver.delete()
    check(f'n={n} common fragment exhaustive ({tested} sets, '
          f'{4-pig} slacks): edge=>k>=4, non-edge=>k>={pig}',
          bad == 0, f'bad={bad}')

# ---------- 3. real builds, alpha_min, deg3=7 ----------
builds = {}
for n, (amin, amax, _, _, pig, _, _) in expect.items():
    pool, x, clauses = sd.build(n, 7, alpha_max=amin,
                                independent_set_size=amin)
    builds[n] = (pool, x, clauses)
    cs = {tuple(c) for c in clauses}
    print(f'  build n={n} alpha={amin} deg3=7: vars={pool.top} '
          f'clauses={len(clauses)}')
    claw_ok = all(tuple([-x(u, v)]) in cs
                  for u, v in [(0, 1), (0, 2), (1, 2)]) and \
              all(tuple([x(3, u)]) in cs for u in (0, 1, 2))
    check(f'n={n} real build claw units', claw_ok)
    pref_ok = all((tuple([x(v, 3)]) in cs) == (v <= 7) and
                  (tuple([-x(v, 3)]) in cs) == (v > 7)
                  for v in range(4, n))
    check(f'n={n} real build centre prefix deg3=7 '
          f'(neighbours 4..7, non-neighbours 8..{n-1})', pref_ok)
    missing = 0
    for a, b in itertools.combinations(range(n), 2):
        for w in range(n):
            if w in (a, b):
                continue
            y = pool.id(('common', a, b, w))
            for c in ([-y, x(a, w)], [-y, x(b, w)],
                      [y, -x(a, w), -x(b, w)]):
                if tuple(c) not in cs:
                    missing += 1
        for i in range(4 - pig):
            sel = pool.id(('common4sel', a, b, i))
            if tuple([-sel, -x(a, b)]) not in cs:
                missing += 1
    check(f'n={n} real build common y-defs + {4-pig} sel clauses '
          f'verbatim, all pairs', missing == 0, f'missing={missing}')
    # Prop 3.10 clauses verbatim for t=3 (new) and t=amin, all v,
    # first few S each; ind id = cnt[v][n-1][t+5]
    miss310 = 0
    for v in range(n):
        others = [u for u in range(n) if u != v]
        for t in {3, amin}:
            ind = pool.id(('cnt', v, n - 1, t + 5))
            for S in list(itertools.combinations(others, t))[:20]:
                cl = [ind] + [-x(v, u) for u in S] + \
                     [x(u, w) for u, w in itertools.combinations(S, 2)]
                if tuple(cl) not in cs:
                    miss310 += 1
    check(f'n={n} real build Prop3.10 t=3 and t={amin} clauses verbatim',
          miss310 == 0, f'missing={miss310}')
    check(f'n={n} ind[v][alpha_max+5]=ind[v][{amax+5}] index exists '
          f'(<= n-1={n-1})', amax + 5 <= n - 1)

# alpha_max build for n=17 (largest t range / class slacks smallest)
pool, x, clauses = sd.build(17, 14, alpha_max=10, independent_set_size=10)
cs = {tuple(c) for c in clauses}
print(f'  build n=17 alpha=10 deg3=14: vars={pool.top} '
      f'clauses={len(clauses)}')
miss = 0
for v in range(17):
    others = [u for u in range(17) if u != v]
    for t in (3, 10):
        ind = pool.id(('cnt', v, 16, t + 5))
        for S in list(itertools.combinations(others, t))[:20]:
            cl = [ind] + [-x(v, u) for u in S] + \
                 [x(u, w) for u, w in itertools.combinations(S, 2)]
            if tuple(cl) not in cs:
                miss += 1
check('n=17 alpha=10 real build Prop3.10 t=3 and t=10 clauses verbatim',
      miss == 0, f'missing={miss}')
pref_ok = all((tuple([x(v, 3)]) in cs) == (v <= 14) and
              (tuple([-x(v, 3)]) in cs) == (v > 14)
              for v in range(4, 17))
check('n=17 deg3=14 centre prefix neighbours 4..14 (11=14-3), '
      'non-neighbours 15,16', pref_ok)

# ---------- 4. degree indicator DP from real n=14 build ----------
pool, x, clauses = builds[14]
n, v, m = 14, 7, 13
lits = [x(v, u) for u in range(n) if u != v]
cnt = {(i, t): pool.id(('cnt', v, i, t))
       for i in range(m + 1) for t in range(m + 1)}
allowed = set(cnt.values()) | set(lits)
dp = [c for c in clauses if all(abs(l) in allowed for l in c)
      and any(abs(l) in set(cnt.values()) for l in c)]
solver = Cadical195(bootstrap_with=dp)
bad = 0
for d in range(0, n):
    base = [lits[i] if i < d else -lits[i] for i in range(m)]
    for t in range(1, n):
        ind = cnt[m, t]
        if solver.solve(assumptions=base + [-ind]) != (t > d):
            bad += 1
        if solver.solve(assumptions=base + [ind]) != (t <= d):
            bad += 1
solver.delete()
check('ind[v][t] <=> deg(v)>=t all d,t (real DP, n=14)', bad == 0,
      f'bad={bad} dp_clauses={len(dp)}')

# ---------- 5. pattern lex ----------
pv, pw = list(range(1, 5)), list(range(5, 9))
lex_clauses = []
for bv in range(16):
    for bw in range(16):
        if bv >= bw:
            continue
        lex_clauses.append(
            [(-pv[i] if (bv >> i) & 1 else pv[i]) for i in range(4)] +
            [(-pw[i] if (bw >> i) & 1 else pw[i]) for i in range(4)])
# note: clause literal order differs from build (interleaved) but the
# set of literals is the same; check semantics only
bad = 0
for bv in range(16):
    for bw in range(16):
        assign = {pv[i]: bool((bv >> i) & 1) for i in range(4)}
        assign.update({pw[i]: bool((bw >> i) & 1) for i in range(4)})
        sat = all(any(assign[abs(l)] == (l > 0) for l in c)
                  for c in lex_clauses)
        if sat != (bv >= bw):
            bad += 1
check('lex clauses <=> bits_v>=bits_w, 256 pairs (bit3=centre=MSB)',
      bad == 0, f'bad={bad}')

# ---------- 6. class slack fragment ----------
for n, (amin, amax, _, _, _, _, _) in expect.items():
    for alpha in {amin, amax}:
        pool = IDPool()
        edge_v = pool.id('edge')
        lits = [pool.id(('c', w)) for w in range(n - 2)]
        aux = [pool.id(('slack', i)) for i in range((n - 2) - alpha)]
        clauses = [[-edge_v, s_] for s_ in aux]
        clauses += CardEnc.atmost(lits=lits + aux, bound=n - 2,
                                  vpool=pool,
                                  encoding=EncType.seqcounter).clauses
        solver = Cadical195(bootstrap_with=clauses)
        bad = 0
        for edge in (0, 1):
            for k in range(0, n - 1):
                assum = [edge_v if edge else -edge_v]
                assum += [lits[i] if i < k else -lits[i]
                          for i in range(n - 2)]
                if solver.solve(assumptions=assum) != \
                        ((k <= alpha) if edge else True):
                    bad += 1
        solver.delete()
        check(f'n={n} class slack alpha={alpha}: edge=>class<={alpha}, '
              f'non-edge unrestricted', bad == 0, f'bad={bad}')

# ---------- 7. symmetry compatibility, constructive ----------
rng = random.Random(6287)
bad = 0
for trial in range(3000):
    n = rng.choice([14, 15, 16, 17])
    adj = [[False] * n for _ in range(n)]
    def set_e(u, v, val):
        adj[u][v] = adj[v][u] = val
    for u, v in itertools.combinations(range(n), 2):
        set_e(u, v, rng.random() < 0.5)
    for u, v in [(0, 1), (0, 2), (1, 2)]:
        set_e(u, v, False)
    for u in (0, 1, 2):
        set_e(3, u, True)
    deg = [sum(row) for row in adj]
    # permute leaves by degree desc (stable), centre fixed
    leaves = sorted([0, 1, 2], key=lambda u: -deg[u])
    # pattern of rest vertices towards relabelled claw
    def pattern(v):
        return sum((1 << i) for i, u in enumerate(leaves + [3])
                   if adj[v][u])
    rest = sorted(range(4, n), key=lambda v: -pattern(v))
    order = leaves + [3] + rest          # new label i = old order[i]
    nadj = [[adj[order[i]][order[j]] for j in range(n)] for i in range(n)]
    ndeg = [sum(row) for row in nadj]
    if not (ndeg[0] >= ndeg[1] >= ndeg[2]):
        bad += 1; continue
    pats = [sum((1 << i) for i in range(4) if nadj[v][i])
            for v in range(4, n)]
    if pats != sorted(pats, reverse=True):
        bad += 1; continue
    d3 = ndeg[3]
    if any(nadj[v][3] != (v <= d3) for v in range(4, n)):
        bad += 1; continue
    if any(nadj[u][v] for u, v in [(0, 1), (0, 2), (1, 2)]) or \
       not all(nadj[3][u] for u in (0, 1, 2)):
        bad += 1
check('symmetry compatibility constructive (3000 random claw graphs): '
      'leaf degree order + pattern order + centre prefix simultaneously '
      'achievable', bad == 0, f'bad={bad}')

# ---------- 8. source checks ----------
src = open('solve_deg7.py').read()
check('source degree atleast bound=7', 'atleast(lits=inc, bound=7' in src)
check('source degree atmost bound=n-3', 'atmost(lits=inc, bound=n - 3' in src)
check('source Prop3.10 t range starts at 3',
      'for t in range(3, alpha_max + 1)' in src)
check('source no degree order of rest (only leaves 0,1 / 1,2)',
      'for v, w in [(0, 1), (1, 2)]' in src)
check('source common slacks 4-pig', 'range(4 - pig)' in src)
check('source Turan computed, values 73/84/96/108',
      [sd.turan(n) for n in (14, 15, 16, 17)] == [73, 84, 96, 108])
# CardEnc bounds non-degenerate for every case
deg_ok = True
for n, (amin, amax, dmin, dmax, pig, tur, _) in expect.items():
    bounds = [(7, n - 1), (n - 3, n - 1), (4, (n - 2) + (4 - pig)),
              (tur, n * (n - 1) // 2)]
    bounds += [(a, n - 1) for a in range(amin, amax + 1)]          # gv
    bounds += [(n - 2, (n - 2) + ((n - 2) - a))
               for a in range(amin, amax + 1)]                      # class
    bounds += [(d, n - 1) for d in range(dmin, dmax + 1)]           # deg3 eq
    if pig > 0:
        bounds.append((pig, n - 2))
    if not all(0 < b < nl for b, nl in bounds):
        deg_ok = False
check('all CardEnc bounds 0<bound<#lits, all 153 cases', deg_ok)

print('\nRESULT:', 'ALL OK' if not fails else f'FAILURES: {fails}')
sys.exit(1 if fails else 0)
