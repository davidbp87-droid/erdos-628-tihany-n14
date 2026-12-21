"""Exact SAT, Erdos #628 (2,5), delta>=7 ONLY (no Lui 2008 delta>=8).

Unified generalisation of solve_alpha3_v2.py+cegis_kpt.py (n=14) and
solve_n15.py / solve_n16.py / solve_n17.py to n=14..17 with the
minimum-degree hypothesis weakened from delta>=8 (Lui 2008, unpublished
USRA report) to delta>=7=k+1 (Kawarabayashi-Pedersen-Toft 2010).
Every clause of the delta>=8 encodings was re-checked for hidden use
of delta>=8; the changes are exactly:

 1. Degree lower bound: 7<=deg(v) for every v (was 8).  Upper bound
    unchanged: deg(v)<=n-3 (no vertex of degree n-2 in a k-critical
    graph, KPT p.8 / Prop. 3.11; degree n-1 would leave a
    double-critical 5-graph on n-1 vertices, excluded by the k<=5
    classification).  Neither uses delta>=8.
 2. Claw-centre case split: deg(3) in 7..n-3 (was 8..n-3).  Centre
    column prefix units unchanged in form (neighbours of 3 among
    4..n-1 are exactly 4..deg3; for deg3=7 that is 4..7).
 3. Alpha range: alpha<=n-7 (a vertex of a maximum independent set
    has >=7 neighbours outside it; was alpha<=n-8).  Lower bound by
    pigeonhole on an edge (G-{a,b} 4-colourable, classes independent
    of size <=alpha, so n-2<=4*alpha): alpha>=3 for n=14,
    alpha>=4 for n=15,16,17 (also alpha>=3 by BKPS).  Hence
      n=14: alpha=3..7,  deg3=7..11   (25 cases)
      n=15: alpha=4..8,  deg3=7..12   (30 cases)
      n=16: alpha=4..9,  deg3=7..13   (42 cases)
      n=17: alpha=4..10, deg3=7..14   (56 cases)
    Each case is alpha EXACT: alpha<=alpha_max clauses plus an
    independent set of size alpha_max by positions.  No reliance on
    previously certified smaller alpha (unlike cegis_kpt.py n=14).
 4. Common neighbours, pigeonhole part recomputed with delta>=7:
    for a NON-edge ab, N(a),N(b) are subsets of the n-2 other
    vertices of size >=7, so |N(a) cap N(b)| >= 14-(n-2) = 16-n:
      n=14: >=2,  n=15: >=1,  n=16: >=0,  n=17: >=0 (16-n=-1).
    For an EDGE ab, |N(a) cap N(b)|>=4 by KPT Cor. 3.1 (a KPT
    statement, in the delta>=k+1 regime; unchanged).  Encoding:
    atleast(ys, pigeon) if pigeon>0, plus atleast(ys+sels, 4) with
    (4-pigeon) slacks, each sel -> non-edge.  Edge => sels false =>
    >=4; non-edge => sels may all be true => only >=pigeon forced.
    Slack counts: n=14:2, n=15:3, n=16:4, n=17:4.  (Fewer slacks
    would over-constrain non-edges: the n=16 audit bug of the
    delta>=8 run.)
 5. KPT Prop. 3.10, alpha(N(v))<=deg(v)-5: t-range EXTENDED DOWN.
    With delta>=8 the first violating t was 4 (deg=8 => <=3); with
    deg(v)=7 allowed, alpha(N(v))<=2, so t=3 must be encoded too:
    no independent t-set in N(v) unless deg(v)>=t+5, for
    t=3..alpha_max (t>alpha_max already excluded by the alpha cap;
    ind[v][t+5] exists since t+5<=alpha_max+5<=n-2<n).  The old
    upper truncation t<=min(n-8,alpha_max) is dropped: for
    t=alpha_max=n-7 the clause uses ind[v][n-2], which is false
    since deg<=n-3, correctly forcing alpha(N(v))<=n-8=deg_max-5.

Clauses checked and UNCHANGED (no delta>=8 dependence):
 - K5-free (omega<=4, KPT Prop. 3.1);
 - fixed claw centre 3, leaves 0,1,2 independent (Huang-Yu claw-free
   case; a claw exists in any counterexample);
 - alpha<=alpha_max clauses (case split);
 - double-critical 4-colourings c[a,b] of G-{a,b} conditional on edge
   ab (definition of double-critical), exactly one colour each;
 - colour-class size <=alpha_max conditional on edge (classes are
   independent; slack count (n-2)-alpha_max, formula unchanged,
   values grow with the larger alpha_max);
 - a,b touch every colour class conditional on edge (else colour the
   endpoint missing a colour with it and the other endpoint with a
   5th colour: a 5-colouring of G, contra chi=6);
 - common neighbour of a,b in each colour class conditional on edge
   (KPT Cor. 3.1, unchanged);
 - first-appearance colour symmetry for c[a,b] and gv colourings
   (permute colours; all other constraints colour-symmetric);
 - pattern lex order of vertices 4..n-1 towards the claw, ONLY
   symmetry breaking on the rest (no degree order of the rest, cf.
   the n=14 audit hole), plus leaf degree order deg(0)>=deg(1)>=
   deg(2): permute leaves first, then sort the rest by pattern;
   the two are compatible and neither uses degree bounds;
 - A(xy)=N(x)\\N[y] weak form |A|!=1 when xy edge (KPT Props.
   3.7/3.8, unchanged);
 - m<=T(n,4) Turan, K5-free: n=14:73, 15:84, 16:96, 17:108
   (unchanged; no lower bound on m is encoded);
 - auxiliary 5-colourings gv of G-v, classes <=alpha_max, v touches
   all 5 colours (existence: v has a neighbour u since deg>=7>0,
   4-colour G-{v,u}, give u the 5th colour; touch: else colour v
   with the missed colour, a 5-colouring of G);
 - independent set of size exactly alpha_max by positions (case is
   alpha exact, see 3);
 - degree indicators ind[v][t] <=> deg(v)>=t (exact DP);
 - CEGIS cuts, only if a candidate appears: 5-colouring partition
   clause (chi>=6) and 6-connectivity cuts (KPT; separator S, |S|<=5,
   forcing an edge across the components of G-S).

External necessary conditions relied on (all in the delta>=7 regime,
none of them Lui's delta>=8): omega<=4, deg<=n-3, Cor. 3.1 (edge =>
>=4 common neighbours, one in each colour class), Props. 3.7/3.8,
Prop. 3.10, 6-connectivity (KPT 2010); claw (Huang-Yu); alpha>=3
(BKPS, subsumed by the pigeonhole lower bounds above except n=14
where both give 3); delta>=7 itself (KPT, delta>=k+1).

UNSAT + DRAT + exported CNF certifies the (n, alpha, deg3) case
modulo those cited conditions.  A FOUND candidate is verified
exhaustively in-process (chi exactly, omega, alpha, degrees, bad
edges) before being reported.
"""
import argparse, itertools, json, sys, time
sys.path.insert(0, '.')
from graphs import (Graph, k_colorable, chromatic_number, max_clique_size,
                    independence_number, bad_edges)
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# n -> (alpha_min, alpha_max, deg3_min, deg3_max)
CASES = {14: (3, 7, 7, 11), 15: (4, 8, 7, 12),
         16: (4, 9, 7, 13), 17: (4, 10, 7, 14)}

def turan(n, r=4):
    parts = [n // r + (1 if i < n % r else 0) for i in range(r)]
    return (n * n - sum(p * p for p in parts)) // 2

def pigeon_common(n):
    """|N(a) cap N(b)| lower bound for a non-edge, delta>=7."""
    return max(0, 16 - n)

def build(n, deg3, alpha_max, independent_set_size=None):
    pool = IDPool()
    def x(u, v):
        if u > v: u, v = v, u
        return pool.id(('x', u, v))
    clauses = []
    for S in itertools.combinations(range(n), 5):  # K5-free
        clauses.append([-x(u, v) for u, v in itertools.combinations(S, 2)])
    for v in range(n):
        inc = [x(v, u) for u in range(n) if u != v]
        clauses += CardEnc.atleast(lits=inc, bound=7, vpool=pool,
                                   encoding=EncType.seqcounter).clauses
        clauses += CardEnc.atmost(lits=inc, bound=n - 3, vpool=pool,
                                  encoding=EncType.seqcounter).clauses
    for u, v in [(0, 1), (0, 2), (1, 2)]:
        clauses.append([-x(u, v)])
    for u in (0, 1, 2):
        clauses.append([x(3, u)])
    for S in itertools.combinations(range(n), alpha_max + 1):
        clauses.append([x(u, v) for u, v in itertools.combinations(S, 2)])
    # double-critical colourings
    for a, b in itertools.combinations(range(n), 2):
        rest = [w for w in range(n) if w not in (a, b)]
        c = {(w, col): pool.id(('c', a, b, w, col)) for w in rest for col in range(4)}
        for w in rest:
            clauses.append([c[w, col] for col in range(4)])
            for c1, c2 in itertools.combinations(range(4), 2):
                clauses.append([-c[w, c1], -c[w, c2]])
        for w, z in itertools.combinations(rest, 2):
            for col in range(4):
                clauses.append([-x(a, b), -x(w, z), -c[w, col], -c[z, col]])
        # class size <= alpha_max conditional on edge ab:
        # sum(lits) + sum(aux) <= n-2, edge -> all aux true,
        # #(aux) = (n-2)-alpha_max, so edge -> sum(lits) <= alpha_max
        for col in range(4):
            lits = [c[w, col] for w in rest]
            aux = [pool.id(('slack', a, b, col, i))
                   for i in range((n - 2) - alpha_max)]
            for s_ in aux:
                clauses.append([-x(a, b), s_])
            clauses += CardEnc.atmost(lits=lits + aux, bound=n - 2,
                                      vpool=pool,
                                      encoding=EncType.seqcounter).clauses
            for endpoint in (a, b):
                ys = []
                for w in rest:
                    y = pool.id(('touch', a, b, endpoint, col, w))
                    clauses.append([-y, c[w, col]])
                    clauses.append([-y, x(endpoint, w)])
                    clauses.append([-c[w, col], -x(endpoint, w), y])
                    ys.append(y)
                clauses.append([-x(a, b)] + ys)
        # colour symmetry: first appearance
        for idx, w in enumerate(rest):
            for col in (1, 2, 3):
                clauses.append([-c[w, col]] +
                               [c[z, col - 1] for z in rest[:idx]])
        # KPT Cor 3.1: common neighbour of a,b in each colour class
        for col in range(4):
            zs = []
            for w in rest:
                z = pool.id(('commoncol', a, b, col, w))
                clauses.append([-z, x(a, w)])
                clauses.append([-z, x(b, w)])
                clauses.append([-z, c[w, col]])
                clauses.append([z, -x(a, w), -x(b, w), -c[w, col]])
                zs.append(z)
            clauses.append([-x(a, b)] + zs)
    # pattern lex order, vertices 4..n-1 towards claw {0,1,2,3}
    for v in range(4, n - 1):
        w = v + 1
        pv = [x(v, u) for u in range(4)]
        pw = [x(w, u) for u in range(4)]
        for bits_v in range(16):
            for bits_w in range(16):
                if bits_v >= bits_w: continue
                clause = []
                for i in range(4):
                    clause.append(-pv[i] if (bits_v >> i) & 1 else pv[i])
                    clause.append(-pw[i] if (bits_w >> i) & 1 else pw[i])
                clauses.append(clause)
    # degree indicators ind[v][t] <=> deg(v)>=t; leaf degree order only
    ind = {}
    for v in range(n):
        lits = [x(v, u) for u in range(n) if u != v]
        m = len(lits)
        p = {(i, t): pool.id(('cnt', v, i, t))
             for i in range(m + 1) for t in range(m + 1)}
        clauses.append([p[0, 0]])
        for t in range(1, m + 1):
            clauses.append([-p[0, t]])
        for i in range(m):
            clauses.append([p[i + 1, 0]])
            for t in range(1, m + 1):
                clauses.append([-p[i, t], p[i + 1, t]])
                clauses.append([-lits[i], -p[i, t - 1], p[i + 1, t]])
                clauses.append([-p[i + 1, t], p[i, t], lits[i]])
                clauses.append([-p[i + 1, t], p[i, t], p[i, t - 1]])
        ind[v] = {t: p[m, t] for t in range(1, m + 1)}
    for v, w in [(0, 1), (1, 2)]:  # deg(v)>=deg(w)
        clauses += [[-ind[w][t], ind[v][t]] for t in range(1, n)]
    # centre column prefix units (centre bit = bit 3, most significant;
    # deg(3)=3 leaves + neighbours among 4..n-1, prefix v<=deg3)
    for v in range(4, n):
        clauses.append([x(v, 3)] if v <= deg3 else [-x(v, 3)])
    # common neighbours: >=pigeon_common(n) all pairs (delta>=7
    # pigeonhole for non-edges; KPT Cor. 3.1 >=4 covers edges),
    # >=4 if edge (KPT Cor. 3.1), bridged by (4-pigeon) slacks
    pig = pigeon_common(n)
    for a, b in itertools.combinations(range(n), 2):
        ys = []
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
            clauses.append([-sel, -x(a, b)])  # sel -> non-edge
        clauses += CardEnc.atleast(lits=ys + sels, bound=4, vpool=pool,
                                   encoding=EncType.seqcounter).clauses
    # KPT Props 3.7/3.8 weak form
    auxA = {}
    for xx in range(n):
        for yy in range(n):
            if yy == xx:
                continue
            for w in range(n):
                if w in (xx, yy):
                    continue
                av = pool.id(('Aset', xx, yy, w))
                auxA[xx, yy, w] = av
                clauses.append([-av, x(xx, w)])
                clauses.append([-av, -x(yy, w)])
                clauses.append([av, -x(xx, w), x(yy, w)])
    for xx in range(n):
        for yy in range(n):
            if yy == xx:
                continue
            for zz in range(n):
                if zz in (xx, yy):
                    continue
                clauses.append([-x(xx, yy), -x(xx, zz), x(yy, zz)] +
                               [auxA[xx, yy, w] for w in range(n)
                                if w not in (xx, yy, zz)])
    # KPT Prop 3.10: alpha(N(v))<=deg(v)-5; no independent t-set in
    # N(v) unless deg(v)>=t+5.  t starts at 3 (deg(v)=7 => <=2).
    for v in range(n):
        others = [u for u in range(n) if u != v]
        for t in range(3, alpha_max + 1):
            for S in itertools.combinations(others, t):
                clauses.append([ind[v][t + 5]] + [-x(v, u) for u in S] +
                               [x(u, w) for u, w in
                                itertools.combinations(S, 2)])
    # Turan K5-free m<=T(n,4)
    alledges = [x(u, v) for u, v in itertools.combinations(range(n), 2)]
    clauses += CardEnc.atmost(lits=alledges, bound=turan(n), vpool=pool,
                              encoding=EncType.seqcounter).clauses
    # auxiliary 5-colourings of G-v
    for v in range(n):
        rest = [w for w in range(n) if w != v]
        gc = {(w, col): pool.id(('gv', v, w, col))
              for w in rest for col in range(5)}
        for w in rest:
            clauses.append([gc[w, col] for col in range(5)])
            for c1, c2 in itertools.combinations(range(5), 2):
                clauses.append([-gc[w, c1], -gc[w, c2]])
        for w, z in itertools.combinations(rest, 2):
            for col in range(5):
                clauses.append([-x(w, z), -gc[w, col], -gc[z, col]])
        for col in range(5):
            clauses += CardEnc.atmost(
                lits=[gc[w, col] for w in rest], bound=alpha_max,
                vpool=pool, encoding=EncType.seqcounter).clauses
            ys = []
            for w in rest:
                y = pool.id(('gvtouch', v, col, w))
                clauses.append([-y, gc[w, col]])
                clauses.append([-y, x(v, w)])
                clauses.append([-gc[w, col], -x(v, w), y])
                ys.append(y)
            clauses.append(ys)
        for idx, w in enumerate(rest):
            for col in (1, 2, 3, 4):
                clauses.append([-gc[w, col]] +
                               [gc[z, col - 1] for z in rest[:idx]])
    if independent_set_size is not None:
        sz = independent_set_size
        pos = {(i, v): pool.id(('ipos', i, v))
               for i in range(sz) for v in range(n)}
        for i in range(sz):
            clauses.append([pos[i, v] for v in range(n)])
            for u, v in itertools.combinations(range(n), 2):
                clauses.append([-pos[i, u], -pos[i, v]])
        for i in range(sz - 1):
            for v in range(n):
                for u in range(v + 1):
                    clauses.append([-pos[i, v], -pos[i + 1, u]])
        for i, j in itertools.combinations(range(sz), 2):
            for u, v in itertools.combinations(range(n), 2):
                clauses.append([-pos[i, u], -pos[j, v], -x(u, v)])
    inc = [x(3, u) for u in range(n) if u != 3]
    clauses += CardEnc.equals(lits=inc, bound=deg3, vpool=pool,
                              encoding=EncType.seqcounter).clauses
    return pool, x, clauses

def connectivity_cuts(n, G):
    adj = {v: set() for v in range(n)}
    for u, v in G.edges:
        adj[u].add(v); adj[v].add(u)
    cuts = []
    for s in range(0, 6):
        for S in itertools.combinations(range(n), s):
            rest = [v for v in range(n) if v not in S]
            seen = {rest[0]}; stack = [rest[0]]
            while stack:
                u = stack.pop()
                for w in adj[u]:
                    if w not in S and w not in seen:
                        seen.add(w); stack.append(w)
            if len(seen) < len(rest):
                A = sorted(seen); B = [v for v in rest if v not in seen]
                cuts.append((S, A, B))
    cuts.sort(key=lambda t: len(t[0]))
    kept = []
    for S, A, B in cuts:
        if any(set(kS) <= set(S) and set(kA) == set(A) for kS, kA, kB in kept):
            continue
        kept.append((S, A, B))
    return kept

def verify_candidate(n, G):
    """Exhaustive independent verification of a FOUND candidate."""
    chi, _ = chromatic_number(G, lo=1, hi=n)
    bad = bad_edges(G, k=6)
    return dict(chi=chi, omega=max_clique_size(G),
                alpha_actual=independence_number(G),
                degrees=G.degrees(), m=G.m, bad_edges=bad,
                is_counterexample=(chi == 6 and max_clique_size(G) <= 5
                                   and len(bad) == 0))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, required=True, choices=sorted(CASES))
    ap.add_argument('--alpha', type=int, required=True)
    ap.add_argument('--deg3', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--max-iter', type=int, default=100000)
    args = ap.parse_args()
    n = args.n
    amin, amax, dmin, dmax = CASES[n]
    assert amin <= args.alpha <= amax, (n, args.alpha, CASES[n])
    assert dmin <= args.deg3 <= dmax, (n, args.deg3, CASES[n])
    t0 = time.time()
    pool, x, clauses = build(n, args.deg3, alpha_max=args.alpha,
                             independent_set_size=args.alpha)
    print(f'n={n} alpha={args.alpha} deg3={args.deg3} base '
          f'vars={pool.top} clauses={len(clauses)} '
          f'built {time.time()-t0:.0f}s', flush=True)
    solver = Cadical195(bootstrap_with=clauses, with_proof=True)
    all_clauses = list(clauses)
    cuts = []
    result = dict(n=n, alpha=args.alpha, deg3=args.deg3, status='timeout',
                  delta_min=7, base_clauses=len(clauses), vars=pool.top,
                  independent_set_size=args.alpha,
                  pigeon_common=pigeon_common(n), turan=turan(n))
    for it in range(1, args.max_iter + 1):
        sat = solver.solve()
        el = round(time.time() - t0, 1)
        if not sat:
            proof = solver.get_proof() or []
            with open(args.out.replace('.json', '.drat'), 'w') as f:
                f.write('\n'.join(proof) + '\n')
            result.update(status='UNSAT', iterations=it, seconds=el,
                          proof_lines=len(proof), cuts=len(cuts))
            print(f'[{el}s] iter {it} UNSAT proof_lines={len(proof)}',
                  flush=True)
            break
        pos = set(solver.get_model())
        G = Graph(n, [(u, v) for u, v in itertools.combinations(range(n), 2)
                      if x(u, v) in pos])
        col = k_colorable(G, 5)
        ccuts = connectivity_cuts(n, G)
        if col is None and not ccuts:
            ver = verify_candidate(n, G)
            result.update(status='FOUND', iterations=it, seconds=el,
                          edges=G.edges, cuts=len(cuts), **ver)
            print(f'[{el}s] iter {it} FOUND m={G.m} verify={ver}',
                  flush=True)
            break
        if col is not None:
            clause = [x(u, v) for u, v in itertools.combinations(range(n), 2)
                      if col[u] == col[v]]
            solver.add_clause(clause); all_clauses.append(clause)
            cuts.append(clause)
        for S, A, B in ccuts:
            clause = [x(u, v) for u in A for v in B]
            solver.add_clause(clause); all_clauses.append(clause)
            cuts.append(clause)
        if it % 20 == 0 or it < 5:
            print(f'[{el}s] iter {it} candidate m={G.m} '
                  f'degs={sorted(G.degrees())} '
                  f'alpha={independence_number(G)} '
                  f'5col={col is not None} conn_cuts={len(ccuts)}',
                  flush=True)
    result['seconds'] = round(time.time() - t0, 1)
    result['solve_seconds'] = result['seconds']
    cnf_path = args.out.replace('.json', '.cnf')
    with open(cnf_path, 'w') as f:
        f.write(f'p cnf {pool.top} {len(all_clauses)}\n')
        for cl in all_clauses:
            f.write(' '.join(map(str, cl)) + ' 0\n')
    result['cnf'] = cnf_path
    result['cnf_clauses'] = len(all_clauses)
    json.dump(result, open(args.out, 'w'), indent=1)
    print({k: v for k, v in result.items() if k != 'edges'}, flush=True)

if __name__ == '__main__':
    main()
