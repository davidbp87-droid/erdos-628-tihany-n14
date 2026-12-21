"""Exact SAT n=17, Erdos #628 (2,5): double-critical chi=6, omega<=4.

Generalisation of solve_n15.py with n-dependent constants re-derived:
 - 8<=deg<=14 (delta>=8 Lui; deg 16 universal would leave a
   double-critical 5-graph on 16 vertices, excluded by the k<=5
   classification; deg 15=n-2 excluded by the standard fact, noted
   in KPT p.8, that a k-critical graph has no vertex of degree n-2
   -- also derivable from KPT Prop. 3.11);
 - fixed claw centre 3, leaves 0,1,2 (Huang-Yu claw-free case);
 - alpha<=alpha_max, K5-free (omega<=4, KPT);
 - double-critical 4-colourings of G-{a,b} (15 vertices) conditional
   on edge ab, colour classes <=alpha_max, a,b touch every class,
   first-appearance colour symmetry, common neighbour of a,b in
   each class (KPT Cor. 3.1);
 - pattern lex order of vertices 4..16 towards claw (ONLY symmetry
   breaking on rest -- no degree order, cf. n=14 audit), degree
   order of leaves 0>=1>=2 (permute leaves first);
 - centre column prefix units from pattern order + deg(3) case
   (neighbours of 3 among 4..16 are exactly 4..deg3);
 - common neighbours: >=1 for every pair (non-edge: deg>=8 each in
   the 15 remaining vertices, pigeonhole >=1; edge: >=4 by KPT
   Cor. 3.1), >=4 if edge (KPT Cor. 3.1); three slacks bridge
   the 1->4 jump (cf. n=16 audit: slacks = 4 - pigeonhole bound);
 - A(xy)=N(x)\\N[y] != 1 weak form (KPT Props. 3.7/3.8);
 - alpha(N(v))<=deg(v)-5 (KPT Prop. 3.10), encoded for
   t=4..min(9,alpha_max) (t>alpha_max already excluded by alpha cap);
 - m<=108 (Turan T(17,4)=108, K5-free);
 - auxiliary 5-colourings of G-v, classes <=alpha_max, v touches
   all 5 colours, first-appearance symmetry;
 - optional independent set of given size by positions (valid only
   when alpha is exactly that size, documented by caller);
 - CEGIS cuts: 5-colouring partition clauses (chi>=6) and
   6-connectivity cuts (KPT), added only if a candidate appears.
Alpha range for caller: alpha>=3 (BKPS; pigeonhole on an edge
leaving 15 vertices in 4 classes <=alpha in fact forces alpha>=4)
and alpha<=9 (a vertex of a maximum independent set has >=8
neighbours outside it, so alpha<=17-8=9). Cases alpha=3..9,
deg(3)=8..14.
UNSAT + DRAT + exported CNF certifies the (alpha, deg3) case modulo
the cited external necessary conditions.
"""
import argparse, itertools, json, sys, time
sys.path.insert(0, '.')
from graphs import Graph, k_colorable, max_clique_size, independence_number, bad_edges
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

N = 17

def build(deg3, alpha_max, independent_set_size=None):
    n = N
    pool = IDPool()
    def x(u, v):
        if u > v: u, v = v, u
        return pool.id(('x', u, v))
    clauses = []
    for S in itertools.combinations(range(n), 5):  # K5-free
        clauses.append([-x(u, v) for u, v in itertools.combinations(S, 2)])
    for v in range(n):
        inc = [x(v, u) for u in range(n) if u != v]
        clauses += CardEnc.atleast(lits=inc, bound=8, vpool=pool,
                                   encoding=EncType.seqcounter).clauses
        clauses += CardEnc.atmost(lits=inc, bound=14, vpool=pool,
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
    # pattern lex order, vertices 4..16 towards claw {0,1,2,3}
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
    # deg(3)=3 leaves + neighbours among 4..16, prefix v<=deg3)
    for v in range(4, n):
        clauses.append([x(v, 3)] if v <= deg3 else [-x(v, 3)])
    # common neighbours >=1 all pairs, >=4 if edge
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
        clauses += CardEnc.atleast(lits=ys, bound=1, vpool=pool,
                                   encoding=EncType.seqcounter).clauses
        # three slacks: non-edge -> all true -> ys>=1 (pigeonhole);
        # edge -> all false -> ys>=4 (KPT Cor. 3.1). Fewer slacks
        # would wrongly force ys>=2 or >=3 for non-edges
        # (audit 2026-12-21, n=16 case).
        sels = [pool.id(('common4sel', a, b, i)) for i in range(3)]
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
    # N(v) unless deg(v)>=t+5
    for v in range(n):
        others = [u for u in range(n) if u != v]
        for t in range(4, min(9, alpha_max) + 1):
            for S in itertools.combinations(others, t):
                clauses.append([ind[v][t + 5]] + [-x(v, u) for u in S] +
                               [x(u, w) for u, w in
                                itertools.combinations(S, 2)])
    # Turan K5-free m<=108
    alledges = [x(u, v) for u, v in itertools.combinations(range(n), 2)]
    clauses += CardEnc.atmost(lits=alledges, bound=108, vpool=pool,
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

def connectivity_cuts(G):
    n = N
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

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--alpha', type=int, required=True)
    ap.add_argument('--deg3', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--max-iter', type=int, default=100000)
    ap.add_argument('--no-independent-set', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    pool, x, clauses = build(
        args.deg3, alpha_max=args.alpha,
        independent_set_size=None if args.no_independent_set else args.alpha)
    print(f'base vars={pool.top} clauses={len(clauses)} '
          f'built {time.time()-t0:.0f}s', flush=True)
    solver = Cadical195(bootstrap_with=clauses, with_proof=True)
    all_clauses = list(clauses)
    cuts = []
    result = dict(n=N, alpha=args.alpha, deg3=args.deg3, status='timeout',
                  base_clauses=len(clauses), vars=pool.top,
                  independent_set_size=None if args.no_independent_set else args.alpha)
    for it in range(1, args.max_iter + 1):
        sat = solver.solve()
        el = round(time.time() - t0, 1)
        if not sat:
            proof = solver.get_proof() or []
            with open(args.out.replace('.json', '.drat'), 'w') as f:
                f.write('\n'.join(proof) + '\n')
            result.update(status='UNSAT', iterations=it, seconds=el,
                          proof_lines=len(proof), cuts=len(cuts))
            print(f'[{el}s] iter {it} UNSAT proof_lines={len(proof)}', flush=True)
            break
        pos = set(solver.get_model())
        G = Graph(N, [(u, v) for u, v in itertools.combinations(range(N), 2)
                      if x(u, v) in pos])
        col = k_colorable(G, 5)
        ccuts = connectivity_cuts(G)
        if col is None and not ccuts:
            result.update(status='FOUND', iterations=it, seconds=el,
                          edges=G.edges, m=G.m, degrees=G.degrees(),
                          omega=max_clique_size(G),
                          alpha_actual=independence_number(G),
                          bad_edges=bad_edges(G, k=6), cuts=len(cuts))
            print(f'[{el}s] iter {it} FOUND m={G.m}', flush=True)
            break
        if col is not None:
            clause = [x(u, v) for u, v in itertools.combinations(range(N), 2)
                      if col[u] == col[v]]
            solver.add_clause(clause); all_clauses.append(clause); cuts.append(clause)
        for S, A, B in ccuts:
            clause = [x(u, v) for u in A for v in B]
            solver.add_clause(clause); all_clauses.append(clause); cuts.append(clause)
        if it % 20 == 0 or it < 5:
            print(f'[{el}s] iter {it} candidate m={G.m} '
                  f'degs={sorted(G.degrees())} alpha={independence_number(G)} '
                  f'5col={col is not None} conn_cuts={len(ccuts)}', flush=True)
    result['seconds'] = round(time.time() - t0, 1)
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
