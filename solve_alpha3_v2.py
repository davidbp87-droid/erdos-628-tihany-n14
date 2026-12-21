"""Exact SAT n=14, alpha=3, v2: symmetry breaking + degree ordering +
connectivity CEGIS cuts + optional DRAT proof + CNF export.

Base encoding as sat_alpha3.py (K5-free, 8<=deg<=11, fixed claw,
double-critical 4-colourings, alpha<=3, all 3,3,3,3,2 partition clauses).
Additions (all valid for a noncomplete double-critical 6-chromatic G):
 - pattern lex-order of vertices 4..13 w.r.t. claw {0,1,2,3}
   (permute 4..13 freely once claw fixed);
 - deg(4)>=deg(5)>=...>=deg(13) and deg(0)>=deg(1)>=deg(2)
   (permute leaves / rest);
 - optional case split deg(3)=d;
 - 6-connectivity enforced by CEGIS cuts: if candidate G-S disconnected
   for some |S|<=5, add clause forcing an edge across the partition.
UNSAT (with DRAT proof + exported CNF) certifies: no counterexample
n=14, alpha=3 (modulo cited necessary conditions in README).
"""
import argparse, itertools, json, sys, time
sys.path.insert(0, '.')
from graphs import Graph, k_colorable, max_clique_size, independence_number, bad_edges
from pysat.solvers import Cadical195, Cadical300, Kissat404, Glucose42
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

SOLVERS = {'cadical195': Cadical195, 'cadical300': Cadical300,
           'kissat': Kissat404, 'glucose': Glucose42}
n = 14

def build(deg3=None, alpha_max=3, partitions=True, deg0=None, m_max=None, m_min=None, deg_max=11, degree_order_rest=True, extra_kpt=False, independent_set_size=None):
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
        clauses += CardEnc.atmost(lits=inc, bound=deg_max, vpool=pool,
                                  encoding=EncType.seqcounter).clauses
    for u, v in [(0, 1), (0, 2), (1, 2)]:
        clauses.append([-x(u, v)])
    for u in (0, 1, 2):
        clauses.append([x(3, u)])
    for S in itertools.combinations(range(n), alpha_max + 1):  # alpha<=alpha_max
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
        if alpha_max in (3, 4, 5):
            # If ab is an edge, the 4-colouring of G-{a,b} has class sizes
            # exactly 3,3,3,3 (12 vertices, classes independent, alpha=3),
            # and a,b each have a neighbour in every colour class (else
            # a 5-colouring of G extends). Conditional cardinality:
            # atmost 3 of c[*][col] when x(a,b): atmost(lits + 9 copies of
            # -x(a,b) as distinct aux equal to -x(a,b), bound 12) is messy;
            # use selector: atmost(lits, 3) OR -x(a,b) via CardEnc on
            # lits+[sel] bound 4 where sel <-> -x(a,b) is enforced only
            # one way: sel true whenever -x(a,b)?? We need: x(a,b) ->
            # sum<=3. Equivalent sum <= 3 + 9*(1-x(a,b)).
            # Encode with 9 aux vars each implied by -x(a,b):
            for col in range(4):
                lits = [c[w, col] for w in rest]
                aux = [pool.id(('slack', a, b, col, i)) for i in range(12 - alpha_max)]
                for s_ in aux:
                    clauses.append([-x(a, b), s_])  # x(a,b) -> s_ (slack consumed)
                clauses += CardEnc.atmost(lits=lits + aux, bound=12,
                                          vpool=pool,
                                          encoding=EncType.seqcounter).clauses
                # a,b touch every colour class
                for endpoint in (a, b):
                    ys = []
                    for w in rest:
                        y = pool.id(('touch', a, b, endpoint, col, w))
                        clauses.append([-y, c[w, col]])
                        clauses.append([-y, x(endpoint, w)])
                        clauses.append([-c[w, col], -x(endpoint, w), y])
                        ys.append(y)
                    clauses.append([-x(a, b)] + ys)
        if extra_kpt:
            # colour symmetry: first appearance of colours 1,2,3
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
    # partition clauses 3,3,3,3,2
    fixed_edges = {(0, 3), (1, 3), (2, 3)}
    fixed_non = {(0, 1), (0, 2), (1, 2)}
    cnt = 0
    def triples(remaining, chosen):
        if not remaining:
            yield chosen; return
        a = remaining[0]; rest = remaining[1:]
        for b, c in itertools.combinations(rest, 2):
            yield from triples([v for v in rest if v not in (b, c)],
                               chosen + [(a, b, c)])
    for pair in (itertools.combinations(range(n), 2) if partitions else []):
        remaining = [v for v in range(n) if v not in pair]
        for trip in triples(remaining, []):
            clause = []; bad = False
            for cls in [pair] + trip:
                for u, v in itertools.combinations(sorted(cls), 2):
                    if (u, v) in fixed_edges:
                        bad = True; break
                    if (u, v) in fixed_non:
                        continue
                    clause.append(x(u, v))
                if bad: break
            if not bad:
                clauses.append(clause); cnt += 1
    # symmetry: pattern of v>=4 towards claw, lex nonincreasing in v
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
    # degree ordering
    # unary prefix-count indicators: ind[v][t] <=> deg(v) >= t (t=1..13)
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
    def deg_geq(v, w):
        return [[-ind[w][t], ind[v][t]] for t in range(1, n)]
    if degree_order_rest:
        for v in range(4, n - 1):
            clauses += deg_geq(v, v + 1)
    clauses += deg_geq(0, 1); clauses += deg_geq(1, 2)
    if extra_kpt:
        # centre column units: pattern lex order, centre bit most
        # significant, so centre neighbours in 4..13 form a prefix
        if deg3 is not None:
            for v in range(4, n):
                clauses.append([x(v, 3)] if v <= deg3 else [-x(v, 3)])
        # |N(a) cap N(b)| >= 4 for all pairs (KPT Cor 3.1 for edges;
        # pigeonhole deg>=8 in 12 vertices for non-edges)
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
            clauses += CardEnc.atleast(lits=ys, bound=4, vpool=pool,
                                       encoding=EncType.seqcounter).clauses
        # KPT Props 3.7/3.8 weak form: A(xy)=N(x)\\N[y] not of size 1;
        # y,z in N(x), yz non-edge => another w in N(x) non-adjacent to y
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
        # KPT Prop 3.10: alpha(N(v)) <= deg(v)-5; deg(v)=8 => <=3
        for v in range(n):
            others = [u for u in range(n) if u != v]
            for S in itertools.combinations(others, 4):
                clauses.append([ind[v][9]] + [-x(v, u) for u in S] +
                               [x(u, w) for u, w in
                                itertools.combinations(S, 2)])
        # Turan K5-free: m <= 73
        alledges = [x(u, v) for u, v in itertools.combinations(range(n), 2)]
        clauses += CardEnc.atmost(lits=alledges, bound=73, vpool=pool,
                                  encoding=EncType.seqcounter).clauses
        # auxiliary 5-colourings of G-v: classes <=alpha_max, v touches
        # all 5 colours, first-appearance colour symmetry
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
        # existence of an independent set of given size, by positions
        # (only valid combined with a certificate that alpha < size is
        # already excluded; caller documents this)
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
    if deg3 is not None:
        inc = [x(3, u) for u in range(n) if u != 3]
        clauses += CardEnc.equals(lits=inc, bound=deg3, vpool=pool,
                                  encoding=EncType.seqcounter).clauses
    if deg0 is not None:
        inc = [x(0, u) for u in range(n) if u != 0]
        clauses += CardEnc.equals(lits=inc, bound=deg0, vpool=pool,
                                  encoding=EncType.seqcounter).clauses
    if m_max is not None or m_min is not None:
        alledges = [x(u, v) for u, v in itertools.combinations(range(n), 2)]
        if m_max is not None:
            clauses += CardEnc.atmost(lits=alledges, bound=m_max, vpool=pool,
                                      encoding=EncType.seqcounter).clauses
        if m_min is not None:
            clauses += CardEnc.atleast(lits=alledges, bound=m_min, vpool=pool,
                                      encoding=EncType.seqcounter).clauses
    return pool, x, clauses, cnt

def connectivity_cuts(G):
    """All minimal partitions A|B with G-(V\\A\\B) disconnected, |S|<=5.
    Return list of clauses (edge across A-B)."""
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
    # keep only inclusion-minimal S cuts to limit clause count
    cuts.sort(key=lambda t: len(t[0]))
    kept = []
    for S, A, B in cuts:
        if any(set(kS) <= set(S) and set(kA) == set(A) for kS, kA, kB in kept):
            continue
        kept.append((S, A, B))
    return kept

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--deg3', type=int, default=None)
    ap.add_argument('--deg0', type=int, default=None)
    ap.add_argument('--m-max', type=int, default=None)
    ap.add_argument('--m-min', type=int, default=None)
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--time-limit', type=float, default=1800)
    ap.add_argument('--out', required=True)
    ap.add_argument('--proof', action='store_true')
    ap.add_argument('--deg-max', type=int, default=11)
    ap.add_argument('--no-degree-order-rest', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    pool, x, clauses, npart = build(args.deg3, deg0=args.deg0, m_max=args.m_max, m_min=args.m_min, deg_max=args.deg_max, degree_order_rest=not args.no_degree_order_rest)
    print(f'built clauses={len(clauses)} partitions={npart} vars={pool.top} '
          f'in {time.time()-t0:.0f}s', flush=True)
    solver = SOLVERS[args.solver](bootstrap_with=clauses,
                                  with_proof=args.proof)
    all_clauses = list(clauses)
    result = dict(n=n, alpha=3, deg3=args.deg3, deg_max=args.deg_max, degree_order_rest=not args.no_degree_order_rest, deg0=args.deg0, m_max=args.m_max, m_min=args.m_min, solver=args.solver,
                  status='timeout', partitions=npart, base_clauses=len(clauses))
    it = 0
    while time.time() - t0 < args.time_limit:
        it += 1
        # pysat interrupt via timer is unreliable for cadical; rely on
        # external timeout. solve() blocks.
        sat = solver.solve()
        elapsed = round(time.time() - t0, 1)
        print(f'[{elapsed}s] iter {it} sat={sat}', flush=True)
        if not sat:
            result.update(status='UNSAT', iterations=it, seconds=elapsed)
            if args.proof:
                proof = solver.get_proof() or []
                with open(args.out.replace('.json', '.drat'), 'w') as f:
                    f.write('\n'.join(proof) + '\n')
                result['proof_lines'] = len(proof)
            break
        pos = set(solver.get_model())
        G = Graph(n, [(u, v) for u, v in itertools.combinations(range(n), 2)
                      if x(u, v) in pos])
        cuts = connectivity_cuts(G)
        print(f'  candidate m={G.m} degs={sorted(G.degrees())} '
              f'conn_cuts={len(cuts)}', flush=True)
        if not cuts:
            result.update(status='FOUND', iterations=it, seconds=elapsed,
                          edges=G.edges, m=G.m, degrees=G.degrees(),
                          omega=max_clique_size(G),
                          alpha_actual=independence_number(G),
                          bad_edges=bad_edges(G, k=6),
                          five_colorable=k_colorable(G, 5) is not None)
            break
        for S, A, B in cuts:
            clause = [x(u, v) for u in A for v in B]
            solver.add_clause(clause); all_clauses.append(clause)
        result['conn_cuts_total'] = result.get('conn_cuts_total', 0) + len(cuts)
    result['seconds'] = round(time.time() - t0, 1)
    # export CNF (all clauses incl. CEGIS cuts) for proof checking
    cnf_path = args.out.replace('.json', '.cnf')
    with open(cnf_path, 'w') as f:
        f.write(f'p cnf {pool.top} {len(all_clauses)}\n')
        for cl in all_clauses:
            f.write(' '.join(map(str, cl)) + ' 0\n')
    result['cnf'] = cnf_path; result['cnf_clauses'] = len(all_clauses)
    json.dump(result, open(args.out, 'w'), indent=1)
    print({k: v for k, v in result.items() if k != 'edges'}, flush=True)

if __name__ == '__main__':
    main()
