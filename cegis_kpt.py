"""CEGIS exact alpha=4/5 n=14 with KPT extra clauses: base encoding
(no partition clauses) + iteratively added violated partition clauses
from 5-colourings of candidates. UNSAT + exported CNF (base + cuts)
+ DRAT proof certifies the case; each cut is a partition clause of
the exact encoding. Usage:
  cegis_kpt.py --alpha 4 --deg3 8 --out results/alpha4cegis_deg8.json
Independent-set existence size=alpha assumes alpha<alpha already
certified (alpha=3 for alpha=4; alpha<=4 for alpha=5)."""
import argparse, itertools, json, sys, time
sys.path.insert(0, '.')
from solve_alpha3_v2 import build, n
from graphs import Graph, k_colorable, max_clique_size, independence_number, bad_edges
from pysat.solvers import Cadical195

ap = argparse.ArgumentParser()
ap.add_argument('--alpha', type=int, required=True)
ap.add_argument('--deg3', type=int, required=True)
ap.add_argument('--out', required=True)
ap.add_argument('--max-iter', type=int, default=100000)
args = ap.parse_args()
t0 = time.time()
pool, x, clauses, _ = build(args.deg3, alpha_max=args.alpha,
                            partitions=False, degree_order_rest=False,
                            extra_kpt=True,
                            independent_set_size=args.alpha)
print(f'base vars={pool.top} clauses={len(clauses)}', flush=True)
solver = Cadical195(bootstrap_with=clauses, with_proof=True)
all_clauses = list(clauses)
cuts = []
result = dict(n=n, alpha=args.alpha, deg3=args.deg3, status='timeout',
              base_clauses=len(clauses), vars=pool.top)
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
    G = Graph(n, [(u, v) for u, v in itertools.combinations(range(n), 2)
                  if x(u, v) in pos])
    col = k_colorable(G, 5)
    if col is None:
        result.update(status='FOUND', iterations=it, seconds=el,
                      edges=G.edges, m=G.m, degrees=G.degrees(),
                      omega=max_clique_size(G),
                      alpha_actual=independence_number(G),
                      bad_edges=bad_edges(G, k=6), cuts=len(cuts))
        print(f'[{el}s] iter {it} FOUND m={G.m}', flush=True)
        break
    clause = []
    for u, v in itertools.combinations(range(n), 2):
        if col[u] == col[v]:
            clause.append(x(u, v))
    solver.add_clause(clause)
    all_clauses.append(clause)
    cuts.append(clause)
    if it % 20 == 0 or it < 5:
        print(f'[{el}s] iter {it} candidate m={G.m} '
              f'degs={sorted(G.degrees())} cutlen={len(clause)}', flush=True)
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
