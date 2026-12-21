"""Export base CNF (alpha<=4, no partition clauses) + edge-var mapping.
Usage: gen_alpha4_cnf.py DEG3 OUTPREFIX
Writes OUTPREFIX.base.cnf (clauses only, no header) and OUTPREFIX.map.json
{vars, base_clauses, edge_vars: {"u,v": id}}."""
import itertools, json, sys
sys.path.insert(0, '.')
from solve_alpha3_v2 import build, n

deg3 = int(sys.argv[1]); prefix = sys.argv[2]
pool, x, clauses, _ = build(deg3, alpha_max=4, partitions=False,
                            degree_order_rest=False)
with open(prefix + '.base.cnf', 'w') as f:
    for cl in clauses:
        f.write(' '.join(map(str, cl)) + ' 0\n')
mapping = {f'{u},{v}': x(u, v) for u, v in itertools.combinations(range(n), 2)}
json.dump(dict(vars=pool.top, base_clauses=len(clauses), edge_vars=mapping,
               deg3=deg3, alpha_max=4, degree_order_rest=False,
               symmetry='pattern lex order only (+ leaf degree order)'),
          open(prefix + '.map.json', 'w'), indent=1)
print(f'deg3={deg3} vars={pool.top} base_clauses={len(clauses)}')
