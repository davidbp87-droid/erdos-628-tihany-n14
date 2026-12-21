"""Export base CNF (alpha<=5, no partition clauses) + edge-var mapping.
Repaired symmetry: pattern lex order only (+ leaf degree order), no
degree order on vertices 4..13. Usage: gen_alpha5_cnf.py DEG3 OUTPREFIX
Writes OUTPREFIX.base.cnf and OUTPREFIX.map.json."""
import itertools, json, sys
sys.path.insert(0, '.')
from solve_alpha3_v2 import build, n

deg3 = int(sys.argv[1]); prefix = sys.argv[2]
pool, x, clauses, _ = build(deg3, alpha_max=5, partitions=False,
                            degree_order_rest=False, extra_kpt=True,
                            independent_set_size=5)
with open(prefix + '.base.cnf', 'w') as f:
    for cl in clauses:
        f.write(' '.join(map(str, cl)) + ' 0\n')
mapping = {f'{u},{v}': x(u, v) for u, v in itertools.combinations(range(n), 2)}
json.dump(dict(vars=pool.top, base_clauses=len(clauses), edge_vars=mapping,
               deg3=deg3, alpha_max=5, degree_order_rest=False,
               extra_kpt=True, independent_set_size=5,
               symmetry='pattern lex order only (+ leaf degree order, '
                        'colour first-appearance)'),
          open(prefix + '.map.json', 'w'), indent=1)
print(f'deg3={deg3} vars={pool.top} base_clauses={len(clauses)}')
