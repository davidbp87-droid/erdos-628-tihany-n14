"""Adversarial audit: pattern-lex + degree-order symmetry breaking in
solve_alpha3_v2.py cannot in general be satisfied simultaneously.

Find a graph satisfying the elementary necessary conditions used in the
encoding (K5-free, 8<=deg<=11, fixed claw 0,1,2 centre 3, alpha<=3)
in which vertex 4 has unique-max claw pattern 1111 and degree 8,
vertex 13 has unique-min pattern 0000 and degree 11, and all other
rest vertices have degree 9 or 10 and pattern strictly between.
Then any permutation of 4..13 sorting patterns descending puts 4 first
and 13 last, while any sorting degrees descending puts 13 first and 4
last: no isomorphic copy (claw fixed pointwise; leaf permutations do
not change patterns 1111/0000) satisfies both orderings.
Hence the two symmetry breakings together are NOT valid unless the
remaining conditions (double-criticality + chi>=6) provably force
pattern/degree monotonicity -- no such argument is given.
"""
import itertools, sys
sys.path.insert(0, '.')
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

n = 14
pool = IDPool()
def x(u, v):
    if u > v: u, v = v, u
    return pool.id(('x', u, v))
clauses = []
for S in itertools.combinations(range(n), 5):
    clauses.append([-x(u, v) for u, v in itertools.combinations(S, 2)])
for v in range(n):
    inc = [x(v, u) for u in range(n) if u != v]
    if v == 4:
        clauses += CardEnc.equals(lits=inc, bound=8, vpool=pool, encoding=EncType.seqcounter).clauses
    elif v == 13:
        clauses += CardEnc.equals(lits=inc, bound=9, vpool=pool, encoding=EncType.seqcounter).clauses
    elif 5 <= v <= 12:
        clauses += CardEnc.atleast(lits=inc, bound=9, vpool=pool, encoding=EncType.seqcounter).clauses
        clauses += CardEnc.atmost(lits=inc, bound=11, vpool=pool, encoding=EncType.seqcounter).clauses
    else:
        clauses += CardEnc.atleast(lits=inc, bound=8, vpool=pool, encoding=EncType.seqcounter).clauses
        clauses += CardEnc.atmost(lits=inc, bound=11, vpool=pool, encoding=EncType.seqcounter).clauses
for u, v in [(0,1),(0,2),(1,2)]:
    clauses.append([-x(u,v)])
for u in (0,1,2):
    clauses.append([x(3,u)])
for S in itertools.combinations(range(n), 4):  # alpha<=3
    clauses.append([x(u,v) for u,v in itertools.combinations(S,2)])
# patterns
for u in range(4):
    clauses.append([x(4,u)])       # pattern 1111
    clauses.append([-x(13,u)])     # pattern 0000
for v in range(5,13):              # pattern not 1111, not 0000
    clauses.append([-x(v,u) for u in range(4)])
    clauses.append([x(v,u) for u in range(4)])

s = Cadical195(bootstrap_with=clauses)
print('sat=', s.solve())
if s.get_model():
    pos = set(s.get_model())
    edges = [(u,v) for u,v in itertools.combinations(range(n),2) if x(u,v) in pos]
    deg = [sum(1 for a,b in edges if a==v or b==v) for v in range(n)]
    pat = {v: sum((1<<u) for u in range(4) if x(v,u) in pos) for v in range(4,14)}
    print('degrees', deg)
    print('patterns', pat)
    print('edges', edges)
