"""Search: elementary constraints + distinct claw patterns sorted
descending on 4..13 + a degree inversion deg(i)<deg(i+1).
If SAT, pattern order is unique, so no permutation satisfies both
pattern-lex and degree order: combined symmetry breaking invalid
(unless double-criticality/chi>=6 force monotonicity)."""
import itertools, sys
sys.path.insert(0,'.')
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
n=14; pool=IDPool()
def x(u,v):
    if u>v: u,v=v,u
    return pool.id(('x',u,v))
clauses=[]
for S in itertools.combinations(range(n),5):
    clauses.append([-x(u,v) for u,v in itertools.combinations(S,2)])
for v in range(n):
    inc=[x(v,u) for u in range(n) if u!=v]
    clauses+=CardEnc.atleast(lits=inc,bound=8,vpool=pool,encoding=EncType.seqcounter).clauses
    clauses+=CardEnc.atmost(lits=inc,bound=11,vpool=pool,encoding=EncType.seqcounter).clauses
for u,v in [(0,1),(0,2),(1,2)]: clauses.append([-x(u,v)])
for u in (0,1,2): clauses.append([x(3,u)])
for S in itertools.combinations(range(n),4):
    clauses.append([x(u,v) for u,v in itertools.combinations(S,2)])
# pattern strictly descending 4..13, all distinct automatically
for v in range(4,13):
    w=v+1; pv=[x(v,u) for u in range(4)]; pw=[x(w,u) for u in range(4)]
    for bv in range(16):
        for bw in range(16):
            if bv>bw: continue
            clauses.append([(-pv[i] if (bv>>i)&1 else pv[i]) for i in range(4)]+
                           [(-pw[i] if (bw>>i)&1 else pw[i]) for i in range(4)])
# degree inversion somewhere: use aux selectors? brute force per pair (i,i+1) and deg values
def deg_eq(v,d,cl):
    inc=[x(v,u) for u in range(n) if u!=v]
    cl+=CardEnc.equals(lits=inc,bound=d,vpool=pool,encoding=EncType.seqcounter).clauses

for i in range(4,13):
    for dlo in range(8,11):
        for dhi in range(dlo+1,12):
            pool2=IDPool(); 
            # rebuild with fresh pool is messy; instead add assumptions via new solver each time
            cl=list(clauses)
            # NOTE: CardEnc aux vars from pool may collide across calls if reused;
            # use fresh pool offset by creating new vars via pool.id unique tags
            for v,d in [(i,dlo),(i+1,dhi)]:
                inc=[x(v,u) for u in range(n) if u!=v]
                cl+=CardEnc.equals(lits=inc,bound=d,vpool=pool,encoding=EncType.seqcounter).clauses
            s=Cadical195(bootstrap_with=cl)
            sat=s.solve()
            print(f'i={i} deg {dlo}<{dhi}: sat={sat}',flush=True)
            if sat:
                pos=set(s.get_model())
                edges=[(u,v) for u,v in itertools.combinations(range(n),2) if x(u,v) in pos]
                deg=[sum(1 for a,b in edges if a==v or b==v) for v in range(n)]
                pat={v:sum((1<<u) for u in range(4) if x(v,u) in pos) for v in range(4,14)}
                print('degrees',deg); print('patterns',pat); print('edges',edges)
                sys.exit(0)
print('no inversion found')
