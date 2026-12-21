"""Pairwise: elementary constraints + pattern(4)=pv > pattern(5)=pw
+ deg(4)<deg(5). If SAT for some pv>pw, combined symmetry breaking
needs more than elementary conditions. If UNSAT for all, then sorting
by pattern desc (ties by degree desc) always yields degree desc:
combined breaking is valid given elementary conditions alone."""
import itertools, sys
sys.path.insert(0,'.')
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
n=14; pool=IDPool()
def x(u,v):
    if u>v: u,v=v,u
    return pool.id(('x',u,v))
base=[]
for S in itertools.combinations(range(n),5):
    base.append([-x(u,v) for u,v in itertools.combinations(S,2)])
for v in range(n):
    inc=[x(v,u) for u in range(n) if u!=v]
    base+=CardEnc.atleast(lits=inc,bound=8,vpool=pool,encoding=EncType.seqcounter).clauses
    base+=CardEnc.atmost(lits=inc,bound=11,vpool=pool,encoding=EncType.seqcounter).clauses
for u,v in [(0,1),(0,2),(1,2)]: base.append([-x(u,v)])
for u in (0,1,2): base.append([x(3,u)])
for S in itertools.combinations(range(n),4):
    base.append([x(u,v) for u,v in itertools.combinations(S,2)])

found=False
for pv in range(16):
    for pw in range(pv):
        cl=list(base)
        for u in range(4):
            cl.append([x(4,u) if (pv>>u)&1 else -x(4,u)])
            cl.append([x(5,u) if (pw>>u)&1 else -x(5,u)])
        # deg4<=9 and deg5>=10  (inversion, strongest form first)
        for v,bound,typ in [(4,9,'atmost'),(5,10,'atleast')]:
            inc=[x(v,u) for u in range(n) if u!=v]
            enc=CardEnc.atmost if typ=='atmost' else CardEnc.atleast
            cl+=enc(lits=inc,bound=bound,vpool=pool,encoding=EncType.seqcounter).clauses
        s=Cadical195(bootstrap_with=cl); sat=s.solve()
        print(f'pv={pv:04b} pw={pw:04b} deg4<=9<10<=deg5 sat={sat}',flush=True)
        if sat:
            pos=set(s.get_model())
            edges=[(u,v) for u,v in itertools.combinations(range(n),2) if x(u,v) in pos]
            deg=[sum(1 for a,b in edges if a==v or b==v) for v in range(n)]
            pat={v:sum((1<<u) for u in range(4) if x(v,u) in pos) for v in range(4,14)}
            print('degrees',deg); print('patterns',pat); print('edges',edges)
            found=True
print('found inversion' if found else 'no strong inversion')
