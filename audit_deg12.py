"""Elementary constraints (K5-free, deg>=8, claw, alpha<=3) + a vertex
of degree 12 or 13: SAT or UNSAT? Also clean symmetry-inversion graph."""
import itertools, json, sys
sys.path.insert(0,'.')
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from graphs import Graph, k_colorable, max_clique_size, independence_number, bad_edges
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
for u,v in [(0,1),(0,2),(1,2)]: base.append([-x(u,v)])
for u in (0,1,2): base.append([x(3,u)])
for S in itertools.combinations(range(n),4):
    base.append([x(u,v) for u,v in itertools.combinations(S,2)])
for d in (12,13):
    cl=list(base)
    inc=[x(4,u) for u in range(n) if u!=4]
    cl+=CardEnc.equals(lits=inc,bound=d,vpool=pool,encoding=EncType.seqcounter).clauses
    s=Cadical195(bootstrap_with=cl); print(f'deg(4)={d} elementary sat={s.solve()}',flush=True)
    if s.get_model():
        pos=set(s.get_model())
        edges=[(u,v) for u,v in itertools.combinations(range(n),2) if x(u,v) in pos]
        G=Graph(n,edges)
        print(' degrees',G.degrees(),'omega',max_clique_size(G),'alpha',independence_number(G),
              '5col',k_colorable(G,5) is not None,'bad',len(bad_edges(G,k=6)),'/',G.m)
# clean symmetry inversion: pattern(4)=15 deg8, pattern(5)=14 deg10, deg<=11 all
cl=list(base)
for v in range(n):
    inc=[x(v,u) for u in range(n) if u!=v]
    cl+=CardEnc.atmost(lits=inc,bound=11,vpool=pool,encoding=EncType.seqcounter).clauses
for u in range(4):
    cl.append([x(4,u)])
    cl.append([x(5,u) if u==3 else -x(5,u)] if False else [x(5,u) if (14>>u)&1 else -x(5,u)])
for v,d in [(4,8),(5,10)]:
    inc=[x(v,u) for u in range(n) if u!=v]
    cl+=CardEnc.equals(lits=inc,bound=d,vpool=pool,encoding=EncType.seqcounter).clauses
s=Cadical195(bootstrap_with=cl); print('symmetry inversion sat=',s.solve())
if s.get_model():
    pos=set(s.get_model())
    edges=[(u,v) for u,v in itertools.combinations(range(n),2) if x(u,v) in pos]
    G=Graph(n,edges)
    pat={v:sum((1<<u) for u in range(4) if x(v,u) in pos) for v in range(4,14)}
    print(' degrees',G.degrees()); print(' patterns',pat)
    print(' omega',max_clique_size(G),'alpha',independence_number(G),
          '5col',k_colorable(G,5) is not None,'bad',len(bad_edges(G,k=6)),'/',G.m)
    json.dump(dict(edges=edges,degrees=G.degrees(),patterns=pat),
              open('results/audit_symmetry_inversion.json','w'),indent=1)
