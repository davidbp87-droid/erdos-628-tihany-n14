"""Graph utilities + exact chromatic number via SAT (python-sat Glucose3)."""
import itertools, time
from pysat.solvers import Glucose3

class Graph:
    def __init__(self, n, edges=()):
        self.n = n
        self.adj = [set() for _ in range(n)]
        for u, v in edges:
            if u != v:
                self.adj[u].add(v); self.adj[v].add(u)
    @property
    def edges(self):
        return [(u, v) for u in range(self.n) for v in self.adj[u] if u < v]
    @property
    def m(self):
        return sum(len(a) for a in self.adj) // 2
    def degrees(self):
        return [len(a) for a in self.adj]
    def delete(self, verts):
        verts = set(verts)
        keep = [v for v in range(self.n) if v not in verts]
        idx = {v: i for i, v in enumerate(keep)}
        return Graph(len(keep), [(idx[u], idx[v]) for u, v in self.edges
                                  if u not in verts and v not in verts])
    def induced(self, verts):
        return self.delete([v for v in range(self.n) if v not in set(verts)])

def k_colorable(G, k, time_limit=None):
    """Return coloring list or None (exact, SAT)."""
    if k <= 0:
        return [] if G.n == 0 else None
    # var(v,c) = v*k + c + 1
    clauses = []
    for v in range(G.n):
        clauses.append([v * k + c + 1 for c in range(k)])
        for c1, c2 in itertools.combinations(range(k), 2):
            clauses.append([-(v * k + c1 + 1), -(v * k + c2 + 1)])
    for u, v in G.edges:
        for c in range(k):
            clauses.append([-(u * k + c + 1), -(v * k + c + 1)])
    with Glucose3(bootstrap_with=clauses) as s:
        if time_limit:
            s.set_phases([])  # no-op; interrupt via timer below
            import threading
            t = threading.Timer(time_limit, s.interrupt)
            t.start()
            try:
                sat = s.solve_limited(expect_interrupt=True)
            finally:
                t.cancel()
            if sat is None:
                raise TimeoutError(f"k={k} n={G.n} exceeded {time_limit}s")
        else:
            sat = s.solve()
        if not sat:
            return None
        model = set(s.get_model())
        return [next(c for c in range(k) if v * k + c + 1 in model)
                for v in range(G.n)]

def chromatic_number(G, lo=1, hi=None, time_limit=None):
    """Exact chi; assumes chi>=lo maybe. Returns (chi, coloring)."""
    if hi is None:
        hi = G.n
    # binary/linear search upward from lo
    for k in range(lo, hi + 1):
        col = k_colorable(G, k, time_limit=time_limit)
        if col is not None:
            return k, col
    return None, None

def max_clique_size(G):
    # simple branch and bound (Tomita-lite) with bitsets
    adj = [0] * G.n
    for u, v in G.edges:
        adj[u] |= 1 << v; adj[v] |= 1 << u
    best = [0]
    order = sorted(range(G.n), key=lambda v: -len(G.adj[v]))
    def expand(cand, size):
        while cand:
            if size + bin(cand).count('1') <= best[0]:
                return
            v = (cand & -cand).bit_length() - 1
            cand &= ~(1 << v)
            expand(cand & adj[v], size + 1)
            if size + bin(cand).count('1') <= best[0]:
                return
        if size > best[0]:
            best[0] = size
    expand((1 << G.n) - 1, 0)
    return best[0]

def independence_number(G):
    comp = Graph(G.n, [(u, v) for u, v in itertools.combinations(range(G.n), 2)
                        if v not in G.adj[u]])
    return max_clique_size(comp)

def bad_edges(G, k=6, time_limit=None, edges=None):
    """Edges uv with chi(G-{u,v}) >= k-1 (= not (k-2)-colorable). For k=6: not 4-colorable.
    Returns (bad_list, chi_after_distribution_or_None)."""
    bad = []
    for u, v in (edges if edges is not None else G.edges):
        H = G.delete([u, v])
        if k_colorable(H, k - 2, time_limit=time_limit) is None:
            bad.append((u, v))
    return bad

# ---------- families ----------
def complete(n):
    return Graph(n, itertools.combinations(range(n), 2))

def cycle(n):
    return Graph(n, [(i, (i + 1) % n) for i in range(n)])

def join(G, H):
    edges = list(G.edges) + [(u + G.n, v + G.n) for u, v in H.edges]
    edges += [(u, v + G.n) for u in range(G.n) for v in range(H.n)]
    return Graph(G.n + H.n, edges)

def mycielski(G):
    n = G.n
    edges = list(G.edges)
    for u, v in G.edges:
        edges.append((u + n, v)); edges.append((u, v + n))
    root = 2 * n
    edges += [(root, u + n) for u in range(n)]
    return Graph(2 * n + 1, edges)

def mycielski_k(k):
    G = complete(2)
    for _ in range(k - 2):
        G = mycielski(G)
    return G

def circular_complete(p, q):
    # K_{p/q}: i~j iff q <= |i-j| <= p-q (circular distance >= q)
    edges = []
    for i, j in itertools.combinations(range(p), 2):
        d = min(j - i, p - (j - i))
        if d >= q:
            edges.append((i, j))
    return Graph(p, edges)

def kneser(n, k):
    verts = list(itertools.combinations(range(n), k))
    edges = [(i, j) for i, j in itertools.combinations(range(len(verts)), 2)
             if not set(verts[i]) & set(verts[j])]
    return Graph(len(verts), edges), verts

def schrijver(n, k):
    verts = [v for v in itertools.combinations(range(n), k)
             if all((v[(i + 1) % k] - v[i]) % n >= 2 for i in range(k))]
    edges = [(i, j) for i, j in itertools.combinations(range(len(verts)), 2)
             if not set(verts[i]) & set(verts[j])]
    return Graph(len(verts), edges), verts

def odd_wheel(rim):
    # rim odd cycle + hub; chi=4
    return join(complete(1), cycle(rim))

def grotzsch():
    return mycielski_k(4)  # 11 vertices, chi 4, triangle-free

def chvatal():
    import networkx as nx
    H = nx.chvatal_graph()
    return Graph(H.number_of_nodes(), list(H.edges()))
