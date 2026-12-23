"""Test of the search of Section 4 (standard library only).

Random graphs on n rows of r labels with |N(x) u N(y)| <= r for every conflicting pair.
Runs the search with random marks from an occupied start (roots = rows with an unmarked label)
and from a vacant start. Checks at every stop:
  occupied:  #uncovered labels in S >= sum over roots of (r - deg(root label))
  vacant:    #uncovered labels in S >= r * |R|
and after every step that X stays independent and no row is lost.
Usage: python3 search_stop.py [SEED]   (50 seconds)
"""
import random, sys, time

def graph(n, r, g):
    V = [(i, a) for i in range(n) for a in range(r)]
    N = {v: set() for v in V}
    E = [(x, y) for x in V for y in V if x < y and x[0] != y[0]]
    g.shuffle(E)
    # half of the time prefer edges inside one symbol class, which gives heavy labels
    if g.random() < .5: E.sort(key=lambda e: (e[0][1] != e[1][1]) and g.random() < .9)
    for x, y in E:
        N[x].add(y); N[y].add(x)
        if any(len(N[u] | N[w]) > r for u in (x, y) for w in N[u]):
            N[x].discard(y); N[y].discard(x)
    return V, N

def search(V, N, X, R, P):
    """X: row -> label. R: set of roots. Returns (X, R, S, uncovered) when stuck, or R empty."""
    X, R, C, steps = dict(X), set(R), [], 0          # C: list of (center, set of blocked rows)
    while R:
        steps += 1; assert steps < 10**5
        S = R.union(*[B for _, B in C])
        dom = {a for a, _ in C} | {X[i] for i in S if i in X}
        unc = [v for v in V if v[0] in S and not (N[v] & dom)]
        y = next((v for v in unc if v in P and v not in dom), None)
        if y is None: return X, R, S, unc
        B = {i for i, x in X.items() if x in N[y]}
        assert not (B & S)
        if B: C.append((y, B)); continue
        while True:                                   # install y, then centers that become free
            i = y[0]; X[i] = y
            if i in R: R.discard(i); C = []; break
            j = next(j for j, (_, B) in enumerate(C) if i in B)
            C = C[:j + 1]; C[j][1].discard(i)
            if C[j][1]: break
            y = C.pop()[0]
        assert all(X[i] not in N[X[k]] for i in X for k in X)
    return X, R, set(), []

g = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
t0, stops, tight, heavy = time.time(), 0, 0, 0
while time.time() - t0 < 50:
    n, r = g.randint(2, 7), g.randint(2, 6)
    V, N = graph(n, r, g)
    heavy += any(len(N[v]) == r - 1 for v in V)
    X, R, _, _ = search(V, N, {}, range(n), set(V))   # everything marked: must fill all rows
    assert not R and len(X) == n
    P = {v for v in V if g.random() < g.choice([.2, .4, .6])}
    root = {i for i in X if X[i] not in P}
    for vac in (False, True):
        X0 = {i: x for i, x in X.items() if not (vac and i in root)}
        Y, R, S, unc = search(V, N, X0, root, P)
        if not vac: assert len(Y) == n and all(Y[i] == X[i] for i in R)
        if R:
            need = r * len(R) if vac else sum(r - len(N[X[i]]) for i in R)
            assert len(unc) >= need; stops += 1; tight += len(unc) == need
print("stops", stops, "of them with equality", tight, "graphs with a label of degree r-1", heavy, "no violation")
