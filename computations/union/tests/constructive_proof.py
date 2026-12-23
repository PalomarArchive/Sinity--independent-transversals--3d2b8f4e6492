"""Runs the constructive proof of Theorem 6.1 for equal weights (constructive-proof.md) on small graphs, in integers. Every step
is asserted, and the weight found is compared with the largest possible one.
Usage: python3 constructive_proof.py SEED SECONDS   (standard library)"""
import itertools, random, sys, time

def bad(N, r):
    return [(x, y) for x in range(len(N)) for y in N[x] if x < y and len(N[x] | N[y]) > r]

def graph(rng, n, r):
    """Random start (cliques, ring, noise), thinned to the union condition, then made
    edge-maximal, so that high degrees and tight unions are common."""
    V = n * r
    N = [set() for _ in range(V)]
    kind = rng.randrange(4)
    if kind < 2:
        sym = [s for _ in range(r) for s in range(n)]
        if kind: rng.shuffle(sym)
        else: sym = [(i + a) % n for i in range(n) for a in range(r)]
        test = lambda x, y: sym[x] == sym[y]
    elif kind == 2:
        h = rng.randrange(1, r)
        test = lambda x, y: ((x//r+1) % n == y//r and x % r >= h and y % r < h) or \
                            ((y//r+1) % n == x//r and y % r >= h and x % r < h)
    else:
        q = rng.random(); test = lambda x, y: rng.random() < q
    for x in range(V):
        for y in range(x + 1, V):
            if x // r != y // r and (test(x, y)) != (rng.random() < 0.03):
                N[x].add(y); N[y].add(x)
    while True:
        b = bad(N, r)
        if not b: break
        x, y = rng.choice(b); N[x].discard(y); N[y].discard(x)
    pairs = [(x, y) for x in range(V) for y in range(x+1, V) if x//r != y//r and y not in N[x]]
    rng.shuffle(pairs)
    for x, y in pairs[:60]:
        N[x].add(y); N[y].add(x)
        if any(len(N[u] | N[v]) > r for u in (N[x] | {x, y} | N[y]) for v in N[u]):
            N[x].discard(y); N[y].discard(x)
    assert not bad(N, r)
    return N

def search(N, n, r, W):
    """Vacant search with marked set W: a transversal, or (S, stars) when stuck."""
    X = {}
    while len(X) < n:
        stars = []                     # [center, set of blocked rows]
        while True:
            S = {i for i in range(n) if i not in X} | {b for _, B in stars for b in B}
            dom = {a for a, _ in stars} | {X[b] for _, B in stars for b in B}
            y = next((v for v in W if v // r in S and not N[v] & dom), None)
            if y is None:
                return None, (S, [(a, [X[b] for b in B]) for a, B in stars])
            hit = {i for i, x in X.items() if x in N[y]}
            if hit:
                assert not hit & S
                stars.append([y, hit]); continue
            done = False
            while True:
                row = y // r
                j = next((j for j, (_, B) in enumerate(stars) if row in B), None)
                X[row] = y
                if j is None: done = True; break
                del stars[j+1:]
                stars[j][1].discard(row)
                if stars[j][1]: break
                y = stars.pop()[0]
            if done: break
    return X, None

stat = dict(graphs=0, layers=0, swaps=0, heavy=0, tight=0, multi=0)

def solve(N, n, r, w):
    top = [max(w[i*r:(i+1)*r]) for i in range(n)]
    W = [v for v in range(n*r) if w[v] == top[v // r]]
    M, stuck = search(N, n, r, W)
    if M: return M
    S, stars = stuck
    Y = [t for _, T in stars for t in T]
    assert len(Y) <= len(S) - 1 and all(T for _, T in stars)
    cov = [sum(max(int(a in N[v]), len(N[v] & set(T))) for a, T in stars) for v in range(n*r)]
    assert sum(cov) <= r * len(Y)
    assert all(cov[v] >= 1 for v in W if v // r in S) and all(cov[y] == 1 for y in Y)
    stat['layers'] += 1; stat['multi'] += any(len(T) > 1 for _, T in stars)
    w2 = [a - b for a, b in zip(w, cov)]
    M = solve(N, n, r, w2)
    while True:
        y = next((y for y in Y if M[y//r] != y and not N[y] & set(M.values())), None)
        if y is None: break
        assert w2[y] >= w2[M[y//r]]
        M[y//r] = y; stat['swaps'] += 1
    assert sum(cov[v] for v in M.values()) >= len(Y)
    return M

if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    rng = random.Random(int(sys.argv[1])); end = time.time() + float(sys.argv[2])
    while time.time() < end:
        n, r = rng.choice([(2,2),(2,5),(3,3),(3,4),(4,3),(4,4),(5,3),(4,5),(5,4),(6,3)])
        N = graph(rng, n, r)
        stat['graphs'] += 1; stat['heavy'] += max(map(len, N)) == r - 1
        for _ in range(3):
            top = rng.choice([1, 3, 12])
            w = [rng.randint(0, top) for _ in range(n*r)]
            M = solve(N, n, r, w); vals = list(M.values())
            assert sorted(v//r for v in vals) == list(range(n))
            assert not any(b in N[a] for a in vals for b in vals)
            got = sum(w[v] for v in vals)
            assert r * got >= sum(w)
            best = max(sum(w[v] for v in T) for T in itertools.product(*[range(i*r, i*r+r) for i in range(n)])
                       if not any(b in N[a] for a, b in itertools.combinations(T, 2)))
            assert got <= best; stat['tight'] += r * best == sum(w)
    print('all assertions held', stat)
