"""Test of the occupied search of Section 4 as Section 5 uses it: rows that are not roots may hold any fixed labels, also
unmarked ones. At every stop at least the sum of r - deg(root label) over the roots is not covered.
Usage: python3 search_stop_fixed_labels.py SEED SECONDS   (standard library)"""
import random, sys, time
from constructive_proof import graph, solve

def occupied(N, n, r, X, R, marked):
    """Changes X and R in place; returns the uncovered labels at the stop, or None."""
    start = dict(X)
    while R:
        stars = []
        while True:
            S = R | {b for _, B in stars for b in B}
            assert len(S) == len(R) + sum(len(B) for _, B in stars)
            assert all(X[b] == start[b] or X[b] in marked for b in range(n))
            dom = {a for a, _ in stars} | {X[b] for b in S}
            free = [v for v in range(n*r) if v // r in S and not N[v] & dom]
            y = next((v for v in free if v in marked), None)
            if y is None: return free
            assert y != X[y // r] and y not in [a for a, _ in stars]
            hit = {i for i in range(n) if X[i] in N[y]}
            if hit:
                assert not hit & S
                stars.append([y, hit]); continue
            done = False
            while True:
                row = y // r
                j = next((j for j, (_, B) in enumerate(stars) if row in B), None)
                X[row] = y
                assert not any(X[a] in N[X[b]] for a in range(n) for b in range(a))
                if j is None: R.discard(row); done = True; break
                del stars[j+1:]; stars[j][1].discard(row)
                if stars[j][1]: break
                y = stars.pop()[0]
            if done: break
    return None

rng = random.Random(int(sys.argv[1])); end = time.time() + float(sys.argv[2])
c = dict(runs=0, stops=0, equal=0, unmarked_nonroot=0, filled=0)
sys.setrecursionlimit(100000)
while time.time() < end:
    n, r = rng.choice([(3,3),(4,4),(5,4),(6,4),(6,5),(7,3)])
    N = graph(rng, n, r)
    X = solve(N, n, r, [rng.randrange(4) for _ in range(n*r)])
    for _ in range(4):
        p = rng.random(); marked = {v for v in range(n*r) if rng.random() < p}
        Y = dict(X); un = [i for i in range(n) if Y[i] not in marked]
        R = {i for i in un if rng.random() < .5}
        c['unmarked_nonroot'] += len(R) < len(un); c['runs'] += 1
        free = occupied(N, n, r, Y, R, marked)
        if free is None: c['filled'] += 1; continue
        low = sum(r - len(N[Y[i]]) for i in R)
        assert len(free) >= low and not set(free) & marked
        c['stops'] += 1; c['equal'] += len(free) == low
print('all assertions held', c)
