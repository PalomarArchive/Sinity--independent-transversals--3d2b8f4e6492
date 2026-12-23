"""Exact test of the proof for three rows in Section 3.1 (fractions, standard library only).
Random weighted 3-row conflict graphs with mass(N(x) u N(y)) <= 1 on conflicts. Checks
 (1) the identity  P - 2/9 = (7/12)Q - R/36 + (5/9)sigma + (8/9)P2   (true for every graph, also without the condition)
 (2) the splitting of 21Q + 20 sigma + 32 P2 over the labels, and the bound at every label
 (3) P >= 2/9.
Usage: python3 three_rows.py [SEED]   (40 seconds)"""
import random, sys, time, itertools
from fractions import Fraction as F
g = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
t0, runs, low = time.time(), 0, F(1)
while time.time() - t0 < 40:
    k, D = g.randint(1, 5), g.choice([6, 9, 12, 15])
    w = {}
    for i in range(3):
        c = [0] * k
        for _ in range(D): c[g.randrange(k)] += 1
        if D % k == 0 and g.random() < .5: c = [D // k] * k
        for a in range(k): w[i, a] = F(c[a], D)
    V = list(w); N = {v: set() for v in V}
    mass = lambda S: sum((w[v] for v in S), F(0))
    E = [(x, y) for x in V for y in V if x[0] < y[0]]; g.shuffle(E)
    if g.random() < .5: E.sort(key=lambda e: e[0][1] != e[1][1] and g.random() < .8)
    cond = g.random() < .8
    for x, y in E:
        if not cond and g.random() < .5: continue
        N[x].add(y); N[y].add(x)
        if cond and any(mass(N[u] | N[z]) > 1 for u in (x, y) for z in N[u]): N[x].discard(y); N[y].discard(x)
    P = P2 = F(0)
    for x, y, z in itertools.product(*[[v for v in V if v[0] == i] for i in range(3)]):
        c = (y in N[x]) + (z in N[x]) + (z in N[y]); p = w[x] * w[y] * w[z]
        if c == 0: P += p
        if c == 2: P2 += p
    m = {v: mass(N[v]) for v in V}
    part = lambda v, i: mass(u for u in N[v] if u[0] == i)
    s = lambda x, u: 1 - m[x] - m[u] + mass(N[x] & N[u])
    Q = sum(w[v] * (m[v] - F(2, 3)) ** 2 for v in V)
    bc = {v: [part(v, i) for i in range(3) if i != v[0]] for v in V}
    R = sum(w[v] * (bc[v][0] - bc[v][1]) ** 2 for v in V)
    sig = sum(w[x] * w[u] * s(x, u) for x in V for u in N[x]) * F(1, 2)
    assert P - F(2, 9) == F(7, 12) * Q - R / 36 + F(5, 9) * sig + F(8, 9) * P2
    if cond:
        tot = F(0)
        for x in V:
            b, c = bc[x]
            far = b * c - sum(w[y] * mass(N[x] & N[y]) for y in N[x]) * F(1, 2)      # non-conflicting pairs in N(x)
            val = 21 * (1 - m[x]) * (m[x] - F(2, 3)) ** 2 + 32 * far + sum(w[u] * (21 * (m[u] - F(2, 3)) ** 2 + 10 * s(x, u)) for u in N[x])
            if w[x]:
                a = 1 - b - c
                S = a * (a - F(1, 3)) ** 2 + b * (b - F(1, 3)) ** 2 + c * (c - F(1, 3)) ** 2
                assert a >= 0 and val >= 19 * S and 19 * S >= (b - c) ** 2
            tot += w[x] * val
        assert tot == 21 * Q + 20 * sig + 32 * P2 and P >= F(2, 9)
        low = min(low, P)
    runs += 1
print("runs", runs, "least P under the condition", low, "all assertions hold")
