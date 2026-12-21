"""Exact local bounds on the two label simplexes."""

from functools import lru_cache
from itertools import combinations, permutations
from fractions import Fraction as F
import numpy as np
from vertices import V, E, edge, group, permute, kind
import cycle

DEN = 12000
UNIT = 144
K = range(4)


def integer(x):
    y = int(x)
    if y != x:
        raise ArithmeticError(x)
    return y


def coefficients(v, i, j):
    # Wedge coefficients W, off-diagonal path coefficients L, and
    # diagonal triangle coefficients, all computed as fractions.
    rest = [a for a in V if a != i and a != j]

    def q(a, b):
        return F(v[edge(a, b)], 2)

    M = [[0] * 4 for _ in K]
    for a, b in combinations(K, 2):
        p, t = [rest[h] for h in K if h != a and h != b]
        M[a][b] = M[b][a] = 1 - q(p, t) / 4
    for a, k in enumerate(rest):
        row = M[a]
        W = sum(row) - 2
        avg = 2 * W / 3
        if kind(v) == "unsaturated":
            lam = [avg] * 3
        else:
            tri = (i, j, k)
            cap = F(5, 6) * min(row[h] for h in K if h != a)
            lam = [
                sum(q(b, c) for c in tri if c != b) / 4 + (4 * W - 2) / 3 for b in tri
            ]
            if max(lam) > cap:
                t = (cap - avg) / (max(lam) - avg)
                lam = [avg + t * (x - avg) for x in lam]
        if (
            sum(lam) != 2 * W
            or min(lam) < 0
            or 6 * max(lam) > 5 * min(row[h] for h in K if h != a)
        ):
            raise ValueError("triangle capacity")
        row[a] = lam[0] + lam[1]
    T = [[integer(UNIT * x) for x in row] for row in M]
    return min(tuple(T[a][b] for a in p for b in p) for p in permutations(K))


def compositions(d, n):
    if d == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for t in compositions(d - 1, n - x):
            yield (x,) + t


@lru_cache(None)
def counts(n):
    return np.array(list(compositions(5, n)), dtype=np.int64)


@lru_cache(None)
def bernstein(n, t, key):
    # Two independent degree-n Bernstein expansions, no rounding.
    # t is twice the link weight. M has units of 1/144.
    M = np.array(key, dtype=np.int64).reshape(4, 4)
    W = M.sum(1) - M.diagonal() - 2 * UNIT
    if not (
        M.min() >= 0
        and M.max() <= 2 * UNIT
        and W.min() >= 0
        and W.max() <= UNIT
        and n <= 30
    ):
        raise ValueError("coefficient range")
    G = counts(n)
    r = G[:, 0]
    x = G[:, 1:]
    N = 3 * UNIT * n * n * (n - 1) * (n - 2)
    a = (x @ W) * (N // (UNIT * n))
    if t <= 2:
        a -= t * r * (N // (8 * n))
    for i, j in combinations(K, 2):
        a -= M[i, j] * x[:, i] * x[:, j] * (n + 2 * r - x[:, i] - x[:, j]) * n
    left = x
    right = -(x @ M) * (N // (UNIT * n * n))
    if t <= 2:
        b = N // (4 * n * n * (n - 1))
        left = np.column_stack((x, r, r * (r - 1)))
        right = np.column_stack((right, r * (r - 1) * b, r * b))

    # Simultaneous permutation of the four outside labels acts
    # bijectively on each side. Only the first side is restricted.
    choices = np.arange(len(G))
    if n >= 20:
        for p in permutations(K):
            if not np.array_equal(M, M[np.ix_(p, p)]):
                continue
            radix = np.array([(n + 1) ** j for j in K], dtype=np.int64)
            choices = choices[x[choices] @ radix <= x[choices][:, p] @ radix]
    if not len(choices):
        raise ValueError("empty test")
    best = None
    for offset in range(0, len(choices), 128):
        g = choices[offset : offset + 128]
        R = left[g] @ right.T
        R += a[None, :]
        R += a[g, None]
        R -= (2 - t) * (N // 4)
        low = int(R.min())
        if best is None or low < best:
            best = low
    return F(best, N)


def price(v, i, j):
    t = v[edge(i, j)]
    label = kind(v)
    if label == "C":
        two = any(v[edge(i, k)] and v[edge(j, k)] for k in V if k not in (i, j))
        return 7 * DEN // 100 if two else 0
    if label == "D":
        n = 20 if t else 30
    elif label == "unsaturated":
        n = 16
    else:
        n = 14
    low = bernstein(n, t, coefficients(v, i, j))
    return -(low * DEN // 1) + 1


def prices(lists):
    for distance in (1, 2, 3):
        cycle.test(distance)
    tab = {}
    reps = 0
    for v in sorted({v for pts in lists for v in pts}):
        if v in tab:
            continue
        row = tuple(price(v, i, j) for i, j in E)
        if max(map(abs, row)) > DEN:
            raise ValueError("price range")
        reps += 1
        for p, g in group(0):
            w = permute(v, g)
            c = permute(row, g)
            if tab.setdefault(w, c) != c:
                raise ValueError("price not invariant")
    print(
        reps,
        "vertex orbits,",
        bernstein.cache_info().currsize,
        "product-simplex checks",
        flush=True,
    )
    return tab
