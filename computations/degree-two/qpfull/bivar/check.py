"""Check the additional eleven-row certificate with integer arithmetic."""
from collections import defaultdict
from functools import cache
from math import lcm
from pathlib import Path
from runpy import run_path

# Reuse exactly the mask definitions and block enumeration for orders 4 to 10.
base = run_path(str(Path(__file__).resolve().parents[1] / 'check.py'))
T, OUT, free, perms, sides, blocks = (
    base[k] for k in ('BOUNDARY', 'OUT', 'free', 'renamings', 'sides', 'blocks')
)
N = 11


def read():
    Y, moves = {}, defaultdict(list)
    with Path(__file__).with_name('certificate.txt').open() as inp:
        D = int(next(inp))
        assert D > 0
        weights = [tuple(map(int, next(inp).split())) for _ in range(N+1)]
        assert all(len(w) == 2 and min(w) >= 0 for w in weights)
        for line in inp:
            k, q, *data = map(int, line.split())
            if k == -1:
                coeff, *ends = data
                assert coeff >= 0
                assert sorted(ends) == [i for i, slot in enumerate(T[q]) for _ in slot]
                assert all(i != j for i, j in zip(ends[::2], ends[1::2]))
                moves[q].append((coeff, tuple(zip(ends[::2], ends[1::2]))))
                continue
            mask, v, w, energy, *rates = data
            assert energy >= 0 and len(rates) == len(OUT[q])
            for p in perms(q):
                code = sum(1 << p[i] for i in range(len(p)) if mask >> i & 1)
                tags = {p[i]: rate for i, rate in zip(OUT[q], rates)}
                for i, rate in tags.items():
                    if not (code >> i & 1) and len(T[q][i]) == 1:
                        assert rate >= 0
                entry = v, w, energy, tags
                assert Y.setdefault((k, q, code), entry) == entry
    return D, Y, moves, weights


def correction(Y, k):
    reports = defaultdict(list)
    for (h, f, seen), items in sides(k).items():
        for q, mask, slots in items:
            role = 0
            if q and h == len(seen) and h:
                role = 3 if q == 3 else 2 if T[q][slots[0]] == (3,) else 1
            reports[h, f, seen, role].append((q, mask, slots))
    low = {}
    for L, items in reports.items():
        h, f, seen, x = L
        for R in reports:
            g, b, flags, y = R
            if h != len(flags) or g != len(seen):
                continue
            if x and y and (3 in (x, y) or h == 2 or x == y == 1):
                continue
            def score(q, mask, slots):
                def cost(step, code):
                    row = Y[k+step, q, code]
                    return row[step] + row[2]*(4-b) + sum(row[3][i] for i in slots)
                return (cost(0, mask) + (b-sum(flags))*cost(1, mask)
                        + sum(cost(1, mask | (1 << i)) for i, on in zip(slots, flags) if on))
            low[L, R] = min(score(*args) for args in items)
    least = min(v + low[R, L] for (L, R), v in low.items())
    return max(0, (1-least)//2)


def verify():
    D, Y, moves, weights = read()
    delta = [correction(Y, k) for k in range(N-1)] + [0]
    B = list(blocks())
    scale = lcm(*range(1, N+1))
    A = [0]*N + [scale*D]

    @cache
    def adjustment(j, q, mask):
        def charge(k):
            u, v = weights[k]
            return u*{0:1, 2:-2, 4:-1}.get(q, 0) + v*(1-N*(q==3))
        value = charge(j) + len(free(q, mask))*charge(j+1)
        if j == 0:
            value -= (2**N)*sum(c for c, edges in moves[q])
        if j == N-1:
            group = perms(2 if q >= 4 else q)
            for c, edges in moves[q]:
                survived = sum(all(not ((mask >> p[i]) & (mask >> p[r]) & 1)
                                   for i, r in edges) for p in group)
                value += (c*survived + len(group)-1)//len(group)
        return value

    for k in reversed(range(N)):
        def residual(q, mask, t, j):
            v, w, energy, rates = Y[j, q, mask]
            hits = sum(len(slot) for i, slot in enumerate(T[q]) if mask >> i & 1)
            score = ((N-t-k)*(v+delta[j]) + k*w + sum(rates.values())
                     + energy*(2*j-hits) + adjustment(j, q, mask))
            val = len(free(q, mask))*A[j+1]//(j+1) - scale*score
            if j > k:
                val -= A[j]//(N-j)
            return val

        bounds = [residual(q, mask, 1, k)*(N-k)
                  for q in (0, 2, 3) for mask in range(1 << len(T[q])) if mask.bit_count() <= k]
        for t, start, scenarios in B:
            if start <= k <= N-t:
                total = sum(residual(t+2, mask, t, k+t-len(vacant))
                            for vacant in scenarios for mask in vacant)
                bounds.append(total*(N-k)//t)
        A[k] = min(bounds)//scale*scale
    answer = -(-A[0]//A[N])
    print('Eleven-row lower bound under structural restrictions:', answer)
    assert answer >= 4214 > 4096


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()

