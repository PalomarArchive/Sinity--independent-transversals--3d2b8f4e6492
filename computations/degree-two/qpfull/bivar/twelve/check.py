"""Check the additional twelve-row certificate with integer arithmetic."""
from collections import defaultdict
from functools import cache, lru_cache
from math import lcm
from pathlib import Path
from runpy import run_path

# Reuse exactly the mask definitions and block enumeration for orders 4 to 10.
base = run_path(str(Path(__file__).resolve().parents[2] / 'check.py'))
T, OUT, free, perms, sides, blocks = (
    base[k] for k in ('BOUNDARY', 'OUT', 'free', 'renamings', 'sides', 'blocks')
)
N = 12


def read():
    Y, moves = {}, defaultdict(list)
    with Path(__file__).with_name('certificate.txt').open() as inp:
        D = int(next(inp))
        assert D > 0
        for line in inp:
            k, q, *data = map(int, line.split())
            if k == -1:
                coeff, *ends = data
                assert coeff >= 0
                assert sorted(ends) == [i for i, slot in enumerate(T[q]) for _ in slot]
                assert all(i != j for i, j in zip(ends[::2], ends[1::2]))
                moves[q].append((coeff, tuple(zip(ends[::2], ends[1::2]))))
                continue
            mask, v, w, energy, send, *tail = data
            rates = tail[-len(OUT[q]):]
            fees = tuple(tail[:-len(OUT[q])])
            assert min(energy, send, *fees) >= 0 and len(rates) == len(OUT[q])
            assert len(fees) == (12 if k >= N-2 else 0)
            assert not send or q == 0
            for p in perms(q):
                code = sum(1 << p[i] for i in range(len(p)) if mask >> i & 1)
                tags = {p[i]: rate for i, rate in zip(OUT[q], rates)}
                for i, rate in tags.items():
                    if not (code >> i & 1) and len(T[q][i]) == 1:
                        assert rate >= 0
                entry = v, w, energy, tags, send, fees
                assert Y.setdefault((k, q, code), entry) == entry
    return D, Y, moves


@cache
def hits(q, mask):
    return sum(len(slot) for i, slot in enumerate(T[q]) if mask >> i & 1)


@cache
def exposed(q, mask, i):
    return any(sum(t in e for j, e in enumerate(T[q]) if mask >> j & 1) == 1
               for t in T[q][i])


@lru_cache(maxsize=16384)
def rebate(fees, chosen, sole, contacts, copies, b, available, dst, opp):
    # Signed credit on one external row. copies means two labels opposite
    # touch the same label here. available counts the opposite slot labels free.
    if chosen:
        alt = b-1
        single = 2*(4-b)-opp
        if copies:
            alt -= available-1
            single -= 2-available
        assert min(single, alt) >= 0
        degree = 6-contacts+chosen
        extra = 0 if chosen == 2 else {0:1, 2:0, 3:0, 4:1, 5:2}[dst]
        total = 0
        for i in range(3):
            if sole:
                v = 2*alt-(i+1)*single
                total += fees[i]*v + fees[i+3]*(v+extra)
                if not extra:
                    total += fees[i+6]*v
            total += fees[i+9]*(degree-(i+2)*opp)
        return total
    choices = b-available
    assert choices >= 1
    total = 0
    for i in range(3):
        a = max(0, i+1-max(0, choices-1-(dst != 0)))
        b1 = max(0, i+2-choices)
        total += fees[i]*a + (fees[i+3]+fees[i+6]+fees[i+9])*b1
    return 2*total


def correction(Y, k):
    reports = defaultdict(list)
    for (h, f, seen), items in sides(k).items():
        for q, mask, slots in items:
            spare = h == 1 and T[q][slots[0]] == (3,)
            count = hits(q, mask)
            reports[h, f, seen, q, spare, count].append((q, mask, slots))
    low = {}
    for L, items in reports.items():
        h, f, seen, src, left, _ = L
        for R in reports:
            g, b, flags, dst, right, opp = R
            if h != len(flags) or g != len(seen):
                continue
            if src and dst and h and (3 in (src, dst) or h+g != 2 or not (left or right)):
                continue
            available = sum(flags)
            copies = h == 2 and g == 1

            def score(q, mask, slots):
                contacts = sum(len(T[q][i]) for i in slots)

                def cost(step, code, active=None):
                    row = Y[k+step, q, code]
                    value = row[step] + row[2]*opp + sum(row[3][i] for i in slots)
                    if copies:
                        value += row[4]
                    if step and row[5]:
                        chosen = len(T[q][active]) if active is not None else 0
                        sole = chosen > 0 and exposed(q, code, active)
                        value -= rebate(row[5], chosen, sole, contacts, copies, b, available, dst, opp)
                    return value

                result = cost(0, mask)
                if b > available:
                    result += (b-available)*cost(1, mask)
                for i, on in zip(slots, flags):
                    if on:
                        result += cost(1, mask | (1 << i), i)
                return result

            low[L, R] = min(score(*args) for args in items)
    least = min(v + low[R, L] for (L, R), v in low.items())
    return max(0, (1-least)//2)


def verify():
    D, Y, moves = read()
    delta = [correction(Y, k) for k in range(N-1)] + [0]
    B = list(blocks())
    scale = lcm(*range(1, N+1))
    A = [0]*N + [scale*D]

    @cache
    def deletion(j, q, mask):
        value = 0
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
            v, w, energy, rates, send, fees = Y[j, q, mask]
            h = hits(q, mask)
            room = 2*(j-k + sum(mask >> i & 1 for i in OUT[q])) - h
            score = ((N-t-k)*(v+delta[j]) + k*w + sum(rates.values())
                     + energy*(2*j-h) + deletion(j, q, mask) + send
                     + room*sum((1+i%3)*a for i, a in enumerate(fees)))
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
    print('Twelve-row lower bound under structural restrictions', answer)
    assert answer >= 9275 > 8192


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()

