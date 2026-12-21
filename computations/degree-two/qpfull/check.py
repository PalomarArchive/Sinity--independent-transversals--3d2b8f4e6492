"""Exact vacancy scores for degree two. Standard library, Python >= 3.10."""
from functools import cache
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path


BOUNDARY = {
    0: ((0,), (0,), (1,), (1,), (2,), (2,), (3,), (3,)),
    2: ((0, 1), (0, 2), (1,), (2,), (3,), (3,)),
    3: ((0, 1), (0, 2), (1, 2), (3,), (3,)),
}
# Types 4 and 5 belong to two-row and three-row blocks respectively.
BOUNDARY[4] = BOUNDARY[5] = BOUNDARY[2]
OUT = {q: tuple(range(len(T))) for q, T in BOUNDARY.items()}
OUT[4] = (1, 3, 4, 5)
OUT[5] = (4, 5)


def valid(q, mask):
    # Within-block slots 0 and 2 cannot be simultaneously active.
    if q >= 4 and mask & 5 == 5:
        return False
    if q == 5 and mask & 10 == 10:
        return False
    return True


@cache
def free(q, mask):
    blocked = {x for j, slot in enumerate(BOUNDARY[q]) if mask >> j & 1 for x in slot}
    return frozenset(range(4)) - blocked


@cache
def renamings(q):
    # Only used to expand compressed data. All expanded scores are tested.
    if q == 0:
        return [tuple(2*p[j//2] + ((j%2) ^ r[j//2]) for j in range(8))
                for p in permutations(range(4)) for r in product(range(2), repeat=4)]
    if q == 3:
        front = permutations((0, 1, 2))
    elif q == 4:
        front = [(0, 1, 2, 3)]
    else:
        front = [(0, 1, 2, 3), (1, 0, 3, 2)]
    return [a+b for a in front for b in permutations((len(a), len(a)+1))]


def read(n):
    Y = {}
    with Path(__file__).with_name(f'scores{n}.txt').open() as file:
        D = int(next(file))
        assert D > 0
        for line in file:
            k, q, mask, v, w, *rates = map(int, line.split())
            assert len(rates) == len(OUT[q])
            for p in renamings(q):
                code = sum(1 << p[j] for j in range(len(p)) if mask >> j & 1)
                tags = {p[j]: score for j, score in zip(OUT[q], rates)}
                entry = v, w, tags
                previous = Y.setdefault((k, q, code), entry)
                assert previous == entry
    for (k, q, mask), (v, w, tags) in Y.items():
        for j in OUT[q]:
            if not (mask >> j & 1) and len(BOUNDARY[q][j]) == 1:
                assert tags[j] >= 0
    return D, Y


@cache
def links(q):
    # A link is described by the slots in this row, followed by the
    # corresponding labels visible as slots at the opposite row.
    T = BOUNDARY[q]
    options = [((), ())]
    for i in OUT[q]:
        for x in permutations(T[i]):
            options.append(((i,), x))
    for i, j in permutations(OUT[q], 2):
        if len(T[i]) == len(T[j]) == 1:
            if T[i] != T[j] and q < 4:
                options.append(((i, j), T[i]+T[j]))
            elif q == 0:
                options.append(((i, j), T[i]))
    return options


def sides(k):
    # Key = (number of slots on the link, free count, visible availability).
    result = {}
    for q, T in BOUNDARY.items():
        for mask in range(1 << len(T)):
            if not valid(q, mask) or mask.bit_count() > k:
                continue
            F = free(q, mask)
            for slots, labels in links(q):
                if not any(mask >> j & 1 for j in slots):
                    key = len(slots), len(F), tuple(int(x in F) for x in labels)
                    result.setdefault(key, []).append((q, mask, slots))
    return result


def correction(Y, k):
    sides_k = sides(k)
    low = {}
    for L, items in sides_k.items():
        h, f, bits = L
        for R in sides_k:
            g, b, flags = R
            if h != len(flags) or g != len(bits):
                continue
            def score(q, mask, slots):
                def cost(step, code):
                    entry = Y[k+step, q, code]
                    return entry[step] + sum(entry[2][i] for i in slots)
                return (cost(0, mask) + (b-sum(flags))*cost(1, mask)
                        + sum(cost(1, mask | (1 << i)) for i, on in zip(slots, flags) if on))
            low[L, R] = min(score(*args) for args in items)
    # One vacant base payment in each direction, hence two copies of delta.
    least = min(v+low[R, L] for (L, R), v in low.items())
    return max(0, (1-least)//2)


def blocks():
    # A slot given as (i,j) is active exactly when row i selects j.
    # Number the first three labels in each row by their order in the note.
    def block(spare, lists):
        t = len(spare)
        scenarios = []
        for selected in product(range(-1, 4), repeat=t):
            if -1 not in selected:
                continue
            vacant = []
            for i, (choice, front) in enumerate(zip(selected, lists)):
                def active(slot):
                    if isinstance(slot, tuple):
                        j, label = slot
                        return selected[j] == label
                    return slot
                mask = sum(1 << j for j, bit in enumerate(front) if active(bit))
                mask += 16*((1 << spare[i])-1)
                if choice < 0:
                    vacant.append(mask)
                elif (1, 0, 2, 3)[choice] not in free(2, mask):
                    break
            else:
                scenarios.append(vacant)
        return scenarios

    for a, b, c in product(range(2), repeat=3):
        for x, y in product(range(3), repeat=2):
            front = [[(1,0), a, (1,1), b], [(0,0), c, (0,1), b]]
            yield 2, a+b+c+max(x,y), block([x,y], front)
    for x, y in product(range(3), repeat=2):
        for j in range(3):
            spare = [x]*3
            spare[j] = y
            front = [[(1,0), (2,0), (1,1), (2,1)],
                     [(0,0), (2,2), (0,1), (2,1)],
                     [(0,2), (1,2), (0,1), (1,1)]]
            yield 3, x+y, block(spare, front)


def verify(n):
    D, Y = read(n)
    delta = [correction(Y, k) for k in range(n-1)] + [0]
    B = list(blocks())
    # Store A_k multiplied by a common multiple of 1 through n.
    scale = lcm(*range(1, n+1))
    A = [0]*n + [scale*D]
    for k in reversed(range(n)):
        def residual(q, mask, t, j):
            v, w, rates = Y[j, q, mask]
            score = scale*((n-t-k)*(v+delta[j]) + k*w + sum(rates.values()))
            val = len(free(q, mask))*A[j+1]//(j+1) - score
            if j > k:
                val -= A[j]//(n-j)
            return val

        bounds = []
        for q in (0, 2, 3):
            for mask in range(1 << len(BOUNDARY[q])):
                if mask.bit_count() <= k:
                    bounds.append(residual(q, mask, 1, k)*(n-k))
        for t, start, scenarios in B:
            if start <= k <= n-t:
                total = sum(residual(t+2, mask, t, k+t-len(vacant))
                            for vacant in scenarios for mask in vacant)
                bounds.append(total*(n-k)//t)
        if k == 0 and n == 11:
            # Additional hypothesis here: at least ten rows have type zero.
            # The first level-zero bound is for that type. Use it on ten
            # rows, and the minimum of all bounds on the remaining row.
            A[0] = ((10*bounds[0]+min(bounds))//11)//scale*scale
        else:
            A[k] = min(bounds)//scale*scale
    answer = -(-A[0]//A[n])
    print(n, 'at most one recipient' if n == 11 else 'all types', answer, flush=True)
    claimed = {4:76, 5:124, 6:271, 7:573, 8:1136, 9:1948, 10:2197, 11:8416}
    assert answer >= claimed[n] > 2**(n+1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for n in range(4, 12):
        verify(n)

