"""Mixed donor exclusion, elementary integer verifier. Python 3.10+."""
from collections import Counter
from itertools import product
from functools import cache

A = ((0, 1), (0, 2), (1, 3), (4, 5))
D = ((6, 7), (6, 8), (7, 8), (9, 10))
# Ordinary C with extra slots none, 9, 7. Then separate C9 with or without
# a spare contact from L. Each entry gives the extra slots and weighted seeds.
certificates = [
((), [(1, ((0, 1), (0, 3), (1, 2), (6, 9), (6, 10), (7, 8), (4, 7), (5, 8))), (2, ((0, 1), (0, 3), (1, 2), (7, 8), (7, 10), (8, 9), (4, 6), (5, 6))), (2, ((0, 5), (1, 2), (3, 4), (6, 7), (8, 9), (8, 10), (0, 7), (1, 6))), (2, ((1, 4), (1, 5), (2, 3), (6, 7), (6, 8), (7, 8), (0, 10), (0, 9))), (1, ((1, 4), (1, 5), (2, 3), (6, 7), (8, 9), (8, 10), (0, 7), (0, 6))), (1, ((0, 4), (0, 5), (1, 2), (6, 7), (8, 9), (8, 10), (1, 6), (3, 7))), (2, ((0, 4), (0, 5), (1, 2), (6, 7), (8, 9), (8, 10), (1, 7), (3, 6))), (1, ((0, 3), (1, 4), (1, 5), (6, 7), (8, 9), (8, 10), (0, 6), (2, 7)))]),
((9,), [(2, ((0, 1), (0, 3), (1, 2), (6, 9), (6, 10), (7, 8), (4, 7), (5, 8))), (1, ((0, 1), (0, 3), (1, 2), (7, 8), (7, 10), (8, 9), (4, 6), (5, 6))), (3, ((1, 4), (1, 5), (2, 3), (6, 7), (6, 8), (7, 8), (0, 10), (0, 9))), (2, ((1, 4), (1, 5), (2, 3), (6, 7), (8, 9), (8, 10), (0, 7), (0, 6))), (4, ((0, 4), (0, 5), (1, 2), (6, 7), (8, 9), (8, 10), (1, 6), (3, 7))), (5, ((0, 4), (0, 5), (1, 2), (6, 7), (8, 9), (8, 10), (1, 7), (3, 6))), (1, ((0, 3), (1, 4), (1, 5), (6, 8), (6, 9), (7, 10), (0, 7), (2, 8))), (2, ((0, 1), (0, 3), (1, 5), (2, 4), (6, 8), (6, 10), (7, 8), (7, 9)))]),
((7,), [(2, ((0, 1), (0, 3), (1, 2), (7, 8), (7, 10), (8, 9), (4, 6), (5, 6))), (2, ((0, 3), (1, 5), (2, 4), (6, 9), (6, 10), (7, 8), (0, 7), (1, 8))), (2, ((0, 5), (1, 2), (3, 4), (6, 7), (8, 9), (8, 10), (0, 7), (1, 6))), (2, ((1, 4), (1, 5), (2, 3), (6, 7), (6, 8), (7, 8), (0, 10), (0, 9))), (1, ((1, 4), (1, 5), (2, 3), (6, 8), (7, 9), (7, 10), (0, 8), (0, 6))), (1, ((0, 4), (0, 5), (1, 2), (6, 8), (7, 9), (7, 10), (1, 8), (3, 6))), (1, ((0, 3), (1, 4), (1, 5), (6, 7), (8, 9), (8, 10), (0, 6), (2, 7))), (1, ((0, 1), (1, 2), (6, 9), (6, 10), (0, 7), (3, 7), (4, 8), (5, 8)))]),
((4,), [(1, ((0, 4), (1, 2), (3, 5), (6, 7), (8, 9), (8, 10), (0, 7), (1, 6))), (1, ((1, 4), (1, 5), (2, 3), (6, 7), (6, 8), (7, 8), (0, 10), (0, 9))), (1, ((0, 4), (0, 5), (1, 2), (6, 9), (6, 10), (7, 8), (1, 8), (3, 7))), (1, ((0, 4), (0, 5), (1, 2), (6, 9), (6, 10), (7, 8), (1, 7), (3, 8))), (1, ((0, 4), (0, 5), (1, 2), (6, 7), (8, 9), (8, 10), (1, 7), (3, 6))), (1, ((0, 3), (1, 4), (1, 5), (6, 8), (7, 9), (7, 10), (0, 8), (2, 6))), (1, ((0, 1), (0, 3), (1, 5), (6, 8), (7, 9), (7, 10), (2, 8), (4, 6))), (1, ((0, 1), (0, 3), (1, 5), (6, 7), (8, 9), (8, 10), (2, 7), (4, 6)))]),
((), [(2, ((0, 1), (0, 3), (1, 2), (6, 9), (6, 10), (7, 8), (4, 7), (5, 8))), (1, ((1, 4), (1, 5), (2, 3), (6, 8), (7, 9), (7, 10), (0, 8), (0, 6))), (1, ((1, 4), (1, 5), (2, 3), (6, 7), (8, 9), (8, 10), (0, 7), (0, 6))), (1, ((0, 4), (0, 5), (1, 2), (6, 8), (7, 9), (7, 10), (1, 6), (3, 8))), (1, ((0, 4), (0, 5), (1, 2), (6, 8), (7, 9), (7, 10), (1, 8), (3, 6))), (1, ((0, 4), (0, 5), (1, 2), (6, 7), (8, 9), (8, 10), (1, 6), (3, 7))), (1, ((0, 4), (0, 5), (1, 2), (6, 7), (8, 9), (8, 10), (1, 7), (3, 6)))]),
]


def orbit(index, extra, seeds):
    for a, b, c in product((0, 1), repeat=3):
        p = list(range(11))
        if a:
            p[4], p[5] = p[5], p[4]
        if b:
            p[7], p[8] = p[8], p[7]
        if c:
            p[9], p[10] = p[10], p[9]
        if index >= 3 and p[7] != 7:
            continue
        if any(p[x] != x for x in extra):
            continue
        for multiplicity, move in seeds:
            assert type(multiplicity) is int and multiplicity > 0
            for _ in range(multiplicity):
                yield [(p[i], p[j]) for i, j in move]


def check(index, extra, seeds):
    moves = list(orbit(index, extra, seeds))
    assert moves
    slots = Counter(sum(A+D, ()))
    for move in moves:
        assert Counter(i for edge in move for i in edge) <= slots
        for i, j in move:
            assert i != j
            assert not (2 <= min(i, j) <= 5 and max(i, j) >= 9)

    @cache
    def margin(T):
        count = sum(not T.intersection(a+d) for a, d in product(A, D))
        surviving = sum(not any(i in T and j in T for i, j in move)
                        for move in moves)
        return len(moves)*count - 4*surviving

    def group(S, u):
        return margin(S | {0}) + margin(S | {6}) + u*margin(S)

    def subsets(excluded):
        letters = sorted(set(slots) - {0, 6} - set(excluded))
        for bits in product((0, 1), repeat=len(letters)):
            yield frozenset(i for i, active in zip(letters, bits) if active)

    tests = 0
    if index < 4:
        donor = 1 if index < 3 else 7
        additions = [frozenset(extra), frozenset(), frozenset()]
        for S in subsets(extra + (donor,)):
            for u in range(3):
                # Each other label of C (or L) can be unavailable (-1),
                # leave u choices, or reduce u by one. At most two reduce u.
                options = [-1, u] + ([u-1] if u else [])
                for statuses in product(options, repeat=3):
                    if sum(0 <= v < u for v in statuses) > 2:
                        continue
                    total = group(S | {donor}, u)
                    total += sum(group(S | ext, v)
                                 for v, ext in zip(statuses, additions) if v >= 0)
                    assert total >= 0, (S, u, statuses, total)
                    tests += 1
    else:
        def bc(S, u, e, t):
            return (group(S | {1}, u) + e*group(S | {3}, u)
                    + (e*(2 not in S)+t)*group(S, u))

        for S in subsets((1, 3, 7)):
            for u, e, t in product(range(3), range(2), range(2)):
                base = bc(S | {7}, u, e, t)
                assert base >= 0
                tests += 1
                for v, f, h in product(range(max(0, u-1), u+1),
                                       range(e+1), range(t+1)):
                    assert base + 3*bc(S, v, f, h) >= 0
                    tests += 1
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    assert [extra for extra, _ in certificates] == [(), (9,), (7,), (4,), ()]
    counts = [check(i, ext, seeds) for i, (ext, seeds) in enumerate(certificates)]
    print('Verified mixed group inequalities', counts, 'total', sum(counts))
