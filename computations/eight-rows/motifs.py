"""Check the labelled-choice inequality once per graph isomorphism type."""
from collections import Counter
from functools import lru_cache
from itertools import combinations

def shapes(n, minimum=(1, 0)):
    if not n:
        yield ()
        return
    for k in range(1, n+1):
        for cycle in range(1 + int(k >= 3)):
            item = (k, cycle)
            if item >= minimum:
                for rest in shapes(n-k, item):
                    yield (item,) + rest

def check(shape):
    H = []
    cycles = Counter()
    for k, cycle in shape:
        start = len(H)
        H.extend(set() for _ in range(k))
        for a in range(start, start+k-1):
            H[a].add(a+1)
            H[a+1].add(a)
        if cycle:
            cycles[k] += 1
            H[start].add(start+k-1)
            H[start+k-1].add(start)
    V = frozenset(range(len(H)))

    @lru_cache(None)
    def matching(S):
        if not S:
            return 1
        i = min(S)
        T = S - {i}
        return matching(T) - sum(matching(T - {j}) for j in H[i] & T)

    def paths(k):
        def grow(seq):
            if len(seq) == k:
                if seq[0] < seq[-1]:
                    yield frozenset(seq)
            else:
                for a in H[seq[-1]]:
                    if a not in seq:
                        yield from grow(seq + [a])
        for x in V:
            yield from grow([x])

    triples = []
    for T in combinations(V, 3):
        h = sum(i in H[j] for i,j in combinations(T,2))
        triples.extend([frozenset(T)] * max(0, h-1))
    rhs = matching(V)
    rhs += sum(matching(V-T) for T in triples)
    rhs -= sum(matching(V-T) for T in paths(4))
    rhs -= sum(T.isdisjoint(U) for T in paths(5) for U in triples)
    rhs -= cycles[7] + cycles[4]*(cycles[4]-1)//2
    if rhs > int(not any(H)):
        raise ValueError((shape, rhs))

if __name__ == '__main__':
    total = 0
    for n in range(1, 9):
        case_count = 0
        for shape in shapes(n):
            check(shape)
            case_count += 1
        total += case_count
        print(n, case_count)
    print(total, 'motif checks passed.')
