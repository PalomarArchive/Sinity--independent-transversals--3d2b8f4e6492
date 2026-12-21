"""Exact reduction certificates for independent transversals at maximum degree two."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def bits(indices):
    return sum(1 << i for i in set(indices))


def row(i):
    return range(4*i, 4*i+4)


def interfaces(slots):
    """Group boundary slots into distinct outside labels of degree one or two."""
    if not slots:
        yield ()
        return
    i, *tail = slots
    for rest in interfaces(tail):
        yield tuple(sorted(((i,),) + rest))
    for k, j in enumerate(tail):
        if i != j:
            for rest in interfaces(tail[:k]+tail[k+1:]):
                yield tuple(sorted(((i,j),) + rest))


def boundaries(k, edges):
    degrees = Counter(v for e in edges for v in e)
    assert all(d <= 2 for d in degrees.values())
    slots = [v for v in range(4*k) for _ in range(2-degrees[v])]
    return sorted(set(interfaces(slots)))


def exceptional(pairs):
    # These are the only three types not eliminated by the one-row check.
    return (not pairs or
            (len(pairs) in (2,3) and len(set(pairs)) == len(pairs)
             and len(set().union(*pairs)) == 3))


def passes_one_row(k, edges, boundary):
    for i in range(k):
        R = set(row(i))
        neighbors = [R.intersection(D) for D in boundary]
        for j in set(range(4*k)) - R:
            neighbors.append({v for v in R if (min(v,j),max(v,j)) in edges})
        if not exceptional([tuple(sorted(D)) for D in neighbors if len(D)==2]):
            return False
    return True


def pairings(slots):
    if not slots:
        yield ()
        return
    a = slots[0]
    for i in range(1,len(slots)):
        for rest in pairings(slots[1:i]+slots[i+1:]):
            yield ((a,slots[i]),)+rest


def hit(move, selected):
    return any(selected & e == e for e in move)


@lru_cache(None)
def possible(sizes):
    # Bit S of h means this move hits the subset encoded by the integer S.
    n = len(sizes)
    present = [bits(S for S in range(1<<n) if S >> i & 1) for i in range(n)]
    slots = [i for i,d in enumerate(sizes) for _ in range(d)]
    result = {}
    for pairs in pairings(slots):
        h = 0
        for a,b in pairs:
            if a != b:
                h |= present[a] & present[b]
        result[h] = frozenset(bits((a,b)) for a,b in pairs if a != b)
    return result


def cover(hits, levels, start=0):
    # Bit S of levels[j] means S still needs strictly more than j hits.
    if not levels:
        return ()
    for i in range(start,len(hits)):
        move = hits[i]
        if levels[-1] & ~move:
            continue
        new = tuple((x & ~move) | (y & move) for x,y in zip(levels,levels[1:]))
        tail = cover(hits,new,i)
        if tail is not None:
            return (move,)+tail
    return None


def find_mixture(boundary, demands, target):
    moves = possible(tuple(map(len,boundary)))
    force = bits(S for S,q in demands if q == target)
    hits = [h for h in moves if not force & ~h]
    for width in range(1,5):
        levels = tuple(bits(S for S,q in demands if width*q > j*target)
                       for j in range(width))
        choice = cover(hits,levels)
        if choice is not None:
            return [moves[h] for h in choice]
    raise ValueError(('no small mixture', boundary))


def check(k, edges, boundary, forbidden=0, mixture=None):
    assert all(0 <= i < j < 4*k and i//4 != j//4 for i,j in edges)
    assert all(1 <= len(D) <= 2 and len(set(D)) == len(D) for D in boundary)
    assert Counter(v for e in (*edges,*boundary) for v in e) == Counter({i:2 for i in range(4*k)})
    options = [bits(X) for X in product(*(row(i) for i in range(k)))
               if all(e not in edges for e in combinations(X,2))]
    target = 2**k
    demands = []
    for S in range(1 << len(boundary)):
        if forbidden and S & forbidden == forbidden:
            continue  # two outside labels known to be in the same row
        blocked = bits(v for i,D in enumerate(boundary) if S >> i & 1 for v in D)
        count = sum(X & blocked == 0 for X in options)
        if count < target:
            demands.append((S,target-count))
    if mixture is None:
        mixture = find_mixture(boundary,demands,target)
    # Check the degree budget and the pointwise inequality for the chosen moves.
    assert mixture
    for move in mixture:
        assert all(0 < e < (1 << len(boundary)) and e.bit_count()==2 for e in move)
        for i,D in enumerate(boundary):
            assert sum((e >> i) & 1 for e in move) <= len(D)
    for S,q in demands:
        hits = sum(hit(M,S) for M in mixture)
        assert target*hits >= q*len(mixture)
    return len(mixture)


def links():
    # All row-pair graphs up to permuting each side and swapping the sides.
    seen = set()
    for m in range(3,9):
        for E in combinations(product(row(0),row(1)),m):
            if E in seen or any(sum(v in e for e in E)>2 for v in range(8)):
                continue
            for a,b in product(permutations(row(0)),permutations(row(1))):
                for p in (a+b,b+a):
                    seen.add(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in E)))
            yield E


CYCLE = ((0,4),(0,5),(1,4),(1,6),(2,5),(2,6))
PATH_EDGE = ((0,4),(0,5),(1,4),(2,6))
EXTERIOR = ((1,3),(2,6),(3,7),(5,7))  # a,b,c,d


def triangle_mixture(T):
    # Entries 0,1,2 are a,c,d. Entries from 3 onwards see labels 9,10,11.
    cross = []
    for assignment in permutations((9,10,11)):
        cross.append({bits((i,j)) for i,v in enumerate(assignment)
                      for j,D in enumerate(T[3:],3) if v in D})
    demands = []
    for S in range(1 << len(T[3:])):
        blocked = {v for i,D in enumerate(T[3:]) if S >> i & 1 for v in D}
        if len(blocked)==3:
            demands.append((S,3))
    small = find_mixture(T[3:],demands,4)
    triangle = {bits(pair) for pair in combinations(range(3),2)}
    separate = [triangle | {e << 3 for e in M} for M in small]
    return cross*len(separate) + separate*len(cross)


def nonmutual():
    E=((0,4),(1,4))
    checks = Counter()
    for a,b in product((2,3), repeat=2):
        pairs = ((0,2),) + ((1,2),)*(a-2) + ((5,6),(5,7)) + ((6,7),)*(b-2)
        left = [3,3]+[1,2]*(3-a)
        right = [6,7]*(3-b)
        shapes = set()
        for k in range(min(len(left),len(right))+1):
            for s in combinations(left,k):
                for t in permutations(right,k):
                    singles = Counter(left+right) - Counter(s+t)
                    T = pairs + tuple(sorted(zip(s,t))) + tuple((v,) for v in singles.elements())
                    if T in shapes:
                        continue
                    shapes.add(T)
                    checks[check(2,E,T)] += 1
    print('Two rows, both with double hits', checks, flush=True)
    return sum(checks.values())


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    one = Counter()
    for T in boundaries(1,()):
        if not passes_one_row(1,(),T):
            one[check(1,(),T)] += 1
    print('One row',one,flush=True)

    two = Counter()
    pending = set()
    exceptions = 0
    representatives = list(links())
    print("Link representatives",len(representatives))
    for E in representatives:
        for T in boundaries(2,E):
            if not passes_one_row(2,E,T):
                continue
            if E == PATH_EDGE[:3] and any(
                    (1,x) in T and (x,y) in T and (5,y) in T
                    for x,y in product((2,3),(6,7))):
                exceptions += 1  # Nine-cycle, no claim of reducibility here.
            elif E in (CYCLE,CYCLE+((3,7),)) and (3,7) in T:
                pending.add('cycle')
            elif E == PATH_EDGE and T == EXTERIOR:
                pending.add('path')
                for j in (0,2,3):
                    two[check(2,E,T,forbidden=bits((1,j)))] += 1
            else:
                two[check(2,E,T)] += 1
    print('Two rows',two,'nine-cycle exceptions',exceptions,flush=True)
    assert len(representatives) == 28 and exceptions == 12
    assert pending == {'cycle','path'}

    # A common outside neighbor 8 of the two labels outside the six-cycle.
    base = CYCLE + ((3,8),(7,8))
    three = Counter()
    for extra in [(), ((3,9),), ((3,9),(7,9)), ((3,9),(7,10)), ((3,7),)]:
        E = base+extra
        for T in boundaries(3,E):
            if passes_one_row(3,E,T):
                three[check(3,E,T)] += 1
    print('Three rows, six-cycle',three,flush=True)

    # b = 8 belongs to a different row from each of a,c,d.
    E = PATH_EDGE+((2,8),(6,8))
    shapes = Counter()
    for rest in sorted(set(interfaces([9,9,10,10,11,11]))):
        T = (EXTERIOR[0],EXTERIOR[2],EXTERIOR[3])+rest
        if passes_one_row(3,E,T):
            shapes[check(3,E,T,mixture=triangle_mixture(T))] += 1
    print('Three rows, path and edge',shapes,flush=True)
    assert [sum(c.values()) for c in (one,two,three,shapes)] == [39,1125,56,5]
    assert nonmutual() == 20
    print('PASS')


if __name__ == '__main__':
    main()

