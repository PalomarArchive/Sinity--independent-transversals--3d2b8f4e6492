"""Vertex lists for the four polytopes. All 15 entries are doubled."""

from itertools import combinations, permutations, product
from functools import lru_cache

V = tuple(range(6))
E = tuple(combinations(V, 2))
I = tuple(range(15))


def edge(i, j):
    return E.index((min(i, j), max(i, j)))


H = tuple(edge(i, i + 1) for i in (0, 2, 4))
U = tuple(tuple(e for e in I if i in E[e]) for i in V)
M = tuple(t for t in combinations(I, 3) if len({a for e in t for a in E[e]}) == 6)


def action(p):
    return tuple(edge(p[i], p[j]) for i, j in E)


def permute(v, g):
    return tuple(v[i] for i in g)


@lru_cache(None)
def group(k):
    heavy = set(H[:k])
    return [
        (p, g)
        for p in permutations(V)
        for g in (action(p),)
        if {g[e] for e in heavy} == heavy
    ]


def saturated(v):
    return sum(v) == 12


def kind(v):
    if not saturated(v):
        return "unsaturated"
    if any(x not in (0, 2) for x in v):
        return "other"
    # A simple 2-regular graph on six vertices.
    if any(
        all(v[edge(i, j)] for i, j in combinations(t, 2)) for t in combinations(V, 3)
    ):
        return "D"
    return "C"


def vertices(k):
    # Choose integer floors. Then complete some degree-one rows by
    # disjoint odd cycles on edges that can still increase.
    def augment(todo, half):
        if not todo:
            yield tuple(2 * w[e] + int(e in half) for e in I)
            return
        start = todo[0]
        yield from augment(todo[1:], half)
        for size in (3, 5):
            for tail in permutations(todo[1:], size - 1):
                if tail[0] > tail[-1]:
                    continue
                cycle = (start,) + tail
                arc = tuple(edge(i, j) for i, j in zip(cycle, cycle[1:] + (start,)))
                if any(bits[e] for e in arc):
                    continue
                yield from augment([i for i in todo if i not in cycle], half + arc)

    out = set()
    for bits in product((0, 1), repeat=15):
        w = [bits[e] + int(e in H[:k]) for e in I]
        degree = [sum(w[e] for e in incident) for incident in U]
        if max(degree) <= 2:
            out.update(augment([i for i in V if degree[i] == 1], ()))
    return sorted(out)


def neighbors(pts):
    # In the saturated polytope the common tight bounds define the
    # smallest face containing a pair. A segment has just two vertices.
    result = {}
    for i, v in enumerate(pts):
        if kind(v) != "D":
            continue
        adjacent = set()
        for j, w in enumerate(pts):
            if i == j:
                continue
            fixed = [e for e in I if v[e] == w[e] and v[e] % 2 == 0]
            if not any(
                h != i and h != j and all(u[e] == v[e] for e in fixed)
                for h, u in enumerate(pts)
            ):
                adjacent.add(j)
        result[i] = frozenset(adjacent)
    if any(set(result) & r for r in result.values()):
        raise ValueError("adjacent double triangles")
    return result
