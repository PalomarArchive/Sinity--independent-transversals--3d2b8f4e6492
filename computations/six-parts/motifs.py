"""Exact pointwise certificate over all 2^15 labeled graphs on six vertices.

No package dependencies. A subset sum over edge masks counts ordinary
(non-induced) subgraphs. All displayed motif counts are unlabelled copies,
so each edge subset contributes once, irrespective of its automorphisms.
"""

from itertools import combinations

VERTICES = range(6)
EDGES = tuple(combinations(VERTICES, 2))
N = 1 << len(EDGES)


def components(mask):
    """Sorted positive degree sequences, one per non-isolated component."""
    adj = [set() for _ in VERTICES]
    for k, (a, b) in enumerate(EDGES):
        if mask & (1 << k):
            adj[a].add(b)
            adj[b].add(a)
    unseen = {i for i in VERTICES if adj[i]}
    result = []
    while unseen:
        todo = [unseen.pop()]
        degrees = []
        while todo:
            i = todo.pop()
            degrees.append(len(adj[i]))
            for j in adj[i] & unseen:
                todo.append(j)
                unseen.remove(j)
        result.append(tuple(sorted(degrees, reverse=True)))
    return tuple(sorted(result))


def subset_sums(values):
    """Replace each entry by the sum over all subsets of its edge set."""
    for k in range(len(EDGES)):
        bit = 1 << k
        for mask in range(N):
            if mask & bit:
                values[mask] += values[mask ^ bit]
    return values


# Each component type listed here is determined by its degree sequence.
edge = (1, 1)
wedge = (2, 1, 1)
triangle = (2, 2, 2)
star3 = (3, 1, 1, 1)
path3 = (2, 2, 1, 1)
paw = (3, 2, 2, 1)


def rhs_coefficients():
    # Six times the right side of (1). Positive or negative primed counts
    # correspond to adding one separate edge with the opposite coefficient.
    coeff = {(edge,) * k: 6 * (-1) ** k for k in range(4)}
    for motif, factor in [
        (wedge, 6),
        (triangle, -6),
        (star3, -6),
        (path3, -6),
        (paw, 5),
    ]:
        coeff[(motif,)] = factor
        coeff[(edge, motif)] = -factor
    return coeff


def edge_list(mask):
    return " ".join(f"{i}{j}" for k, (i, j) in enumerate(EDGES) if mask & (1 << k))


def verify():
    types = [components(mask) for mask in range(N)]
    coeff = rhs_coefficients()
    rhs = subset_sums([coeff.get(t, 0) for t in types])
    slack = [6 * int(mask == 0) - value for mask, value in enumerate(rhs)]
    if min(slack) < 0:
        bad = slack.index(min(slack))
        raise ArithmeticError(f"inequality fails on {edge_list(bad)}")
    print(f"PASS (1) on {N} labeled graphs, equality on {slack.count(0)}")
