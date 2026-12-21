"""Cubic checks on faces with six tight row equations."""

from functools import lru_cache
from itertools import permutations
import numpy as np
from charges import DEN
from vertices import V, E, I, M, H, neighbors, group, permute


def matching_tensor():
    C = np.zeros((15, 15, 15), dtype=np.int64)
    for matching in M:
        for t in permutations(matching):
            C[t] = 1
    return C


def polarized(pts, table):
    # 6*DEN times the symmetric polarization of the excess over two.
    P = np.array(pts, dtype=np.int64)
    A = np.array([table[v] for v in pts], dtype=np.int64)
    W = 2 * (A @ P.T)
    W = W + W.T
    h = np.einsum("ijk,ai,bj,ck->abc", matching_tensor(), P, P, P, optimize=True)
    return h * (DEN // 8) + W[:, :, None] + W[:, None, :] + W[None, :, :] - 12 * DEN


def verify(k, pts, table):
    n = len(pts)
    tensor = polarized(pts, table)
    index = {v: i for i, v in enumerate(pts)}
    action = [[index[permute(v, g)] for v in pts] for _, g in group(k)]
    cuts = [
        frozenset(i for i, v in enumerate(pts) if v[e] == b + 2 * (e in H[:k]))
        for e in I
        for b in (0, 2)
    ]
    nb = neighbors(pts)
    doubles = frozenset(nb)
    all_ids = frozenset(range(n))
    for d, N in nb.items():
        w = sorted(N | {d})
        if tensor[d][np.ix_(w, w)].max() > 0:
            raise ValueError(("apex", k, d))
        if k <= 1:
            # The exposing functional is the dot product of doubled arrays.
            score = [sum(a * b for a, b in zip(pts[d], v)) for v in pts]
            if score[d] <= 16 or max(score[j] for j in all_ids - {d}) > 16:
                raise ValueError("section height")
            if {j for j in all_ids if score[j] == 16} != N:
                raise ValueError("section")
            cuts.append(N)
        else:
            w = sorted(N)
            if tensor[np.ix_(w, w, w)].max() > 0:
                raise ValueError("neighbor triple")

    @lru_cache(None)
    def facets(f):
        sub = {c & f for c in cuts if c & f and c & f != f}
        return [a for a in sub if not any(a < b for b in sub)]

    seen = set()

    def visit(f):
        if f in seen or not f - doubles:
            return
        for g in action:
            seen.add(frozenset(g[j] for j in f))
        R = tensor[sorted(f - doubles)].sum(0)
        # With two designated heavy edges, the chain can end on an
        # arbitrary law on neighboring vertices within the current face.
        for d in f & doubles:
            w = sorted(f & nb[d])
            if w and R[np.ix_(w, w)].max() > 0:
                raise ValueError("neighbor pair")
        sub = set()

        def check(h):
            if h in sub or not h - doubles:
                return
            sub.add(h)
            w = sorted(h - doubles)
            block = R[np.ix_(w, w)]
            if block.max() <= 0:
                return
            if block.sum(0).max() > 0:
                raise ValueError(("nested faces", k, f, h))
            for child in facets(h):
                check(child)

        check(f)
        for child in facets(f):
            visit(child)

    visit(all_ids - doubles if k <= 1 else all_ids)
    print("saturated", k, n, "vertices,", len(seen), "face sets", flush=True)
    return {pts[d]: {pts[i] for i in N} for d, N in nb.items()}
