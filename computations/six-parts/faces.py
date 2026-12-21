"""Cone from mixtures of unsaturated vertices and certify each quadratic bound."""

from collections import Counter
from functools import lru_cache
import numpy as np
from charges import DEN
from vertices import H, U, V, I, group, saturated
from saturated import matching_tensor


def ids(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x -= bit


def mask(bits):
    return sum(1 << i for i, b in enumerate(bits) if b)


def verify(k, pts, table, neighbors):
    n = len(pts)
    P = np.array(pts, dtype=np.int64)
    A = np.array([table[v] for v in pts], dtype=np.int64)
    Z = 4 - np.stack([P[:, list(u)].sum(axis=1) for u in U], axis=1)
    ss = Z.sum(1)
    ix = {v: i for i, v in enumerate(pts)}
    regular = {i for i, v in enumerate(pts) if saturated(v)}
    forbidden = {
        ix[d]: regular - {ix[d]} - {ix[v] for v in adjacent}
        for d, adjacent in neighbors.items()
    }

    # Faces are sets of vertices. Symmetry keys encode the defining
    # inequalities that are tight on the entire face.
    gp = np.array(
        [list(g) + [15 + j for j in g] + [30 + j for j in p] for p, g in group(k)],
        dtype=np.int64,
    )
    permuted_bits = np.left_shift(1, gp).T
    cuts = [mask(P[:, j] == t + 2 * (j in H[:k])) for t in (0, 2) for j in I]
    cuts.extend(mask(Z[:, j] == 0) for j in V)

    @lru_cache(None)
    def facets(f):
        out = []
        for b in sorted(
            {f & c for c in cuts} - {f, 0}, key=int.bit_count, reverse=True
        ):
            if not any(b & x == b for x in out):
                out.append(b)
        return tuple(out)

    def key(f):
        tight = [j for j, c in enumerate(cuts) if f & c == f]
        return int(permuted_bits[tight].sum(axis=0).min())

    C = matching_tensor().reshape(15, 225)

    def pair(a, b):
        deficit = (
            ss[a, None] * ss[None, b]
            + 2 * ss[a, None]
            + 2 * ss[None, b]
            - 2 * Z[a] @ Z[b].T
        )
        return 2 * A[a] @ P[b].T + 2 * P[a] @ A[b].T - (DEN // 4) * deficit

    def matrix(a, b):
        # 6*DEN times the sum, over first-slot vertices in a, of
        # the polar form on the last two slots (restricted to b).
        K = (P[a].sum(0) @ C).reshape(15, 15)
        R = (P[b] @ K @ P[b].T) * (DEN // 8)
        R += len(a) * pair(b, b)
        t = pair(a, b).sum(0)
        R += t[None, :]
        R += t[:, None]
        for j, d in enumerate(b):
            if d in forbidden:
                bad = [i for i, z in enumerate(b) if z in forbidden[d]]
                R[j, bad] = 0
                R[bad, j] = 0
        return R

    def scores(u, v, candidates):
        # A search heuristic only. Every resulting anchor is checked
        # independently against all compatible pairs in its face.
        K = (P[u] @ C).reshape(15, 15)
        return (
            P[candidates] @ (K @ P[v]) * (DEN // 8)
            + pair(candidates, [u, v]).sum(1)
            + pair([u], [v])[0, 0]
        )

    def anchor(seq, pot):
        while pot:
            top = max(ss[j] for j in pot)
            a = [j for j in pot if ss[j] == top]
            R = matrix(a, seq)
            bound = 12 * DEN * len(a)
            if R.max() <= bound:
                return a
            if len(seq) < 150 and np.all(
                np.maximum(R - bound, 0).sum(1) + R.diagonal() <= bound
            ):
                hist["diagonal"] += 1
                return a
            i, j = np.unravel_index(R.argmax(), R.shape)
            row = scores(seq[i], seq[j], pot)
            nxt = [j for j, c in zip(pot, row) if c <= 12 * DEN]
            if len(nxt) >= len(pot):
                raise ValueError("no progress")
            pot = nxt
            del R
        raise ValueError(("no certified anchor", k, seq))

    seen = set()
    hist = Counter()

    def visit(f):
        key0 = key(f)
        if key0 in seen:
            return
        seen.add(key0)
        seq = list(ids(f))
        pot = [j for j in seq if ss[j] > 0]
        if not pot:
            hist["saturated"] += 1
            return
        hist["anchors"] += 1
        support = sum(1 << j for j in anchor(seq, pot))
        for child in facets(f):
            if child & support != support:
                visit(child)

    visit((1 << n) - 1)
    print("full", k, n, "vertices,", dict(hist), flush=True)
