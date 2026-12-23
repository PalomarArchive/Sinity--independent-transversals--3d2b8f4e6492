"""Python mirror of DegreeTwo/Cover/Defs.lean and GenDefs.lean (functions only).

Shared by the exporters. `export_cover.py` carries its own copy of the first part.
"""
import sys
sys.setrecursionlimit(10000)

# ---------------------------------------------------------------- link codes
def mask_up_to(f, n):
    return sum(1 << q for q in range(n) if f(q))


def sw(i, j, x):
    return j if x == i else i if x == j else x


def test(c, q):
    return c >> q & 1 == 1


def swap_row(i, j, c):
    return mask_up_to(lambda q: test(c, 4 * sw(i, j, q // 4) + q % 4), 16)


def swap_col(i, j, c):
    return mask_up_to(lambda q: test(c, 4 * (q // 4) + sw(i, j, q % 4)), 16)


def transp(c):
    return mask_up_to(lambda q: test(c, 4 * (q % 4) + q // 4), 16)


TR = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def gen(g, c):
    if g < 6:
        return swap_row(*TR[g], c)
    if g < 12:
        return swap_col(*TR[g - 6], c)
    return transp(c)


def deg_ok(c):
    return all(sum(test(c, 4 * u + v) for v in range(4)) <= 2 and
               sum(test(c, 4 * v + u) for v in range(4)) <= 2 for u in range(4))


def code(E):
    return sum(1 << (4 * (3 - a) + (7 - b)) for a, b in E)


# ---------------------------------------------------------------- slot configurations
def inE(E, a, b):
    return any((x == a and y == b) or (x == b and y == a) for x, y in E)


def int_tab(k, E):
    out = []
    for S in range(8 * k):
        nb = [b for b in range(4 * k) if inE(E, S // 2, b)]
        out.append(nb[S % 2] + 1 if S % 2 < len(nb) else 0)
    return out


def fwd_tab(k, I):
    return [[t] if I[t] else [t] + [a for a in range(8 * k) if t < a and a // 2 != t // 2 and I[a] == 0]
            for t in range(8 * k)]


def partner(p, S):
    return p[S] if S < len(p) else S


def content(k, I, p, S):
    return 4 * k + 1 + min(S, partner(p, S)) if I[S] == 0 else I[S] - 1


def row_pairing(k, I, p, i):
    out = []
    for s in range(8):
        cs = content(k, I, p, 8 * i + s)
        out.append(next((t for t in range(8) if t != s and content(k, I, p, 8 * i + t) == cs), s))
    return out


def pairs_of(p):
    return [(min(s // 2, p[s] // 2), max(s // 2, p[s] // 2)) for s in range(8) if s < p[s]]


def allowed_abs(p):
    pairs = pairs_of(p)
    if not pairs:
        return True
    return (len(pairs) in (2, 3) and len(set(pairs)) == len(pairs)
            and len({v for q in pairs for v in q}) == 3)


def slot_d(I, p, S):
    if I[S] != 0:
        return ()
    if partner(p, S) == S:
        return (S // 2,)
    if S < partner(p, S):
        return (S // 2, partner(p, S) // 2)
    return ()


def dkey(d):
    return 64 * (d[0] + 1) if len(d) == 1 else 64 * (d[0] + 1) + d[1] + 1 if len(d) == 2 else 0


def norm_d(k, I, p):
    slots = [S for S in range(8 * k) if slot_d(I, p, S)]
    slots.sort(key=lambda S: 32 * dkey(slot_d(I, p, S)) + S)
    return tuple(slot_d(I, p, S) for S in slots)


def dcode(ds):
    c = 0
    for d in reversed(ds):
        c = dkey(d) + 4096 * c
    return c


def row_check(k, I, q):
    return len(q) % 8 != 0 or allowed_abs(row_pairing(k, I, q, len(q) // 8 - 1))


def allow_of(alw, k, I, q):
    if alw == 1:
        return len(q) != 8 or bool(pairs_of(row_pairing(k, I, q, 0)))
    if alw == 2:
        t = len(q) - 1
        a = q[t]
        if t == 3:
            return a in (6, 7)
        if t in (6, 7):
            return a in (3, 14, 15)
        if t == 11:
            return a in (14, 15)
    return True


def special_of(spec, T):
    if spec == 1:
        return any((1, x) in T and (x, y) in T and (5, y) in T for x in (2, 3) for y in (6, 7))
    if spec == 2:
        return (3, 7) in T
    if spec == 3:
        return T == ((1, 3), (2, 6), (3, 7), (5, 7))
    return False


def children(k, I, F, alw, pre):
    t = len(pre)
    if t in pre:
        cands = [pre.index(t)]
    else:
        cands = [a for a in F[t] if a not in [x for x in pre if t < x]]
    return [pre + [a] for a in cands if row_check(k, I, pre + [a]) and allow_of(alw, k, I, pre + [a])]


def enum(k, I, F, alw, pre, leaf):
    """Number of nodes below `pre`; `leaf` is called on every full configuration."""
    if len(pre) == 8 * k:
        leaf(pre)
        return 1
    return 1 + sum(enum(k, I, F, alw, q, leaf) for q in children(k, I, F, alw, pre))


def all_pairs(k):
    return [(a, b) for a in range(4 * k) for b in range(a + 1, 4 * k) if a // 4 != b // 4]


def ext_enum(st, pairs):
    out = []

    def rec(i, acc):
        if i == len(pairs):
            out.append(tuple(acc))
            return
        e = pairs[i]
        if st(e) != 1:
            rec(i + 1, acc)
        if st(e) != 0 and sum(e[0] in x for x in acc) < 2 and sum(e[1] in x for x in acc) < 2:
            rec(i + 1, acc + [e])
    rec(0, [])
    return out


# ---------------------------------------------------------------- GenDefs.lean
def valid_sym(k, pi):
    n = 4 * k
    return (len(pi) == n and all(x < n for x in pi) and len(set(pi)) == n
            and all(pi[a] // 4 == pi[4 * (a // 4)] // 4 for a in range(n)))


def map_pair_code(pi, e):
    x, y = pi[e[0]], pi[e[1]]
    return 64 * x + y if x <= y else 64 * y + x


def sym_e(pi, E):
    return sorted(map_pair_code(pi, e) for e in E)


def map_d(pi, d):
    return tuple(sorted(pi[a] for a in d))


def sym_order(pi, T):
    return [c % 32 for c in sorted(32 * dkey(map_d(pi, T[i])) + i for i in range(len(T)))]


def sym_d(pi, T):
    return tuple(map_d(pi, T[i]) for i in sym_order(pi, T))


def ecode(EC):
    c = 0
    for x in reversed(EC):
        c = x + 4096 * c
    return c


def kcode(EC, D):
    return dcode(D) + 2 ** 300 * ecode(EC)


def enum_g(k, I, F, allow, pre, leaf):
    """As `enum`, with the branch condition given as a function of the extended prefix."""
    if len(pre) == 8 * k:
        leaf(pre)
        return 1
    t = len(pre)
    cands = [pre.index(t)] if t in pre else [a for a in F[t] if a not in [x for x in pre if t < x]]
    return 1 + sum(enum_g(k, I, F, allow, pre + [a], leaf) for a in cands
                   if row_check(k, I, pre + [a]) and allow(pre + [a]))
