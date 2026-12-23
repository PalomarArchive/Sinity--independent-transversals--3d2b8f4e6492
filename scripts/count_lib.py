"""Python mirror of DegreeTwo/Count/Defs.lean (counting bounds for 4 to 12 rows).

Not trusted: the Lean kernel re-evaluates every check.  Names follow Defs.lean.
"""
from functools import lru_cache
from itertools import product
from math import lcm
from pathlib import Path
from runpy import run_path

TYPES = (0, 2, 3, 4, 5)
QI = {0: 0, 2: 1, 3: 2, 4: 3, 5: 4}


def lmasks(q):
    if q == 0:
        return [1, 1, 2, 2, 4, 4, 8, 8]
    if q == 3:
        return [3, 5, 6, 8, 8]
    return [3, 5, 2, 4, 8, 8]


def nslots(q):
    return len(lmasks(q))


def ext_slots(q):
    if q == 4:
        return [1, 3, 4, 5]
    if q == 5:
        return [4, 5]
    return list(range(nslots(q)))


def valid(q, mask):
    if q >= 4 and mask & 5 == 5:
        return False
    if q == 5 and mask & 10 == 10:
        return False
    return True


@lru_cache(None)
def blocked(q, mask):
    b = 0
    for s, l in enumerate(lmasks(q)):
        if mask >> s & 1:
            b |= l
    return b


def free_bits(q, mask):
    return 15 ^ blocked(q, mask)


def free_cnt(q, mask):
    return bin(free_bits(q, mask)).count('1')


def popc(x):
    return bin(x).count('1')


def link_ok(q, sl, labs):
    lm = lmasks(q)
    ext = ext_slots(q)
    if not sl and not labs:
        return True
    if len(sl) == 1:
        s = sl[0]
        if s not in ext:
            return False
        if len(labs) == 1:
            return lm[s] == 1 << labs[0]
        if len(labs) == 2:
            a, b = labs
            return a != b and a < 4 and b < 4 and lm[s] == (1 << a) | (1 << b)
        return False
    if len(sl) == 2:
        s, t = sl
        if s == t or s not in ext or t not in ext:
            return False
        if len(labs) == 2:
            a, b = labs
            return q < 4 and a != b and a < 4 and b < 4 and lm[s] == 1 << a and lm[t] == 1 << b
        if len(labs) == 1:
            a = labs[0]
            return q == 0 and a < 4 and lm[s] == 1 << a and lm[t] == 1 << a
    return False


@lru_cache(None)
def all_links(q):
    out = [((), ())]
    S = range(nslots(q))
    L = range(4)
    for s in S:
        for a in L:
            if link_ok(q, (s,), (a,)):
                out.append(((s,), (a,)))
        for a in L:
            for b in L:
                if link_ok(q, (s,), (a, b)):
                    out.append(((s,), (a, b)))
    for s in S:
        for t in S:
            for a in L:
                if link_ok(q, (s, t), (a,)):
                    out.append(((s, t), (a,)))
            for a in L:
                for b in L:
                    if link_ok(q, (s, t), (a, b)):
                        out.append(((s, t), (a, b)))
    return out


# ---- keys (type 0 is stored by the numbers of labels hit once and twice)

def cnt0(mask, a):
    return (mask >> (2 * a) & 1) + (mask >> (2 * a + 1) & 1)


def key_of(q, mask):
    if q == 0:
        c = [cnt0(mask, a) for a in range(4)]
        return c.count(1) + 5 * c.count(2)
    return mask


def cls_of(q, mask, s):
    if q == 0:
        c = cnt0(mask, s // 2)
        if mask >> s & 1:
            return 3 if c == 2 else 2
        return 1 if c == 1 else 0
    return s


# ---- block descriptors.  A source is (0, e): external variable e, or (i+1, l): local label l of row i.

def desc_sing(q):
    n = nslots(q)
    return dict(t=1, ty=q, nv=n, src=[[(0, e) for e in range(n)]], groups=[list(range(n))])


DESC_PAIR = dict(t=2, ty=4, nv=7,
                 src=[[(2, 1), (0, 0), (2, 0), (0, 1), (0, 3), (0, 4)],
                      [(1, 1), (0, 2), (1, 0), (0, 1), (0, 5), (0, 6)]],
                 groups=[[0, 1, 2, 3, 4], [0, 1, 2, 5, 6]])


def desc_triple(j):
    ev = [(0, 0), (0, 1)]
    od = [(0, 2), (0, 3)]
    sp = [od if i == j else ev for i in range(3)]
    return dict(t=3, ty=5, nv=4,
                src=[[(2, 1), (3, 1), (2, 0), (3, 0)] + sp[0],
                     [(1, 1), (3, 2), (1, 0), (3, 0)] + sp[1],
                     [(1, 2), (2, 2), (1, 0), (2, 0)] + sp[2]],
                groups=[[0, 1, 2, 3]])


DESCS = [desc_sing(0), desc_sing(2), desc_sing(3), DESC_PAIR, desc_triple(0), desc_triple(1), desc_triple(2)]


def mask_of(desc, sel, ext, i):
    m = 0
    for s, (kind, x) in enumerate(desc['src'][i]):
        if kind == 0:
            act = ext >> x & 1
        else:
            act = sel[kind - 1] == x + 1
        if act:
            m |= 1 << s
    return m


def ext_ok(desc, ext, k):
    return all(sum(ext >> e & 1 for e in g) <= k for g in desc['groups'])


def block_sum(rho, desc, ext):
    """rho(i, d, mask); sum over fillings of proper subsets of the rows."""
    t, q = desc['t'], desc['ty']
    total = 0
    for sel in product(range(5), repeat=t):
        if 0 not in sel:
            continue
        masks = [mask_of(desc, sel, ext, i) for i in range(t)]
        if any(sel[i] and (blocked(q, masks[i]) >> (sel[i] - 1) & 1) for i in range(t)):
            continue
        d = sum(1 for x in sel if x)
        for i in range(t):
            if sel[i] == 0:
                total += rho(i, d, masks[i])
    return total


class Cert:
    """Order n: scores Y[(k, q, mask)] = (v, w, {slot: rate}), D, and the derived alpha, beta, delta."""

    def __init__(self, n, D, Y):
        self.n, self.D, self.Y = n, D, Y
        self.L = lcm(*range(1, n + 1))

    def v(self, j, q, mask):
        return self.Y[j, q, mask][0]

    def w(self, j, q, mask):
        return self.Y[j, q, mask][1]

    def rt(self, j, q, mask, s):
        return self.Y[j, q, mask][2].get(s, 0)

    def cost0(self, k, q, mask, sl):
        return self.v(k, q, mask) + sum(self.rt(k, q, mask, s) for s in sl)

    def cost1(self, k, q, mask, sl):
        return self.w(k + 1, q, mask) + sum(self.rt(k + 1, q, mask, s) for s in sl)

    def dirv(self, k, q, mask, sl, b, fv):
        """Directed sum from an item towards a row with b free labels and flag bits fv."""
        r = self.cost0(k, q, mask, sl) + self.de[k] + (b - popc(fv) if b >= popc(fv) else 0) * self.cost1(k, q, mask, sl)
        for i, s in enumerate(sl):
            if fv >> i & 1:
                r += self.cost1(k, q, mask | 1 << s, sl)
        return r

    def hsc(self, t, k, j, q, mask):
        return ((self.n - t - k) * (self.v(j, q, mask) + self.de[j]) + k * self.w(j, q, mask)
                + sum(self.rt(j, q, mask, s) for s in ext_slots(q)))

    def resid(self, t, k, j, q, mask):
        return self.be[j] * free_cnt(q, mask) - self.al[j] - self.L * self.hsc(t, k, j, q, mask)


def bits_of(q, mask, labs):
    fb = free_bits(q, mask)
    return sum((fb >> a & 1) << i for i, a in enumerate(labs))


def rep_code(q, mask, sl, labs):
    return ((len(sl) * 3 + len(labs)) * 5 + free_cnt(q, mask)) * 4 + bits_of(q, mask, labs)


def items(k):
    """All raw items valid at level k."""
    for q in TYPES:
        for mask in range(1 << nslots(q)):
            if popc(mask) > k or not valid(q, mask):
                continue
            for sl, labs in all_links(q):
                if any(mask >> s & 1 for s in sl):
                    continue
                yield q, mask, sl, labs
