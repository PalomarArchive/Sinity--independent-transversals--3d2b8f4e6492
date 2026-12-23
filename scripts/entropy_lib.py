"""Python mirror of DegreeTwo/Entropy/Defs.lean, used by export_entropy.py. Not trusted."""
import sys
from pathlib import Path
from collections import Counter
from functools import cache
from math import comb
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'computations'/'degree-two'/'fluxend'))
import check as C
from prices import PRICE, TRANSFERS, WEIGHT, PAST, GROUP, UNIT
R = C.R
TERMS = 3
INNER = 10**20
LOG2 = C.LOG2
DEAD = 16

def series(t, a, b):
    p, lo = INNER*a//b, 0
    for j in range(1, 2*t, 2):
        lo += 2*(p//j); p = p*a*a//(b*b)
    return lo
@cache
def loglo(a, b, t=TERMS):
    e = a.bit_length()-b.bit_length()
    if e >= 0: b <<= e
    else: a <<= -e
    if a < b: a *= 2; e -= 1
    return (series(t, a-b, a+b)+e*(LOG2+100*(e < 0)))*UNIT//INNER

pop = lambda m: m.bit_count()
nib = lambda P, i: P >> 4*i & 15
tb = lambda m, v: m >> v & 1
MAXGET = {1: 3, 5: 3, 9: 2, 11: 2}

class Star:
    def __init__(s, n, P, G): s.n, s.P, s.G = n, P, G
    def nb(s, v): return s.G >> 16*v & 65535
    @staticmethod
    def of(n, P, edges):
        G = 0
        for a, b in edges:
            assert tb(P, a) and tb(P, b) and a//4 != b//4
            G |= 1 << 16*a+b | 1 << 16*b+a
        return Star(n, P, G)
    def fills(s):
        out = []
        def go(i, x, L):
            if i == s.n: out.append((x, s.P & (65535 ^ L))); return
            for v in range(4*i, 4*i+4):
                if tb(s.P, v) and not tb(L, v): go(i+1, x | 1 << v, L | s.nb(v))
        go(0, 0, 0)
        return out

def sel(x, h): return (x & 15 << 4*h).bit_length()-1
def lost_but(S, x, i, j):
    L = 0
    for h in range(S.n):
        if h != i and h != j: L |= S.nb(sel(x, h))
    return L
def idx(h, x, m):
    if h is None: return m
    u = h[0]+pop(x & h[1])
    return 4+m if u == 0 else 8+m if u == 1 else 11
def st(x, F, v): return 2 if tb(x, v) else tb(F, v)

def akey(n, e, W, k, mv, cap): return W + (k+16*(cap+4*(n+8*(e+8*mv)))) * 2**96
def dig(W, b, i): return W >> b*i & (1 << b)-1

@cache
def atom(key):
    W = key % 2**96; q = key >> 96
    k = q % 16; q //= 16; cap = q % 4; q //= 4; n = q % 8; q //= 8; e = q % 8; mv = q//8
    cnt = dig(W, 8, 11)
    assert cnt > 0 and dig(W, 8, k-1) > 0
    ans = 0
    for r in range(13):
        t = r-e
        if not 0 <= t <= 13-n: continue
        g = WEIGHT[r]
        num = 6*sum(dig(W, 8, i)*g[i] for i in range(11)); den = 12*cnt*UNIT; tax = 0
        for (a, b), (d, got, gave) in TRANSFERS.items():
            if a == k: z = dig(mv, 6, b); num += cnt*z*d[r]; tax += z*got[r]
            if b == k: z = dig(mv, 6, a); num -= cnt*z*d[r]; tax -= z*gave[r]
        c = loglo(num, den)
        for (a, b), (d, got, gave) in TRANSFERS.items():
            if a == k: c = min(c, loglo(num+6*cnt*cap*d[r], den)-cap*got[r])
            if b == k: c = min(c, loglo(num-6*cnt*cap*d[r], den)+cap*gave[r])
        ans += R//(13*comb(12, r))*comb(13-n, t)*(c+UNIT-g[k-1]-(tax+5)//6)
    return ans
USED = set()
def at(key):
    USED.add(key); return atom(key)
@cache
def move(a, b): return C.move(a, b)
price = C.price

def base(q, m, s):
    c = price('tot', m)*(s == 2)+price('f', m)*((s == 1)-(m-1)*(s == 2))+price('b', m)*((s == 0)-(4-m)*(s == 2))
    return c+(price('don', m, s) if not q else 0)
def ecode(S, x, F, i, j, w):
    a = S.P & (65535 ^ lost_but(S, x, i, j))
    return (pop(nib(F, i))*3+st(x, F, w))*10+2*pop(nib(a, i))+tb(a, w)
def edge(t, a, b):
    return price(bool(t), a, b)-price(bool(t), b, a) if a % 2 or b % 2 else 0
def slots(S, v, rows):
    out = []
    for j in sorted(set(rows)):
        a = [w for w in range(4*j, 4*j+4) if tb(S.nb(v), w)]
        out += [(j, w) for w in a+[DEAD]*(rows.count(j)-len(a))]
    return out
def rep(S, i):
    return sum(1+[0, 8, 64][pop(S.nb(v))] for v in range(4*i, 4*i+4) if tb(S.P, v))
def tri_of(S, sl):
    (_, a), (_, b) = sl
    return a != DEAD and b != DEAD and tb(S.nb(a), b)
def trikey(z, r): return (((z[0]*1024+z[1])*1024)+z[2])*1024+r
TRI = {}
for k, v in PRICE.items():
    if k[0] == 'tri':
        e = lambda rp: rp[0]+8*rp[1].count(1)+64*rp[1].count(2)
        TRI[trikey(sorted(map(e, k[1])), e(k[2]))] = v
def tri_charge(S, i):
    r = [rep(S, h) for h in range(3)]; z = sorted(r)
    return 3*TRI.get(trikey(z, r[i]), 0)-sum(TRI.get(trikey(z, t), 0) for t in r)

def root(S, v, h, rows, fills=None):
    i = v//4; n = S.n
    fills = fills or S.fills()
    ys = [(y, idx(h, y, pop(nib(F, i)))) for y, F in fills]
    W = [(y, 256**(k-1)+(2**88 if tb(y, v) else 0)) for y, k in ys]
    oth = [j for j in range(n) if j != i]
    subs = [(0, 0)]
    for j in oth: subs += [(M | 15 << 4*j, e+1) for M, e in subs]
    sl = slots(S, v, rows) if rows else []
    tri = bool(sl) and tri_of(S, sl)
    const = tri_charge(S, i) if tri else 0
    total = 0
    for x, F in fills:
        m = pop(nib(F, i)); k = idx(h, x, m); s = st(x, F, v)
        c = base(h is not None, m, s)+const
        if pop(S.nb(v) & x) == 2: c += price('twice', m+4*(h is not None))
        for j, w in sl: c += edge(tri, ecode(S, x, F, i, j, v), ecode(S, x, F, j, i, w))
        total -= R*c
        def switches(j):
            O = (F ^ x) & 15 << 4*j; A = S.P & (65535 ^ lost_but(S, x, i, j)) & 15 << 4*i
            for w in range(4*j, 4*j+4):
                if tb(O, w):
                    fr = A & (65535 ^ S.nb(w)); y = x ^ x & 15 << 4*j | 1 << w
                    yield pop(O), fr, idx(h, y, pop(fr))
        if s == 2:
            masses = []
            for j in oth:
                z = 0
                for b, fr, ky in switches(j):
                    if (m == 1) != (pop(fr) == 1): z += (6//b)*64**ky
                masses.append((15 << 4*j, z))
            loc = sum(z > 0 for _, z in masses)
            alt = [w for w in range(4*i, 4*i+4) if tb(F, w) and w != v]
            u = 0
            if m == 1: u = min(4-pop(nib(S.P, i)), MAXGET[k]-loc)
            elif m == 2: u = 2-pop(S.nb(alt[0]))
            elif k == 7: u = int(not loc and all(pop(S.nb(w)) < 2 for w in alt))
            for M, e in subs:
                w = sum(z for y, z in W if y & M == x & M)
                mv = sum(z for J, z in masses if not M & J)
                for cap in range(u+1):
                    total += comb(u, cap)*at(akey(n+u, e+u-cap, w, k, mv, cap))
        elif s == 0 and m == 1:
            for j in oth:
                if S.nb(v) & x & 15 << 4*j:
                    for b, fr, ky in switches(j):
                        if tb(fr, v): total += move(k, ky)//(b*pop(fr & ~F))
    return total

def donor_ch(m, s, d):
    return price('only', m, d)+sum(price('self', m, d, t)*(3*(s == t)-c+(d == t)) for t, c in enumerate((4-m, m-1, 1)))
def donor_net(S, fills, v, w):
    return R*sum(donor_ch(pop(F & 15), st(x, F, v), st(x, F, w)) for x, F in fills)
def spare_net(fills, v, u, role):
    return R*sum(price('extra', role, pop(F & 15), st(x, F, v), u) for x, F in fills)
def wing_net(fills, v, w, c, role):
    return R*sum(price('wing', role, pop(F & 15), st(x, F, v), st(x, F, c), pop(nib(F, w//4)), st(x, F, w), int(c == DEAD)) for x, F in fills)

def full(a, i): return ((1 << a)-1) << 4*i
def admissible(S):
    """at most two contacts per label; donors into a row; links"""
    g = [S.nb(v) for v in range(12)]
    return all(pop(z) <= 2 for z in g) and C.allowed(g)

# ---- conditions for the four kinds of one-root stars; the root is the last label of row 0
def clear(S, i): return all(pop(nib(S.nb(q), i)) <= 1 for q in range(12))
def ord_cond(S, v): return clear(S, 0)
def spare_cond(S, v, u, role):
    size = pop(nib(S.P, 0)); con = sum(pop(S.nb(w)) for w in range(4) if w != v)
    if not all(pop(S.nb(w)) <= 1 for w in range(4) if w != v): return False
    if not clear(S, 0): return False
    if u == 0 and not (2 <= size and con <= size-2): return False
    if u == 1 and not size <= 2: return False
    if u == 2 and not size == 1: return False
    if con > max(0, 2-role): return False
    return role != 3 or (size, u) in ((4, 0), (2, 1), (1, 2))
def wing_dat(S, v, j):
    """donor and centre (DEAD if deleted), or None"""
    w = next((w for w in range(4*j, 4*j+4) if tb(S.nb(v), w)), None)
    if w is None: return None
    c = next((c for c in range(4) if c != v and tb(S.nb(w), c)), DEAD)
    return w, c
def wing_cond(S, v, j, w, c):
    if not clear(S, j) or S.nb(w) & (65535 ^ 15): return False
    if c == DEAD and pop(S.P & 15) > 2: return False
    return not any(pop(S.nb(l) & 15) > 1 for l in range(4, 12) if l != w)
def donors_of(S, v):
    out = [None]
    if S.P & 15 != 15: out.append(DEAD)
    return out+[w for w in range(4) if w != v and tb(S.P, w) and S.nb(w) == 0]
def margin(net, M, d=1): return 4*net-GROUP*M*d*R

def check_star(S, v):
    """list of (kind, data, margin per filling) for the root v"""
    fl = S.fills(); M = len(fl); out = []
    if not M: return out
    if ord_cond(S, v):
        r = root(S, v, None, [1, 2], fl)
        for w in donors_of(S, v):
            out.append(('ordinary', w, margin(r-(0 if w is None else donor_net(S, fl, v, w)), M)//M))
    for u in range(3):
        rs = [q for q in range(4) if spare_cond(S, v, u, q)]
        if rs:
            r = root(S, v, (u, 0), [1, 2], fl)
            for q in rs: out.append(('spare', (u, q), margin(r-spare_net(fl, v, u, q), M)//M))
    for j in (1, 2):
        d = wing_dat(S, v, j)
        if d:
            w, c = d; rs = (0, 1) if wing_cond(S, v, j, w, c) else ()
            if rs:
                r = root(S, v, (int(c == DEAD), 1 << w), [1, 2], fl)
                for q in rs: out.append(('wing%d' % q, (w, c), margin(r-wing_net(fl, v, w, c, q), M)//M))
    return out

# ---- stars with several roots
MUT = lambda kind, m, s: price(('mut', kind), m, s)
def core_star(rest, sz, spare):
    """donor rows 1..3 hold the three-row star `rest` (sizes sz) and the donor, numbered last"""
    P = 7 | (8 if spare else 0); E = []
    for i in range(3):
        P |= full(sz[i]+1, i+1); d = 4*(i+1)+sz[i]
        E += [(j, d) for j in range(3) if j != i]
    E += [(a+4, b+4) for a, b in rest]
    return Star.of(4, P, E), [4*(i+1)+sz[i] for i in range(3)]
def core_net(S, D, spare, fl):
    h = (0, sum(1 << d for d in D))
    r = sum(root(S, v, h, [], fl) for v in range(3))+sum(root(S, d, None, [], fl) for d in D)
    for d in D: r += 3*R*sum(price('only', pop(nib(F, d//4)), st(x, F, d)) for x, F in fl)
    for x, F in fl:
        k = pop(F & 15); u = pop(x & h[1])
        c = price('row', k+4, u)-price('tot', k)-price('extra', 3, k, st(x, F, 3), min(2, u))+C.fee(3, (1 << u)-1+8*(not spare))
        r -= R*c
    return r
def center_net(S, kind, D, mates, fl):
    """row 0 = centre 0, wings 1, 2, spare 3; D the donors on 01 and 02; mates[j] = (count, mask) of the other donor into the
    row of donor j, for j < kind"""
    h = (0, 1 << D[0] | 1 << D[1])
    r = root(S, 0, h, [1, 2], fl)
    for j, w in enumerate(D, 1):
        if j <= kind: r += root(S, w, (mates[j-1][0], 1 << j | mates[j-1][1]), [0, 0], fl)
        else:
            r += root(S, w, None, [0, 0], fl)
            r += 3*R*sum(price('only', pop(nib(F, w//4)), st(x, F, w)) for x, F in fl)
    for x, F in fl:
        k = pop(F & 15); u = pop(x & h[1]); masks = tb(x, D[0])+2*tb(x, D[1])+16*(1-tb(S.P, 3))
        c = price('row', k+4, u)-price('tot', k)-price('extra', kind, k, st(x, F, 3), u)
        for j, w in enumerate(D, 1):
            if j <= kind: c += MUT(kind, pop(nib(F, j)), st(x, F, w))-MUT(kind, k, st(x, F, j))
            else: c -= price('wing', kind, k, st(x, F, j), st(x, F, 0), pop(nib(F, j)), st(x, F, w), tb(x, D[2-j]))
            masks += (2 << j)*int(not tb(S.P, j) or pop(S.nb(j) & x & (65535 ^ 1 << w)) > 0)
        if kind == 1: c -= price('cyc', tb(x, D[1])+2*(1-tb(S.P, 2))+4*(1-tb(S.P, 5))+8*(1-tb(S.P, 3))+16*(1-tb(S.P, 7)))
        r -= R*(c+C.fee(kind, masks))
    return r
def bridge_net(S, fl):
    r = root(S, 0, None, [1, 2], fl)
    for x, F in fl:
        for i, j in ((1, 2), (2, 1)):
            dead = lambda q, l: 1-tb(S.P, 4*q+l)
            r -= R*C.cycle_cost(dead(i, 1)+2*tb(x, 0)+4*dead(j, 1)+8*dead(i, 3)+16*dead(j, 3))
    return r
