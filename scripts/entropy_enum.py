"""The listed three-row stars, the closure hints and the (star, root) pairs."""
from itertools import combinations, permutations
import entropy_lib as L
import re
SMALL = [0]+[1 << i for i in range(12)]+[1 << i | 1 << j for j in range(12) for i in range(j)]
PERM = list(permutations(range(4)))
def join(G, v, N):
    G |= N << 16*v
    for w in range(12):
        if N >> w & 1: G |= 1 << 16*w+v
    return G
def mk3(sz, G): return L.Star(3, L.full(sz[0], 0) | L.full(sz[1], 1) | L.full(sz[2], 2), G)
def link_ok(S, i, j):
    d = [L.pop(L.nib(S.nb(4*i+a), j)) for a in range(4)]
    if sum(d) <= 2: return True
    return sum(d) == 3 and any(d[a] == 2 and L.tb(S.nb(4*i+a), 4*j+b) and L.pop(L.nib(S.nb(4*j+b), i)) == 2 for a in range(4) for b in range(4))
def adm(S): return all(L.pop(S.nb(v)) <= 2 for v in range(12)) and all(link_ok(S, i, j) for i, j in ((0, 1), (0, 2), (1, 2)))
def key(sz, G):
    """canonical form under permutations inside rows, with the labels in canonical order"""
    S = mk3(sz, G); V = [4*i+a for i in range(3) for a in range(sz[i])]
    nb = {v: [w for w in V if L.tb(S.nb(v), w)] for v in V}
    seen, cs = set(), []
    for cyc in (0, 1):
        for s in V:
            if s in seen or (not cyc and len(nb[s]) == 2): continue
            p = [s]; seen.add(s)
            while True:
                n = [w for w in nb[p[-1]] if w not in seen]
                if not n: break
                p.append(n[0]); seen.add(n[0])
            alts = [p, p[::-1]]
            if cyc: alts = [a[i:]+a[:i] for a in alts for i in range(len(a))]
            cs.append(min((cyc, tuple(v//4 for v in a), a) for a in alts))
    cs.sort(key=lambda t: t[:2])
    return tuple(t[:2] for t in cs), [v for t in cs for v in t[2]]
def nsets(Q): return [N for N in SMALL if N & Q == N]
REPS, HINTS = {}, {}
def step(src, sz, row):
    """sz: new sizes; the new label is the last one of the row"""
    v = 4*row+sz[row]-1; old = tuple(s-(i == row) for i, s in enumerate(sz))
    Q = sum(L.full(sz[i], i) for i in range(row+1, 3))
    tgt, idx, hints = [], {}, []
    for G in REPS[old]:
        H = 0
        for n, N in enumerate(nsets(Q)):
            G2 = join(G, v, N)
            if not adm(mk3(sz, G2)): continue
            k, order = key(sz, G2)
            if k not in idx: idx[k] = len(tgt), order; tgt.append(G2)
            t, o2 = idx[k]
            f = dict(zip(order, o2)); h = t
            ps = []
            for i in range(3):
                m = {a: f[4*i+a]-4*i for a in range(sz[i])}
                rest = [x for x in range(4) if x not in m.values()]
                for a in range(sz[i], 4): m[a] = rest.pop(0)
                ps.append(PERM.index(tuple(m[a] for a in range(4))))
            h = t*32768+ps[2]*1024+ps[1]*32+ps[0]
            H |= h << 25*n
        hints.append(H)
    REPS[sz] = tgt; HINTS[sz] = hints
def build():
    for b in range(5):
        for c in range(5):
            if b == 0 or c == 0: REPS[0, b, c] = [0]
            else: step(None, (0, b, c), 1)
    for a in (1, 2, 3):
        for b in range(5):
            for c in range(b+1): step(None, (a, b, c), 0)
def pairs(sz):
    """(star with root, root) for the stars of the given sizes without the root"""
    a, b, c = sz; Q = L.full(b, 1) | L.full(c, 2)
    for G in REPS[sz]:
        for N in nsets(Q):
            if L.pop(N >> 4 & 15) <= 1 and L.pop(N >> 8) <= 1:
                S = mk3((a+1, b, c), join(G, a, N))
                if adm(S): yield G, N, S
def rkey(sz, G, v):
    """like E.key, with the root v marked and rows 1, 2 exchanged when they have equal size; also the order and whether exchanged"""
    S = mk3(sz, G); V = [4*i+a for i in range(3) for a in range(sz[i])]
    nb = {u: [w for w in V if L.tb(S.nb(u), w)] for u in V}; best = None
    for sw in ((0, 1) if sz[1] == sz[2] else (0,)):
        col = lambda u: 3 if u == v else (0, 2, 1)[u//4] if sw else u//4
        seen, cs = set(), []
        for cyc in (0, 1):
            for s in V:
                if s in seen or (not cyc and len(nb[s]) == 2): continue
                p = [s]; seen.add(s)
                while True:
                    n = [w for w in nb[p[-1]] if w not in seen]
                    if not n: break
                    p.append(n[0]); seen.add(n[0])
                alts = [p, p[::-1]]
                if cyc: alts = [a[i:]+a[:i] for a in alts for i in range(len(a))]
                cs.append(min((cyc, tuple(map(col, a)), a) for a in alts))
        cs.sort(key=lambda t: t[:2]); k = tuple(t[:2] for t in cs)
        if best is None or k < best[0]: best = k, [u for t in cs for u in t[2]], sw
    return best
ROOTS, RHINTS = {}, {}
def perm(m):
    """the number of a permutation of four labels, given on some of them"""
    m = dict(m); rest = [x for x in range(4) if x not in m.values()]
    return PERM.index(tuple(m[a] if a in m else rest.pop(0) for a in range(4)))
def roots():
    """ROOTS[a, b, c]: the stars with root a-1, up to permutations in rows fixing the root and the exchange of rows 1, 2.
    RHINTS: for each star without the root, 28 bits for each neighbour set of the root (format of `rootHintOK`)."""
    for (a, b, c), l in list(REPS.items()):
        if not b >= c >= 1: continue
        sz = (a+1, b, c); Q = L.full(b, 1) | L.full(c, 2); tgt, idx, hs = [], {}, []
        for G in l:
            H = 0
            for n, N in enumerate(nsets(Q)):
                if L.pop(N >> 4 & 15) > 1 or L.pop(N >> 8) > 1: continue
                G2 = join(G, a, N)
                if not adm(mk3(sz, G2)): continue
                k, order, sw = rkey(sz, G2, a)
                if k not in idx: idx[k] = len(tgt), order, sw; tgt.append(G2)
                t, o2, s2 = idx[k]; f = dict(zip(order, o2)); x = sw ^ s2
                p = [perm({u % 4: f[u] % 4 for u in f if u//4 == i}) for i in range(3)]
                assert all(f[u]//4 == ((0, 2, 1) if x else (0, 1, 2))[u//4] for u in f)
                H |= (t*65536+x*32768+p[2]*1024+p[1]*32+p[0]) << 28*n
            hs.append(H)
        ROOTS[sz] = tgt; RHINTS[sz] = hs
