#!/usr/bin/env python3
"""Counting bound for eleven rows (qpfull/bivar).

Usage: export_count11.py NOTES_DIR PROJECT_DIR
Writes DegreeTwo/Count11/Data/C11.lean (the packed certificate), DegreeTwo/Count11/Check/C11x{i}.lean
(kernel checks of the levels) and DegreeTwo/Count11/Tables.lean.
Not trusted: the script re-runs every check of DegreeTwo/Count11/Defs.lean in Python and fails if one
does not hold; Lean re-evaluates all of them in the kernel.
"""
import sys
from math import lcm
from pathlib import Path
from runpy import run_path

NOTES = Path(sys.argv[1]).resolve()
PROJ = Path(sys.argv[2]).resolve()
lib = run_path(str(PROJ / 'scripts/count_lib.py'))
globals().update({k: v for k, v in lib.items() if not k.startswith('__')})
biv = run_path(str(NOTES / 'qpfull/bivar/check.py'))
OUT = PROJ / 'DegreeTwo/Count11'
N = 11
W = 80
OFF = 1 << 79
SENT = 1 << 78
CLAIMED = 4214
LEVELS_PER_MODULE = 3
HG = ((0, 0), (1, 2), (2, 1), (1, 1), (2, 2))


def lst(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


# ---- the type 0 items of Consts.lean (same code as export_count.py; compared with the file below)

def sig0(mask, sl, labs):
    return ([len(sl), len(labs), key_of(0, mask), free_cnt(0, mask), bits_of(0, mask, labs), popc(mask)]
            + [cls_of(0, mask, s) for s in sl]
            + [x for s in sl for x in [key_of(0, mask | 1 << s)] + [cls_of(0, mask | 1 << s, t) for t in sl]])


def canon_items():
    canon, seen = [], {}
    for mask in range(256):
        for sl, labs in all_links(0):
            if any(mask >> s & 1 for s in sl):
                continue
            sg = tuple(sig0(mask, sl, labs))
            if sg not in seen:
                seen[sg] = len(canon)
                canon.append((mask, sl, labs))
    text = '  [' + ', '.join(f'({m}, {lst(a)}, {lst(b)})' for m, a, b in canon) + ']'
    assert text in (PROJ / 'DegreeTwo/Count/Consts.lean').read_text(), 'canon0 differs from Consts.lean'
    return canon


# ---- mirrors of DefsX.lean and Count11/Defs.lean

def hits_m(q, mask):
    return sum(popc(l) for s, l in enumerate(lmasks(q)) if mask >> s & 1)


def pairing_ok(q, pi):
    n = nslots(q)
    return (len(pi) == 4 and all(a != b and a < n and b < n for a, b in pi)
            and all(sum(a == s for a, _ in pi) + sum(b == s for _, b in pi) == popc(lmasks(q)[s])
                    for s in range(n)))


def surv(pi, mask):
    return all(not (mask >> a & 1 and mask >> b & 1) for a, b in pi)


def cdiv(a, b):
    return (a + b - 1) // b


def dl_def(mv, mask):
    return sum(cdiv(c * sum(surv(pi, mask) for pi in imgs), len(imgs)) for c, imgs in mv)


def c0_def(mv):
    return 2 ** N * sum(c for c, _ in mv)


def aq(q):
    return {0: 1, 2: -2, 4: -1}.get(q, 0)


def bq(q):
    return 1 - N if q == 3 else 1


def role(q, sl, labs):
    if q == 0 or len(sl) != len(labs) or len(sl) == 0:
        return 0
    if q == 3:
        return 3
    return 2 if lmasks(q)[sl[0]] == 8 else 1


def excl(x, y, h):
    return x != 0 and y != 0 and (x == 3 or y == 3 or h == 2 or (x == 1 and y == 1))


def case_idx(h, g, x):
    if h == g:
        return 0 if h == 0 else 3 + x if h == 1 else 7 + x
    return 1 if h == 1 else 2


def rep_idx(q, mask, labs):
    return free_cnt(q, mask) * 4 + bits_of(q, mask, labs)


def x_idx(q, key, f):
    return (QI[q] * 64 + key) * 2 + f


def tab_idx(q, key, f):
    return (QI[q] * 64 + key) * 8 + f


def pack(vals):
    T = 0
    for i, x in vals.items():
        assert -OFF < x < OFF, x
        T |= (x + OFF) << (W * i)
    return T


def py_solve():
    """The recurrence of qpfull/bivar/check.py (function verify), returning everything."""
    D, Y, moves, weights = biv['read']()
    delta = [biv['correction'](Y, k) for k in range(N - 1)] + [0]
    B = list(biv['blocks']())
    T, free, perms = biv['T'], biv['free'], biv['perms']
    scale = lcm(*range(1, N + 1))
    A = [0] * N + [scale * D]

    def adjustment(j, q, mask):
        def charge(k):
            u, v = weights[k]
            return u * {0: 1, 2: -2, 4: -1}.get(q, 0) + v * (1 - N * (q == 3))
        value = charge(j) + len(free(q, mask)) * charge(j + 1)
        if j == 0:
            value -= (2 ** N) * sum(c for c, edges in moves[q])
        if j == N - 1:
            group = perms(2 if q >= 4 else q)
            for c, edges in moves[q]:
                survived = sum(all(not ((mask >> p[i]) & (mask >> p[r]) & 1) for i, r in edges) for p in group)
                value += (c * survived + len(group) - 1) // len(group)
        return value

    for k in reversed(range(N)):
        def residual(q, mask, t, j):
            v, w, energy, rates = Y[j, q, mask]
            hits = sum(len(slot) for i, slot in enumerate(T[q]) if mask >> i & 1)
            score = ((N - t - k) * (v + delta[j]) + k * w + sum(rates.values())
                     + energy * (2 * j - hits) + adjustment(j, q, mask))
            val = len(free(q, mask)) * A[j + 1] // (j + 1) - scale * score
            if j > k:
                val -= A[j] // (N - j)
            return val
        bounds = [residual(q, mask, 1, k) * (N - k)
                  for q in (0, 2, 3) for mask in range(1 << len(T[q])) if mask.bit_count() <= k]
        for t, start, scenarios in B:
            if start <= k <= N - t:
                total = sum(residual(t + 2, mask, t, k + t - len(vacant)) for vacant in scenarios for mask in vacant)
                bounds.append(total * (N - k) // t)
        A[k] = min(bounds) // scale * scale
    return D, Y, moves, weights, delta, A, adjustment


def build(canon):
    D, Y, moves, weights, delta, A, adjustment = py_solve()
    perms = biv['perms']
    c = Cert(N, D, {key: (v, w, tags) for key, (v, w, e, tags) in Y.items()})
    EN = {key: e for key, (v, w, e, tags) in Y.items()}
    c.de = delta
    c.be = [A[j + 1] // (j + 1) for j in range(N)]
    c.al = [A[j] // (N - j) for j in range(N)]
    for j in range(N):
        assert c.be[j] * (j + 1) == A[j + 1] and c.al[j] * (N - j) == A[j]
    for j in range(N - 1):
        assert (j + 1) * c.be[j] == (N - j - 1) * c.al[j + 1]
    ans = -(-c.al[0] // c.be[N - 1])
    assert ans == CLAIMED and (ans - 1) * c.be[N - 1] < c.al[0] and c.be[N - 1] > 0
    stats = dict(n=N, bound=ans, entries=len(Y), blocksums=0, residuals=0, items=0, evals=0, pairsums=0,
                 xstates=0, images=0)
    # ---- head: weights, deletion terms
    U = [u for u, v in weights]
    V = [v for u, v in weights]
    assert len(U) == N + 1 and min(U) >= 0 and min(V) >= 0
    MV = []
    for q in TYPES:
        group = perms(2 if q >= 4 else q)
        mv = [(cf, [[(p[i], p[r]) for i, r in edges] for p in group]) for cf, edges in moves[q]]
        for cf, imgs in mv:
            assert cf >= 0 and imgs and all(pairing_ok(q, pi) for pi in imgs)
            stats['images'] += len(imgs)
        MV.append(mv)
    C0 = [c0_def(mv) for mv in MV]
    dl = {}
    for q in TYPES:
        for mask in range(1 << nslots(q)):
            dl[QI[q] * 256 + mask] = dl_def(MV[QI[q]], mask)
    DLT = pack(dl)

    def Lw(j, q):
        return U[j] * aq(q) + V[j] * bq(q)

    def adjv(j, q, mask):
        return (Lw(j, q) + free_cnt(q, mask) * Lw(j + 1, q) - (C0[QI[q]] if j == 0 else 0)
                + (dl[QI[q] * 256 + mask] if j + 1 == N else 0))

    def xdef(j, q, mask):
        return EN[j, q, mask] * (2 * j - hits_m(q, mask)) + adjv(j, q, mask)

    # ---- packed tables
    tabs, xts = [], []
    for j in range(N):
        vals, xv = {}, {}
        for (k, q, mask), (v, w, rates) in c.Y.items():
            if k != j:
                continue
            assert adjv(j, q, mask) == adjustment(j, q, mask)
            key = key_of(q, mask)
            ent = {0: v, 1: w}
            for s in range(nslots(q)):
                ent[2 + cls_of(q, mask, s)] = rates.get(s, 0)
            for f, x in ent.items():
                assert vals.setdefault(tab_idx(q, key, f), x) == x, 'type 0 scores are not a function of the key'
            assert EN[j, q, mask] >= 0
            assert xv.setdefault(x_idx(q, key, 0), EN[j, q, mask]) == EN[j, q, mask]
            assert xv.setdefault(x_idx(q, key, 1), xdef(j, q, mask)) == xdef(j, q, mask)
        tabs.append(pack(vals))
        xts.append(pack(xv))
    # every state the checks read has an entry
    for j in range(N):
        for q in TYPES:
            for mask in range(1 << nslots(q)):
                if valid(q, mask) and popc(mask) <= j:
                    assert (j, q, mask) in c.Y
                    stats['xstates'] += 1
    # ---- dummy check
    for (j, q, mask), (v, w, rates) in c.Y.items():
        assert valid(q, mask) and popc(mask) <= j
        for s in ext_slots(q):
            if lmasks(q)[s] in (1, 2, 4, 8) and not mask >> s & 1:
                assert rates[s] >= 0
    # ---- block checks
    for desc in DESCS:
        t, ty = desc['t'], desc['ty']
        for k in range(0, N - t + 1):
            for ext in range(1 << desc['nv']):
                if ext_ok(desc, ext, k):
                    stats['blocksums'] += 1

                    def rho(i, d, m):
                        stats['residuals'] += 1
                        return c.resid(t, k, k + d, ty, m) - c.L * xdef(k + d, ty, m)
                    assert block_sum(rho, desc, ext) >= 0, (ty, k, ext)
    # ---- pair checks

    def dirv11(k, q, mask, sl, b, fv):
        def cost1(m):
            return c.w(k + 1, q, m) + EN[k + 1, q, m] * (4 - b) + sum(c.rt(k + 1, q, m, s) for s in sl)
        r = (c.v(k, q, mask) + EN[k, q, mask] * (4 - b) + sum(c.rt(k, q, mask, s) for s in sl) + c.de[k]
             + max(b - popc(fv), 0) * cost1(mask))
        for i, s in enumerate(sl):
            if fv >> i & 1:
                r += cost1(mask | 1 << s)
        return r

    lows = []
    for k in range(N - 1):
        low = {}
        its = [(0, m, sl, labs) for m, sl, labs in canon if popc(m) <= k]
        its += [it for it in items(k) if it[0] != 0]
        stats['items'] += len(its)
        for q, mask, sl, labs in items(k):
            ci = case_idx(len(sl), len(labs), role(q, sl, labs))
            ri = rep_idx(q, mask, labs)
            for b in range(5):
                for fv in range(1 << len(sl)):
                    val = dirv11(k, q, mask, sl, b, fv)
                    i = ci, ri * 20 + b * 4 + fv
                    if i not in low or val < low[i]:
                        low[i] = val
        for q, mask, sl, labs in its:
            stats['evals'] += 5 << len(sl)
        full = [dict() for _ in range(11)]
        for h, g in HG:
            roles = range(4) if h == g and h else (0,)
            for x in roles:
                for f in range(5):
                    for bits in range(1 << g):
                        for b in range(5):
                            for fv in range(1 << h):
                                i = (f * 4 + bits) * 20 + b * 4 + fv
                                full[case_idx(h, g, x)][i] = low.pop((case_idx(h, g, x), i), SENT)
        assert not low
        for h, g in HG:
            roles = range(4) if h == g and h else (0,)
            for x in roles:
                for y in roles:
                    if excl(x, y, h):
                        continue
                    TL, TR = full[case_idx(h, g, x)], full[case_idx(g, h, y)]
                    for f in range(5):
                        for bits in range(1 << g):
                            for b in range(5):
                                for fl in range(1 << h):
                                    stats['pairsums'] += 1
                                    u = TL[(f * 4 + bits) * 20 + b * 4 + fl]
                                    w = TR[(b * 4 + fl) * 20 + f * 4 + bits]
                                    assert u + w >= 0, (k, h, g, f, bits, b, fl, x, y, u + w)
        lows.append([pack(t) for t in full])
    return c, tabs, xts, lows, U, V, MV, DLT, C0, stats


def lean_mv(MV):
    def pi(p):
        return '[' + ', '.join(f'({a}, {b})' for a, b in p) + ']'
    rows = []
    for mv in MV:
        rows.append('[' + ',\n      '.join(f'({cf}, [' + ', '.join(pi(p) for p in imgs) + '])' for cf, imgs in mv) + ']')
    return '[' + ',\n     '.join(rows) + ']'


def main():
    canon = canon_items()
    c, tabs, xts, lows, U, V, MV, DLT, C0, stats = build(canon)
    name = 'c11'
    out = ['import DegreeTwo.Count11.Defs', '',
           '/-! Generated by scripts/export_count11.py: the certificate of order 11. -/', '',
           'namespace DegreeTwo.Count11.Data', 'open DegreeTwo.Count DegreeTwo.Count11', '',
           f'def {name} : Cert11 where',
           '  c := {', f'    n := {N}', f'    L := {c.L}',
           f'    al := {lst(c.al)}', f'    be := {lst(c.be)}', f'    de := {lst(c.de)}',
           '    tab := [' + ',\n      '.join(hex(t) for t in tabs) + ']',
           '    low := [] }',
           '  xt := [' + ',\n    '.join(hex(t) for t in xts) + ']',
           '  low := [' + ',\n    '.join('[' + ', '.join(hex(t) for t in row) + ']' for row in lows) + ']',
           f'  u := {lst(U)}', f'  v := {lst(V)}',
           f'  mv := {lean_mv(MV)}',
           f'  dlt := {hex(DLT)}',
           f'  c0 := {lst(C0)}', '',
           'end DegreeTwo.Count11.Data', '']
    (OUT / 'Data').mkdir(parents=True, exist_ok=True)
    (OUT / 'Check').mkdir(parents=True, exist_ok=True)
    (OUT / 'Data' / 'C11.lean').write_text('\n'.join(out))
    mods = []
    levels = list(range(N))
    for mi in range(0, N, LEVELS_PER_MODULE):
        chunk = levels[mi:mi + LEVELS_PER_MODULE]
        mod = f'C11x{mi // LEVELS_PER_MODULE}'
        mods.append(mod)
        body = ['import DegreeTwo.Count11.Data.C11', '',
                f'/-! Generated by scripts/export_count11.py: kernel checks of order 11, levels {chunk[0]} to {chunk[-1]}\n(pair groups, block groups, dummy rates and additions of each level; see `Cert11.levelOK`). -/', '',
                'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                'namespace DegreeTwo.Count11.Data', 'open DegreeTwo.Count DegreeTwo.Count11', '']
        for k in chunk:
            body.append(f'theorem {name}_l{k} : {name}.levelOK {k} = true := by decide +kernel')
        body += ['', 'end DegreeTwo.Count11.Data', '']
        (OUT / 'Check' / f'{mod}.lean').write_text('\n'.join(body))
    stats['modules'] = mods
    out = [f'import DegreeTwo.Count11.Check.{m}' for m in mods]
    out += ['', '/-! Generated by scripts/export_count11.py: the head, all levels, and the bound of order 11. -/', '',
            'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
            'namespace DegreeTwo.Count11.Data', 'open DegreeTwo.Count DegreeTwo.Count11', '',
            f'theorem {name}_head : {name}.headOK = true := by decide +kernel',
            f'theorem {name}_levels : ∀ k, k < {N} → {name}.levelOK k = true']
    out += [f'  | {k}, _ => {name}_l{k}' for k in range(N)]
    out += [f'  | k + {N}, h => absurd h (by omega)',
            f'theorem {name}_n : {name}.c.n = {N} := rfl',
            f'theorem {name}_bpos : 0 < {name}.c.be.getD ({name}.c.n - 1) 0 := by decide +kernel',
            f'theorem {name}_bound : ((({stats["bound"]} : Nat) : Int) - 1) * {name}.c.be.getD ({name}.c.n - 1) 0 < '
            f'{name}.c.al.getD 0 0 := by decide +kernel',
            '', 'end DegreeTwo.Count11.Data', '']
    (OUT / 'Tables.lean').write_text('\n'.join(out))
    print(stats, flush=True)


if __name__ == '__main__':
    main()
