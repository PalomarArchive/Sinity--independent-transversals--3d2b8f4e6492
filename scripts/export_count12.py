#!/usr/bin/env python3
"""Counting bound for twelve rows (qpfull/bivar/twelve).

Usage: export_count12.py NOTES_DIR PROJECT_DIR
Writes DegreeTwo/Count12/Consts.lean (the numbering of reports), DegreeTwo/Count12/Data/*.lean
(the packed certificate) and DegreeTwo/Count12/Check/*.lean (kernel checks), plus
DegreeTwo/Count12/Tables.lean.  Not trusted: the script evaluates every check of
DegreeTwo/Count12/Defs.lean in Python and fails if one does not hold; Lean re-evaluates all of
them in the kernel.
"""
import re
import sys
from math import lcm
from pathlib import Path
from runpy import run_path

NOTES = Path(sys.argv[1]).resolve()
PROJ = Path(sys.argv[2]).resolve()
lib = run_path(str(PROJ / 'scripts/count_lib.py'))
globals().update({k: v for k, v in lib.items() if not k.startswith('__')})
chk = run_path(str(NOTES / 'qpfull/bivar/twelve/check.py'))
OUT = PROJ / 'DegreeTwo/Count12'
N = 12
F0 = 10
W = 80
OFF = 1 << 79
SENT = 1 << 78
CLAIMED = 9275
SHAPES = ((0, 0), (1, 1), (1, 2), (2, 1), (2, 2))


def lst(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


# ---- the mirror of Defs.lean

def pos(x):
    return x if x > 0 else 0


def slot_size(q, s):
    return popc(lmasks(q)[s])


def hits_m(q, mask):
    return sum(popc(l) for s, l in enumerate(lmasks(q)) if mask >> s & 1)


def cnt_act(q, mask, a):
    return sum(1 for s, l in enumerate(lmasks(q)) if mask >> s & 1 and l >> a & 1)


def exposed_m(q, mask, s):
    return any(lmasks(q)[s] >> a & 1 and cnt_act(q, mask, a) == 1 for a in range(4))


def pop_ext(q, mask):
    return sum(1 for s in ext_slots(q) if mask >> s & 1)


def room(q, mask, d):
    return 2 * (d + pop_ext(q, mask)) - hits_m(q, mask)


def z_of(dq, ch):
    if ch == 2:
        return 0
    if dq in (0, 4):
        return 1
    return 2 if dq == 5 else 0


def credit_v(i, c, d):
    if i < 3:
        return 2 * pos(i % 3 + 1 - pos(c - 1 - d))
    return 2 * pos(i % 3 + 2 - c)


def credit_u(i, ch, so, cp, ct, b, av, dq, opp):
    if i < 9:
        if so and (i < 6 or z_of(dq, ch) == 0):
            return (2 * (b - 1 - (av - 1 if cp else 0))
                    - (i % 3 + 1) * (2 * (4 - b) - opp - (2 - av if cp else 0))
                    + (z_of(dq, ch) if 3 <= i < 6 else 0))
        return 0
    return 6 - ct + ch - (i % 3 + 2) * opp


def credit(i, ch, so, cp, ct, b, av, dq, opp):
    if ch == 0:
        return credit_v(i, b - av, 0 if dq == 0 else 1)
    return credit_u(i, ch, so, cp, ct, b, av, dq, opp)


def spare_of(q, sl):
    return q != 0 and len(sl) == 1 and lmasks(q)[sl[0]] == 8


def compat(q, sp, h, g, q2, sp2):
    return q == 0 or q2 == 0 or h == 0 or (q != 3 and q2 != 3 and h + g == 2 and (sp or sp2))


def rep_code12(h, g, bits, q, sp, f, hits):
    return (((((h * 3 + g) * 4 + bits) * 6 + q) * 2 + sp) * 5 + f) * 9 + hits


def pairing_ok(q, pi):
    n = nslots(q)
    return (len(pi) == 4 and all(a != b and a < n and b < n for a, b in pi)
            and all(sum(1 for a, b in pi if a == s) + sum(1 for a, b in pi if b == s) == slot_size(q, s)
                    for s in range(n)))


def surv_m(pi, mask):
    return all(not (mask >> a & 1 and mask >> b & 1) for a, b in pi)


class Sc:
    def __init__(self, Y, de, moves):
        self.Y, self.de, self.mv = Y, de, moves

    def v(self, j, q, m): return self.Y[j, q, m][0]
    def w(self, j, q, m): return self.Y[j, q, m][1]
    def e(self, j, q, m): return self.Y[j, q, m][2]
    def rt(self, j, q, m, s): return self.Y[j, q, m][3].get(s, 0)
    def s(self, j, q, m): return self.Y[j, q, m][4]

    def fee(self, j, q, m):
        f = self.Y[j, q, m][5]
        return f if f else (0,) * 12

    def cst(self, j, q, mask, sl, occ, cp, opp):
        return ((self.w(j, q, mask) if occ else self.v(j, q, mask)) + sum(self.rt(j, q, mask, s) for s in sl)
                + self.e(j, q, mask) * opp + (self.s(j, q, mask) if cp else 0))

    def occ_pay(self, j, q, mask, sl, ch, so, cp, ct, b, av, dq, opp):
        r = self.cst(j, q, mask, sl, True, cp, opp)
        if j >= F0:
            f = self.fee(j, q, mask)
            r -= sum(f[i] * credit(i, ch, so, cp, ct, b, av, dq, opp) for i in range(12) if f[i])
        return r

    def dir12(self, k, q, mask, sl, labs, b, fv, dq, opp):
        cp = len(sl) == 2 and len(labs) == 1
        av = popc(fv)
        ct = sum(slot_size(q, s) for s in sl)
        r = self.cst(k, q, mask, sl, False, cp, opp) + self.de[k]
        if b > av:
            r += (b - av) * self.occ_pay(k + 1, q, mask, sl, 0, False, cp, ct, b, av, dq, opp)
        for i, s in enumerate(sl):
            if fv >> i & 1:
                m2 = mask | 1 << s
                r += self.occ_pay(k + 1, q, m2, sl, slot_size(q, s), exposed_m(q, m2, s), cp, ct, b, av, dq, opp)
        return r

    def del_at(self, q, j, mask):
        r = 0
        if j == 0:
            r -= 2 ** N * sum(c for c, imgs in self.mv[q])
        if j + 1 == N:
            for c, imgs in self.mv[q]:
                r += (c * sum(1 for pi in imgs if surv_m(pi, mask)) + len(imgs) - 1) // len(imgs)
        return r

    def hsc12(self, t, k, j, q, mask):
        r = ((N - t - k) * (self.v(j, q, mask) + self.de[j]) + k * self.w(j, q, mask)
             + sum(self.rt(j, q, mask, s) for s in ext_slots(q)))
        r += self.e(j, q, mask) * (2 * j - hits_m(q, mask)) + self.del_at(q, j, mask) + self.s(j, q, mask)
        if j >= F0:
            f = self.fee(j, q, mask)
            r += room(q, mask, j - k) * sum((i % 3 + 1) * f[i] for i in range(12))
        return r


def solve():
    """The recurrence of twelve/check.py (`verify`), returning the scaled A as well."""
    D, Y, moves = chk['read']()
    delta = [chk['correction'](Y, k) for k in range(N - 1)] + [0]
    B = list(chk['blocks']())
    T, OUTS, free, perms, hits = chk['T'], chk['OUT'], chk['free'], chk['perms'], chk['hits']
    scale = lcm(*range(1, N + 1))
    A = [0] * N + [scale * D]

    def deletion(j, q, mask):
        value = 0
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
            v, w, energy, rates, send, fees = Y[j, q, mask]
            h = hits(q, mask)
            rm = 2 * (j - k + sum(mask >> i & 1 for i in OUTS[q])) - h
            score = ((N - t - k) * (v + delta[j]) + k * w + sum(rates.values())
                     + energy * (2 * j - h) + deletion(j, q, mask) + send
                     + rm * sum((1 + i % 3) * a for i, a in enumerate(fees)))
            val = len(free(q, mask)) * A[j + 1] // (j + 1) - scale * score
            if j > k:
                val -= A[j] // (N - j)
            return val

        bounds = [residual(q, mask, 1, k) * (N - k)
                  for q in (0, 2, 3) for mask in range(1 << len(T[q])) if mask.bit_count() <= k]
        for t, start, scenarios in B:
            if start <= k <= N - t:
                total = sum(residual(t + 2, mask, t, k + t - len(vacant))
                            for vacant in scenarios for mask in vacant)
                bounds.append(total * (N - k) // t)
        A[k] = min(bounds) // scale * scale
    mv = {}
    for q in TYPES:
        group = perms(2 if q >= 4 else q) if moves[q] else []
        mv[q] = [(c, [[(p[i], p[r]) for i, r in edges] for p in group]) for c, edges in moves[q]]
    return D, Y, delta, A, mv, scale


def pack(vals, width=W):
    T = 0
    for i, x in vals.items():
        assert -OFF < x < OFF, x
        T |= (x + OFF) << (width * i)
    return T


def read_canon():
    src = (PROJ / 'DegreeTwo/Count/Consts.lean').read_text()
    m = re.search(r'def canon0 : List \(Nat × List Nat × List Nat\) :=\n(.*)\n', src)
    return [(a, tuple(b), tuple(c)) for a, b, c in eval(m.group(1))]


def report(q, mask, sl, labs):
    return (len(sl), len(labs), bits_of(q, mask, labs), q, 1 if spare_of(q, sl) else 0,
            free_cnt(q, mask), hits_m(q, mask))


def main():
    D, Y, delta, A, mv, scale = solve()
    sc = Sc(Y, delta, mv)
    be = [A[j + 1] // (j + 1) for j in range(N)]
    al = [A[j] // (N - j) for j in range(N)]
    for j in range(N):
        assert be[j] * (j + 1) == A[j + 1] and al[j] * (N - j) == A[j]
    for j in range(N - 1):
        assert (j + 1) * be[j] == (N - j - 1) * al[j + 1]
    ans = -(-al[0] // be[N - 1])
    assert ans == CLAIMED and (ans - 1) * be[N - 1] < al[0] and be[N - 1] > 0
    stats = dict(n=N, bound=ans, entries=len(Y), blocksums=0, items=0, evals=0, pairsums=0)

    # ---- signs, dummies, deletion pairings, fee levels
    for (j, q, mask), (v, w, e, rates, s, fees) in Y.items():
        assert valid(q, mask) and popc(mask) <= j
        assert e >= 0 and s >= 0 and (q == 0 or s == 0) and all(f >= 0 for f in fees)
        assert j >= F0 or not any(fees)
        for t in ext_slots(q):
            if lmasks(q)[t] in (1, 2, 4, 8) and not mask >> t & 1:
                assert rates[t] >= 0
    for q in TYPES:
        for c, imgs in mv[q]:
            assert c >= 0 and imgs and all(pairing_ok(q, pi) for pi in imgs)

    # ---- packed tables
    tabs, xts = [], []
    for j in range(N):
        vals, xv = {}, {}
        for (k, q, mask), (v, w, e, rates, s, fees) in Y.items():
            if k != j:
                continue
            key = key_of(q, mask)
            ent = {0: v, 1: w}
            for t in range(nslots(q)):
                ent[2 + cls_of(q, mask, t)] = rates.get(t, 0)
            for f, x in ent.items():
                i = (QI[q] * 64 + key) * 8 + f
                assert vals.setdefault(i, x) == x, 'type 0 scores are not a function of the key'
            ex = {0: e, 1: s}
            for i in range(12):
                ex[2 + i] = fees[i] if fees else 0
            for f, x in ex.items():
                i = (QI[q] * 64 + key) * 16 + f
                assert xv.setdefault(i, x) == x, 'type 0 scores are not a function of the key'
        tabs.append(pack(vals))
        xts.append(pack(xv))

    # ---- reports
    reps = sorted({report(*it) for it in items(N)})
    NR = len(reps)
    ridx = {r: i for i, r in enumerate(reps)}
    opp = {h * 3 + g: [] for h, g in SHAPES}
    rpos = {}
    for r in reps:
        h, g, bits, q, sp, f, hits = r
        L = opp[g * 3 + h]
        rpos[r] = len(L)
        L.append((ridx[r], len(L), f, bits, q, sp, hits))
    NC = max(len(L) for L in opp.values())
    assert NR < 511 and NC <= 128
    RIDX = 0
    for code in range(9 * 2160):
        RIDX |= 511 << (9 * code)
    REPC = RPOS = 0
    for r, i in ridx.items():
        code = rep_code12(*r)
        RIDX &= ~(511 << (9 * code))
        RIDX |= i << (9 * code)
        REPC |= code << (15 * i)
        RPOS |= rpos[r] << (7 * i)
    out = ['/-! Generated by scripts/export_count12.py: the numbering of the reports of order twelve. -/', '',
           'namespace DegreeTwo.Count12', '',
           '/-- The number of reports. -/', f'def NR : Nat := {NR}', '',
           '/-- The largest number of reports of one shape. -/', f'def NC : Nat := {NC}', '',
           '/-- `9` bits per report code: the index of the report (`511`: none). -/',
           f'def RIDX : Nat := {hex(RIDX)}', '',
           '/-- `15` bits per index: the code of the report. -/', f'def REPC : Nat := {hex(REPC)}', '',
           '/-- `7` bits per index: the position of the report in its list of `OPP`. -/',
           f'def RPOS : Nat := {hex(RPOS)}', '',
           '/-- `OPP.getD (h * 3 + g) []`: the reports `(index, position, free, bits, type, spare, hits)` of',
           'the states with `g` slots and `h` labels on the link. -/',
           'def OPP : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=',
           '  [' + ',\n   '.join('[' + ', '.join(str(t) for t in opp.get(i, [])) + ']' for i in range(9)) + ']',
           '', 'end DegreeTwo.Count12', '']
    (OUT / 'Consts.lean').write_text('\n'.join(out))

    # ---- block checks
    for desc in DESCS:
        t = desc['t']
        for k in range(0, N - t + 1):
            for ext in range(1 << desc['nv']):
                if ext_ok(desc, ext, k):
                    stats['blocksums'] += 1
                    val = block_sum(lambda i, d, m: be[k + d] * free_cnt(desc['ty'], m) - al[k + d]
                                    - scale * sc.hsc12(t, k, k + d, desc['ty'], m), desc, ext)
                    assert val >= 0, (desc['ty'], k, ext)

    # ---- pair checks: lower bounds per report, then sums
    canon = read_canon()
    lows = []
    for k in range(N - 1):
        its = [(0, m, sl, labs) for m, sl, labs in canon if popc(m) <= k]
        its += [it for it in items(k) if it[0] != 0]
        stats['items'] += len(its)
        low = {}
        for q, mask, sl, labs in its:
            r = report(q, mask, sl, labs)
            li, h, g, sp = ridx[r], len(sl), len(labs), r[4]
            for (ri, ps, b, fv, dq, sp2, hits) in opp[h * 3 + g]:
                if not compat(q, sp, h, g, dq, sp2):
                    continue
                stats['evals'] += 1
                val = sc.dir12(k, q, mask, sl, labs, b, fv, dq, hits)
                i = li * NC + ps
                if i not in low or val < low[i]:
                    low[i] = val
        if k in (2, 9, 10):
            # the canonical items stand for all type 0 items: same report, same directed sums
            for q, mask, sl, labs in items(k):
                if q != 0:
                    continue
                r = report(q, mask, sl, labs)
                li, h, g = ridx[r], len(sl), len(labs)
                for (ri, ps, b, fv, dq, sp2, hits) in opp[h * 3 + g][::7]:
                    assert sc.dir12(k, q, mask, sl, labs, b, fv, dq, hits) >= low[li * NC + ps]
        for h, g in SHAPES:
            for a in opp[g * 3 + h]:
                for b in opp[h * 3 + g]:
                    if not compat(a[4], a[5], h, g, b[4], b[5]):
                        continue
                    stats['pairsums'] += 1
                    x = low.get(a[0] * NC + b[1], SENT)
                    y = low.get(b[0] * NC + a[1], SENT)
                    assert x + y >= 0, (k, h, g, a, b, x, y)
        rows = []
        for li in range(NR):
            rows.append(pack({ps: low.get(li * NC + ps, SENT) for ps in range(NC)}))
        lows.append(rows)
        print('level', k, 'items', len(its), flush=True)

    # ---- data modules
    for k, rows in enumerate(lows):
        body = [f'/-! Generated by scripts/export_count12.py: lower bounds of the pair check of size {k}. -/', '',
                'namespace DegreeTwo.Count12.Data', '', f'def low{k} : List Nat :=',
                '  [' + ',\n   '.join(hex(r) for r in rows) + ']', '', 'end DegreeTwo.Count12.Data', '']
        (OUT / 'Data' / f'L{k}.lean').write_text('\n'.join(body))
    mvs = []
    for q in range(6):
        ms = mv.get(q, [])
        mvs.append('[' + ', '.join('(' + str(c) + ', [' + ', '.join(
            '[' + ', '.join(f'({a}, {b})' for a, b in pi) + ']' for pi in imgs) + '])' for c, imgs in ms) + ']')
    out = ['import DegreeTwo.Count12.Defs'] + [f'import DegreeTwo.Count12.Data.L{k}' for k in range(N - 1)]
    out += ['', '/-! Generated by scripts/export_count12.py: the certificate of order 12. -/', '',
            'namespace DegreeTwo.Count12.Data', 'open DegreeTwo.Count DegreeTwo.Count12', '',
            'def c12 : Cert12 where',
            '  base :=',
            f'    {{ n := {N}', f'      L := {scale}', f'      al := {lst(al)}', f'      be := {lst(be)}',
            f'      de := {lst(delta)}',
            '      tab := [' + ',\n        '.join(hex(t) for t in tabs) + ']',
            '      low := [] }',
            '  xt := [' + ',\n    '.join(hex(t) for t in xts) + ']',
            f'  f0 := {F0}',
            '  mv := [' + ',\n    '.join(mvs) + ']',
            '  low := [' + ', '.join(f'low{k}' for k in range(N - 1)) + ']', '',
            'end DegreeTwo.Count12.Data', '']
    (OUT / 'Data' / 'C12.lean').write_text('\n'.join(out))

    # ---- check modules: one per pair level, block levels in groups
    mods = []
    head = ['set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
            'namespace DegreeTwo.Count12.Data', 'open DegreeTwo.Count DegreeTwo.Count12', '']
    parts = ['partC {k} 0 64', 'partC {k} 64 64', 'partQ {k} 2 0 16', 'partQ {k} 2 16 16',
             'partQ {k} 2 32 16', 'partQ {k} 2 48 16', 'partQ {k} 3 0 32', 'partQ {k} 4 0 32',
             'partQ {k} 4 32 32', 'partQ {k} 5 0 64', 'part2 {k}']
    for k in range(N - 1):
        mod = f'P{k}'
        mods.append(mod)
        body = ['import DegreeTwo.Count12.Data.C12', '',
                f'/-! Generated by scripts/export_count12.py: the pair check of size {k}. -/', ''] + head
        for i, pt in enumerate(parts):
            body.append(f'theorem c12_p{k}_{i} : c12.{pt.format(k=k)} = true := by decide +kernel')
        body += [f'theorem c12_p{k} : c12.pairLevel {k} = true := by',
                 '  simp only [Cert12.pairLevel, ' + ', '.join(f'c12_p{k}_{i}' for i in range(len(parts)))
                 + ', Bool.and_self, Bool.or_true]', '',
                 'end DegreeTwo.Count12.Data', '']
        (OUT / 'Check' / f'{mod}.lean').write_text('\n'.join(body))
    for gi, chunk in enumerate(([0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11])):
        mod = f'B{gi}'
        mods.append(mod)
        body = ['import DegreeTwo.Count12.Data.C12', '',
                f'/-! Generated by scripts/export_count12.py: block checks of sizes {chunk[0]} to {chunk[-1]}. -/',
                ''] + head
        for k in chunk:
            for i in range(7):
                body.append(f'theorem c12_b{k}_{i} : c12.blockPart {k} {i} = true := by decide +kernel')
            body += [f'theorem c12_b{k}_d : chkDummy c12.base.scores {k} = true := by decide +kernel',
                     f'theorem c12_b{k}_s : c12.chkSignK {k} = true := by decide +kernel',
                     f'theorem c12_b{k} : c12.blockLevel {k} = true := by',
                     '  simp only [Cert12.blockLevel, ' + ', '.join(f'c12_b{k}_{i}' for i in range(7))
                     + f', c12_b{k}_d, c12_b{k}_s, Bool.and_self]']
        body += ['', 'end DegreeTwo.Count12.Data', '']
        (OUT / 'Check' / f'{mod}.lean').write_text('\n'.join(body))
    out = [f'import DegreeTwo.Count12.Check.{m}' for m in mods]
    out += ['', '/-! Generated by scripts/export_count12.py: all levels of order twelve, and the bound. -/', '',
            'set_option maxRecDepth 100000', '',
            'namespace DegreeTwo.Count12.Data', 'open DegreeTwo.Count DegreeTwo.Count12', '',
            'theorem c12_head : c12.headOK = true := by decide +kernel',
            'theorem c12_opp : oppOK = true := by decide +kernel',
            f'theorem c12_pairs : ∀ k, k + 2 ≤ {N} → c12.pairLevel k = true']
    out += [f'  | {k}, _ => c12_p{k}' for k in range(N - 1)]
    out += [f'  | k + {N - 1}, h => absurd h (by omega)',
            f'theorem c12_blocks : ∀ k, k < {N} → c12.blockLevel k = true']
    out += [f'  | {k}, _ => c12_b{k}' for k in range(N)]
    out += [f'  | k + {N}, h => absurd h (by omega)',
            f'theorem c12_n : c12.base.n = {N} := rfl',
            'theorem c12_bpos : 0 < c12.base.be.getD (c12.base.n - 1) 0 := by decide +kernel',
            f'theorem c12_bound : ((({ans} : Nat) : Int) - 1) * c12.base.be.getD (c12.base.n - 1) 0 < c12.base.al.getD 0 0 := by decide +kernel',
            '', 'end DegreeTwo.Count12.Data', '']
    (OUT / 'Tables.lean').write_text('\n'.join(out))
    stats.update(modules=mods, reports=NR, columns=NC)
    print(stats)


if __name__ == '__main__':
    main()
