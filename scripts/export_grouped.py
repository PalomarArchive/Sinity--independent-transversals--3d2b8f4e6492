"""Export the grouped certificates of dtc/linked (check.py, mixed.py) as Lean literals.

Usage: python3 -I -B export_grouped.py GRAPH_DIR LEAN_DIR [WORK_PER_THEOREM] [WORK_PER_MODULE]

The certificates of the two checkers are seed lists averaged over swaps. Here every
labelled case gets explicit weighted moves in the frame format of
`DegreeTwo/GroupedDeletion/Defs.lean`:

* index `i < m` is the `i`-th named outside label (the donors), with its two deleted
  neighbours; index `m + 2a + j` is the `j`-th further outside neighbour of the deleted
  label `a` (labels 0..3 are the first deleted row, 4..7 the second);
* linked: 28 labelled matchings between the labels 1, 2, 3 and 5, 6, 7 (the 19 cases of
  `check.py` and their images under the exchange of the two rows);
* mixed: 7 labelled cases (the 5 of `mixed.py`; the extra slot on a spare label may be
  its first or its second slot).

Every case is re-verified here in plain form, by the Python mirror of the Lean checker,
before it is written. Lean checks everything again in the kernel; this script is not
trusted.
"""
import sys
from itertools import product, combinations
from pathlib import Path
from runpy import run_path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from export_lib import lean_list, lean_pair, derived  # noqa: E402

graph, lean = Path(sys.argv[1]), Path(sys.argv[2])
WORK = int(sys.argv[3]) if len(sys.argv) > 3 else 250000
MODWORK = int(sys.argv[4]) if len(sys.argv) > 4 else 6000000

K = 2


# ---- mirror of DegreeTwo/GroupedDeletion/Defs.lean -------------------------------------
def frameD(named):
    return [list(d) for d in named] + [[S // 2] for S in range(8 * K)]


def used_at(E, named, a):
    return sum(a in d for d in named) + sum(a in e for e in E)


def free_idx(E, named):
    m = len(named)
    return list(range(m)) + [S + m for S in range(8 * K) if S % 2 + used_at(E, named, S // 2) < 2]


def coB(D, i, j):
    return len(D[i]) == 1 and len(D[j]) == 1 and D[i][0] // 4 != D[j][0] // 4


def gpre(E, D, moves):
    b = len(D)
    assert sum(w for w, _ in moves) > 0
    for d in D:
        assert len(set(d)) == len(d) and all(0 <= a < 4 * K for a in d)
    for w, M in moves:
        assert w > 0
        for i, j in M:
            assert i < j < b and not coB(D, i, j)
        for i in range(b):
            assert sum(i in e for e in M) <= len(D[i])


class Vals:
    """countC, survW and the group values of the Lean checker."""

    def __init__(self, opts, mm, W, i0, i6):
        self.opts, self.mm, self.W, self.i0, self.i6 = opts, mm, W, i0, i6
        self.evals = 0

    def F(self, T):
        self.evals += 1
        c = sum(o & T == 0 for o in self.opts)
        s = sum(w for w, M in self.mm if all(e & T != e for e in M))
        return c, s

    def gval(self, T):
        c0, s0 = self.F(T + (1 << self.i0))
        c6, s6 = self.F(T + (1 << self.i6))
        c, s = self.F(T)
        return c0 + c6, s0 + s6, c, s

    def le2(self, srv, cnt):
        return (1 << K) * srv <= self.W * cnt


def all_sub(P, free):
    n = 0
    for bits in product((0, 1), repeat=len(free)):
        S = sum(1 << i for i, b in zip(free, bits) if b)
        assert P(S), S
        n += 1
    return n


def linked_at(v):
    def P(S):
        kc, ks, c, s = v.gval(S)
        return all(v.le2(ks + u * s, kc + u * c) for u in range(3))
    return P


def st_term(st, u, k0, f0):
    return 0 if st == 0 else k0 + u * f0 if st == 1 else k0 + (u - 1) * f0


def st_ok(u, a, b, c):
    return not ((2 in (a, b, c)) and u == 0) and not (a == b == c == 2)


def two_row_at(v, z, xm, counter):
    def P(S):
        g1, g2, g3 = v.gval(S + (1 << z)), v.gval(S + xm), v.gval(S)
        for u, a, b, c in product(range(3), repeat=4):
            if not st_ok(u, a, b, c):
                continue
            counter[0] += 1
            srv = g1[1] + u * g1[3] + st_term(a, u, g2[1], g2[3]) + st_term(b, u, g3[1], g3[3]) + st_term(c, u, g3[1], g3[3])
            cnt = g1[0] + u * g1[2] + st_term(a, u, g2[0], g2[2]) + st_term(b, u, g3[0], g3[2]) + st_term(c, u, g3[0], g3[2])
            if not v.le2(srv, cnt):
                return False
        return True
    return P


def h_term(u, e, t, nb, ka, fa, kb, fb, kc, fc):
    return (ka + u * fa) + e * (kb + u * fb) + (e * nb + t) * (kc + u * fc)


def three_row_at(v, zi, c4, c5, bi, counter):
    def P(S):
        nb = 0 if S >> bi & 1 else 1
        T = S + (1 << zi)
        a1, b1, c1 = v.gval(T + (1 << c4)), v.gval(T + (1 << c5)), v.gval(T)
        a2, b2, c2 = v.gval(S + (1 << c4)), v.gval(S + (1 << c5)), v.gval(S)
        for u, e, t in product(range(3), range(2), range(2)):
            bs = h_term(u, e, t, nb, a1[1], a1[3], b1[1], b1[3], c1[1], c1[3])
            bc = h_term(u, e, t, nb, a1[0], a1[2], b1[0], b1[2], c1[0], c1[2])
            counter[0] += 1
            if not v.le2(bs, bc):
                return False
            for w, f, h in product(range(3), range(2), range(2)):
                if not (w <= u <= w + 1 and f <= e and h <= t):
                    continue
                counter[0] += 1
                hs = h_term(w, f, h, nb, a2[1], a2[3], b2[1], b2[3], c2[1], c2[3])
                hc = h_term(w, f, h, nb, a2[0], a2[2], b2[0], b2[2], c2[0], c2[2])
                if not v.le2(bs + 3 * hs, bc + 3 * hc):
                    return False
        return True
    return P


def merge(moves):
    acc = {}
    for M in moves:
        key = tuple(sorted(set(tuple(sorted(e)) for e in M)))
        assert len(key) == len(M)
        acc[key] = acc.get(key, 0) + 1
    return [(w, list(M)) for M, w in sorted(acc.items())]


# ---- linked ------------------------------------------------------------------
lk = run_path(str(graph / 'dtc/linked/check.py'))
L_NAMED = [[0, 1], [0, 2], [4, 5], [4, 6]]
L_SLOT = {0: 0, 1: 1, 6: 2, 7: 3, 2: 6, 3: 8, 4: 10, 5: 11, 8: 14, 9: 16, 10: 18, 11: 19}
SA, SD = {1: 2, 2: 3, 3: 5}, {5: 8, 6: 9, 7: 11}
canon = {L: seeds for L, _, seeds in lk['certificates']}
assert set(canon) == lk['canonical_links']()

linked = []  # (E, moves, free)
tests_linked = tests_canon = 0
pairs9 = list(product((1, 2, 3), (5, 6, 7)))
for size in range(3):
    for E in combinations(pairs9, size):
        if len({x for e in E for x in e}) != 2 * size:
            continue
        link = tuple(sorted((SA[a], SD[b]) for a, b in E))
        rev = tuple(sorted((j - 6, i + 6) for i, j in link))
        if link in canon:
            raw = [list(M) for M in lk['orbit'](link, canon[link])]
        else:
            raw = [[((i + 6) % 12, (j + 6) % 12) for i, j in M] for M in lk['orbit'](rev, canon[rev])]
        moves = merge([[(L_SLOT[i], L_SLOT[j]) for i, j in M] for M in raw])
        E = sorted(E)
        D = frameD(L_NAMED)
        gpre(E, D, moves)
        opts, mm, W = derived(K, E, D, [], moves)
        free = [i for i in free_idx(E, L_NAMED) if i not in (0, 2)]
        v = Vals(opts, mm, W, 0, 2)
        n = 3 * all_sub(linked_at(v), free)
        tests_linked += n
        tests_canon += n if link in canon else 0
        linked.append(dict(E=E, moves=moves, free=free, opts=opts, mm=mm, W=W, nF=3, extra=10))
assert len(linked) == 28

# ---- mixed -------------------------------------------------------------------
mx = run_path(str(graph / 'dtc/linked/mixed.py'))
M_NAMED = [[0, 1], [0, 2], [4, 5], [4, 6], [5, 6]]
M_SLOT = {0: 0, 1: 1, 6: 2, 7: 3, 8: 4, 2: 7, 3: 9, 4: 11, 5: 12, 9: 19, 10: 20}
# (name, certificate, swap applied to the seeds, kind, donor index z, extra indices)
M_CASES = [('none', 0, None, 2, 1, []), ('spare0', 1, None, 2, 1, [19]), ('spare1', 1, (9, 10), 2, 1, [20]),
           ('donor', 2, None, 2, 1, [3]), ('lspare0', 3, None, 2, 3, [11]), ('lspare1', 3, (4, 5), 2, 3, [12]),
           ('three', 4, None, 3, 3, [])]
mixed = []
tests_mixed = {}
for name, ci, swap, kind, z, X in M_CASES:
    extra, seeds = mx['certificates'][ci]
    raw = [list(M) for M in mx['orbit'](ci, extra, seeds)]
    if swap:
        p = {swap[0]: swap[1], swap[1]: swap[0]}
        raw = [[(p.get(i, i), p.get(j, j)) for i, j in M] for M in raw]
    moves = merge([[(M_SLOT[i], M_SLOT[j]) for i, j in M] for M in raw])
    D = frameD(M_NAMED)
    gpre([], D, moves)
    opts, mm, W = derived(K, [], D, [], moves)
    v = Vals(opts, mm, W, 0, 2)
    counter = [0]
    if kind == 2:
        excl = [0, 2, z] + X
        free = [i for i in free_idx([], M_NAMED) if i not in excl]
        all_sub(two_row_at(v, z, sum(1 << x for x in X), counter), free)
        nF = 9
    else:
        excl = [0, 2, 3, 1, 9]
        free = [i for i in free_idx([], M_NAMED) if i not in excl]
        all_sub(three_row_at(v, 3, 1, 9, 7, counter), free)
        nF = 18
    tests_mixed[name] = counter[0]
    mixed.append(dict(name=name, kind=kind, z=z, X=X, excl=excl, moves=moves, free=free, opts=opts, mm=mm, W=W,
                      nF=nF, extra=400))
assert tests_canon == 9984 and tests_linked == 13440, (tests_canon, tests_linked)
assert [tests_mixed[n] for n in ('none', 'spare0', 'donor', 'lspare0', 'three')] == [15360, 7680, 7680, 7680, 3648]
assert sum(tests_mixed[n] for n in ('none', 'spare0', 'donor', 'lspare0', 'three')) == 42048


# ---- Lean --------------------------------------------------------------------
HEAD = ('import DegreeTwo.GroupedDeletion.Defs\n\n/-! Generated by scripts/export_grouped.py. -/\n\n'
        'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n')


def unit(c):
    """Estimated kernel work of one selection."""
    return c['nF'] * (len(c['opts']) + sum(len(M) + 1 for _, M in c['moves'])) + c['extra']


def tree(idx, free, d, S, s):
    if d == s:
        return f's{idx}_{S}'
    S2 = S + (1 << free[d])
    return (f'(allSub_join (rfl : {S} + 2^{free[d]} = {S2}) {tree(idx, free, d + 1, S, s)} '
            f'{tree(idx, free, d + 1, S2, s)})')


def case_text(idx, c, B, Pdef, okline):
    free = c['free']
    work = (1 << len(free)) * unit(c)
    s = 0
    while s < len(free) and (work >> s) > WORK:
        s += 1
    mv = lean_list(c['moves'], lambda m: f'({m[0]}, {lean_list(m[1], lean_pair)})')
    mml = lean_list(c['mm'], lambda m: f'({m[0]}, {lean_list(m[1])})')
    text = ''
    if 'E' in c:
        text += f'def E{idx} : List (Nat × Nat) := {lean_list(c["E"], lean_pair)}\n'
    text += (f'def m{idx} : List WMove := {mv}\n'
             f'def o{idx} : List Nat := {lean_list(c["opts"])}\n'
             f'def mm{idx} : List (Nat × List Nat) := {mml}\n'
             f'def P{idx} : Nat → Bool := {Pdef}\n'
             f'theorem pre{idx} : gpre {B} m{idx} o{idx} mm{idx} {c["W"]} = true := by decide +kernel\n')
    rest = lean_list(free[s:])
    for bits in product((0, 1), repeat=s):
        S = sum(1 << i for i, b in zip(free, bits) if b)
        text += f'theorem s{idx}_{S} : allSub P{idx} {rest} {S} = true := by decide +kernel\n'
    text += okline(tree(idx, free, 0, 0, s)) + '\n'
    return text, work, 1 << s


modules = []  # (name, text, work)


def pack(prefix, ns, items):
    cur, curw, out = '', 0, []
    for text, work in items:
        if cur and curw + work > MODWORK:
            out.append((cur, curw))
            cur, curw = '', 0
        cur += text
        curw += work
    if cur:
        out.append((cur, curw))
    names = []
    for n, (text, work) in enumerate(out):
        name = f'{prefix}{n}'
        modules.append((name, HEAD + f'namespace DegreeTwo.GroupedDeletion.{ns}\nopen DegreeTwo.Cert DegreeTwo.Cover '
                        f'DegreeTwo.GroupedDeletion\n\n' + text + f'end DegreeTwo.GroupedDeletion.{ns}\n', work))
        names.append(name)
    return names


summary = {'linked': [], 'mixed': []}
items = []
for idx, c in enumerate(linked):
    text, work, pieces = case_text(
        idx, c, f'(linkedB E{idx})', f'linkedAt 2 {c["W"]} o{idx} mm{idx} 0 2',
        lambda t, idx=idx, c=c: (
            f'theorem free{idx} : linkedFree E{idx} = {lean_list(c["free"])} := by decide +kernel\n'
            f'theorem ok{idx} : LCase.OK ⟨E{idx}, m{idx}, o{idx}, mm{idx}, {c["W"]}⟩ :=\n'
            f'  LCase.OK.intro pre{idx} free{idx} {t}\n'))
    items.append((text, work))
    summary['linked'].append(dict(E=c['E'], moves=len(c['moves']), W=c['W'], selections=1 << len(c['free']),
                                  work=work, theorems=pieces))
lmods = pack('L', 'LC', items)
items = []
for idx, c in enumerate(mixed):
    xm = sum(1 << x for x in c['X'])
    if c['kind'] == 2:
        Pdef = f'twoRowAt 2 {c["W"]} o{idx} mm{idx} 0 2 {c["z"]} {xm}'
        stmt = f'MCase.OK2 ⟨m{idx}, o{idx}, mm{idx}, {c["W"]}⟩ {c["z"]} {lean_list(c["X"])}'
    else:
        Pdef = f'threeRowAt 2 {c["W"]} o{idx} mm{idx} 0 2 3 1 9 7'
        stmt = f'MCase.OK3 ⟨m{idx}, o{idx}, mm{idx}, {c["W"]}⟩'
    text, work, pieces = case_text(
        idx, c, 'mixedB', Pdef,
        lambda t, idx=idx, c=c, stmt=stmt: (
            f'theorem free{idx} : mixedFree {lean_list(c["excl"])} = {lean_list(c["free"])} := by decide +kernel\n'
            f'theorem ok{idx} : {stmt} :=\n  MCase.OK{c["kind"]}.intro pre{idx} free{idx} {t}\n'))
    items.append((text, work))
    summary['mixed'].append(dict(name=c['name'], moves=len(c['moves']), W=c['W'], selections=1 << len(c['free']),
                                 tests=tests_mixed[c['name']], work=work, theorems=pieces))
mmods = pack('M', 'MC', items)

check = lean / 'DegreeTwo/GroupedDeletion/Check'
check.mkdir(parents=True, exist_ok=True)
for old in check.glob('*.lean'):
    old.unlink()
for name, text, work in modules:
    (check / f'{name}.lean').write_text(text)

# which module holds which case
where_l, where_m = {}, {}
for name, text, _ in modules:
    for idx in range(len(linked)):
        if name.startswith('L') and f'theorem ok{idx} :' in text:
            where_l[idx] = name
    for idx in range(len(mixed)):
        if name.startswith('M') and f'theorem ok{idx} :' in text:
            where_m[idx] = name

tab = ''.join(f'import DegreeTwo.GroupedDeletion.Check.{n}\n' for n, _, _ in modules)
tab += ('\n/-! Generated by scripts/export_grouped.py: the case lists of `dtc/linked`. -/\n\n'
        'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
        'namespace DegreeTwo.GroupedDeletion\nopen DegreeTwo.Cert DegreeTwo.Cover\n\n')
cases = [f'⟨LC.E{i}, LC.m{i}, LC.o{i}, LC.mm{i}, {c["W"]}⟩' for i, c in enumerate(linked)]
tab += ('/-- The 28 labelled matchings of at most two conflicts between the labels 1, 2, 3 and 5, 6, 7,\n'
        'each with its grouped certificate. -/\n'
        f'def linkedCases : List LCase := {lean_list(cases)}\n\n')
allp = 'trivial'
for i in reversed(range(len(linked))):
    allp = f'(And.intro LC.ok{i} {allp})'
tab += ('/-- `check.py`: every admissible link between the two receiving rows is listed, and every listed\n'
        'case passes the grouped checker. -/\n'
        f'theorem linked_ok : LinkedOK linkedCases :=\n  ⟨by decide +kernel, {allp}⟩\n\n')
for idx, c in enumerate(mixed):
    stmt = (f'MCase.OK2 ⟨MC.m{idx}, MC.o{idx}, MC.mm{idx}, {c["W"]}⟩ {c["z"]} {lean_list(c["X"])}' if c['kind'] == 2
            else f'MCase.OK3 ⟨MC.m{idx}, MC.o{idx}, MC.mm{idx}, {c["W"]}⟩')
    tab += (f'def mixed_{c["name"]}_case : MCase := ⟨MC.m{idx}, MC.o{idx}, MC.mm{idx}, {c["W"]}⟩\n'
            f'theorem mixed_{c["name"]} : {stmt.replace(f"⟨MC.m{idx}, MC.o{idx}, MC.mm{idx}, {c["W"]}⟩", f"mixed_{c["name"]}_case")} := MC.ok{idx}\n\n')
tab += 'end DegreeTwo.GroupedDeletion\n'
(lean / 'DegreeTwo/GroupedDeletion/Tables.lean').write_text(tab)

summary['modules'] = [dict(name=n, work=w) for n, _, w in modules]
summary['tests'] = dict(linked=tests_linked, mixed=tests_mixed)
print('linked cases', len(linked), 'tests', tests_linked, 'moves', sum(len(c['moves']) for c in linked))
print('mixed cases', len(mixed), 'tests', tests_mixed, 'moves', [len(c['moves']) for c in mixed])
print('modules', [(n, w) for n, _, w in modules])
print('theorems', sum(c['theorems'] for c in summary['linked']), sum(c['theorems'] for c in summary['mixed']))
