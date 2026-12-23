"""Generate the coverage data for DegreeTwo.ReceivingRows (rows receiving double hits).

Usage: python3 -I -B export_receiving.py GRAPH_DIR LEAN_DIR [NODE_LIMIT]

Mirrors DegreeTwo/ReceivingRows/Defs.lean, runs every search and writes

  DegreeTwo/ReceivingRows/Data/Cert*.lean   the 74 certificates of nine/more with their boundary
                                   indices in the sorted order of `normD`
  DegreeTwo/ReceivingRows/Check/M*.lean     one `GJob` per set of internal conflicts, with kernel checks
  DegreeTwo/ReceivingRows/Tables.lean       the job lists and the `GExt` statements

It fails if some configuration reached by a search is neither set aside (`sp2`, which is
compared with `exclude` of nine/more/check.py on every leaf) nor the image of a listed
certificate under one of the label symmetries. Nothing here is trusted by Lean.
"""
import json, sys
from collections import Counter
from pathlib import Path
from runpy import run_path

graph, lean = Path(sys.argv[1]), Path(sys.argv[2])
LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
L = run_path(str(lean / 'scripts/cover_lib.py'))
ex = run_path(str(lean / 'scripts/export_lib.py'))
more = run_path(str(graph / 'nine/more/check.py'))
int_tab, fwd_tab, norm_d, dkey, dcode = L['int_tab'], L['fwd_tab'], L['norm_d'], L['dkey'], L['dcode']
row_check, all_pairs, ext_enum = L['row_check'], L['all_pairs'], L['ext_enum']
valid_sym, sym_e, sym_d, kcode = L['valid_sym'], L['sym_e'], L['sym_d'], L['kcode']
sys.setrecursionlimit(10000)


# ---------------------------------------------------------------- mirror of ReceivingRows/Defs.lean
def exh(q, l):
    return l == 0 or (q == 3 and l != 3)


def alw(qs, x, q):
    t = len(q) - 1
    a = q[t]
    if a < t:
        return True
    l, m = t % 8 // 2, a % 8 // 2
    qi = qs[t // 8]
    if l == 0:
        return a // 8 == t // 8 and m == 1 + t % 2
    if a == t:
        return not exh(qi, l)
    if a // 8 == t // 8:
        return qi == 3 and l == 1 and m == 2
    return x and not exh(qi, l) and not exh(qs[a // 8], m)


def st2(qa, qb):
    return lambda e: 0 if exh(qa, e[0]) or exh(qb, e[1] - 4) else 2


def ok2(E):
    return len(E) <= 2 and all(e == f or (e[0] != f[0] and e[1] != f[1]) for e in E for f in E)


def cross_q(d):
    return len(d) == 2 and d[0] < 4 and 4 <= d[1]


def bad22(x, y, x2, y2):
    return ((x != 3 and y != 7 and x2 != 3 and y2 != 7) or (x == 3 and y == 7 and x2 == 3 and y2 == 7)
            or (x == 3 and y != 7 and x2 != 3 and y2 == 7) or (x != 3 and y == 7 and x2 == 3 and y2 != 7))


def sp_of(qa, qb, E, P):
    if qa == 3 and qb == 3:
        return False
    if qa == 3:
        if E:
            return False
        if len(P) <= 1:
            return True
        return len(P) == 2 and (P[0][1] == 7) != (P[1][1] == 7)
    if len(E) == 0:
        if len(P) <= 1:
            return True
        return len(P) == 2 and not bad22(P[0][0], P[0][1], P[1][0], P[1][1])
    if len(E) == 1:
        e = E[0]
        return (e[0] == 3 or e[1] == 7) and (not P or (e[0] == 3 and e[1] == 7 and P == ((3, 7),)))
    return False


def sp2(qa, qb, E, T):
    return sp_of(qa, qb, E, tuple(d for d in T if cross_q(d)))


SYMS_P = [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 6, 5, 7], [0, 2, 1, 3, 4, 6, 5, 7]]
SYMS_X = [[4, 5, 6, 7, 0, 1, 2, 3], [4, 6, 5, 7, 0, 1, 2, 3], [4, 5, 6, 7, 0, 2, 1, 3], [4, 6, 5, 7, 0, 2, 1, 3]]


def syms2(qa, qb):
    return SYMS_P + SYMS_X if qa == qb else SYMS_P


TRI_E = ((3, 7), (3, 11), (7, 11))


# ---------------------------------------------------------------- search (as GenDefs: enum with `al`)
def children(k, I, F, allow, pre):
    t = len(pre)
    cands = [pre.index(t)] if t in pre else [a for a in F[t] if a not in [x for x in pre if t < x]]
    return [pre + [a] for a in cands if row_check(k, I, pre + [a]) and allow(pre + [a])]


def enum(k, I, F, allow, pre, leaf):
    if len(pre) == 8 * k:
        leaf(pre)
        return 1
    return 1 + sum(enum(k, I, F, allow, q, leaf) for q in children(k, I, F, allow, pre))


# ---------------------------------------------------------------- the listed certificates, re-indexed
data = json.loads((graph / 'nine/more/moves.json').read_text())
certs = []     # (name, k, E, D sorted, moves)
by_key = {}
for name, k, E, D in more['instances']():
    order = sorted(range(len(D)), key=lambda i: (dkey(D[i]), i))
    pos = {old: new for new, old in enumerate(order)}
    Ds = tuple(tuple(D[i]) for i in order)
    assert all(len(d) == 1 or d[0] < d[1] for d in Ds)
    moves = []
    for entry in data[name].split():
        w, digits = entry.split(':')
        moves.append((int(w), sorted(tuple(sorted((pos[int(digits[p], 16)], pos[int(digits[p + 1], 16)])))
                                     for p in range(0, len(digits), 2))))
    Es = tuple(sorted(tuple(sorted(e)) for e in E))
    key = kcode(sorted(64 * a + b for a, b in Es), Ds)
    assert key not in by_key
    by_key[key] = len(certs)
    certs.append((name, k, Es, Ds, moves))
assert len(certs) == 74

HEAD = 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
lean_list, lean_pair = ex['lean_list'], ex['lean_pair']


def lean_nats(xs):
    return lean_list(xs)


data_dir = lean / 'DegreeTwo/ReceivingRows/Data'
check_dir = lean / 'DegreeTwo/ReceivingRows/Check'
for d in (data_dir, check_dir):
    d.mkdir(parents=True, exist_ok=True)
    for old in d.glob('*.lean'):
        old.unlink()
texts = []
for idx, (name, k, E, D, moves) in enumerate(certs):
    text, W = ex['cert_text'](idx, k, list(E), [list(d) for d in D], [], moves)
    b = len(D)
    work = (1 << b) * (4 ** k + sum(len(M) for _, M in moves) + 1)
    texts.append((work, text, W))
chunks, cur, acc = [], [], 0
for idx, (work, text, W) in enumerate(texts):
    if cur and (acc + work > 800000 or len(cur) >= 30):
        chunks.append(cur)
        cur, acc = [], 0
    cur.append(idx)
    acc += work
chunks.append(cur)
where = {}     # certificate index -> module
data_mods = []
for c, idxs in enumerate(chunks):
    mod = f'Cert{c}'
    data_mods.append(mod)
    for i in idxs:
        where[i] = mod
    (data_dir / f'{mod}.lean').write_text(
        'import DegreeTwo.Cert.Defs\n\n/-! Generated by scripts/export_receiving.py: certificates of nine/more with the\n'
        'boundary indices in the order of `DegreeTwo.Cover.normD`. -/\n\n' + HEAD +
        f'namespace DegreeTwo.ReceivingRows.Data.{mod}\nopen DegreeTwo.Cert\n\n' +
        '\n'.join(f'-- case {certs[i][0]}\n' + texts[i][1] for i in idxs) +
        f'\nend DegreeTwo.ReceivingRows.Data.{mod}\n')

# ---------------------------------------------------------------- jobs
jobs = {}
used = set()
stats = Counter()


def make_job(name, k, E, allow, syms, aside, fam, check=None):
    E = tuple(E)
    I = int_tab(k, E)
    F = fwd_tab(k, I)
    need = {}
    count = Counter()

    def leaf(p):
        T = norm_d(k, I, p)
        count['leaves'] += 1
        if check is not None:
            check(E, T)
        if aside(E, T):
            count['aside'] += 1
            return
        for n, pi in enumerate(syms):
            key = kcode(sym_e(pi, E), sym_d(pi, T))
            if key in by_key:
                c = by_key[key]
                assert certs[c][1] == k and certs[c][3] == sym_d(pi, T)
                assert sorted(64 * a + b for a, b in certs[c][2]) == sym_e(pi, E)
                need.setdefault(key, c)
                count['tries'] += n + 1
                return
        raise SystemExit(f'no certificate: {name} E={E} T={T}')
    total = enum(k, I, F, allow, [], leaf)
    d, pres = 0, [[]]
    while True:
        sizes = [enum(k, I, F, allow, pre, lambda p: None) for pre in pres]
        if max(sizes) <= LIMIT or d >= 8 * k - 1:
            break
        d += 1
        pres = [q for pre in pres for q in children(k, I, F, allow, pre)]
    used.update(need.values())
    jobs[name] = dict(k=k, E=E, I=I, F=F, d=d, pres=pres, certs=list(need.items()), nodes=total,
                      sizes=sizes, fam=fam, **count)
    stats[fam, 'nodes'] += total
    for key, v in count.items():
        stats[fam, key] += v
    return jobs[name]


FAMS = {}      # family -> (sp, al, syms) as Lean text
names = {}
for qa, qb in ((3, 3), (3, 2), (2, 2)):
    fam = f'{qa}{qb}'
    FAMS[fam] = (f'(sp2 {qa} {qb})', f'(alw [{qa}, {qb}] true)', f'(syms2 {qa} {qb})')
    syms = syms2(qa, qb)
    assert all(valid_sym(2, pi) for pi in syms)

    def check(E, T, qa=qa, qb=qb):
        # the set-aside configurations are exactly those the note does not exclude
        P = tuple(d for d in T if cross_q(d))
        assert more['exclude'](qa, qb, E, P) != sp2(qa, qb, E, T), (qa, qb, E, T)
    names[fam] = []
    for E in ext_enum(st2(qa, qb), all_pairs(2)):
        if not ok2(E):
            continue
        name = f'p{fam}_{len(names[fam])}'
        make_job(name, 2, E, lambda q, qs=(qa, qb): alw(qs, True, q), syms,
                 lambda E, T, qa=qa, qb=qb: sp2(qa, qb, E, T), fam, check)
        names[fam].append(name)
FAMS['tri'] = ('sp3', '(alw [2, 2, 2] false)', '[idSym 3]')
make_job('tri', 3, TRI_E, lambda q: alw((2, 2, 2), False, q), [list(range(12))], lambda E, T: False, 'tri')
assert len(used) == 74, len(used)


def job_text(name, j):
    sp, al, syms = FAMS[j['fam']]
    ents = ', '.join(f'⟨{where[c]}.b{c}, {where[c]}.m{c}, {where[c]}.o{c}, {where[c]}.mm{c}, {texts[c][2]}⟩'
                     for _, c in j['certs'])
    t = (f'def {name} : GJob := ⟨{j["k"]}, {lean_list(j["E"], lean_pair)}, {lean_nats(j["I"])},\n'
         f'  {lean_list(j["F"], lean_nats)},\n'
         f'  {lean_nats([key for key, _ in j["certs"]])},\n  [{ents}],\n'
         f'  {j["d"]}, {lean_list(j["pres"], lean_nats)}⟩\n'
         f'theorem {name}_pre : {name}.pre {syms} = true := by decide +kernel\n'
         f'theorem {name}_top : {name}.top {al} = true := by decide +kernel\n')
    for n, pre in enumerate(j['pres']):
        t += (f'theorem {name}_s{n} : {name}.sub {sp} {al} {syms} {lean_nats(pre)} = true := '
              'by decide +kernel\n')
    subs = ''.join(f'And.intro {name}_s{n} (' for n in range(len(j['pres']))) + 'True.intro' + ')' * len(j['pres'])
    oks = ''.join(f'And.intro {where[c]}.ok{c} (' for _, c in j['certs']) + 'True.intro' + ')' * len(j['certs'])
    t += (f'theorem {name}_ok : {name}.OK {sp} {al} {syms} :=\n  ⟨{name}_pre, {name}_top,\n   {subs},\n   {oks}⟩\n')
    return t


order = names['33'] + names['32'] + names['22'] + ['tri']
groups, cur, acc = [], [], 0
for name in order:
    w = jobs[name]['nodes']
    if cur and acc + w > 30000:
        groups.append(cur)
        cur, acc = [], 0
    cur.append(name)
    acc += w
groups.append(cur)
check_mods = []
for n, group in enumerate(groups):
    mods = sorted({where[c] for name in group for _, c in jobs[name]['certs']})
    (check_dir / f'M{n}.lean').write_text(
        'import DegreeTwo.ReceivingRows.Defs\n' + ''.join(f'import DegreeTwo.ReceivingRows.Data.{m}\n' for m in mods) +
        '\n/-! Generated by scripts/export_receiving.py: enumeration jobs and their kernel checks. -/\n\n' +
        HEAD + 'namespace DegreeTwo.ReceivingRows.Jobs\nopen DegreeTwo.Cert DegreeTwo.Cover DegreeTwo.ReceivingRows '
        'DegreeTwo.ReceivingRows.Data\n\n' +
        '\n'.join(job_text(name, jobs[name]) for name in group) + '\nend DegreeTwo.ReceivingRows.Jobs\n')
    check_mods.append(f'M{n}')


# ---------------------------------------------------------------- tables
def all_g(ns):
    return ''.join(f'And.intro ⟨Jobs.{n}_ok, rfl⟩ (' for n in ns) + 'True.intro' + ')' * len(ns)


t = (''.join(f'import DegreeTwo.ReceivingRows.Check.{m}\n' for m in check_mods) +
     '\n/-! Generated by scripts/export_receiving.py: the job lists. -/\n\n' + HEAD +
     'namespace DegreeTwo.ReceivingRows\nopen DegreeTwo.Cert DegreeTwo.Cover\n\n')
for qa, qb in ((3, 3), (3, 2), (2, 2)):
    fam = f'{qa}{qb}'
    sp, al, syms = FAMS[fam]
    t += (f'/-- The jobs for two rows of types `q_{qa}`, `q_{qb}`: one for each matching of at most two\n'
          'conflicts between the labels that have a neighbour other than a donor. -/\n'
          f'def jobs{fam} : List GJob := [' + ', '.join(f'Jobs.{n}' for n in names[fam]) + ']\n\n'
          f'theorem ext{fam} : GExt {sp} {al} {syms} (st2 {qa} {qb}) ok2 2 jobs{fam} :=\n'
          f'  ⟨by decide +kernel, {all_g(names[fam])}⟩\n\n')
sp, al, syms = FAMS['tri']
t += ('/-- Three rows of type `q_2` whose spares form a triangle. -/\n'
      f'theorem tri_ok : Jobs.tri.OK {sp} {al} {syms} := Jobs.tri_ok\n\n'
      'theorem tri_k : Jobs.tri.k = 3 := rfl\n\n'
      'theorem tri_E : Jobs.tri.E = triE := rfl\n\n'
      'end DegreeTwo.ReceivingRows\n')
(lean / 'DegreeTwo/ReceivingRows/Tables.lean').write_text(t)

# ---------------------------------------------------------------- report
summary = {
    'node_limit': LIMIT,
    'families': {fam: {key: stats[fam, key] for key in ('nodes', 'leaves', 'aside', 'tries')}
                 for fam in ('33', '32', '22', 'tri')},
    'jobs': {n: dict(k=j['k'], E=j['E'], nodes=j['nodes'], d=j['d'], pieces=len(j['pres']),
                     max_piece=max(j['sizes']), certs=len(j['certs']), leaves=j['leaves'],
                     aside=j.get('aside', 0)) for n, j in jobs.items()},
    'listed_certificates_used': len(used),
    'new_certificates': 0,
    'modules': dict(data=data_mods, check=check_mods),
}
print('jobs', len(jobs), 'nodes', sum(j['nodes'] for j in jobs.values()),
      'pieces', sum(len(j['pres']) for j in jobs.values()))
for fam in ('33', '32', '22', 'tri'):
    print(fam, summary['families'][fam], 'jobs', len(names.get(fam, [1])))
print('listed certificates used', len(used), 'of', len(certs), '(re-indexed, none new)')
print('modules', data_mods, check_mods)
