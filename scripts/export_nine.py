"""Generate the coverage data for DegreeTwo.Nine (the nine-cycle exception).

Usage: python3 -I -B export_nine.py GRAPH_DIR LEAN_DIR [NODE_LIMIT]

Mirrors DegreeTwo/Nine/Defs.lean, runs the five three-row searches of
nine/README.md (families abc, ac, b, a, z) as the Lean kernel will, and writes

  DegreeTwo/Nine/Fam.lean        the literals of each family
  DegreeTwo/Nine/Data/S*.lean    the listed certificates of `nine` with their boundary
                                 indices in the sorted order of `normD` (same moves)
  DegreeTwo/Nine/Check/N*.lean   one `GJob` per set of internal conflicts, with kernel checks
  DegreeTwo/Nine/Tables.lean     the `GExt` statements and the forbidden-pair certificates

It FAILS if a configuration reached by a search is neither a listed certificate of
nine/cases.py up to the symmetries of its family nor a boundary that cases.py sets aside.
Nothing here is trusted: Lean recomputes every table and reruns every search.
"""
import itertools, json, re, sys
from pathlib import Path
from runpy import run_path

graph, lean = Path(sys.argv[1]), Path(sys.argv[2])
LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
L = run_path(str(lean / 'scripts/cover_lib.py'))
ex = run_path(str(lean / 'scripts/export_lib.py'))
spec = run_path(str(graph / 'nine/cases.py'))
data = json.loads((graph / 'nine/moves.json').read_text())
int_tab, fwd_tab, norm_d, enum_g, ext_enum, all_pairs, dkey, dcode, kcode, sym_e, sym_d, sym_order, valid_sym = (
    L[x] for x in ('int_tab', 'fwd_tab', 'norm_d', 'enum_g', 'ext_enum', 'all_pairs', 'dkey', 'dcode',
                   'kcode', 'sym_e', 'sym_d', 'sym_order', 'valid_sym'))


# ---------------------------------------------------------------- mirror of Nine/Defs.lean
def path_shape(Ls):
    return len(Ls) <= 2 or (len(Ls) == 3 and any(sum(f[0] == e[0] for f in Ls) >= 2 for e in Ls)
                            and any(sum(f[1] == e[1] for f in Ls) >= 2 for e in Ls))


def link_filter(k, E):
    return all(j <= i or path_shape([e for e in E if e[0] // 4 == i and e[1] // 4 == j])
               for i in range(k) for j in range(k))


def one_at_seven(E):
    return sum(e[0] == 7 and e[1] >= 8 for e in E) <= 1


def st_fam(must, full):
    return lambda e: 1 if e in must else 0 if (e[1] < 8 or e[0] in full or e[1] in full) else 2


def al_fam(tab, free):
    def al(q):
        t = len(q) - 1
        a = q[t]
        return (t not in tab or a in tab[t]) and (not free or t < 16 or a == t or a < 16)
    return al


# ---------------------------------------------------------------- the families
AB = ((0, 4), (0, 5), (1, 4))
# name: known conflicts, labels with both neighbours known, slot table, no pairs inside the third
# row, filter (Lean text and function), spare labels, reflection
FAM = {
    'ABC': dict(kind='abc', must=AB + ((1, 8), (2, 8), (2, 9), (5, 10), (6, 9), (6, 10)),
                full=(0, 1, 2, 4, 5, 6, 8, 9, 10), tab={}, free=False, ok='linkFilter 3 E',
                okf=lambda E: link_filter(3, E), spare=(11,), refl=None),
    'AC': dict(kind='ac', must=AB + ((1, 8), (2, 8), (5, 9), (6, 9)), full=(0, 1, 2, 4, 5, 6, 8, 9),
               tab={5: (13,)}, free=False, ok='linkFilter 3 E', okf=lambda E: link_filter(3, E),
               spare=(10, 11), refl={8: 9, 9: 8}),
    'B': dict(kind='b', must=AB + ((2, 8), (6, 8)), full=(0, 1, 2, 4, 5, 6, 8),
              tab={3: (5,), 11: (13,)}, free=False, ok='linkFilter 3 E', okf=lambda E: link_filter(3, E),
              spare=(9, 10, 11), refl={}),
    'A': dict(kind='a', must=AB + ((1, 8), (2, 8)), full=(0, 1, 2, 4, 5, 6, 8),
              tab={5: (12, 13), 11: (12, 13)}, free=True, ok='linkFilter 3 E && oneAtSeven E',
              okf=lambda E: link_filter(3, E) and one_at_seven(E), spare=(9, 10, 11), refl=None),
    'Z': dict(kind='z', must=AB + ((3, 8), (7, 8)), full=(0, 1, 2, 3, 4, 5, 6, 7, 8),
              tab={3: (4, 5), 4: (3, 12, 13), 5: (3, 12, 13), 11: (12, 13)}, free=False, ok='true',
              okf=lambda E: True, spare=(9, 10, 11), refl={}),
}


def syms_of(f):
    out = []
    for ex_ in ([False, True] if f['refl'] is not None else [False]):
        for p in itertools.permutations(f['spare']):
            pi = list(range(12))
            for a, b in zip(f['spare'], p):
                pi[a] = b
            if ex_:
                for a in range(4):
                    pi[a], pi[a + 4] = a + 4, a
                for a, b in f['refl'].items():
                    pi[a] = b
            assert valid_sym(3, pi)
            out.append(pi)
    return out


# ---------------------------------------------------------------- listed certificates (as export_certs.py)
def merge(moves):
    acc = {}
    for w, M in moves:
        key = tuple(sorted(set(M)))
        acc[key] = acc.get(key, 0) + w
    return [(w, list(M)) for M, w in sorted(acc.items())]


index = [f for f in json.loads((lean / 'DegreeTwo/Cert/Data/index.json').read_text())['files']
         if f[0].startswith('Nine')]
listed = []
for kind in spec['KINDS']:
    for case, left in spec['cases'](kind):
        if left:
            continue
        k, E, D, X = case
        base = []
        for entry in data[spec['key'](kind, case)].split():
            w, digits = entry.split(':')
            base.append((int(w), [tuple(sorted((int(digits[p], 16), int(digits[p + 1], 16))))
                                  for p in range(0, len(digits), 2)]))
        swaps = spec['singletons'](D, X)
        moves = []
        for choice in itertools.product((0, 1), repeat=len(swaps)):
            perm = {}
            for c, (i, j) in zip(choice, swaps):
                if c:
                    perm[i], perm[j] = j, i
            for w, M in base:
                moves.append((w, [tuple(sorted((perm.get(a, a), perm.get(b, b)))) for a, b in M]))
        i = len(listed)
        # the same certificate with its indices in the order of `normD`
        order = sorted(range(len(D)), key=lambda j: (dkey(D[j]), j))
        pos = {j: n for n, j in enumerate(order)}
        listed.append(dict(
            kind=kind, i=i, k=k, E=tuple(sorted(tuple(sorted(e)) for e in E)),
            D=tuple(tuple(D[j]) for j in order), forb=tuple(tuple(sorted((pos[a], pos[b]))) for a, b in X),
            moves=merge([(w, [tuple(sorted((pos[a], pos[b]))) for a, b in M]) for w, M in merge(moves)]),
            is_sorted=order == list(range(len(D))),
            mod=next((name for name, lo, hi in index if lo <= i < hi), None),
            W=sum(w for w, _ in moves), D0=D, X0=X))
assert len(listed) == 178
new = []          # listed certificates whose indices had to be reordered, in order of first use


def lean_cert(c):
    """Lean names (prefix, index, weight) of a certificate with sorted boundary."""
    if c['is_sorted']:
        assert c['mod'], 'export_certs.py does not write this certificate'
        return (f'DegreeTwo.Cert.{c["mod"]}', c['i'], c['W'])
    if 'new' not in c:
        c['new'] = len(new)
        new.append(c)
    return ('S', c['new'], c['W'])


def ent(ref, mods):
    p, i, W = ref
    if p == 'S':
        p = f'DegreeTwo.Nine.{mods[i]}'
    return f'⟨{p}.b{i}, {p}.m{i}, {p}.o{i}, {p}.mm{i}, {W}⟩', f'{p}.ok{i}'


# ---------------------------------------------------------------- the searches
jobs = {}
fam_jobs = {}
for fname, f in FAM.items():
    assert list(f['must']) == sorted(f['must'])   # the order of `actualE`
    must = set(f['must'])
    st = st_fam(must, f['full'])
    al = al_fam(f['tab'], f['free'])
    f['syms'] = S = syms_of(f)
    table = {(tuple(64 * a + b for a, b in c['E']), c['D']): c
             for c in listed if c['kind'] == f['kind'] and not c['forb']}
    P = spec['matrices'](f['kind'])[1]
    Es = ext_enum(st, all_pairs(3))
    f['ext_leaves'] = len(Es)
    f['left'] = set()
    fam_jobs[fname] = []
    for E in Es:
        if not f['okf'](E):
            continue
        I = int_tab(3, E)
        F = fwd_tab(3, I)
        need = {}
        stat = dict(leaves=0, tries=0)

        def leaf(p):
            T = norm_d(3, I, p)
            stat['leaves'] += 1
            for pi in S:
                stat['tries'] += 1
                key = (tuple(sym_e(pi, E)), sym_d(pi, T))
                if key in table:
                    need.setdefault(kcode(*key), table[key])
                    return
            # set aside: must be a boundary that cases.py leaves over
            rest = list(T)
            for d in P:
                rest.remove(d)
            assert E == f['must'] and spec['leftover'](f['kind'], (), tuple(rest)), (fname, E, T)
            f['left'].add(T)
        total = enum_g(3, I, F, al, [], leaf)
        d, pres = 0, [[]]
        while True:
            sizes = [enum_g(3, I, F, al, pre, lambda p: None) for pre in pres]
            if max(sizes) <= LIMIT or d >= 23:
                break
            d += 1
            t = len(pres[0])
            nxt = []
            for pre in pres:
                cands = [pre.index(t)] if t in pre else [a for a in F[t] if a not in [x for x in pre if t < x]]
                nxt += [pre + [a] for a in cands if L['row_check'](3, I, pre + [a]) and al(pre + [a])]
            pres = nxt
        name = f'{f["kind"]}_{len(fam_jobs[fname])}'
        jobs[name] = dict(fam=fname, E=E, I=I, F=F, d=d, pres=pres, nodes=total, sizes=sizes,
                          certs=[(key, lean_cert(c), c['i']) for key, c in need.items()], **stat)
        fam_jobs[fname].append(name)
    f['left'] = sorted(f['left'])

# forbidden-pair certificates, applied by hand in the proofs
extras = {'A': [], 'B': [], 'Z': []}
for c in listed:
    if c['kind'] != 'extra':
        continue
    fname = next(n for n, f in FAM.items() if set(f['must']) == set(c['E']))
    assert c['D'] in FAM[fname]['left']
    extras[fname].append((c, lean_cert(c)))
assert [len(v) for v in extras.values()] == [7, 4, 2]

# ---------------------------------------------------------------- Lean text
lean_list, lean_pair = ex['lean_list'], ex['lean_pair']
HEAD = 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'


def nats(xs):
    return lean_list(xs)


t = ('import DegreeTwo.Nine.Defs\n\n/-! Generated by scripts/export_nine.py: the literals of the five '
     'deletion families. -/\n\nnamespace DegreeTwo.Nine\nopen DegreeTwo.Cert DegreeTwo.Cover\n\n')
DOC = {
    'ABC': '`a, b, c = 8, 9, 10` in one row', 'AC': '`a, c = 8, 9` in one row, `b` outside on `26`',
    'B': '`b = 8`; `a`, `c` outside on `12`, `56`', 'A': '`a = 8`; `b`, `c` outside on `26`, `56`',
    'Z': 'a common neighbour `z = 8` of `3` and `7`; `a`, `b`, `c` outside on `12`, `26`, `56`'}
for fname, f in FAM.items():
    t += (f'/-! ## Family {f["kind"]}: {DOC[fname]} -/\n\n'
          f'/-- Known conflicts. -/\ndef must{fname} : List (Nat × Nat) := {lean_list(f["must"], lean_pair)}\n'
          f'/-- Labels with both neighbours known. -/\ndef full{fname} : List Nat := {nats(f["full"])}\n'
          f'/-- Slots with known partners. -/\ndef tab{fname} : List (Nat × List Nat) := '
          f'{lean_list(sorted(f["tab"].items()), lambda p: f"({p[0]}, {nats(p[1])})")}\n'
          f'/-- Boundaries set aside (with internal conflicts `must{fname}`). -/\n'
          f'def left{fname} : List (List (List Nat)) :=\n  {lean_list(f["left"], lambda T: lean_list(T, nats))}\n'
          f'/-- Symmetries of the deleted labels. -/\n'
          f'def syms{fname} : List (List Nat) :=\n  {lean_list(f["syms"], nats)}\n'
          f'def st{fname} : Nat × Nat → Nat := stFam must{fname} full{fname}\n'
          f'def al{fname} : List Nat → Bool := alFam tab{fname} {"true" if f["free"] else "false"}\n'
          f'def sp{fname} : List (Nat × Nat) → List (List Nat) → Bool := spFam must{fname} left{fname}\n'
          f'def ok{fname} ({"_" if f["ok"] == "true" else "E"} : List (Nat × Nat)) : Bool := {f["ok"]}\n\n')
t += 'end DegreeTwo.Nine\n'
(lean / 'DegreeTwo/Nine/Fam.lean').write_text(t)

# reordered certificates
data_dir, check_dir = lean / 'DegreeTwo/Nine/Data', lean / 'DegreeTwo/Nine/Check'
for d in (data_dir, check_dir):
    d.mkdir(parents=True, exist_ok=True)
    for old in d.glob('*.lean'):
        old.unlink()
chunks, cur, acc = [], [], 0
for c in new:
    opts, mm, W = ex['derived'](c['k'], list(c['E']), [list(d) for d in c['D']], list(c['forb']), c['moves'])
    assert W == c['W']
    work = (1 << len(c['D'])) * (len(opts) + sum(len(M) for _, M in c['moves']) + 1)
    if cur and (acc + work > 1000000 or len(cur) >= 30):
        chunks.append(cur)
        cur, acc = [], 0
    cur.append(c)
    acc += work
if cur:
    chunks.append(cur)
new_mod = {}
for n, cur in enumerate(chunks):
    body, ents, proof = '', [], ''
    for c in cur:
        i = c['new']
        new_mod[i] = f'S{n}'
        text, W = ex['cert_text'](i, c['k'], list(c['E']), [list(d) for d in c['D']], list(c['forb']), c['moves'])
        body += f'/-- `nine` certificate {c["i"]} (kind {c["kind"]}), indices reordered. -/\n' + text + '\n'
        ents.append(f'⟨b{i}, m{i}, o{i}, mm{i}, {W}⟩')
        proof += f'And.intro ok{i} ('
    (data_dir / f'S{n}.lean').write_text(
        'import DegreeTwo.Cert.Defs\n\n/-! Generated by scripts/export_nine.py: certificates of `nine` '
        'with their\nboundary indices in the sorted order of `normD`. -/\n\n' + HEAD +
        f'namespace DegreeTwo.Nine.S{n}\nopen DegreeTwo.Cert\n\n' + body +
        f'def certs : List Entry := [{", ".join(ents)}]\n\n'
        f'theorem certs_ok : AllOK certs :=\n  {proof}True.intro{")" * len(ents)}\n\n'
        f'end DegreeTwo.Nine.S{n}\n')


def mod_of(ref):
    return f'DegreeTwo.Nine.Data.{new_mod[ref[1]]}' if ref[0] == 'S' else ref[0].replace('.Cert.', '.Cert.Data.')


def job_units(name, j):
    """The Lean text of a job in units of at most MODW search nodes: (text, nodes)."""
    fn = j['fam']
    es = [ent(ref, new_mod) for _, ref, _ in j['certs']]
    args = f'sp{fn} al{fn} syms{fn}'
    head = (f'def {name} : GJob := ⟨3, {lean_list(j["E"], lean_pair)}, {nats(j["I"])},\n'
            f'  {lean_list(j["F"], nats)},\n'
            f'  {nats([key for key, _, _ in j["certs"]])},\n  [{", ".join(e for e, _ in es)}],\n'
            f'  {j["d"]}, {lean_list(j["pres"], nats)}⟩\n'
            f'theorem {name}_pre : {name}.pre syms{fn} = true := by decide +kernel\n'
            f'theorem {name}_top : {name}.top al{fn} = true := by decide +kernel\n')
    units, text, acc = [], head, 0
    for n, pre in enumerate(j['pres']):
        if acc and acc + j['sizes'][n] > MODW:
            units.append((text, acc))
            text, acc = '', 0
        text += f'theorem {name}_s{n} : {name}.sub {args} {nats(pre)} = true := by decide +kernel\n'
        acc += j['sizes'][n]
    subs = ''.join(f'And.intro {name}_s{n} (' for n in range(len(j['pres']))) + 'True.intro' + ')' * len(j['pres'])
    oks = ''.join(f'And.intro {o} (' for _, o in es) + 'True.intro' + ')' * len(es)
    text += f'theorem {name}_ok : {name}.OK {args} :=\n  ⟨{name}_pre, {name}_top,\n   {subs},\n   {oks}⟩\n'
    units.append((text, acc))
    return units


MODW = int(sys.argv[4]) if len(sys.argv) > 4 else 16000
groups, cur, acc = [], [], 0      # a group: list of (job name, text, nodes)
for name, j in jobs.items():
    for text, w in job_units(name, j):
        if cur and acc + w > MODW:
            groups.append(cur)
            cur, acc = [], 0
        cur.append((name, text, w))
        acc += w
groups.append(cur)
check_mods = []
for n, units in enumerate(groups):
    mods = sorted({mod_of(ref) for name, _, _ in units for _, ref, _ in jobs[name]['certs']})
    (check_dir / f'N{n}.lean').write_text(
        'import DegreeTwo.Nine.Fam\n' + ''.join(f'import {m}\n' for m in mods) +
        (f'import DegreeTwo.Nine.Check.N{n - 1}\n' if n else '') +
        '\n/-! Generated by scripts/export_nine.py: enumeration jobs and their kernel checks. -/\n\n' +
        HEAD + 'namespace DegreeTwo.Nine.Jobs\nopen DegreeTwo.Cert DegreeTwo.Cover DegreeTwo.Nine\n\n' +
        '\n'.join(text for _, text, _ in units) + '\nend DegreeTwo.Nine.Jobs\n')
    check_mods.append(f'N{n}')

# tables
t = (f'import DegreeTwo.Nine.Check.{check_mods[-1]}\n' +
     ''.join(f'import {m}\n' for m in sorted({mod_of(ref) for v in extras.values() for _, ref in v})) +
     '\n/-! Generated by scripts/export_nine.py: the searches of the five families and the\n'
     'certificates with forbidden pairs. -/\n\n' + HEAD +
     'namespace DegreeTwo.Nine\nopen DegreeTwo.Cert DegreeTwo.Cover\n\n')
for fname, f in FAM.items():
    names = fam_jobs[fname]
    alljobs = ''.join(f'And.intro ⟨Jobs.{n}_ok, rfl⟩ (' for n in names) + 'True.intro' + ')' * len(names)
    t += (f'def jobs{fname} : List GJob := [' + ', '.join(f'Jobs.{n}' for n in names) + ']\n\n'
          f'/-- **Family {f["kind"]}.** Every set of internal conflicts compatible with `st{fname}` and '
          f'`ok{fname}`,\nand every slot configuration satisfying `al{fname}`, is certified up to '
          f'`syms{fname}` or is in `left{fname}`. -/\n'
          f'theorem ext{fname} : GExt sp{fname} al{fname} syms{fname} st{fname} ok{fname} 3 jobs{fname} :=\n'
          f'  ⟨by decide +kernel, {alljobs}⟩\n\n')
t += ('/-! ## Certificates with forbidden pairs\n\nEach is a set-aside boundary of its family with one '
      'forbidden pair of boundary indices;\n`(i, i)` says that index `i` carries no label. -/\n\n')
extra_info = {}
for fname, lst in extras.items():
    for n, (c, ref) in enumerate(lst):
        e, o = ent(ref, new_mod)
        nm = f'ex{fname}{n}'
        B = (f'⟨3, {lean_list(c["E"], lean_pair)}, {lean_list(c["D"], nats)}, {lean_list(c["forb"], lean_pair)}⟩')
        li = FAM[fname]['left'].index(c['D'])
        t += (f'/-- `left{fname}[{li}]` with forbidden pair `{c["forb"][0]}`: indices carrying '
              f'`{list(c["D"][c["forb"][0][0]])}` and `{list(c["D"][c["forb"][0][1]])}`. -/\n'
              f'def {nm} : Entry := {e}\n'
              f'theorem {nm}_ok : {nm}.ok = true := {o}\n'
              f'theorem {nm}_B : {nm}.B = {B} := rfl\n\n')
        extra_info[nm] = dict(left=li, forb=c['forb'], listed=c['i'])
t += 'end DegreeTwo.Nine\n'
(lean / 'DegreeTwo/Nine/Tables.lean').write_text(t)

used = {i for j in jobs.values() for _, _, i in j['certs']} | {c['i'] for v in extras.values() for c, _ in v}
summary = {
    'node_limit': LIMIT,
    'families': {fn: dict(ext_leaves=f['ext_leaves'], jobs=len(fam_jobs[fn]), left=len(f['left']),
                          syms=len(f['syms']), nodes=sum(jobs[n]['nodes'] for n in fam_jobs[fn]),
                          leaves=sum(jobs[n]['leaves'] for n in fam_jobs[fn]),
                          sym_tries=sum(jobs[n]['tries'] for n in fam_jobs[fn]),
                          certs=len({i for n in fam_jobs[fn] for _, _, i in jobs[n]['certs']}))
                 for fn, f in FAM.items()},
    'jobs': {n: dict(E=j['E'], nodes=j['nodes'], d=j['d'], pieces=len(j['pres']), max_piece=max(j['sizes']),
                     certs=len(j['certs']), leaves=j['leaves']) for n, j in jobs.items()},
    'listed_used': len(used), 'listed_used_as_is': len([i for i in used if listed[i]['is_sorted']]),
    'reordered': len(new),
    'listed_unused': {k: len([c for c in listed if c['kind'] == k and c['i'] not in used])
                      for k in spec['KINDS']},
    'extras': extra_info,
    'modules': dict(data=sorted(set(new_mod.values()), key=lambda s: int(s[1:])), check=check_mods,
                    check_nodes=[sum(w for _, _, w in g) for g in groups]),
}
print(json.dumps(summary['families'], indent=1))
print('jobs', len(jobs), 'nodes', sum(j['nodes'] for j in jobs.values()),
      'pieces', sum(len(j['pres']) for j in jobs.values()))
print('listed used', summary['listed_used'], 'as is', summary['listed_used_as_is'], 'reordered', len(new),
      'unused', summary['listed_unused'])
print('modules', summary['modules'])
