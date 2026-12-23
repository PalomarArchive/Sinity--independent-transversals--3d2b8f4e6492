"""Generate the coverage data for DegreeTwo.Cover.

Usage: python3 -I -B export_cover.py GRAPH_DIR LEAN_DIR [NODE_LIMIT]

This script mirrors the definitions of DegreeTwo/Cover/Defs.lean (link codes
and generators, slot configurations, `enum`, `extEnum`) and writes

  DegreeTwo/Cover/Data/New*.lean   certificates not among the exported ones
  DegreeTwo/Cover/Check/C*.lean    one `Job` per enumeration with its kernel checks
  DegreeTwo/Cover/Orbit.lean       the orbit certificate for links of two rows
  DegreeTwo/Cover/Tables.lean      the job lists used by the proofs

Nothing here is trusted: Lean recomputes every table and reruns every search.
"""
import io, json, re, sys
from collections import Counter, deque
from contextlib import redirect_stdout
from pathlib import Path
from runpy import run_path

graph, lean = Path(sys.argv[1]), Path(sys.argv[2])
LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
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


# ---------------------------------------------------------------- certificates
piv = run_path(str(graph / 'pivots/check.py'))
g = piv['main'].__globals__
orig_check, orig_find = g['check'], g['find_mixture']
last = {}
exported = []


def pairs_of_masks(mask_edges):
    res = []
    for e in sorted(mask_edges):
        idx = [i for i in range(e.bit_length()) if e >> i & 1]
        assert len(idx) == 2
        res.append(tuple(idx))
    return res


def merge(moves):
    acc = {}
    for w, M in moves:
        key = tuple(sorted(set(M)))
        acc[key] = acc.get(key, 0) + w
    return [(w, list(M)) for M, w in sorted(acc.items())]


def find2(boundary, demands, target):
    m = orig_find(boundary, demands, target)
    last['m'] = m
    return m


def check2(k, edges, boundary, forbidden=0, mixture=None):
    last.pop('m', None)
    r = orig_check(k, edges, boundary, forbidden, mixture)
    used = mixture if mixture is not None else last['m']
    forb = ()
    if forbidden:
        forb = (tuple(i for i in range(forbidden.bit_length()) if forbidden >> i & 1),)
    exported.append(((k, tuple(sorted(tuple(sorted(e)) for e in edges)),
                      tuple(tuple(d) for d in boundary), forb),
                     merge([(1, pairs_of_masks(M)) for M in used])))
    return r


g['check'], g['find_mixture'] = check2, find2
with redirect_stdout(io.StringIO()):
    piv['main']()
index = json.loads((lean / 'DegreeTwo/Cert/Data/index.json').read_text())['files']
known = {}   # boundary -> Lean prefix such as `Pivots3.` and index and weight
for i, (key, _) in enumerate(exported):
    mod = next(name for name, lo, hi in index if name.startswith('Pivots') and lo <= i < hi)
    known.setdefault(key, (mod, i))
weights = {}
for name, lo, hi in index:
    if name.startswith('Pivots'):
        text = (lean / f'DegreeTwo/Cert/Data/{name}.lean').read_text()
        for m in re.finditer(r'theorem ok(\d+) : check b\1 m\1 o\1 mm\1 (\d+) = true', text):
            weights[name, int(m.group(1))] = int(m.group(2))
n_listed = len(exported)
new = []     # (key, moves)


def cert(key):
    """Lean names of a certificate for the boundary, creating one if it is not listed."""
    if key not in known:
        k, E, T, forb = key
        assert not forb
        del exported[n_listed:]
        check2(k, E, T)
        moves = exported[-1][1]
        known[key] = ('New%d' % (len(new) // 60), len(new))
        weights[known[key]] = sum(w for w, _ in moves)
        new.append((key, moves))
    return known[key]


# ---------------------------------------------------------------- Lean text
def lean_list(xs, f=str):
    return '[' + ', '.join(f(x) for x in xs) + ']'


def lean_pair(p):
    return f'({p[0]}, {p[1]})'


def lean_nats(xs):
    return lean_list(xs)


HEAD = 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
jobs = {}      # name -> dict
modules_needed = {}


def make_job(name, k, E, spec, alw):
    E = tuple(E)
    I = int_tab(k, E)
    F = fwd_tab(k, I)
    need = {}

    def leaf(p):
        T = norm_d(k, I, p)
        if special_of(spec, T):
            need.setdefault(('special', T), None)
        else:
            need.setdefault(T, cert((k, E, T, ())))
    total = enum(k, I, F, alw, [], leaf)
    # split the search at depth d so that no piece exceeds LIMIT nodes
    d, pres = 0, [[]]
    while True:
        sizes = [enum(k, I, F, alw, pre, lambda p: None) for pre in pres]
        if max(sizes) <= LIMIT or d >= 8 * k - 1:
            break
        d += 1
        pres = [q for pre in pres for q in children(k, I, F, alw, pre)]
    certs = [(T, c) for T, c in need.items() if c is not None]
    specials = [T for T, c in need.items() if c is None]
    assert len({dcode(T) for T, _ in certs}) == len(certs)
    jobs[name] = dict(k=k, E=E, I=I, F=F, spec=spec, alw=alw, d=d, pres=pres, certs=certs,
                      nodes=total, sizes=sizes, specials=[T for _, T in specials])
    return jobs[name]


def job_text(name, j):
    ents = ', '.join(f'⟨{m}.b{i}, {m}.m{i}, {m}.o{i}, {m}.mm{i}, {weights[m, i]}⟩' for _, (m, i) in j['certs'])
    t = (f'def {name} : Job := ⟨{j["k"]}, {lean_list(j["E"], lean_pair)}, {lean_nats(j["I"])},\n'
         f'  {lean_list(j["F"], lean_nats)},\n'
         f'  {lean_nats([dcode(T) for T, _ in j["certs"]])},\n  [{ents}],\n'
         f'  {j["spec"]}, {j["alw"]}, {j["d"]}, {lean_list(j["pres"], lean_nats)}⟩\n'
         f'theorem {name}_pre : {name}.pre = true := by decide +kernel\n'
         f'theorem {name}_top : {name}.top = true := by decide +kernel\n')
    for n, pre in enumerate(j['pres']):
        t += f'theorem {name}_s{n} : {name}.sub {lean_nats(pre)} = true := by decide +kernel\n'
    subs = ''.join(f'And.intro {name}_s{n} (' for n in range(len(j['pres']))) + 'True.intro' + ')' * len(j['pres'])
    oks = ''.join(f'And.intro {m}.ok{i} (' for _, (m, i) in j['certs']) + 'True.intro' + ')' * len(j['certs'])
    t += (f'theorem {name}_ok : {name}.OK :=\n  ⟨{name}_pre, {name}_top,\n   {subs},\n   {oks}⟩\n')
    return t


# ---------------------------------------------------------------- the jobs
PATH3 = ((0, 4), (0, 5), (1, 4))
CYCLE = ((0, 4), (0, 5), (1, 4), (1, 6), (2, 5), (2, 6))
CYCLE7 = CYCLE + ((3, 7),)
PATH_EDGE = ((0, 4), (0, 5), (1, 4), (2, 6))
reps = [tuple(E) for E in piv['links']()]
assert len(reps) == 28
link_names = []
for n, E in enumerate(reps):
    spec = 1 if E == PATH3 else 2 if E in (CYCLE, CYCLE7) else 3 if E == PATH_EDGE else 0
    make_job(f'link{n}', 2, E, spec, 0)
    link_names.append(f'link{n}')
assert sum(len(jobs[n]['specials']) for n in link_names) == 16
make_job('donor', 2, ((0, 4), (0, 5)), 0, 1)


def st_of(must, forbid):
    return lambda e: 1 if e in must else 0 if forbid(e) else 2


cyc_names = {6: [], 7: []}
for base in (CYCLE, CYCLE7):
    st = st_of(set(base) | {(3, 8), (7, 8)}, lambda e: e[1] < 8)
    for E in ext_enum(st, all_pairs(3)):
        name = f'cyc{len(base)}_{len(cyc_names[len(base)])}'
        make_job(name, 3, E, 0, 0)
        cyc_names[len(base)].append(name)
st = st_of(set(PATH_EDGE) | {(2, 8), (6, 8)}, lambda e: e[1] < 8 or e[0] in (1, 3, 5, 7))
path_E = ext_enum(st, all_pairs(3))
assert len(path_E) == 1
make_job('path3row', 3, path_E[0], 0, 2)
forb_names = [known[2, PATH_EDGE, ((1, 3), (2, 6), (3, 7), (5, 7)), (f,)] for f in ((0, 1), (1, 2), (1, 3))]

# ---------------------------------------------------------------- new certificates
ex = run_path(str(lean / 'scripts/export_lib.py'))
data_dir = lean / 'DegreeTwo/Cover/Data'
check_dir = lean / 'DegreeTwo/Cover/Check'
for d in (data_dir, check_dir):
    d.mkdir(parents=True, exist_ok=True)
    for old in d.glob('*.lean'):
        old.unlink()
new_mods = []
for c in range(0, len(new), 60):
    name = f'New{c // 60}'
    body, ents, proof = '', [], ''
    for idx in range(c, min(c + 60, len(new))):
        (k, E, D, forb), moves = new[idx]
        text, W = ex['cert_text'](idx, k, list(E), [list(d) for d in D], [], moves)
        body += text + '\n'
        ents.append(f'⟨b{idx}, m{idx}, o{idx}, mm{idx}, {W}⟩')
        proof += f'And.intro ok{idx} ('
    (data_dir / f'{name}.lean').write_text(
        'import DegreeTwo.Cert.Defs\n\n/-! Generated by scripts/export_cover.py. -/\n\n' + HEAD +
        f'namespace DegreeTwo.Cover.{name}\nopen DegreeTwo.Cert\n\n' + body +
        f'def certs : List Entry := [{", ".join(ents)}]\n\n'
        f'theorem certs_ok : AllOK certs :=\n  {proof}True.intro{")" * len(ents)}\n\n'
        f'end DegreeTwo.Cover.{name}\n')
    new_mods.append(name)

# ---------------------------------------------------------------- job modules
order = link_names + ['donor'] + cyc_names[6] + cyc_names[7] + ['path3row']
groups, cur, acc = [], [], 0
for name in order:
    w = jobs[name]['nodes']
    if cur and acc + w > 40000:
        groups.append(cur)
        cur, acc = [], 0
    cur.append(name)
    acc += w
groups.append(cur)
check_mods = []
for n, names in enumerate(groups):
    mods = sorted({m for name in names for _, (m, _) in jobs[name]['certs']})
    imports = ''.join(f'import DegreeTwo.Cert.Data.{m}\n' if m.startswith('Pivots')
                      else f'import DegreeTwo.Cover.Data.{m}\n' for m in mods)
    (check_dir / f'C{n}.lean').write_text(
        'import DegreeTwo.Cover.Defs\n' + imports +
        '\n/-! Generated by scripts/export_cover.py: enumeration jobs and their kernel checks. -/\n\n' +
        HEAD + 'namespace DegreeTwo.Cover.Jobs\nopen DegreeTwo.Cert DegreeTwo.Cover\n\n' +
        '\n'.join(job_text(name, jobs[name]) for name in names) + '\nend DegreeTwo.Cover.Jobs\n')
    check_mods.append(f'C{n}')

# ---------------------------------------------------------------- orbit certificate
small = [(), ((0, 4),), ((0, 4), (0, 5)), ((0, 4), (1, 5))]
rep_codes = [code(E) for E in small] + [code(E) for E in reps]
rep_set = set(rep_codes)
valid = [c for c in range(1 << 16) if deg_ok(c)]
# breadth-first search from the representatives: generators are involutions
dist = {c: 0 for c in rep_set}
hint = {}
dq = deque(rep_set)
while dq:
    y = dq.popleft()
    for gi in range(13):
        z = gen(gi, y)
        if z not in dist:
            dist[z] = dist[y] + 1
            hint[z] = gi
            dq.append(z)
assert all(c in dist for c in valid)
FUEL = max(dist[c] for c in valid)
H = sum(hint.get(c, 13) << (4 * c) for c in range(1 << 16))


def walk(c):
    n = 0
    while c not in rep_set:
        c = gen((H >> (4 * c)) & 15, c)
        n += 1
    return n


steps = [walk(c) for c in valid]
assert max(steps) == FUEL
CH = 9
orbit = ('import DegreeTwo.Cover.Defs\n\n/-! Generated by scripts/export_cover.py: every admissible link code\n'
         'reaches a listed representative along generators. -/\n\n' + HEAD +
         'namespace DegreeTwo.Cover\nopen DegreeTwo.Cert\n\n'
         f'/-- Codes of the {len(rep_codes)} representative links. -/\n'
         f'def repCodes : List Nat := {lean_nats(rep_codes)}\n\n'
         '/-- Digit `c` in base 16 is the generator to apply at the code `c`. -/\n'
         f'def hints : Nat := 0x{H:x}\n\n'
         f'def orbitFuel : Nat := {FUEL}\n\n'
         'def orbitP : Nat → Bool := orbitOK repCodes hints orbitFuel\n\n')
for i in range(1 << (16 - CH)):
    orbit += f'theorem orbit_{i} : allBelow orbitP {CH} {i << CH} = true := by decide +kernel\n'


def tree(d, m):
    if d == CH:
        return f'orbit_{m >> CH}'
    return (f'(allBelow_join (rfl : {m} + 2^{d-1} = {m + (1 << (d-1))}) '
            f'{tree(d-1, m)} {tree(d-1, m + (1 << (d-1)))})')


orbit += ('\n/-- **Orbit certificate.** -/\ntheorem orbit_ok : allBelow orbitP 16 0 = true :=\n  ' + tree(16, 0) +
          '\n\nend DegreeTwo.Cover\n')
(lean / 'DegreeTwo/Cover/Orbit.lean').write_text(orbit)

# ---------------------------------------------------------------- tables
def all_jobs(names):
    return ''.join(f'And.intro ⟨Jobs.{n}_ok, rfl⟩ (' for n in names) + 'True.intro' + ')' * len(names)


t = ('import DegreeTwo.Cover.Orbit\n' + ''.join(f'import DegreeTwo.Cover.Check.{m}\n' for m in check_mods) +
     '\n/-! Generated by scripts/export_cover.py: the job lists. -/\n\n' + HEAD +
     'namespace DegreeTwo.Cover\nopen DegreeTwo.Cert\n\n'
     '/-- Codes of the links with at most two conflicts: none, `04`, `04 05`, `04 15`. -/\n'
     f'def smallCodes : List Nat := {lean_nats(rep_codes[:4])}\n\n'
     '/-- The two-row jobs, one for each representative link with three to eight conflicts. -/\n'
     'def linkJobs : List (Nat × Job) := [' +
     ', '.join(f'({code(jobs[n]["E"])}, Jobs.{n})' for n in link_names) + ']\n\n'
     'theorem repCodes_eq : repCodes = smallCodes ++ linkJobs.map Prod.fst := by decide +kernel\n\n'
     'theorem linkJobs_ok : AllLinks linkJobs :=\n  ' +
     ''.join(f'And.intro ⟨Jobs.{n}_ok, by decide +kernel, rfl⟩ (' for n in link_names) + 'True.intro' +
     ')' * len(link_names) + '\n\n'
     '/-- A donor on a two-conflict link: the search over configurations in which row 0 receives a donor. -/\n'
     'theorem donor_ok : Jobs.donor.OK := Jobs.donor_ok\n\n')
for size in (6, 7):
    names = cyc_names[size]
    t += (f'def cycle{size}Jobs : List Job := [' + ', '.join(f'Jobs.{n}' for n in names) + ']\n\n'
          f'theorem cycle{size}_ok : ExtOK (stCycle cycle{size}) 3 0 cycle{size}Jobs :=\n'
          f'  ⟨by decide +kernel, {all_jobs(names)}⟩\n\n')
t += ('def pathJobs : List Job := [Jobs.path3row]\n\n'
      'theorem path_ok : ExtOK stPath 3 2 pathJobs :=\n'
      f'  ⟨by decide +kernel, {all_jobs(["path3row"])}⟩\n\n'
      '/-- The path-and-edge boundary with the outside label on `26` in the row of the label on\n'
      '`13`, `37` or `57` (boundary indices 0, 2, 3; the label on `26` has index 1). -/\n'
      'def pathForb : List Entry := [' +
      ', '.join(f'⟨{m}.b{i}, {m}.m{i}, {m}.o{i}, {m}.mm{i}, {weights[m, i]}⟩' for m, i in forb_names) + ']\n\n'
      'theorem pathForb_ok : AllOK pathForb :=\n  ' +
      ''.join(f'And.intro {m}.ok{i} (' for m, i in forb_names) + 'True.intro)))\n\n'
      'theorem pathForb_B : pathForb.map Entry.B =\n'
      '    [⟨2, pathEdge, pathExt, [(0, 1)]⟩, ⟨2, pathEdge, pathExt, [(1, 2)]⟩, ⟨2, pathEdge, pathExt, [(1, 3)]⟩] := rfl\n\n'
      'end DegreeTwo.Cover\n')
forb_imports = ''.join(f'import DegreeTwo.Cert.Data.{m}\n' for m in sorted({m for m, _ in forb_names}))
(lean / 'DegreeTwo/Cover/Tables.lean').write_text(forb_imports + t)

# ---------------------------------------------------------------- report
used = {c for j in jobs.values() for _, c in j['certs']}
summary = {
    'node_limit': LIMIT,
    'jobs': {n: dict(k=j['k'], E=j['E'], nodes=j['nodes'], d=j['d'], pieces=len(j['pres']),
                     max_piece=max(j['sizes']), certs=len(j['certs']), specials=len(j['specials']))
             for n, j in jobs.items()},
    'listed_certificates_used': len([c for c in used if c[0].startswith('Pivots')]) + 3,
    'new_certificates': len(new),
    'orbit': dict(admissible=len(valid), representatives=len(rep_codes), fuel=FUEL,
                  generator_steps=sum(steps)),
    'modules': dict(data=new_mods, check=check_mods),
}
print('jobs', len(jobs), 'nodes', sum(j['nodes'] for j in jobs.values()),
      'pieces', sum(len(j['pres']) for j in jobs.values()))
print('listed certificates used', summary['listed_certificates_used'], 'new', len(new))
print('orbit', summary['orbit'])
print('modules', new_mods, check_mods)
