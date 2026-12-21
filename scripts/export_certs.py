"""Export the deletion certificates of pivots/, nine/ and nine/more/ as Lean literals.

Usage: python3 -I -B export_certs.py GRAPH_DIR OUT_DIR
Every certificate is re-verified here in plain form (weighted moves, no
symmetry averaging) before it is written.  Lean then checks it again in the
kernel; this script is not trusted.

In this repository GRAPH_DIR is computations/degree-two and OUT_DIR is
DegreeTwo/Cert/Data (export_certs) or DegreeTwo/Cert/OneRowTable.lean
(export_onerow). The output uses plain imports; run scripts/to_module.py on
the generated files to obtain the Lean modules checked in here.
"""
import io, json, sys
from contextlib import redirect_stdout
from itertools import product, combinations
from pathlib import Path
from runpy import run_path

graph, out = Path(sys.argv[1]), Path(sys.argv[2])
certs = []  # (family, name, k, E, D, forb, moves[(w, [(i,j)])])


def pairs_of(mask_edges):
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


# ---- pivots -----------------------------------------------------------------
piv = run_path(str(graph / 'pivots/check.py'))
g = piv['main'].__globals__
orig_check, orig_find = g['check'], g['find_mixture']
last = {}


def find2(boundary, demands, target):
    m = orig_find(boundary, demands, target)
    last['m'] = m
    return m


def check2(k, edges, boundary, forbidden=0, mixture=None):
    last.pop('m', None)
    r = orig_check(k, edges, boundary, forbidden, mixture)
    used = mixture if mixture is not None else last['m']
    forb = []
    if forbidden:
        idx = tuple(i for i in range(forbidden.bit_length()) if forbidden >> i & 1)
        assert len(idx) == 2
        forb = [idx]
    certs.append(('Pivots', None, k, sorted(tuple(sorted(e)) for e in edges),
                  [list(d) for d in boundary], forb,
                  merge([(1, pairs_of(M)) for M in used])))
    return r


g['check'], g['find_mixture'] = check2, find2
with redirect_stdout(io.StringIO()):
    piv['main']()

# ---- nine ---------------------------------------------------------------------
spec = run_path(str(graph / 'nine/cases.py'))
data = json.loads((graph / 'nine/moves.json').read_text())
for kind in spec['KINDS']:
    for case, left in spec['cases'](kind):
        if left:
            continue
        k, E, D, X = case
        line = data[spec['key'](kind, case)]
        base = []
        for entry in line.split():
            w, digits = entry.split(':')
            base.append((int(w), [tuple(sorted((int(digits[p], 16), int(digits[p+1], 16))))
                                  for p in range(0, len(digits), 2)]))
        swaps = spec['singletons'](D, X)
        moves = []
        for choice in product((0, 1), repeat=len(swaps)):
            perm = {}
            for c, (i, j) in zip(choice, swaps):
                if c:
                    perm[i], perm[j] = j, i
            for w, M in base:
                moves.append((w, [tuple(sorted((perm.get(a, a), perm.get(b, b)))) for a, b in M]))
        certs.append(('Nine', None, k, sorted(tuple(sorted(e)) for e in E),
                      [list(d) for d in D], [tuple(x) for x in X], merge(moves)))

# ---- nine/more ------------------------------------------------------------------
more = run_path(str(graph / 'nine/more/check.py'))
data = json.loads((graph / 'nine/more/moves.json').read_text())
for name, k, E, D in more['instances']():
    moves = []
    for entry in data[name].split():
        w, digits = entry.split(':')
        moves.append((int(w), [tuple(sorted((int(digits[p], 16), int(digits[p+1], 16))))
                               for p in range(0, len(digits), 2)]))
    certs.append(('More', None, k, sorted(tuple(sorted(e)) for e in E),
                  [list(d) for d in D], [], merge(moves)))


# ---- verify plainly and emit -----------------------------------------------------
def derived(k, E, D, forb, moves):
    Eset = set(E)
    opts = []
    # Same order as DegreeTwo.Cert.completions: last row varies slowest.
    comps = [[]]
    for r in range(k):
        comps = [[4*r + a] + t for t in comps for a in range(4)]
    for t in comps:
        if any(a in t and b in t for a, b in Eset):
            continue
        opts.append(sum(1 << i for i, d in enumerate(D) if any(a in t for a in d)))
    mm = [(w, [(1 << i) | (1 << j) for i, j in M]) for w, M in moves]
    W = sum(w for w, _ in moves)
    return opts, mm, W


def verify(k, E, D, forb, moves, opts, mm, W):
    b = len(D)
    assert W > 0
    for d in D:
        assert len(set(d)) == len(d) and all(0 <= a < 4*k for a in d)
    for w, M in moves:
        assert all(i < j < b for i, j in M)
        for i in range(b):
            assert sum(i in e for e in M) <= len(D[i])
    fm = [(1 << i) | (1 << j) for i, j in forb]
    for S in range(1 << b):
        if any(S & f == f for f in fm):
            continue
        c = sum(o & S == 0 for o in opts)
        s = sum(w for w, M in mm if all(e & S != e for e in M))
        assert 2**k * s <= c * W, (k, E, D, forb, S)


def lean_list(xs, f=str):
    return '[' + ', '.join(f(x) for x in xs) + ']'


def lean_pair(p):
    return f'({p[0]}, {p[1]})'


THRESH = int(sys.argv[4]) if len(sys.argv) > 4 else 100000


def tree(idx, d, m, d0):
    if d == d0:
        return f's{idx}_{m >> d0}'
    return (f'(allBelow_join (rfl : {m} + 2^{d-1} = {m + (1 << (d-1))}) '
            f'{tree(idx, d-1, m, d0)} {tree(idx, d-1, m + (1 << (d-1)), d0)})')


stats = {}
files = {}
for fam, _, k, E, D, forb, moves in certs:
    opts, mm, W = derived(k, E, D, forb, moves)
    verify(k, E, D, forb, moves, opts, mm, W)
    n = stats.setdefault(fam, [0, 0, 0])
    idx = n[0]
    b = len(D)
    work = (1 << b) * (len(opts) + sum(len(M) for _, M in moves) + 1)
    n[0] += 1
    n[1] += work
    n[2] = max(n[2], b)
    s = 0
    while s < b and (work >> s) > THRESH:
        s += 1
    B = (f'⟨{k}, {lean_list(E, lean_pair)}, {lean_list(D, lambda d: lean_list(d))}, '
         f'{lean_list(forb, lean_pair)}⟩')
    mv = lean_list(moves, lambda m: f'({m[0]}, {lean_list(m[1], lean_pair)})')
    mml = lean_list(mm, lambda m: f'({m[0]}, {lean_list(m[1])})')
    text = (f'def b{idx} : Boundary := {B}\n'
            f'def m{idx} : List WMove := {mv}\n'
            f'def o{idx} : List Nat := {lean_list(opts)}\n'
            f'def mm{idx} : List (Nat × List Nat) := {mml}\n'
            f'def P{idx} : Nat → Bool := okAt {k} {W} {lean_list(forb, lean_pair)} o{idx} mm{idx}\n'
            f'theorem pre{idx} : pre b{idx} m{idx} o{idx} mm{idx} {W} = true := by decide +kernel\n')
    for j in range(1 << s):
        text += (f'theorem s{idx}_{j} : allBelow P{idx} {b-s} {j << (b-s)} = true := by decide +kernel\n')
    text += (f'theorem ok{idx} : check b{idx} m{idx} o{idx} mm{idx} {W} = true :=\n'
             f'  check_intro pre{idx} {tree(idx, b, 0, b-s)}\n')
    files.setdefault(fam, []).append((work, text, idx, W))

CHUNKWORK = int(sys.argv[3]) if len(sys.argv) > 3 else 1000000
index = []
for old in out.glob('*.lean'):
    old.unlink()
for fam, items in files.items():
    chunks, cur, acc = [], [], 0
    for item in items:
        work = item[0]
        if cur and (acc + work > CHUNKWORK or len(cur) >= 60):
            chunks.append(cur)
            cur, acc = [], 0
        cur.append(item)
        acc += work
    chunks.append(cur)
    start = 0
    for c, cur in enumerate(chunks):
        name = f'{fam}{c}'
        entries = ', '.join(f'⟨b{i}, m{i}, o{i}, mm{i}, {W}⟩' for _, _, i, W in cur)
        proof = ''.join(f'And.intro ok{i} (' for _, _, i, _ in cur) + 'True.intro' + ')' * len(cur)
        body = ('import DegreeTwo.Cert.Defs\n\n/-! Generated by scripts/export_certs.py. -/\n\n'
                'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
                f'namespace DegreeTwo.Cert.{name}\n\n' + '\n'.join(t for _, t, _, _ in cur) +
                f'\ndef certs : List Entry := [{entries}]\n\n'
                f'theorem certs_ok : AllOK certs :=\n  {proof}\n'
                f'\nend DegreeTwo.Cert.{name}\n')
        (out / f'{name}.lean').write_text(body)
        index.append((name, start, start + len(cur)))
        start += len(cur)
def nest(parts):
    return ' ++ ('.join(parts) + ')' * (len(parts) - 1)


fams = {}
for name, lo, hi in index:
    fams.setdefault(name.rstrip('0123456789'), []).append(name)
allf = ('import DegreeTwo.Cert.Sound\n' + ''.join(f'import DegreeTwo.Cert.Data.{n}\n' for n, _, _ in index) +
        '\n/-! Generated by scripts/export_certs.py: the certificate lists and their meaning. -/\n\n'
        'noncomputable section\nopen Classical\nnamespace DegreeTwo.Cert\nopen DegreeTwo.Delete\n\n')
for fam, names in fams.items():
    low = fam.lower()
    allf += (f'/-- The {stats[fam][0]} certificates exported from the `{low}` checker. -/\n'
             f'def {low} : List Entry := ' + nest([f'{n}.certs' for n in names]) + '\n\n'
             f'theorem {low}_ok : AllOK {low} :=\n  ' +
             ''.join(f'AllOK.append {n}.certs_ok (' for n in names[:-1]) + f'{names[-1]}.certs_ok' +
             ')' * (len(names) - 1) + '\n\n')
allf += ('def listed : List Entry := ' + nest([f.lower() for f in fams]) + '\n\n'
         'theorem listed_ok : AllOK listed :=\n  ' +
         ''.join(f'AllOK.append {f.lower()}_ok (' for f in list(fams)[:-1]) + f'{list(fams)[-1].lower()}_ok' +
         ')' * (len(fams) - 1) + '\n\n'
         'theorem listed_length : listed.length = ' + str(sum(v[0] for v in stats.values())) +
         ' := by\n  decide +kernel\n\n'
         '/-- **Every listed deletion certificate is a valid reduction.** If the rows `D` of `G`\n'
         'realize the boundary of a listed entry and the bound holds on the remaining rows,\n'
         'then the bound holds for `G`. -/\n'
         'theorem listed_reduction {R : Type} [Fintype R] {G : Graph R} {D : Finset R} {rows : ℕ → R}\n'
         '    {f : ℕ → Option (Vertex ↥(Dᶜ))} {c : Entry} (hc : c ∈ listed)\n'
         '    (h : Realizes G D c.B rows f) (hs : ∀ G\' : Graph ↥(Dᶜ), Bound G\') : Bound G :=\n'
         '  bound_of_cert h (listed_ok.mem hc) hs\n\nend DegreeTwo.Cert\n')
(out.parent / 'All.lean').write_text(allf)
(out / 'index.json').write_text(json.dumps({'files': index, 'stats': stats}, indent=1))
for fam, (count, work, bmax) in stats.items():
    print(fam, 'certificates', count, 'leaf work', work, 'max indices', bmax)
print(len(index), 'files')
