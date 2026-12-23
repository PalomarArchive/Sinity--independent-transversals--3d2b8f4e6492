"""Checks four_rows_certificate.json: a proof of P(no conflict) >= 3/32 for four rows under the union condition.

Every term of the certificate is a mean over the 24 orders of the rows:
  squares: E[1(labels have the given conflicts) * phi^T Y phi], phi_f = P(added labels have the conflicts of f), Y >= 0
  union:   c * E[1(four labels have the given conflicts) * (1 - m(N(x) u N(y)))], c >= 0, xy one of the conflicts
  rest:    c * P(five labels have the given conflicts), c >= 0
For every weighted conflict graph on four rows of mass 1 (union condition or not), P - 3/32 is the sum of the
terms.
Under the union condition all terms are >= 0. Part 1 checks the signs exactly. Part 2 evaluates both sides exactly on
random graphs. Both sides are linear functions of the vector of probabilities of the conflict graphs on five labels, so
agreement on graphs whose vectors have the full rank proves the identity; part 2 computes that rank modulo a prime.
Part 3, for the equality case: the certificate has a term for every graph on five labels that does not occur in
disjoint cliques, and phi^T Y phi = 0 for the matrix with one label x forces conflict mass 1/4 in every other row.
Exact arithmetic only (standard library), about two minutes.
Usage: python -I four_rows_check.py CERTIFICATE [GRAPHS] [SEED]
"""
import itertools as I, json, random, sys
from fractions import Fraction as F
cert = json.load(open(sys.argv[1])); count = int(sys.argv[2]) if len(sys.argv) > 2 else 140
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
PR = 2**61-1

def semidefinite(M):
    M = [[F(a) for a in r] for r in M]; n = len(M)
    assert all(M[i][j] == M[j][i] for i in range(n) for j in range(n))
    for c in range(n):
        p = M[c][c]
        if p < 0: return False
        if p == 0:
            if any(M[c][j] for j in range(c, n)): return False
            continue
        for i in range(c+1, n):
            f = M[i][c]/p
            if f: M[i] = [a-f*b for a, b in zip(M[i], M[c])]
    return True
assert all(semidefinite(s['Y']) for s in cert['squares'])
assert all(F(u[3]) > 0 for u in cert['union']) and all(F(r[2]) > 0 for r in cert['rest'])
assert all(list(u[2]) in [list(p) for p in u[1]] for u in cert['union'])
print('1. signs: the matrices are positive semidefinite and all', len(cert['union'])+len(cert['rest']),
      'coefficients positive')

for s in cert['squares']: s['Y'] = [[F(a) for a in r] for r in s['Y']]
def fits(rows, conf, lab, adj):
    return all(adj[lab[i]][lab[j]] == ((i, j) in conf)
               for j in range(len(rows)) for i in range(j) if rows[i] != rows[j])
def both_sides(w, adj, row):
    P = sum(w[a]*w[b]*w[c]*w[d] for a in row[0] for b in row[1] for c in row[2] for d in row[3]
            if not any(adj[x][y] for x, y in I.combinations((a, b, c, d), 2)))
    total = F(0)
    for p in I.permutations(range(4)):
        def places(rows, conf):
            conf = {tuple(e) for e in conf}
            for lab in I.product(*[row[p[r]] for r in rows]):
                if fits(rows, conf, lab, adj):
                    q = F(1)
                    for a in lab: q *= w[a]
                    yield lab, q
        for s in cert['squares']:
            t = len(s['rows'])
            for lab, q in places(s['rows'], s['conflicts']):
                phi = []
                for add, conf in s['flags']:
                    rr = list(s['rows'])+add; cc = {tuple(e) for e in conf}; tot = F(0)
                    for new in I.product(*[row[p[r]] for r in add]):
                        l = lab+new
                        if all(adj[l[i]][l[j]] == ((i, j) in cc)
                               for j in range(t, len(rr)) for i in range(j) if rr[i] != rr[j]):
                            m = F(1)
                            for a in new: m *= w[a]
                            tot += m
                    phi.append(tot)
                total += q*sum(a*sum(y*b for y, b in zip(r, phi) if b) for r, a in zip(s['Y'], phi) if a)
        for rows, conf, (x, y), c in cert['union']:
            for lab, q in places(rows, conf):
                total += F(c)*q*(1-sum(w[z] for z in range(len(w)) if adj[lab[x]][z] or adj[lab[y]][z]))
        for rows, conf, c in cert['rest']:
            for lab, q in places(rows, conf): total += F(c)*q
    return P-F(3, 32), total/24

# the vector of a graph: probabilities of all conflict graphs on five labels, mean over the orders of the rows
def canon(rows, bits):
    n = len(rows); best = None
    for o in I.permutations(range(n)):
        rr = [rows[i] for i in o]
        if rr != sorted(rr): continue
        k = tuple((bits >> (o[i]*n+o[j])) & 1 for j in range(n) for i in range(j))
        if best is None or k < best: best = k
    return tuple(sorted(rows)), best
memo = {}
def vector(w, adj, row):
    v = {}
    for rows in I.combinations_with_replacement(range(4), 5):
        for lab in I.product(*[row[r] for r in rows]):
            bits = sum(1 << (i*5+j) for i in range(5) for j in range(5) if adj[lab[i]][lab[j]])
            key = (rows, bits)
            if key not in memo:                            # the least form over all orders of the rows
                memo[key] = min(canon([p[r] for r in rows], bits) for p in I.permutations(range(4)))
            q = 1
            for a in lab: q = q*(w[a].numerator*pow(w[a].denominator, -1, PR)) % PR
            k = memo[key]; v[k] = (v.get(k, 0)+q) % PR
    return v
def reduce(v, basis):
    v = dict(v)
    while v:
        k = min(v)
        if not v[k]: del v[k]; continue
        if k not in basis:
            inv = pow(v[k], -1, PR); basis[k] = {a: b*inv % PR for a, b in v.items() if b}; return True
        f = v[k]
        for a, b in basis[k].items(): v[a] = (v.get(a, 0)-f*b) % PR
        v = {a: b for a, b in v.items() if b}
    return False
# the space that contains all these vectors: the extension of a graph on four labels by one label has the same total
# probability in every row (all rows have mass 1)
def key5(rows, conf):
    bits = sum(1 << (i*5+j) | 1 << (j*5+i) for i, j in conf)
    k = (rows, bits)
    if k not in memo: memo[k] = min(canon([p[r] for r in rows], bits) for p in I.permutations(range(4)))
    return memo[k]
def pairs(rows): return [(i, j) for j in range(len(rows)) for i in range(j) if rows[i] != rows[j]]
def subsets(s): return I.chain.from_iterable(I.combinations(s, k) for k in range(len(s)+1))
kinds = {key5(rows, c) for rows in I.combinations_with_replacement(range(4), 5) for c in subsets(pairs(rows))}
equations = {}
for rows in I.combinations_with_replacement(range(4), 4):
    for c in subsets(pairs(rows)):
        sums = []
        for r in range(4):
            v = {}
            for nb in subsets([i for i in range(4) if rows[i] != r]):
                k = key5(rows+(r,), c+tuple((i, 4) for i in nb)); v[k] = v.get(k, 0)+1
            sums.append(v)
        for v in sums[1:]:
            reduce({k: x for k in {**v, **sums[0]} if (x := (v.get(k, 0)-sums[0].get(k, 0)) % PR)}, equations)
full = len(kinds)-len(equations)
print('   kinds of graphs on five labels', len(kinds), ' equations', len(equations), ' full rank', full, flush=True)

basis = {}
for g in range(count):
    sizes = [2, 2, 2, 2] if g % 2 else rng.sample([3, 2, 2, 1], 4)   # labels per row
    w = []; row = []
    for k in sizes:
        r = [rng.randint(1, 5) for _ in range(k)]; row.append(range(len(w), len(w)+k)); w += [F(a, sum(r)) for a in r]
    adj = [[False]*len(w) for _ in w]; dens = rng.random()
    for r1, r2 in I.combinations(row, 2):
        for a in r1:
            for b in r2: adj[a][b] = adj[b][a] = rng.random() < dens
    new = reduce(vector(w, adj, row), basis)
    if new:
        l, r = both_sides(w, adj, row); assert l == r, (g, l, r)
    if len(basis) == full: break
    if g % 20 == 19: print('   graphs', g+1, 'rank', len(basis), flush=True)
print('2. identity:', 'proved, both sides agree on graphs of full rank' if len(basis) == full else
      f'NOT proved, rank {len(basis)} of {full} only; use more graphs')

# part 3
def cliques(rows, conf):                                   # occurs in disjoint cliques on four classes?
    return any(all((c[i] == c[j]) == ((i, j) in conf) for i, j in pairs(rows)) for c in I.product(range(4), repeat=5))
missing = {key5(rows, c) for rows in I.combinations_with_replacement(range(4), 5) for c in subsets(pairs(rows))
           if not cliques(rows, c)}
listed = {key5(tuple(r), tuple(tuple(e) for e in c)) for r, c, _ in cert['rest']}
one = next(s for s in cert['squares'] if len(s['rows']) == 1); assert one['rows'] == [0]
place = {}
for i, (add, conf) in enumerate(one['flags']):             # labels 0, 1, 2; the flag as a function of labelled 1, 2
    c = {tuple(e) for e in conf}; place[tuple(add), (0, 1) in c, (0, 2) in c, (1, 2) in c] = i
    if add[0] == add[1]: place[tuple(add), (0, 2) in c, (0, 1) in c, False] = i
def form(r, j, nb):                    # P(z in row r with 0z in conflict or not), written with a second label in row j
    v = {}
    for nb2 in ([False] if j == 0 else [False, True]):
        for e in ([False] if j == r else [False, True]):
            k = place[((r, j), nb, nb2, e) if r <= j else ((j, r), nb2, nb, e)]; v[k] = v.get(k, 0)+1
    return v
def minus(a, b, c=1): return [F(a.get(k, 0))-c*b.get(k, 0) for k in range(len(one['flags']))]
def rank(rows):                                            # over the rationals
    rows = [r[:] for r in rows]; n = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(n, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[n], rows[p] = rows[p], rows[n]
        for i in range(n+1, len(rows)):
            f = rows[i][c]/rows[n][c]
            if f: rows[i] = [a-f*b for a, b in zip(rows[i], rows[n])]
        n += 1
    return n
relations = [minus(form(r, j, nb), form(r, 0, nb)) for r in range(4) for nb in ([False] if r == 0 else [False, True])
             for j in range(1, 4)]
zero = one['Y']+relations                                  # forms that vanish at phi(x) when P = 3/32
wanted = [minus(form(r, r, True), form(0, 0, False), F(1, 4)) for r in (1, 2, 3)]
forced = rank(zero) == rank(zero+wanted)
print('3. equality: all', len(missing), 'graphs that do not occur in disjoint cliques have a term:', missing == listed,
      '; conflict masses 1/4 forced:', forced, f'(rank {rank(one["Y"])} of Y, {rank(zero)} with the relations)')
