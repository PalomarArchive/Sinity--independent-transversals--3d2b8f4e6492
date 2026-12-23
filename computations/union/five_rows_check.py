"""Checks five_rows_certificate.json: P(no conflict) >= 24/625 = 5!/5^5 for five rows under the union condition.

For every weighted conflict graph on five rows of mass 1, P - 24/625 is the mean over the 120 orders of the rows of
  squares:   E[1(two root labels have given conflicts) * (K phi)^T Z (K phi)], phi_f = P(two further labels have the
             conflicts of f with the root and each other), K an integer matrix, Z positive definite
  slack:     c * E[1(five labels have given conflicts) * (1 - m(N(x) u N(y)))], c > 0, xy one of the conflicts
  densities: c * P(six labels have given conflicts), c > 0
Part 1 checks the signs exactly: Z = R R^T / 2^80 + E with E diagonally dominant.
Part 2 evaluates both sides from these definitions on random weighted graphs, exactly modulo the prime 2^31 - 1.
Part 2 is a test, not a proof of the identity; for the proof see symbolic5.py.
Needs numpy. Usage: python3 five_rows_check.py CERTIFICATE [GRAPHS] [SEED]
"""
import itertools as I, json, random, sys
from fractions import Fraction as F
import numpy as np
cert = json.load(open(sys.argv[1])); graphs = int(sys.argv[2]) if len(sys.argv) > 2 else 3
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1); p = 2**31-1; n = 5; scale = cert['scale']
mod = lambda x: x.numerator*pow(x.denominator, -1, p) % p
for s in cert['squares']:
    m = len(s['Z']); Z = [[F(s['Z'][max(i, j)][min(i, j)]) for j in range(m)] for i in range(m)]
    R = np.array([r+[0]*(m-len(r)) for r in s['R']], dtype=object); RR = R.dot(R.T)
    for i in range(m):
        E = [Z[i][j]/scale-F(int(RR[i][j]), 2**80) for j in range(m)]
        assert E[i] > sum(abs(E[j]) for j in range(m) if j != i)
    s['mod'] = np.array([[mod(a/scale) for a in r] for r in Z], dtype=np.int64)
    s['K'] = np.array(s['K'], dtype=np.int64) % p
assert all(F(t[3]) > 0 and t[2] in t[1] for t in cert['slack']) and all(F(t[2]) > 0 for t in cert['densities'])
print('1. signs: three matrices positive definite (sizes', [len(s['Z']) for s in cert['squares']], ') and all',
      len(cert['slack'])+len(cert['densities']), 'coefficients positive', flush=True)
def dot(A, x):
    return np.array([int((r*x % p).sum() % p) for r in A], dtype=np.int64)
def pairs(rows): return [(i, j) for j in range(len(rows)) for i in range(j) if rows[i] != rows[j]]
def code(rows, conf):
    conf = {tuple(c) for c in conf}; return sum(1 << b for b, e in enumerate(pairs(rows)) if e in conf)
for name, at in (('slack', 3), ('densities', 2)):
    group = {}
    for t in cert[name]: group.setdefault(tuple(t[0]), []).append((code(t[0], t[1]), t[2] if at == 3 else None, mod(F(t[at]))))
    cert[name] = group
def tuples(rows, order, row, w, adj):
    """all choices of labels: labels, probabilities, codes of their conflicts"""
    L = np.array(list(I.product(*[row[order[r]] for r in rows]))); q = np.ones(len(L), dtype=np.int64)
    for c in L.T: q = q*w[c] % p
    return L, q, sum((adj[L[:, i], L[:, j]] << b for b, (i, j) in enumerate(pairs(rows))), np.zeros(len(L), dtype=np.int64))
for g in range(graphs):
    row = []; w = []
    for k in rng.sample([1, 2, 2, 2, 3], n):
        r = [rng.randint(1, 9) for _ in range(k)]; row.append(list(range(len(w), len(w)+k))); w += [F(a, sum(r)) for a in r]
    v = len(w); w = np.array([mod(a) for a in w], dtype=np.int64); adj = np.zeros((v, v), dtype=np.int64); dens = rng.random()
    for a, b in I.combinations(row, 2):
        for x in a:
            for y in b: adj[x, y] = adj[y, x] = rng.random() < dens
    L, q, c = tuples(range(n), range(n), row, w, adj); left = (int(q[c == 0].sum())-mod(F(24, 625))) % p; right = 0
    slack = np.array([[(1-int(w[(adj[x] | adj[y]) > 0].sum())) % p for y in range(v)] for x in range(v)], dtype=np.int64)
    for order in I.permutations(range(n)):
        for rows, terms in cert['densities'].items():
            _, q, c = tuples(rows, order, row, w, adj)
            for code_, _, a in terms: right += a*(int(q[c == code_].sum()) % p)
        for rows, terms in cert['slack'].items():
            L, q, c = tuples(rows, order, row, w, adj)
            for code_, (x, y), a in terms:
                o = c == code_
                if o.any(): right += a*(int((q[o]*slack[L[o, x], L[o, y]] % p).sum()) % p)
        for s in cert['squares']:
            for lab in I.product(*[row[order[r]] for r in s['rows']]):
                if any(adj[lab[i], lab[j]] != ([i, j] in s['conflicts']) for i, j in pairs(s['rows'])): continue
                phi = []; memo = {}
                for add, conf in s['flags']:
                    key = tuple(add)
                    if key not in memo:
                        rr = tuple(s['rows'])+key; q = {}
                        for new in I.product(*[row[order[r]] for r in key]):
                            l = lab+new; k = tuple((i, j) for i, j in pairs(rr) if j > 1 and adj[l[i], l[j]])
                            q[k] = (q.get(k, 0)+int(w[new[0]])*int(w[new[1]])) % p
                        memo[key] = q
                    phi.append(memo[key].get(tuple(sorted(map(tuple, conf), key=lambda e: (e[1], e[0]))), 0))
                u = dot(s['K'], np.array(phi, dtype=np.int64)); val = int((u*dot(s['mod'], u) % p).sum() % p)
                right += val*int(w[lab[0]])*int(w[lab[1]])
        right %= p
    right = right*pow(120, -1, p) % p
    print('2. graph', g+1, 'labels per row', [len(r) for r in row], 'both sides', left, right, 'equal' if left == right else 'DIFFERENT', flush=True)
