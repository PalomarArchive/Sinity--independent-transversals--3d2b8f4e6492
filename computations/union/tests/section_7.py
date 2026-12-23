"""Tests of Section 7, in floating point.
1. Theorem 7.1, Step 2: Psi_n(nu) >= exp(int_0^n log u) for random decreasing step functions u.
2. Theorem 7.1: random graphs with weights q of total n and q(N[x]) <= 1; the least value over all w of
   log i_n(w) - sum_x q(x) log(w(x)/q(x)) must be >= 0.
3. Inequality (7.1): the least eigenvalue of 1 - m + T and of 1 - m - T for two rows must be >= 0.
4. Theorem 7.2: the density of the proof for epsilon = 1e-7: the least z, the error of the marginals and the largest E rho^2 (< 2).
Usage: python3 section_7.py   (NumPy and SciPy, about a minute)
"""
import numpy as np, itertools as I, math
from scipy.optimize import linprog, minimize
rng = np.random.default_rng(1)

worst = 9
for _ in range(8000):
    n = int(rng.integers(1, 6)); c = np.append(np.sort(rng.random(int(rng.integers(1, 5)))*n), n)
    u = np.sort(np.exp(rng.normal(size=len(c))*rng.choice([.1, .5, 1, 3])))[::-1]
    nu = u-np.append(u[1:], 0); s = 0
    for t in I.combinations_with_replacement(range(len(c)), n):
        p = 1.
        for i, k in enumerate(t): p *= max(c[k]-i, 0)*nu[k]
        s += p/math.prod(math.factorial(m) for m in np.bincount(t))
    worst = min(worst, s/math.exp(np.diff(np.append(0, c))@np.log(u)))
print('1. least ratio', worst)
assert worst > 1-1e-9

def point(rows, V, Aeq, beq, k=3):
    out = []
    for _ in range(k):
        r = linprog(rng.normal(size=V), A_ub=rows, b_ub=np.ones(len(rows)), A_eq=Aeq, b_eq=beq, method='highs')
        if r.status: return None
        out.append(r.x)
    q = rng.dirichlet(np.ones(k))@np.array(out); q[q < 1e-9] = 0; return q
worst, count = 9, 0
for _ in range(1500):
    n = int(rng.integers(2, 5)); V = int(rng.integers(n+1, 10)); d = rng.random()*.7
    A = np.triu(rng.random((V, V)) < d, 1); A = A | A.T | np.eye(V, dtype=bool)
    q = point(A.astype(float), V, np.ones((1, V)), [n])
    if q is None: continue
    s = np.flatnonzero(q); S = [t for t in I.combinations(s, n) if not any(A[a, b] for a, b in I.combinations(t, 2))]
    M = np.zeros((len(S), V)); M[np.arange(len(S))[:, None], np.array(S)] = 1; M = M[:, s]; lq = M@np.log(q[s])
    def f(l):
        e = M@l+lq; m = e.max(); p = np.exp(e-m); Z = p.sum(); return m+np.log(Z)-q[s]@l, M.T@(p/Z)-q[s]
    worst = min(worst, minimize(f, np.zeros(len(s)), jac=True, method='BFGS').fun); count += 1
print('2. graphs', count, 'least log i_n(w) - sum q log(w/q):', worst)
assert worst > -1e-7

worst, count = 9, 0
for _ in range(3000):
    k = 4; C = rng.random((k, k)) < rng.random(); A = np.block([[np.zeros((k, k)), C], [C.T, np.zeros((k, k))]])
    rows = np.array([np.maximum(A[x], A[y]) for x in range(k) for y in range(k, 2*k) if A[x, y]] or [np.zeros(2*k)])
    q = point(rows, 2*k, np.kron(np.eye(2), np.ones(k)), [1, 1])
    if q is None: continue
    s = np.flatnonzero(q); w = np.sqrt(q[s]); B = A[np.ix_(s, s)]
    D, T = np.diag(1-B@q[s]), w[:, None]*B*w
    worst = min(worst, np.linalg.eigvalsh(D+T)[0], np.linalg.eigvalsh(D-T)[0]); count += 1
print('3. graphs', count, 'least eigenvalue of 1-m+T and 1-m-T:', worst)
assert worst > -1e-7

least, err, big = 9, 0, 0
for _ in range(2000):
    k = 5; C = rng.random((k, k)) < rng.random(); A = np.block([[np.zeros((k, k)), C], [C.T, np.zeros((k, k))]])
    rows = np.array([np.maximum(A[x], A[y]) for x in range(k) for y in range(k, 2*k) if A[x, y]] or [np.zeros(2*k)])
    q = point(rows, 2*k, np.kron(np.eye(2), np.ones(k)), [1, 1])
    if q is None: continue
    s = np.flatnonzero(q); w = q[s]; one = s < k; B = (1-1e-7)*A[np.ix_(s, s)]
    z = np.linalg.solve(np.diag(1-B@w)-B*w, np.ones(len(s))); a, b = w[one], w[~one]
    rho = (z[one][:, None]+z[~one])/(1+z[one]@a)*(1-B[np.ix_(one, ~one)])
    least = min(least, z.min()); err = max(err, abs(rho@b-1).max(), abs(a@rho-1).max()); big = max(big, a@rho**2@b)
print('4. least z', least, 'marginal error', err, 'largest E rho^2', big)
assert least > -1e-6 and err < 1e-6 and big < 2+1e-6; print('no violation')
