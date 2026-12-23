"""Shared by the exporters: the Lean text of one deletion certificate.

`cert_text` recomputes the literals `opts`, `mm`, `W` expected by
`DegreeTwo.Cert.check` and re-verifies the certificate in plain form.
"""
THRESH = 100000


def lean_list(xs, f=str):
    return '[' + ', '.join(f(x) for x in xs) + ']'


def lean_pair(p):
    return f'({p[0]}, {p[1]})'


def derived(k, E, D, forb, moves):
    Eset = set(E)
    opts = []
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


def tree(idx, d, m, d0):
    if d == d0:
        return f's{idx}_{m >> d0}'
    return (f'(allBelow_join (rfl : {m} + 2^{d-1} = {m + (1 << (d-1))}) '
            f'{tree(idx, d-1, m, d0)} {tree(idx, d-1, m + (1 << (d-1)), d0)})')


def cert_text(idx, k, E, D, forb, moves):
    opts, mm, W = derived(k, E, D, forb, moves)
    verify(k, E, D, forb, moves, opts, mm, W)
    b = len(D)
    work = (1 << b) * (len(opts) + sum(len(M) for _, M in moves) + 1)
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
    return text, W
