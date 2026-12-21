"""Integer verification for the restrictions in README.md."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json


def slots(q, start):
    return [start + i for i in ((1, 2, 3, 3) if q == 2 else (3, 3))]


def donors(q, start):
    return [(start + i, start + j)
            for i, j in list(combinations(range(3), 2))[:q]]


def canonical(a, b, E, P):
    # Exchange peripherals in either row, and exchange equally typed rows.
    order = ((0, 1, 2, 3), (0, 2, 1, 3))
    images = []
    for l, r, reverse in product(order, order, range(1 + (a == b))):
        f = tuple(i + 4 * reverse for i in l) + tuple(i + 4 * (1 - reverse) for i in r)

        def image(es):
            return tuple(sorted(tuple(sorted((f[i], f[j]))) for i, j in es))

        images.append((image(E), image(P)))
    return min(images)


def exclude(a, b, E, P):
    # P records common outside labels and their two endpoints.
    if a == b == 3:
        return True
    if E:
        if a == 3 or len(E) == 2:
            return True
        (i, j), = E
        if i != 3 and j != 7:
            return True
        return bool(P) and not (E == P == ((3, 7),))
    if len(P) >= 3 or P.count((3, 7)) == 2:
        return True
    if len(P) != 2:
        return False
    if a == 3:
        return P == ((3, 5), (3, 6))
    both_peripheral = all(i != 3 and j != 7 for i, j in P)
    crossed = any(i == 3 and j != 7 for i, j in P) and any(i != 3 and j == 7 for i, j in P)
    return both_peripheral or crossed


def describe(a, b, E, P):
    def name(edges):
        return '.'.join(str(i) + str(j) for i, j in edges) or '-'
    return str(a) + str(b) + '/' + name(E) + '/' + name(P)


def pairs():
    for a, b in ((3, 3), (3, 2), (2, 2)):
        cap = Counter(slots(a, 0) + slots(b, 4))
        links = sorted(product(set(slots(a, 0)), set(slots(b, 4))))
        seen = set()
        for size in range(3):
            for E in combinations(links, size):
                if len(set().union(*E)) != 2 * size:
                    continue
                for n in range(len(slots(a, 0)) - size + 1):
                    for P in combinations_with_replacement(links, n):
                        used = Counter(i for p in E + P for i in p)
                        if not used <= cap or not exclude(a, b, E, P):
                            continue
                        e, p = canonical(a, b, E, P)
                        if (e, p) in seen:
                            continue
                        seen.add((e, p))
                        unused = cap - Counter(i for pair in e + p for i in pair)
                        D = donors(a, 0) + donors(b, 4) + list(p)
                        D.extend((i,) for i in sorted(unused.elements()))
                        yield describe(a, b, e, p), 2, e, D


def instances():
    yield from pairs()
    D = []
    for base in (0, 4, 8):
        D.extend(donors(2, base))
        D.extend([(base + 1,), (base + 2,)])
    yield 'triangle', 3, ((3, 7), (3, 11), (7, 11)), D


def check(k, E, D, line):
    assert all(len(v) in (1, 2) and len(v) == len(set(v)) for v in D)
    assert all(0 <= i < j < 4*k and i//4 != j//4 for i, j in E)
    assert Counter(i for e in (*E, *D) for i in e) == Counter({i: 2 for i in range(4*k)})
    moves = []
    for item in line.split():
        weight, text = item.split(':')
        weight = int(weight)
        assert weight > 0 and len(text) % 2 == 0
        edges = set()
        for p in range(0, len(text), 2):
            i, j = int(text[p], 16), int(text[p+1], 16)
            assert 0 <= i < j < len(D)
            edges.add((1 << i) | (1 << j))
        for i, v in enumerate(D):
            assert sum(e >> i & 1 for e in edges) <= len(v)
        moves.append((weight, edges))
    total = sum(w for w, edges in moves)
    assert total > 0
    options = []
    for t in product(*(range(4*i, 4*i+4) for i in range(k))):
        if not any(i in t and j in t for i, j in E):
            options.append(sum(1 << i for i, v in enumerate(D) if any(j in t for j in v)))
    tests = 0
    for S in range(1 << len(D)):
        c = sum((z & S) == 0 for z in options)
        if c < 2**k:
            surviving = sum(w for w, edges in moves if all(S & e != e for e in edges))
            assert 2**k * surviving <= c * total
            tests += 1
    return tests


def check_three_donor_law():
    def entries(a, s):
        f = (3-a)*(2-a)//2 + s
        u, v = [(3, 0), (s, 2), (0, 2*s), (0, 0)][a]
        return f, u, v

    for a, b, s, t, e in product(range(4), range(4), range(2), range(2), range(2)):
        f, u, v = entries(a, s)
        g, w, z = entries(b, t)
        twice_j = int(max(a, b) <= 2) * (2 - int(a == b == 2))
        twice = 2*(u+v)*(w+z) - v*z - e*s*t*a*b*twice_j
        assert 2*twice <= 9*(f*g - e*s*t)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    check_three_donor_law()
    data = json.loads(Path(__file__).with_name('moves.json').read_text())
    terms = Counter()
    tests = Counter()
    for name, k, E, D in instances():
        tag = name.split('/')[0]
        terms[tag] += 1
        tests[tag] += check(k, E, D, data.pop(name))
    assert not data
    for tag, n in terms.items():
        print(tag, n, 'certificates,', tests[tag], 'subset checks')
    print('PASS', sum(terms.values()), 'certificates,', sum(tests.values()), 'subset checks')


if __name__ == '__main__':
    main()

