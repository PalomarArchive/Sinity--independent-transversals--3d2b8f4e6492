"""Six-cycle prices and exact two-by-two polarization. See the accompanying proof."""

from itertools import combinations_with_replacement as cr, accumulate
from fractions import Fraction as F

D = 696192
I = range(1, 6)


def edge(a, b):
    return int((a - b) % 6 in (1, 5))


def key(j, a, b):
    return min((j, *sorted((a, b))), (6 - j, *sorted((6 - a, 6 - b))))


keys = sorted({key(j, a, b) for j in I for a, b in cr(I, 2)})
table = dict(
    zip(
        keys,
        [
            0,
            0,
            87024,
            87024,
            0,
            21082,
            167672,
            179064,
            62755,
            0,
            233020,
            169511,
            -5380,
            180903,
            0,
            0,
            -10541,
            13878,
            82531,
            17414,
            0,
            61174,
            71715,
            2690,
            0,
            128857,
            42356,
            -143430,
            86501,
            -174048,
            -174048,
            79522,
            0,
            72720,
            9074,
            -122348,
            0,
            90382,
            0,
        ],
        strict=True,
    )
)


def price(j, a, b):
    return table[key(j, a, b)]


for j, a, b in cr(I, 3):
    total = price(j, a, b) + price(a, j, b) + price(b, j, a)
    allowed = 0
    if j < a < b:
        u, v = sorted(set(I) - {j, a, b})
        allowed = (4 - edge(u, v)) * D // 8
    if total != allowed:
        raise ValueError("star conservation")


def chords():
    pts = [tuple(seq.count(i) for i in range(7)) for seq in cr(I, 4)]
    for a, b in cr(pts, 2):
        diff = list(accumulate(x - y for x, y in zip(a, b)))
        if max(diff) - min(diff) <= 1:
            yield a, b
    pure = [tuple(4 * int(i == j) for j in range(7)) for i in range(7)]
    for i in range(1, 7):
        yield pure[6], pure[i]


def endpoints(i, j):
    d = (j - i) % 6
    for a, b in chords():
        x = tuple(a[(k - i) % 6] + b[(k - i) % 6] for k in range(6)) + (a[6] + b[6],)
        z = sum(price(d, k, l) * a[k] * b[l] for k in I for l in I)
        yield x, 2 * a[d] * b[d] + a[d] * b[6] + a[6] * b[d], z


def kernel(i, j):
    # D times the bilinear part, on the six choices per endpoint including slack.
    rest = sorted(set(range(6)) - {i, j})
    q = edge(i, j)
    wedge = {i: 0, j: 0, 6: F(1, 2)}
    lam = {}
    for k in rest:
        tri = (i, j, k)
        out = sorted(set(range(6)) - set(tri))
        h = sum(edge(a, b) for a, b in cr(out, 2))
        wedge[k] = 1 - F(h, 4)
        for a in tri:
            deg = sum(edge(a, b) for b in tri)
            lam[a, k] = F(2, 3) if h == 0 else F(1, 2) if h == 1 else F(deg, 4)
        cap = F(5, 6) * min(1 - F(edge(a, b), 4) for a, b in cr(out, 2))
        if (
            sum(lam[a, k] for a in tri) != 2 * wedge[k]
            or max(lam[a, k] for a in tri) > cap
        ):
            raise ValueError("triangle allocation")

    def entry(k, l):
        m = 0
        if k in rest and l in rest:
            if k == l:
                m = lam[i, k] + lam[j, k]
            else:
                a, b = sorted(set(rest) - {k, l})
                m = 1 - F(edge(a, b), 4)
        elif k == 6 and l in rest:
            m = lam[i, l] / 2
        elif l == 6 and k in rest:
            m = lam[j, k] / 2
        z = D * (
            wedge[k]
            + wedge[l]
            - m
            - F(1 - q, 2)
            - F(q, 4) * ((k in (j, 6)) + (l in (i, 6)))
        )
        if z.denominator != 1:
            raise ValueError("scale")
        return int(z)

    return [[entry(k, l) for l in range(7)] for k in range(7)]


def test(j):
    K = kernel(0, j)
    left = list(endpoints(0, j))
    right = list(endpoints(j, 0))
    if len(left) != 501 or len(right) != 501:
        raise ValueError("chord count")
    least = None
    for x, r2, p in left:
        w = [sum(a * b for a, b in zip(x, col)) for col in zip(*K)]
        for y, s2, q in right:
            score = (
                8 * sum(a * b for a, b in zip(w, y))
                + (D // 2) * (r2 * y[0] + s2 * x[j])
                - 32 * (p + q)
            )
            if least is None or score < least:
                least = score
    bound = F(least, 512 * D)
    if bound < (F(-501, 7252) if j == 2 else 0):
        raise ValueError((j, bound))
    print("distance", j, "minimum", bound)
