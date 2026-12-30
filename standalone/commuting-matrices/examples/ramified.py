"""Column checks for the ramified first jet in jets.tex.

Use x=a^2,y=b^2,z=c^2,u=abc and d=pi*u+eps.  The coefficient
ring has pi^2=2, 2*pi=0, eps^2=0.  Entries below are (row,column).
"""

from functools import lru_cache
from itertools import product
from jets import add, multiply, derivative, bracket, pair, hilbert, unpack


def exponent(word):
    return tuple(2 * word.count(i) for i in "xyz")


def plus(a, b):
    return tuple(i+j for i, j in zip(a, b))


def minus(a, b):
    return tuple(i-j for i, j in zip(a, b))


def terms(word, sign=1):
    # Two summands of sign * d * word, in the order (coefficient,
    # exponent of pi, exponent of eps, monomial in a,b,c).
    m = exponent(word)
    return [(sign, 1, 0, plus(m, (1, 1, 1))), (sign, 0, 1, m)]


RULES = [
    (exponent("xx"), []),
    (exponent("xyy"), terms("x")),
    (exponent("xyz"), terms("yy", -1)),
    (exponent("xzz"), terms("yz", -1)),
    (exponent("yyzz"), []),
    (exponent("yzzz"), []),
    (exponent("zzzz"), []),
    (exponent("yyy"), [(1, 0, 0, exponent("xz"))] + terms("y")),
]

WORDS = ["", "y", "z", "x", "yy", "yz", "zz", "xy", "xz", "yyz", "yzz", "zzz"]
LAYERS = list(product(range(2), repeat=3))
BASIS = [plus(exponent(w), layer) for layer in LAYERS for w in WORDS]
assert len(BASIS) == len(set(BASIS)) == 96


def reduce_coefficients(values):
    result = {}
    for (i, j, w), c in values.items():
        if i < 3 and j < 2:
            k = (i % 2, j, w)
            result[k] = result.get(k, 0) + (2 if i == 2 else 1)*c
    return {k: c % (2 if k[0] else 4) for k, c in result.items()
            if c % (2 if k[0] else 4)}


def expand(i, j, w, rule):
    m, rhs = rule
    tail = minus(w, m)
    assert min(tail) >= 0
    out = {}
    for c, s, t, v in rhs:
        out = add(out, normal(i+s, j+t, plus(tail, v)), c)
    return reduce_coefficients(out)


@lru_cache(None)
def normal(i, j, w):
    if i >= 3 or j >= 2:
        return {}
    for rule in RULES:
        if min(minus(w, rule[0])) >= 0:
            return expand(i, j, w, rule)
    assert w in BASIS
    return reduce_coefficients({(i, j, w): 1})


def check_pairs():
    for r, s in product(RULES, repeat=2):
        m = tuple(max(i, j) for i, j in zip(r[0], s[0]))
        assert expand(0, 0, m, r) == expand(0, 0, m, s)


def actions():
    out = []
    for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        a = {}
        for col, w in enumerate(BASIS, 1):
            for (i, j, m), c in normal(0, 0, plus(w, v)).items():
                a[i, j, BASIS.index(m)+1, col] = c
        out.append(a)
    return out

def product_over_ring(a, b):
    out = {}
    for (i, j, row, x), m in a.items():
        for (k, l, y, col), n in b.items():
            if x == y:
                u = (i+k, j+l, (row, col))
                out[u] = out.get(u, 0) + m*n
    return reduce_coefficients(out)


def layers(vectors, shift):
    out = []
    for k, v in enumerate(vectors):
        a = {}
        for i, x in enumerate(LAYERS):
            y = list(x)
            y[k] = 1 - y[k]
            j = LAYERS.index(tuple(y))
            if x[k]:
                for (r, c), m in v.items():
                    a[12*j+r, 12*i+c] = m
            elif shift:
                for l in range(1, 13):
                    a[12*j+l, 12*i+l] = 1
        out.append(a)
    return out


def check():
    check_pairs()
    act = actions()
    for i in range(3):
        a, b = act[i], act[i-1]
        assert product_over_ring(a, b) == product_over_ring(b, a)
    n, _, base, tangent = hilbert()
    t = layers(unpack(n, base), True)
    v = layers(unpack(n, tangent), False)
    for j, expected in enumerate((t, v)):
        for operator, target in zip(act, expected):
            residue = {(r, c): 1 for (s, q, r, c), z in operator.items()
                       if s == 0 and q == j and z % 2}
            assert residue == target
    for i in range(3):
        assert not bracket(t[i], t[i-1])
    residual = derivative(t, v)
    assert all(x % 2 == 0 for b in residual for x in b.values())
    p = multiply(multiply(t[0], t[1]), t[2])
    total = sum(pair(multiply(p, a), h) for a, h in zip(v, residual))
    assert total % 4 == 2
    print("64 overlaps and all 96 columns checked over the ramified ring")
    print("entries", list(map(len, act)), "integer pairing", total, "L(abc)", (total // 2) % 2)


if __name__ == "__main__":
    check()
