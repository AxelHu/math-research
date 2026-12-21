"""A third-order obstruction for the Cayley game on C3 x C3.

Run with Python 3, standard library. All calculations are over F_3.
The positive word checked at the end shows that the index is exactly three.
"""
from collections import Counter
from itertools import combinations_with_replacement, product


def check(condition):
    if not condition:
        raise ArithmeticError("third-order Cayley certificate failed")


# A row encodes four bidegrees for (player, first, second, third).
TERMS = (
    (1, "01022021"),
    (-1, "01101221"),
    (1, "02101220"),
    (-1, "11022110"),
    (1, "12022010"),
    (1, "12122020"),
)
GROUP = tuple(product(range(3), repeat=2))
ROWS = tuple(product(range(2), GROUP))


def question(a, x):
    odd, g = x
    return ((g[0] + odd*a[0]) % 3, (g[1] + odd*a[1]) % 3)


def local(a, x, y, z):
    total = 0
    for sign, digits in TERMS:
        r, s, t, u, v, w, p, q = map(int, digits)
        for j in (0, 1):
            def monomial(h, i, k):
                return h[j]**i * h[1-j]**k

            total += sign * monomial(a, r, s) * monomial(z, p, q) * (
                monomial(x, t, u) * monomial(y, v, w)
                - monomial(y, t, u) * monomial(x, v, w)
            )
    return total % 3


def obstruction():
    values = {
        (a, x, y, z): local(a, x, y, z)
        for a, x, y, z in product(GROUP, repeat=4)
    }
    phi = {}
    for x, y, z in product(ROWS, repeat=3):
        phi[x, y, z] = sum(
            values[a, question(a, x), question(a, y), question(a, z)] for a in GROUP
        ) % 3
    for x, y in product(ROWS, repeat=2):
        check((phi[x, y, x] + phi[x, y, y]) % 3 == 0)
    for x, y, z in product(ROWS, repeat=3):
        check((phi[x, y, z] + phi[y, z, x] + phi[z, x, y]) % 3 == 0)

    # Coefficient extraction from E_0 ... E_8 O_0^{-1} ... O_8^{-1}.
    # A repeated index can only arise from an inverse factor.
    value = 0
    for x, y, z in combinations_with_replacement(ROWS, 3):
        if (x == y and x[0] == 0) or (y == z and y[0] == 0):
            continue
        value += (-1)**(x[0]+y[0]+z[0]) * phi[x, y, z]
    check(value % 3 == 1)
    print("324 pair identities, 5832 cyclic identities, cubic value", value % 3)


def positive():
    word = []
    for a in range(3):
        for s in range(3):
            for k in range(3):
                word.append((0, ((a+k) % 3, s)))
                word.append((1, ((-a-k) % 3, -s % 3)))
    signed = Counter()
    for i, x in enumerate(word):
        signed[x] += (-1)**i
    for x in ROWS:
        check(signed[x] == 3*(-1)**x[0])
    for a in GROUP:
        line = [question(a, x) for x in word]
        while line:
            i = next(i for i in range(len(line)-1) if line[i] == line[i+1])
            del line[i:i+2]
    print("Length", len(word), "word for 3r cancels on all nine players")


if __name__ == "__main__":
    obstruction()
    positive()
