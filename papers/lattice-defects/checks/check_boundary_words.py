#!/usr/bin/env python3
"""Finite checks for the boundary calculation. Standard library, Python 3.9+.

Run with -O as well as without it. No test infers the asymptotic
equidistribution theorem from finite data.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def require(test, details):
    if not test:
        raise ValueError(details)


def digits(value, radix, size):
    word = []
    for _ in range(size):
        value, last = divmod(value, radix)
        word.append(last)
    require(value == 0, "digit overflow")
    return tuple(reversed(word))


def grid(word, p, q):
    """Use the two local maps directly, without the integer edge formula."""
    n = len(word)
    cells = {(i, i): word[i] for i in range(n)}
    for distance in range(1, n):
        for j in range(n - distance):
            i = j + distance
            a, b = cells[i - 1, j], cells[i, j + 1]
            cells[i, j] = p * (a % q) + b // q
            a, b = cells[j, i - 1], cells[j + 1, i]
            cells[j, i] = q * (a % p) + b // p
    return cells


def energy(symbol, p, q, A, B):
    return A[symbol % q] - A[symbol // p] + B[symbol % p] - B[symbol // q]


def edge_words(s, p, q, n):
    x, v = divmod(s, p**n)
    u, y = divmod(s, q**n)
    return digits(x, q, n), digits(y, q, n), digits(v, p, n), digits(u, p, n)


def exponent(word, values):
    return sum(values[x] for x in word)


def check_grid(p, q, n):
    A = tuple((i*i + 2*i) % 7 - 1 for i in range(q))
    B = tuple((3*i + 1) % 5 for i in range(p))
    u = [energy(i, p, q, A, B) for i in range(p*q)]
    binary = [B[i % p] - B[i // q] for i in range(p*q)]
    require(len(set(binary)) > 1, "nonconstant weight")
    for s, word in enumerate(product(range(p*q), repeat=n)):
        cells = grid(word, p, q)
        X, Y, v, u0 = edge_words(s, p, q, n)
        left = exponent(X, A)
        right = exponent(Y, A)
        top = exponent(v, B)
        bottom = exponent(u0, B)
        require(sum(u[d] for d in cells.values()) == right-left+top-bottom, (n, s))
        require(sum(binary[d] for d in cells.values()) == top-bottom, (p, q, n, s))
        for (i, j), value in cells.items():
            predicted = (s // (p**(n-1-i) * q**(n-1-j))) % (p*q)
            require(predicted == value, ("cell", p, q, n, s, i, j))
        for c in range(n):
            t = (p*q)**(n-c)
            for k in range(1, n-c+1):
                label = (s % t)*(p*q)**k // t
                require(digits(label, p*q, k) == word[c:c+k], ("label", n, s, c, k))
    print("grid", p, q, "side", n, "squares", (p*q)**n, "PASS")


def floor_log3(n):
    e = 0
    while 3**(e+1) <= n:
        e += 1
    return e


def center_indices(n, c):
    j_minus = floor_log3(6**c)
    j_plus = 0
    while 3**j_plus * 2**n < 6**c:
        j_plus += 1
    return j_minus, j_plus


def check_conditioning():
    """Check the conditioning identity before replacing counts by volume."""
    n, c, a, r, k = 5, 2, 1, 0, 1
    A, B = (0, -1, 2), (0, 3)
    table = defaultdict(lambda: [0, Fraction(), Fraction()])
    totals = defaultdict(lambda: [0, Fraction(), Fraction()])
    for s in range(6**n):
        X, Y, v, q = edge_words(s, 2, 3, n)
        j0, j1 = center_indices(n, c)
        D = (q, v, X[-a:], X[j0-r:j0+r], Y[j1-r:j1+r])
        w = (s // 6**(n-c-k)) % 6**k
        g = Fraction(2)**(exponent(Y[:-a], A)-exponent(X[:-a], A))
        u = sum(energy(i, 2, 3, A, B) for i in grid(digits(s, 6, n), 2, 3).values())
        weight = Fraction(2)**u
        for record in [table[D, w], totals[D]]:
            record[0] += 1
            record[1] += g
            record[2] += weight
    for (D, w), (size, remote, full) in table.items():
        n_all, g_all, w_all = totals[D]
        ratio = (remote / size) / (g_all / n_all)
        require(full / w_all == Fraction(size, n_all)*ratio, ("response", D, w))
    print("conditioning", len(totals), "marks,", len(table), "nonempty cells PASS")


def window_example(n, c, r, a, k, q, v, low):
    """Check a single complete arithmetic progression after fixing q, v and low."""
    K, L, T = 2**n, 3**n, 6**(n-c)
    j0, j1 = center_indices(n, c)
    require(0 <= q < K and 0 <= v < K and 0 <= low < 3**a, "marks")
    require(r <= min(j0, j1) and max(j0, j1)+r <= n-a, "window inside word")
    stride = K * 3**a
    first = q*L + ((K*low + v - q*L) % stride)
    base, width = 6**k, 3**(2*r)
    t0, t1 = 3**(n-j0-r), 3**(n-j1-r)
    central = Counter()
    joint = Counter()
    for s in range(first, (q+1)*L, stride):
        X, v0 = divmod(s, K)
        q0, Y = divmod(s, L)
        require((q0, v0, X % 3**a) == (q, v, low), "progression")
        w = (s % T)*base // T
        u, t = (X // t0) % width, (Y // t1) % width
        require(u == ((s * 3**(j0-r)) % (K*L))*width // (K*L), "negative phase")
        require(t == ((s * 3**(j1-r)) % L)*width // L, "positive phase")
        central[w] += 1
        joint[w, u, t] += 1
    size = sum(central.values())
    require(abs(size * stride - L) < stride, "progression length")
    error = max(abs(base*central[i]-size) for i in range(base))
    require(error*stride*T <= base*stride*L + 2*T*T + (2*base+1)*stride*T, "binary")
    n_boxes = base*width*width
    low_count = min(joint.values()) if len(joint) == n_boxes else 0
    print("side", n, "centre", c, "r", r, "a", a, "k", k, "samples", size,
          "occupied", len(joint), "/", n_boxes,
          "range", low_count, max(joint.values()))


def main():
    for p, q, n in [(2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5),
                    (3, 5, 3), (4, 5, 3)]:
        check_grid(p, q, n)
    check_conditioning()
    for args in [
        (25, 12, 1, 1, 1, 0, 0, 0),
        (36, 18, 1, 3, 1, 2**36-1, 2**36-1, 26),
        (43, 21, 1, 5, 1, 33333331, 55555553, 91),
        (51, 26, 1, 8, 2, 299999999, 110001, 71),
        (54, 27, 2, 8, 1, 987654321, 333, 70),
    ]:
        window_example(*args)
    print("PASS finite identities only. No effective threshold is inferred.")


if __name__ == "__main__":
    main()
