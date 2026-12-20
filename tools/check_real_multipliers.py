#!/usr/bin/env python3
"""Regression for matched short blocks and simultaneous length/edit sharpness.

Requires Python 3.10+ and mpmath. Run without arguments. Word counts and edit
costs use integers. Analytic comparisons use independent high-precision
evaluations, without forming exponentially small total multipliers.
"""

from collections import Counter
from itertools import product

import mpmath as mp

mp.mp.dps = 60


def counts(w, j, cyclic):
    text = w + w[:j-1] if cyclic else w
    return Counter(text[i:i+j] for i in range(len(text)-j+1))


def check_counts(u, v, k, swaps):
    assert len(u) == len(v)
    indices = [i for i, (a, b) in enumerate(zip(u, v)) if a != b]
    assert len(indices) == 2 * swaps
    for p, q in zip(indices[::2], indices[1::2]):
        assert q == p + 1 and u[p:q+1] == v[p:q+1][::-1]
    for cyclic in (False, True):
        for j in range(1, k+1):
            assert counts(u, j, cyclic) == counts(v, j, cyclic)
    return sum((counts(u, k+1, True) - counts(v, k+1, True)).values())


def pure_obstruction(k):
    words = ["", ""]
    for s, *t in product((0, 1), repeat=k-1):
        left = "".join(map(str, t[::-1]))
        right = "".join(str(bit ^ s) for bit in t[::-1])
        for row in (0, 1):
            words[row] += left + ("AB", "BA")[row ^ s] + right + "#" * (k+1)
    u, v = [word[-2:] + word[:-2] for word in words]
    swaps = 2**(k-1)
    assert check_counts(u, v, k, swaps) == (k-2)*swaps


def segments(k, active, r, b, a):
    ell = k-3
    out = []
    for bits in product((0, 1), repeat=len(active)):
        t = dict(zip(active, bits))
        left = "".join("F" if t.get(i, 0) else "R" for i in range(ell))
        P = b * (1 + sum(r**(ell-i) * t[i] for i in active))
        for s in (0, 1):
            right = "".join("G" if i in t and t[i] ^ s else "R" for i in range(ell))
            Q = a * sum(r**i * (t[i] ^ s) for i in active)
            pair = [left + "F" + ("GR", "RG")[s ^ row] + right + "R"*(2*k)
                    for row in (0, 1)]
            out.append((pair, s, P, Q))
    return out


def exact_letter_word(w, z, r, b, a):
    """Return the image and log derivative after subtracting len(w) log(r)."""
    cost = mp.mpc(0)
    for letter in reversed(w):
        if letter == "F":
            cost -= 2 * mp.log(1+b*z)
            z = r*z / (1+b*z)
        elif letter == "G":
            z = r*z + a
        else:
            assert letter == "R"
            z *= r
    return z, cost


def analytic_round(r, d, k, angle, single=False):
    """Compare the full orbit, the segment formula and the signed mixed sum."""
    assert 2*r**d < 1 and k >= 4
    b = (1-r)/8
    a = b * mp.expj(angle)
    ell = k-3
    active = (0,) if single else tuple(range(0, ell, d))
    data = segments(k, active, r, b, a)
    words = ["R"*(2*k) + "".join(pair[row] for pair, *_ in data) for row in (0, 1)]
    assert words[0][:k] == words[1][:k] == words[0][-k:] == words[1][-k:] == "R"*k
    assert len(words[0]) == 2*k + len(data)*(4*k-3)
    check_counts(*words, k, len(data))

    def reduced(row, x, ignore_tail):
        total = mp.mpc(0)
        for _, s, P, Q in reversed(data):
            marker = a * (r if s ^ row else 1)
            y = marker + r**2*Q + (0 if ignore_tail else r**(ell+2+2*k)*x)
            total -= 2 * mp.log(1+P*y)
            x = r**(ell+1) * y / (1+P*y)
        return r**(2*k) * x, total

    true, leading = [], []
    for row, word in enumerate(words):
        x = mp.mpc(0)
        for _ in range(12):
            y, cost = reduced(row, x, False)
            if abs(y-x) < mp.mpf("1e-52"):
                break
            x = y
        else:
            raise AssertionError("Insufficient fixed-point accuracy")
        y2, cost2 = exact_letter_word(word, x, r, b, a)
        assert abs(y-y2) + abs(cost-cost2) < mp.mpf("1e-48")
        true.append(cost)
        leading.append(reduced(row, 0, True)[1])

    def delta(P, Q):
        return mp.log(1+P*(a+r**2*Q)) - mp.log(1+P*(r*a+r**2*Q))

    # Flip one digit at a time. Every increment is a rectangle integral.
    shifts = []
    for pivot in active:
        partial = mp.mpc(0)
        rest = [i for i in active if i != pivot]
        for bits in product((0, 1), repeat=len(rest)):
            t = dict(zip(rest, bits))
            P = b * (1 + sum(r**(ell-i) * t[i] for i in rest))
            Q = a * sum(r**i * (t[i] ^ (i < pivot)) for i in rest)
            dx, dy = b*r**(ell-pivot), a*r**pivot
            partial += (delta(P, Q+dy) + delta(P+dx, Q)
                        - delta(P, Q) - delta(P+dx, Q+dy)) / 2
        shifts.append(partial / 2**len(rest))

    obs = (true[0]-true[1])/len(data)
    ideal = (leading[0]-leading[1])/len(data)
    assert abs(ideal-sum(shifts)) < mp.mpf("1e-50")
    assert abs(obs-ideal) <= 8*b/(1-r) * r**(3*k-1)
    unit = b**2*a**2 * (1-r) * r**(k-1)
    for shift in shifts:
        assert mp.re(shift/unit) > mp.mpf("0.7")
        assert abs(mp.im(shift/unit)) < mp.re(shift/unit)/5
    ratio = obs / (len(active)*unit)
    assert mp.re(ratio) > mp.mpf("0.6")
    assert abs(mp.im(ratio)) < mp.re(ratio)/4
    return ratio, len(active), len(data), len(words[0])


def main():
    for k in range(3, 13):
        pure_obstruction(k)
    print("Exact half L1 at length k+1 for the binary-key construction: k=3..12")
    print("r d k active swaps letters   real / unit   complex / unit")
    for raw, d, k in [("0.25", 1, 7), ("0.25", 1, 10), ("0.55", 2, 15),
                       ("0.72", 3, 21), ("0.82", 4, 28)]:
        for single in (False, True):
            real, m, swaps, n = analytic_round(mp.mpf(raw), d, k, 0, single)
            plane, *_ = analytic_round(mp.mpf(raw), d, k, mp.pi/4, single)
            assert abs(mp.im(real)) < mp.mpf("1e-46")
            print(raw, d, k, m, swaps, n, mp.nstr(mp.re(real), 9), mp.nstr(plane, 9))
    print("PASS: all checks at 60 decimal digits")


if __name__ == "__main__":
    main()
