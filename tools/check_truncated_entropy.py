#!/usr/bin/env python3
"""Deterministic checks for the finite-height truncation argument.

Standard Python 3.11+, no network, randomness or third-party dependencies.
Decimal examples are diagnostics. Ruler membership is exact integer arithmetic.
"""
from decimal import Decimal as D, getcontext
from itertools import product

getcontext().prec = 70
ZERO, ONE, TWO = D(0), D(1), D(2)
LN2 = TWO.ln()
TOL = D("1e-44")


def show(x):
    return f"{x:.10f}"


def check_rulers():
    count = 0
    for d in range(1, 129):
        marks = {*range(d), *range(d, d * d + 1, d)}
        assert len(marks) == 2 * d
        for j in range(1, d * d + 1):
            b = d * ((j + d - 1) // d)
            assert b in marks and b - j in marks
            count += 1
    print("Integer differences checked", count)


def check_missing():
    # d is the mixture share on labels falling above the log cutoff.
    # Include height zero and many highly uneven log-height patterns.
    grids = [[-26, -4, 22], [-8, 8, 24], [-11, 0, 3], [-3, 2, 14]]
    weights = [[1, 1, 1, 1], [999999, 1, 3, 7], [1, 17, 509, 2]]
    count = missed = 0
    tight = ZERO
    for raw in weights:
        weights1 = [D(i) / sum(raw) for i in raw]
        trunc = sum(x * min(-x.ln(), 9) for x in weights1)
        cutoff = (TWO * (1 + trunc)).ln()
        for chosen in product(*[[None, *row] for row in grids]):
            if all(v is None for v in chosen):
                continue
            active = [(i, x) for i, x in enumerate(chosen) if x is not None]
            total = sum(weights1[i] * D(x).exp() for i, x in active)
            shares = {i: weights1[i] * D(x).exp() / total for i, x in active}
            v = {i: total.ln() - x for i, x in active}
            missing = sum((shares[i] for i in shares if v[i] > cutoff), ZERO)
            assert missing <= (-cutoff).exp() + TOL
            assert 1 - missing + 2 * missing * (1 - missing) >= 1 - TOL
            missed += missing > 0
            for i in shares:
                if v[i] > cutoff:
                    continue
                # At u=1/2 compare d against the actual max over each pair.
                b = sum(weights1[j] * (-min(abs(v[i] + a - b - cutoff)
                                           for a in grids[i] for b in grids[j]) / 2).exp()
                        for j in range(4))
                bound = (-cutoff).exp() * b
                assert missing <= bound + TOL
                tight = max(tight, missing / bound)
            count += 1
    print("Race rows", count, "with omissions", missed,
          "largest d/(exp(-L)b_i)", show(tight))


def spike(s):
    # The rare tail consists of 2**(s*s) identical entries.
    # Neither the support nor tiny weights are expanded.
    rare = ONE / s
    major = ONE - rare
    left = -major.ln()
    right = D(s * s) * LN2 + D(s).ln()
    return major, rare, left, right


def truncated(s, cutoff):
    major, rare, left, right = spike(s)
    return major * min(left, cutoff) + rare * min(right, cutoff)


def check_entropy():
    print("s H A_small/H A_large/H lost_log_small lost_log_large t_after_drop")
    for k in (4, 8, 12, 16, 24, 32):
        s = 2**k
        major, rare, left, right = spike(s)
        h = truncated(s, right)
        a, b = truncated(s, s), truncated(s, s*s)
        assert a < 1 + 1 / D(s) and b == h
        t_after = (-left).exp() / rare
        assert abs(t_after - (s - 1)) < TOL
        print(s, *(show(x) for x in (h, a/h, b/h,
              ((1+h)/(1+a)).ln(), ((1+h)/(1+b)).ln(), t_after)))


def antiderivative_delta(lo, hi, a, u):
    # Integral of exp(-x)*(1-(exp(x)/a)**u) dx from lo to hi.
    if lo >= hi:
        return ZERO
    beta = 1 - u
    return ((-lo).exp() - (-hi).exp()
            - a**(-u) * ((-beta*lo).exp() - (-beta*hi).exp()) / beta)


def periodic_integral(t, lo, hi, a, u):
    # A periodic sum on [0,t] with the last fractional cell kept exactly.
    full = int(t)
    rem = t - full
    out = full * antiderivative_delta(lo, hi, a, u)
    for j in range(-int(hi) - 2, -int(lo) + 3):
        out += antiderivative_delta(max(lo, D(-j)), min(hi, rem-j), a, u)
    return out


def moments(b, a, u, off):
    # Sort descending by w, then use the exact distribution of a maximum.
    mu = sq = ZERO
    survival = ONE
    for j in range(1, int(b.ln()) + 3):
        w = (off - j).exp()
        if not (ONE / b <= w <= a):
            continue
        rate = (1 - (w/a)**u) / (b*w)
        empty = (-rate).exp()
        prob = survival * (1 - empty)
        mu += prob * w
        sq += prob * w * w
        survival *= empty
    return mu, sq


def check_floors():
    print("q log2(s) log(B) max(log(B)-B*EW) max(B*EW^2/a) periodic_ratio")
    cases = 0
    for q in (D("1.5"), D(2), D(4)):
        u = ONE / q
        beta = 1 - u
        c = (-ONE).exp() * beta * (1 - TWO**(-u)) / u
        a = (u*c/2)**(1/u)
        assert 0 < a < 1 and c * a**(-u) > 1/u
        for k in (12, 24, 48, 64):
            s = 2**k
            major, rare, left, right = spike(s)
            v = D((s//2)**2 // 2)
            b = 1 + truncated(s, v)
            assert left < v < right
            losses, second = [], []
            for j in range(29):
                mean, sq = moments(b, a, u, D(j)/29)
                err = b.ln() - b*mean
                assert err <= (-a.ln() + 1 + 1/(1-(-u).exp())
                               + 1/(1-(-ONE).exp())**2) + TOL
                assert b * sq <= a / (1-(-ONE).exp()) + TOL
                losses.append(err)
                second.append(b*sq/a)
            ratio = ZERO
            for w in (ONE/(2*b), ONE/b, (a/b).sqrt(), a/2, a, 2*a):
                lo, hi = max(w.ln(), -b.ln()), a.ln()
                plain = antiderivative_delta(lo, hi, a, u)
                full = (major * periodic_integral(left, lo, hi, a, u)
                        + rare * periodic_integral(v, lo, hi, a, u))
                assert 0 <= full <= b * plain + TOL
                assert plain <= (1 - min(1, (w/a)**u))/w + TOL
                if plain:
                    ratio = max(ratio, full/(b*plain))
                cases += 1
            print(q, k, *(show(x) for x in (b.ln(), max(losses), max(second), ratio)))
    print("Floor integrals checked", cases)


def check_endpoint():
    # F=1_[0,1/10), weights 4/5,1/5. On [0,2] only cells 0 and 1 matter.
    a, b = D("0.8"), D("0.2")
    x, y = -a.ln(), -b.ln()
    assert D("0.1") < x < 1 and D("1.1") < y < 2
    weighted = (1+b)/10
    naive = (a*x + b*y)/10
    assert naive < weighted < naive + D("0.1")
    print("Omitting the endpoint allowance fails", show(weighted), ">", show(naive))


if __name__ == "__main__":
    check_rulers()
    check_missing()
    check_entropy()
    check_floors()
    check_endpoint()
    print("PASS")
