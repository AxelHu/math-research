#!/usr/bin/env python3
"""Rational certificates for six phases of the cubic indicator coefficient.

Run with Python 3.10 or later. The candidates below can be generated with
a floating point cutting plane solver. Verification uses only integers,
fractions and an exactly checked interval for sqrt(2).
"""
from fractions import Fraction as F
from math import isqrt


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


# Each case gives P in hundredths, nested inclusion masses and dual cuts.
# A cut lists the matching word (2 incoming, 0 outgoing, 1 free), the
# threshold y, a nonnegative multiplier and an increasing sublist of sites.
# The masses, thresholds and multipliers are in units of 1/SCALE.

SCALE = 10**12
CASES = (
    (51, (
        980000000000, 980000000001, 980000000012, 980000000000,
        989974003267, 1000000000000, 1000000000000, 1000000000000,
        1000000000000, 1000000000000, 1000000000000, 1000000000000,
    ), (
        ("211021111111", 19999843200, 134883028178, (0,)),
        ("210211111111", 19999843200, 80867394874, (0, 3)),
        ("211111111111", 19998867453, 104611305305, (0, 1, 2)),
        ("210211111111", 19999407453, 274180313446, (0, 1)),
        ("202021111111", 10025839507, 45194093005, (0, 2, 4)),
    )),
    (54, (
        918750940302, 925880669733, 943093359222, 997365720095,
        997365715255, 997369098747, 997461181782, 1000000000000,
        1000000000000, 1000000000000, 1000000000000, 1000000000000,
    ), (
        ("210210211111", 2552647907, 8947659854, (0, 1, 3, 6)),
        ("211111111111", 74119335494, 261144977174, (0, 1)),
        ("211111111111", 56906667878, 239003700025, (0, 1, 2)),
        ("202111111111", 56906667878, 182609695595, (0, 2)),
        ("210202111111", 2627155192, 10955676531, (0, 1, 3, 5)),
        ("210210211111", 2528384382, 28229451298, (0, 1, 3, 4, 6)),
        ("210210211111", 2549252055, 1453292682, (0, 1, 3, 4, 6)),
    )),
    (55, (
        897595021578, 913760433167, 952787189065, 991849807495,
        992320822505, 995620453069, 1000000000000, 1000000000000,
        1000000000000, 1000000000000, 1000000000000, 1000000000000,
    ), (
        ("211111111111", 86238921849, 535011107690, (0, 1)),
        ("211111111111", 47210326712, 125618043310, (0, 1, 2)),
        ("202111111111", 47210326712, 11300219725, (0, 2)),
        ("202111111111", 7675316434, 69474111443, (0, 2, 3, 4)),
        ("202102111111", 4363754076, 15304346361, (0, 2, 3, 5)),
        ("202102111111", 4395339783, 3947800363, (0, 2, 3, 5)),
    )),
    (60, (
        796361095966, 884897867836, 968866032879, 977310792054,
        997698244185, 997742724228, 997857526928, 999740498867,
        999788659910, 999905996216, 999968106942, 999978296090,
    ), (
        ("211021111111", 2256869748, 15995799474, (0, 1, 2, 4, 5)),
        ("211111021111", 221100424, 1190229716, (0, 1, 2, 3, 4, 5, 7, 8)),
        ("211110211111", 2150529804, 4409658802, (0, 1, 2, 3, 4, 6)),
        ("211021020211", 105780123, 119164115, (0, 1, 2, 4, 5, 7, 9)),
        ("211111111111", 115112304688, 119665188728, (0, 1)),
        ("211111111111", 22684412753, 215670387214, (0, 1, 2, 3)),
        ("211111021111", 91931975, 216774042, (0, 1, 2, 3, 4, 5, 7, 8, 9)),
        ("211111021111", 36411453, 28992919, (0, 1, 2, 3, 4, 5, 7, 8, 9, 10)),
        ("211110211111", 2134416340, 5919171292, (0, 1, 2, 3, 4, 6)),
        ("211021021111", 91931975, 5111020, (0, 1, 2, 4, 5, 7, 8, 9)),
        ("211021021111", 19105946, 194438556, (0, 1, 2, 4, 5, 7, 8, 9, 10, 11)),
        ("211111111111", 115091959636, 485113221547, (0, 1)),
    )),
    (65, (
        700000000000, 917634574236, 940153321669, 994518387130,
        994518387130, 994518387130, 998897596310, 999354395210,
        999843790845, 999884194678, 999981738159, 999981738159,
    ), (
        ("210210211021", 0, 14124241, (0, 1, 3, 6, 7, 8, 10)),
        ("211111111111", 5481306783, 12962485674, (0, 1, 2, 3, 4, 5)),
        ("211102111111", 5481306783, 23374468863, (0, 1, 2, 3, 5)),
        ("210211111111", 5481306783, 33231592039, (0, 1, 3, 4, 5)),
        ("211111111111", 299999996987, 368131439470, (0,)),
        ("211111111111", 59846604333, 563852777056, (0, 1, 2)),
        ("211111111111", 5481306783, 842803017, (0, 1, 2, 3)),
        ("210210211111", 0, 60084427, (0, 1, 3, 6, 7, 8, 9, 10)),
        ("210210211111", 663103270, 191056327, (0, 1, 3, 6, 7)),
        ("210210211111", 124730402, 1208289988, (0, 1, 3, 6, 7, 8, 9)),
        ("210210211021", 0, 56610347, (0, 1, 3, 6, 7, 8, 10, 11)),
        ("210210211111", 628106309, 3112573378, (0, 1, 3, 6, 7)),
    )),
    (70, (
        600000000000, 989949493661, 989949493662, 989949493663,
        989949493672, 992979962250, 1000000000000, 1000000000000,
        1000000000000, 1000000000000, 1000000000000, 1000000000000,
    ), (
        ("211111111111", 399999742302, 775923187203, (0,)),
        ("211021111111", 10051005082, 10102640432, (0, 1, 4)),
        ("210211111111", 10051005082, 70353544372, (0, 1, 3, 4)),
        ("211111111111", 10050351698, 247528046140, (0, 1)),
        ("211111111111", 10050104458, 144119865223, (0, 1, 2)),
        ("211102111111", 7003678401, 47564524370, (0, 1, 2, 5)),
    )),
)


def geometric_bounds(phase, n):
    unit = 10**24
    t = isqrt(2 * unit**2)
    require(t**2 < 2 * unit**2 < (t+1)**2, "sqrt interval")
    lo, hi = F(t, unit), F(t+1, unit)
    a, b = lo-1, hi-1
    q_lo = [phase * a**k for k in range(n)]
    q_hi = [phase * b**k for k in range(n)]
    # 1/sqrt(2) = sqrt(2)/2
    prices_lo = [(F(0), q*lo/2, q) for q in q_lo]
    prices_hi = [(F(0), q*hi/2, q) for q in q_hi]
    require(all(q_lo[i]*lo/2 > q_hi[i+1] for i in range(n-1)),
            "positive prices must decrease strictly")
    tail = phase**2 * b**(2*n) / (1-b**2)
    return q_lo, q_hi, prices_lo, prices_hi, tail


def correction(c, w):
    """Minimal common thinning needed for this prefix."""
    if not c:
        require(w == 0, "positive value on zero mass")
        return F(0)
    return max(F(0), (2*w - 2*c + c**2)/c**2)


def dynamic_check(p, prices):
    """For each (incoming edge, covered mass) retain the largest W."""
    states = {(True, F(0)): F(0), (False, F(0)): F(0)}
    slack = F(0)
    for mass, row in zip(p, prices, strict=True):
        new = {}
        for (incoming, c), w in states.items():
            for code in ((2,) if incoming else (0, 1)):
                coverage = max(c, mass) if code else c
                value = w + row[code]*(coverage-c)
                key = (code == 0, coverage)
                new[key] = max(value, new.get(key, F(0)))
        states = new
        slack = max(slack, max(correction(c, w) for (_, c), w in states.items()))
    require(slack < 1, "primal thinning is excessive")
    return slack


def all_words(n):
    """Independently enumerate subsets of the n+1 possible matching edges."""
    for mask in range(2**(n+1)):
        if mask & (mask << 1):
            continue
        yield tuple(2 if mask & (1 << k) else (0 if mask & (2 << k) else 1)
                    for k in range(n))


def direct_check(p, prices, words, slack):
    """Second check by sorting the masses, using no dynamic program."""
    n = len(p)
    levels = sorted(set(p) | {F(0)})
    tags = [(levels[j] - levels[j-1],
             tuple(k for k in range(n) if p[k] >= levels[j]))
            for j in range(1, len(levels))]
    largest = F(0)
    for word in words:
        total = value = F(0)
        prev = F(1)
        for weight, tag in tags:
            score = max(prices[k][word[k]] for k in tag)
            require(score <= prev, "nested scores out of order")
            prev = score
            if score == 0:
                break
            total += weight
            value += weight*score
            largest = max(largest, correction(total, value))
    # The tag list may split ties. The convex prefix residual is largest
    # at a tie endpoint. The minimal common thinning is thus unchanged.
    require(largest == slack, "independent primal checks disagree")


def upper_bound(cuts, words, lower, upper, rewards):
    """Bound the truncated optimum by positive combinations of valid cuts."""
    cost = F(0)
    unpaid = rewards.copy()
    for raw, sy, sm, sites in cuts:
        word = tuple(map(int, raw))
        require(word in words, "invalid matching")
        require(sites == tuple(sorted(set(sites))), "sites out of order")
        require(all(0 <= k < len(rewards) and word[k] for k in sites),
                "invalid active site")
        y, mult = F(sy, SCALE), F(sm, SCALE)
        require(0 <= y <= 1 and mult >= 0, "invalid dual parameters")
        cost += mult * (1-y)**2 / 2
        next_hi = F(0)
        for k in reversed(sites):
            this_lo = max(F(0), lower[k][word[k]]-y)
            coefficient = max(F(0), this_lo - next_hi)
            unpaid[k] -= mult*coefficient
            next_hi = max(F(0), upper[k][word[k]]-y)
    return cost + sum(max(F(0), x) for x in unpaid)


def round_out(z, up=False):
    scale = 10**10
    t = -((-z)*scale // 1) if up else z*scale // 1
    return f"{t//scale}.{t%scale:010d}"


def verify(number, raw, cuts):
    phase = F(number, 100)
    p = [F(x, SCALE) for x in raw]
    require(len(p) == 12 and all(0 <= x <= 1 for x in p), "invalid inclusion")
    lo, hi, lower, upper, tail = geometric_bounds(phase, len(p))
    words = set(all_words(len(p)))
    require(len(words) == 610, "matching count")
    slack = dynamic_check(p, upper)
    direct_check(p, upper, words, slack)
    left = (1-slack)*sum(x*q**2 for x, q in zip(p, lo, strict=True))
    right = upper_bound(cuts, words, lower, upper, [q**2 for q in hi]) + tail
    require(0 <= right-left <= F(6, 10**10), (number, right-left))
    return round_out(left), round_out(right, True)


if __name__ == "__main__":
    require(tuple(case[0] for case in CASES) == (51, 54, 55, 60, 65, 70), "case list")
    for case in CASES:
        print(f"0.{case[0]}", *verify(*case), f"{len(case[2])} cuts")
    print("PASS 6 phases, 12 sites, 610 matchings, exact rational bounds")
