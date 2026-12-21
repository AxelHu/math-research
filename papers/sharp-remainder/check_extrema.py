"""Rational finite regressions for the candidate lists at fixed triple ratio."""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial, floor


def partitions_up_to(total, max_part):
    yield ()
    for x in range(min(max_part, total), 0, -1):
        for tail in partitions_up_to(total - x, x):
            yield (x,) + tail


def elementary(atoms):
    diffuse = 1 - sum(atoms)
    coeff = [Q(diffuse**j, factorial(j)) for j in range(5)]
    for x in atoms:
        for j in range(4, 0, -1):
            coeff[j] += coeff[j - 1] * x
    return coeff[2:]


def bracket(func, lo, hi, target):
    if not func(lo) <= target <= func(hi):
        raise ArithmeticError((lo, hi, target))
    if func(hi) == target:
        return hi, hi
    if func(lo) == target:
        return lo, lo
    for _ in range(54):
        mid = (lo + hi) / 2
        if func(mid) < target:
            lo = mid
        else:
            hi = mid
    return lo, hi


def objective_intervals(p, count, x, full):
    lo, hi = x
    ylo, yhi = (1-count*hi, 1-count*lo) if full else (0, 0)
    lower = {j: count*lo**j + ylo**j for j in (2, 3, 4)}
    upper = {j: count*hi**j + yhi**j for j in (2, 3, 4)}
    if upper[2] >= 1:
        raise ArithmeticError("Unresolved pair denominator")
    zlo, zhi = (1-upper[2])/2, (1-lower[2])/2
    qlo = (p-upper[2])/4 + max(0, lower[3]-upper[4])/(4*zhi)
    qhi = (p-lower[2])/4 + (upper[3]-lower[4])/(4*zlo)
    return qlo, qhi, zlo, zhi


@lru_cache(maxsize=None)
def candidates(p):
    h = (1-3*p)/2
    m, k = floor(1/h), ceil(1/h)-1

    def large_repeated(x):
        y = 1 - m*x
        s = m*x*x + y*y
        return (s-m*x**3-y**3)/(1-s)

    def small_repeated(x):
        w = (k+1)*x
        return Q(k-1, k+1)*w*(3-2*w)/(3*(2-w))

    big = bracket(large_repeated, Q(1, m+1), Q(1, m), h)
    small = bracket(small_repeated, Q(0), Q(1, k+1), p)
    P = objective_intervals(p, m, big, True)
    R = objective_intervals(p, k, small, True)
    E = []
    for i in range(1, m+1):
        if i == 1:
            score = lambda x: x*x/(1+x)
        else:
            score = lambda x: i*x*x*(1-x)/(1-i*x*x)
        x = bracket(score, Q(0), Q(1, i), h)
        E.append(objective_intervals(p, i, x, False))
    return P, R, E


def verify():
    slopes = (Q(5, 28), Q(205, 1068), Q(1, 100), Q(2))
    profiles = endpoints = ordered_pairs = lower = upper = 0
    for denominator in (12, 13):
        for partition in partitions_up_to(denominator, denominator):
            atoms = tuple(Q(i, denominator) for i in partition)
            profiles += 1
            e, f, g = elementary(atoms)
            if e == 0:
                if atoms != (Q(1),):
                    raise ArithmeticError(("missing", atoms))
                endpoints += 1
                continue
            p, q, z = f/e, g/e, e
            if p == 0:
                if len(atoms) != 2 or sum(atoms) != 1 or q or not 0 < z <= Q(1, 4):
                    raise ArithmeticError(("two atoms", atoms))
                endpoints += 1
                continue
            if p == Q(1, 3):
                if atoms or z != Q(1, 2) or q != Q(1, 12):
                    raise ArithmeticError(("diffuse", atoms))
                endpoints += 1
                continue
            for i, x in enumerate(atoms):
                for j, y in enumerate(atoms):
                    if i == j:
                        continue
                    if x + y >= 1 - p:
                        raise ArithmeticError(("pair", i, j, atoms))
                    ordered_pairs += 1
            P, R, E = candidates(p)
            m, k = len(E), ceil(2/(1-3*p))-1
            full = sum(atoms) == 1
            uniform = len(set(atoms)) == 1
            is_P = full and ((uniform and len(atoms) == m) or
                             (len(atoms) == m+1 and len(set(atoms[:-1])) == 1))
            is_R = full and len(atoms) == k+1 and len(set(atoms[1:])) == 1
            for c in slopes:
                score = q + c*z
                # A sampled candidate is already dominated in its own comparison.
                # For every other list certify strict inequality by rational intervals.
                if not (is_P or is_R or len(atoms) == 1):
                    witness = min(qhi + c*zhi for _, qhi, _, zhi in (P, R, E[0]))
                    if not witness < score:
                        raise ArithmeticError(("lower", atoms, p, c, witness, score))
                    lower += 1
                if not (is_P or uniform):
                    witness = max(qlo + c*zlo for qlo, _, zlo, _ in [P] + E)
                    if not witness > score:
                        raise ArithmeticError(("upper", atoms, p, c, witness, score))
                    upper += 1
    print(f"Denominators 12, 13: {profiles} profiles, {endpoints} endpoint cases")
    print(f"Strict pair gaps checked: {ordered_pairs}")
    print(f"Interior p values with candidate brackets: {candidates.cache_info().currsize}")
    print(f"Strict lower comparisons for noncandidates: {lower}")
    print(f"Strict upper comparisons for noncandidates: {upper}")


if __name__ == "__main__":
    verify()
