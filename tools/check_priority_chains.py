"""Independent rational checks for the priority-chain comparison.

Without --cpp only Python's standard library is required. Use --cpp to
compare with a point-evaluation build of the integer certificate.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import tempfile
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from math import comb, isqrt, prod
from pathlib import Path

DEN = 2**256
SCALE = 2**54
LABELS = (2, 3, 4, 5)


def check(result, message):
    if not result:
        raise ArithmeticError(message)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        if other == 0:
            return self
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, c):
        a, b = self.lo * c, self.hi * c
        return Interval(min(a, b), max(a, b))

    __rmul__ = __mul__

    def __truediv__(self, c):
        return self * (Q(1) / c)

    def square(self):
        a, b = self.lo**2, self.hi**2
        return Interval(min(a, b) if self.lo * self.hi > 0 else Q(0), max(a, b))

    def show(self, places=12):
        # Certify nearest rounding by exact bounds at both ends.
        factor = 10**places
        a = (self.lo * factor + Q(1, 2)) // 1
        b = (self.hi * factor + Q(1, 2)) // 1
        check(a == b and a >= 0, "display digits not certified")
        return f"{a // factor}.{a % factor:0{places}d}"

    def agrees(self, other):
        return (max(self.lo, other.lo) <= min(self.hi, other.hi)
                and max(self.hi, other.hi) - min(self.lo, other.lo) < Q(1, 10**36))


@cache
def kernel(x):
    """An enclosure of 1/sqrt(x), rounded directly by integer comparison."""
    y = Q(1) / x
    m = isqrt((DEN**2 * y.numerator) // y.denominator)
    check(m**2 <= DEN**2 * y < (m+1)**2, "integer square root")
    return Interval(Q(m, DEN), Q(m+1, DEN))


def subsets(items):
    for k in range(1, len(items)+1):
        yield from combinations(items, k)


def uniform(n):
    """Binomial differences, inverted masses, and symmetric priority loads."""
    g = {}
    masses = {}
    for k in range(1, n+1):
        g[k] = k * comb(n, k) * sum(
            (-1)**j * comb(n-k, j) * kernel(k+j) for j in range(n-k+1)
        )
        masses[k] = sum(
            (-1)**(k-j) * comb(k-1, j-1) * g[j] for j in range(1, k+1)
        )
        check(masses[k].lo > 0, f"nonpositive mass at n={n}, k={k}")
        recovered = sum(comb(k-1, j-1) * masses[j] for j in range(1, k+1))
        check(g[k].agrees(recovered), "priority load")
    G = sum(y.square() for y in g.values())
    print(f"n={n} G={G.show()} G/n={(G/n).show()} "
          f"kappa={((G-Interval(n, n))/(n-1)).show()}")
    print(" masses", *(x.show(8) for x in masses.values()))
    return G


def branch(z):
    """The original unscaled difference recursion, with no chains."""
    h = [a**4 for a in z]
    w = [a**3 for a in z]

    def evaluate(items, f):
        if not items:
            return Q(0)
        H = sum(h[i] for i in items)
        W = sum(w[i] for i in items)
        root = f(H)

        def difference(x):
            return (f(x)-root) / (H-x)

        return sum(
            (h[i]*root.square() + h[i]**2*evaluate(items-{i}, difference)) * (W/w[i])
            for i in items
        )

    return evaluate(set(range(len(z))), kernel)


def barycentric(z):
    """Increasing chains, with divided differences from Lagrange weights."""
    labels = set(range(len(z)))
    terms = []
    for initial in subsets(sorted(labels)):
        for order in permutations(labels-set(initial)):
            s = set(initial)
            H = [sum(z[i]**4 for i in s)]
            factor = sum(z[i] for i in s) * sum(z[i]**3 for i in s)
            for i in order:
                s.add(i)
                H.append(H[-1]+z[i]**4)
                factor *= z[i]**5 * sum(z[j]**3 for j in s)
            d = sum(kernel(x) / prod(y-x for y in H if y != x) for x in H)
            terms.append(factor * d.square())
    return sum(terms)


def merged(x):
    """Previous merged-priority bound with rates x_i = sqrt(h_i)."""
    contributions = []
    for items in subsets(tuple(range(len(x)))):
        remaining = sorted(set(range(len(x)))-set(items))
        a = sum(x[i] for i in items)
        top = []
        bottom = []
        for extra in [(), *subsets(remaining)]:
            joined = items + extra
            sign = (-1)**len(extra)
            top.append(sign * kernel(sum(x[i]**2 for i in joined)))
            bottom.append(Q(sign) / sum(x[i] for i in joined))
        check(sum(bottom) > 0, "merged denominator")
        contributions.append(a * sum(top).square() / sum(bottom))
    return sum(contributions)


def probe_cpp(n, points):
    source = Path(__file__).with_suffix(".cpp")
    with tempfile.TemporaryDirectory(prefix="priority-") as directory:
        binary = Path(directory) / "probe"
        subprocess.run([
            os.environ.get("CXX", "g++"), "-std=c++20", "-O2",
            "-Wall", "-Wextra", "-Werror", f"-DCLOCK_LABELS={n}",
            "-DPRIORITY_POINT_TEST", str(source), "-o", str(binary),
        ], check=True)
        rows = [" ".join(str(int(t*SCALE)) for t in row) for row in points]
        result = subprocess.run([str(binary)], input="\n".join(rows)+"\n",
                                check=True, capture_output=True, text=True)
    return [(Q(int(a), SCALE), Q(int(b), SCALE))
            for a, b in (line.split() for line in result.stdout.splitlines())]


def compare(n, G, cpp):
    samples = [
        [Q(1)]*(n-1),
        [Q(1, 2)]*(n-1),
        [Q(k, 8) for k in (7, 5, 3, 6)[:n-1]],
        [Q(k, 8) for k in (2, 8, 7, 4)[:n-1]],
        [Q(k, 8) for k in (3, 6, 8, 2)[:n-1]],
    ]
    rows = probe_cpp(n, samples) if cpp else []
    if cpp:
        check(len(rows) == len(samples), "missing point evaluation")
    for k, point in enumerate(samples):
        z = [Q(1)]
        for t in point:
            z.append(z[-1] * t)
        a, b = branch(z), barycentric(z)
        check(a.agrees(b), "branch and barycentric formulas differ")
        if k == 0:
            check(a.agrees(G), "uniform branch value")
        if cpp:
            lo, hi = rows[k]
            check(lo <= a.lo <= a.hi <= hi, "integer enclosure missed point")
        print(" point", *(str(t) for t in point), "value", a.show())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cpp", action="store_true", help="compile and test the C++ point evaluator")
    args = ap.parse_args()
    for n in LABELS:
        G = uniform(n)
        compare(n, G, args.cpp)
        if n == 4:
            older = merged((2, 1, 1, 1))
            check(older.lo > G.hi, "old upper bound obstruction")
            print(" merged obstruction", older.show(), "excess", (older-G).show())
    print("PASS", "with integer point checks" if args.cpp else "Python only")


if __name__ == "__main__":
    main()
