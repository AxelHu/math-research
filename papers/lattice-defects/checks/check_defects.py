#!/usr/bin/env python3
"""Exact local tests for the estimates in Section 6 of the free-square paper.

Distances in row h are kept as integer numerators over q**h. The small
rectangles test the geometric bound and the need for space on the right
when raising a threshold. No lower bound on the asymptotic count is
inferred from these examples.
"""

from collections import Counter


def require(condition, details):
    if not condition:
        raise ArithmeticError(details)


def distance_numerator(value, denominator):
    residue = value % denominator
    return min(residue, denominator - residue)


def verify(p, q):
    low, high = 16*p*q, 4*p*q
    reserve = 0
    while high * p**reserve < low:
        reserve += 1

    rows = lifts = corners = no_room = 0
    for a in range(1, 2*q**2 + 1):
        if a % q == 0:
            continue
        for h in range(1, 12):
            rows += 1
            denominator = q**h
            width = 13 + h
            ds = [distance_numerator(a*p**x, denominator) for x in range(width)]
            if h == 1:
                require(all(q*d >= denominator for d in ds), ("first row", p, q, a))
            run = 0
            images = Counter()
            for x, d in enumerate(ds):
                if low*d < denominator:
                    if x+1 < width:
                        require(ds[x+1] == p*d, ("geometric run", p, q, a, h, x))
                    run += d*d
                    require(run * low**2 * (p*p-1) <= denominator**2 * p*p,
                            ("run budget", p, q, a, h, x))
                    continue

                run = 0
                for west in range(min(x, 2)+1):
                    for south in range(3):
                        sw = distance_numerator(a*p**(x-west), denominator*q**south)
                        require(sw * p**west >= d, ("southwest", p, q, a, h, x))
                        corners += 1

                y = x
                while y < width and high*ds[y] < denominator:
                    y += 1
                if x >= width-reserve:
                    no_room += y == width
                    continue
                require(y < width and y-x <= reserve, ("lift", p, q, a, h, x))
                images[y] += 1
                require(images[y] <= reserve+1, ("multiplicity", p, q, a, h, y))
                lifts += 1

    require(no_room > 0, ("right-edge regression not exercised", p, q))
    print(f"p={p} q={q} rows={rows} reserve={reserve} valid lifts={lifts} "
          f"southwest comparisons={corners} would exit without reserve={no_room}")


if __name__ == "__main__":
    for pair in [(2, 3), (2, 9), (3, 4), (4, 9), (5, 6)]:
        verify(*pair)
    print("PASS finite threshold and row estimates")
