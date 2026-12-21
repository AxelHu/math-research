"""Check six roots and jumps of the scalar boundary formulas.

Run with Python 3.10+ beside check_cubic_transition.py. Only the interval
arithmetic is shared. This does not certify a uniform small-s cutoff.
"""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


library = run_path(str(Path(__file__).with_name("check_cubic_transition.py")))
Box = library["Box"]
sq = library["sq"]
require = library["require"]
a = Box(2).sqrt() - 1
v = sq(a)


def boundary(t, s, sign):
    # t = a^j/2. On the left sign = 1 and on the right sign = -1.
    P = (1+s)/2
    L = t*(1+s)
    m = L/a
    gap = sign*(L-s)
    require(gap.lo > 0, "seam inside bracket")

    # D = (P+L)/(1-v) - N/H, differentiating at fixed j.
    N = sq(m)*(P-s)
    H = (P-L)*(m-s)
    dN = 2*m*(t/a)*(P-s) - sq(m)/2
    dH = (F(1, 2)-t)*(m-s) + (P-L)*(t/a-1)
    D = (P+L)/(1-v) - N/H
    dD = (F(1, 2)+t)/(1-v) - (dN*H-N*dH)/sq(H)

    g = sq(L)-D*gap
    derivative = 2*L*t - dD*gap + D*sign*(1-t)
    curvature = D + sq(m)*sq(P-m)*sq(gap/(P-L))/(sq(m-s)*(m-s))
    require((derivative*sign).lo > 0 and curvature.lo > 0, "sign test")
    return g, sq(derivative)/curvature


def isolate(j, sign):
    t = Box(F(1, 2))
    for _ in range(j):
        t = t*a

    def sample(b):
        return (2*t/(1-t+(sq(1-t)+4*sign*b*t).sqrt())).lo

    inside, outside = sample(1), sample(2)
    require(boundary(t, Box(inside), sign)[0].lo > 0, "inner sign")
    require(boundary(t, Box(outside), sign)[0].hi < 0, "outer sign")
    boundary(t, Box(min(inside, outside), max(inside, outside)), sign)
    for _ in range(120):
        mid = (inside+outside)/2
        g = boundary(t, Box(mid), sign)[0]
        if g.lo > 0:
            inside = mid
        else:
            require(g.hi < 0, "ambiguous root sign")
            outside = mid
    g, jump = boundary(t, Box(min(inside, outside), max(inside, outside)), sign)
    require(g.lo <= 0 <= g.hi and jump.lo > 0, "jump enclosure")
    scale = 10**10
    print(j, "left" if sign == 1 else "right",
          jump.lo*scale//1, -((-jump.hi)*scale//1))


if __name__ == "__main__":
    print("j  side   lower and upper bounds on 10^10 times the jump in s")
    for index in (6, 10, 14):
        for side in (1, -1):
            isolate(index, side)
