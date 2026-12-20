"""Outward-rounded endpoint tests for the geometric transition window.

The table encloses a unique local transition at every listed dimension.
The code uses exact integers and no asymptotic estimate.
"""

from dataclasses import dataclass
from math import isqrt


UNIT = 1 << 168
DEN = 10**16
# The lower endpoint is the second integer divided by DEN.
# The upper endpoint increases that integer by one.
CASES = (
    (32, 5923788549291029, 30, 15),
    (64, 5545007478386592, 62, 31),
    (86, 5454234245130742, 84, 42),
    (88, 5448288725532358, 86, 42),
    (105, 5406665782862583, 103, 51),
    (106, 5404023449996309, 103, 51),
    (128, 5350109419790820, 125, 62),
    (256, 5223679187863465, 253, 126),
    (489, 5165119499120334, 486, 243),
    (491, 5164859607217114, 488, 243),
    (512, 5162233448937237, 509, 254),
    (591, 5154115602315861, 588, 293),
    (592, 5154013064794471, 588, 294),
    (1024, 5124551705293110, 1020, 510),
    (2048, 5104512425359670, 2044, 1022),
    (2836, 5098965485118983, 2832, 1416),
    (2838, 5098955333092125, 2834, 1416),
    (3423, 5096495586009672, 3419, 1709),
    (3424, 5096492336695224, 3419, 1709),
    (4096, 5094047467049295, 4091, 2045),
    (8192, 5087826976721150, 8187, 4093),
    (16384, 5084721090459940, 16379, 8189),
    (16507, 5084697976871194, 16502, 8251),
    (16509, 5084697603581529, 16504, 8251),
    (19926, 5084169299028476, 19921, 9960),
    (19927, 5084169153835059, 19921, 9960),
    (32768, 5082969194899091, 32762, 16381),
)


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


@dataclass(frozen=True, slots=True)
class I:
    lo: int
    hi: int

    @classmethod
    def ratio(cls, n, d):
        require(d > 0, "denominator")
        return cls(n*UNIT // d, -((-n*UNIT)//d))

    def __add__(self, v):
        return I(self.lo + v.lo, self.hi + v.hi)

    def __sub__(self, v):
        return I(self.lo - v.hi, self.hi - v.lo)

    def __mul__(self, v):
        x = (self.lo*v.lo, self.lo*v.hi, self.hi*v.lo, self.hi*v.hi)
        return I(min(x)//UNIT, -((-max(x))//UNIT))

    def __truediv__(self, v):
        require(v.lo > 0, "nonpositive interval in division")
        return self * I(UNIT**2 // v.hi, -((-UNIT**2)//v.lo))

    def sqrt(self):
        require(self.lo >= 0, "negative square root")
        a, b = isqrt(self.lo*UNIT), isqrt(self.hi*UNIT)
        return I(a, b + int(b*b < self.hi*UNIT))


@dataclass(frozen=True, slots=True)
class Jet:
    """Enclosures of a value and its derivative on one gamma interval."""

    x: I
    d: I

    @property
    def lo(self):
        return self.x.lo

    @property
    def hi(self):
        return self.x.hi

    def __add__(self, v):
        return Jet(self.x + v.x, self.d + v.d)

    def __sub__(self, v):
        return Jet(self.x - v.x, self.d - v.d)

    def __mul__(self, v):
        return Jet(self.x*v.x, self.x*v.d + self.d*v.x)

    def __truediv__(self, v):
        y = self.x/v.x
        return Jet(y, (self.d - y*v.d)/v.x)

    def sqrt(self):
        y = self.x.sqrt()
        return Jet(y, self.d/(y+y))


ZERO = I(0, 0)
ONE = I(UNIT, UNIT)


def evaluate(n, g, side):
    # On the whole bracket use interval derivatives as well as values.
    step = I.ratio(g, DEN*n*n)
    if side == "whole":
        top = I.ratio(g+1, DEN*n*n)
        one, zero = Jet(ONE, ZERO), Jet(ZERO, ZERO)
        t = one - Jet(I(step.lo, top.hi), I.ratio(1, n*n))
    else:
        one, zero = ONE, ZERO
        t = one - step
    w = (one + t*t).sqrt() - t
    require(0 < w.lo and w.hi < UNIT and t.lo > 0, "bad scale")
    u = w*w
    # Compute raw tail factors from the end. This uses no expansion
    # about the limiting ratio and no estimate for the fitted endpoint.
    b = [one]*n
    sigma = [one]*n
    tail = one
    for j in range(1, n):
        tail = one + u*tail
        b[n-j-1] = tail.sqrt()
        sigma[j] = t*sigma[j-1]
    level = zero
    num, den = zero, zero
    k = 0
    for i, (x, y) in enumerate(zip(sigma, b)):
        num += x*y
        den += x*x
        new = num/den
        if new.lo > level.hi:
            k = i+1
            level = new
        else:
            require(new.hi < level.lo, "ambiguous prefix comparison")
    require(1 < k < n, "missing fit boundary")
    # Verify the fitted sequence and its multiplier certificate directly.
    V = [level*s for s in sigma[:k]] + b[k:]
    for i in range(k-1, n-1):
        require(V[i+1].hi < (t*V[i]).lo, "outside the pooled prefix")
    P = zero
    total = zero
    alpha = zero
    theta_max = 0
    theta_cap = UNIT
    worst = []
    for i in range(n):
        total += b[i]*V[i]
        P += V[i]*V[i]
        if i >= k:
            continue
        alpha += sigma[i]*(V[i]-b[i])
        if i+1 == k:
            require(alpha.lo <= 0 <= alpha.hi, "last multiplier")
            continue
        lam = alpha/sigma[i+1]
        require(lam.lo > 0, "not an isotonic maximum")
        theta = lam/(w*V[i])
        cap = (b[i]-one)/(w*(w+t)*V[i])
        theta_max = max(theta_max, theta.hi)
        theta_cap = min(theta_cap, cap.lo)
        worst.append(one-b[i]+(w+t)*lam)
    require((P-total).lo <= 0 <= (P-total).hi, "candidate equality")
    i = max(range(len(worst)), key=lambda j: worst[j].lo)
    require(all(j == i or y.hi < worst[i].lo for j, y in enumerate(worst)),
            "uncertain worst label")
    if side == "lower":
        require(max(e.hi for e in worst) < 0, "singleton inequality")
    elif side == "whole":
        require(worst[i].d.lo > 0, "defect derivative")
        require(6*theta_max < UNIT, "probability condition")
        vmin = min(y.lo for y in V)
        # (4/5) min(cap) min(V) > w^2 max(B)^2 / 2.
        require(8*theta_cap*vmin > 5*UNIT*(u*b[0]*b[0]).hi,
                "gap-pattern bound")
    else:
        require(worst[i].lo > 0, "no singleton obstruction")
    return k, i+1


def main():
    for n, g, k, i in CASES:
        for side, parameter in (("lower", g), ("upper", g+1), ("whole", g)):
            require(evaluate(n, parameter, side) == (k, i), (n, side))
        print(n, g, g+1, "k", k, "first singleton", i, flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
