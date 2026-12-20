"""Exact derivative checks for the second transition.

Python 3.10 or later, standard library. Run with assertions enabled.
Polynomial data are from Preprint 191. The residuals are checked here again.
No floating-point value enters any decision.
"""
from functools import lru_cache
from math import comb
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("run with assertions enabled")

P0 = (
    2083333333333375, 1541666666634167, 1190972226342317, 894841068799686,
    610310029615043, 335918622359944, 98268437220073, -66674432848877,
    -104099199109676, -36138061357634, -47785440006925, 574096452438952,
    -625769238274228, 219906128014800,
)
P1 = (
    2037037037037893, 1574074073403595, 1333333420053340, 1138541556268547,
    908894783888763, 602808412942069, 251611814678286, -247063855973621,
    211320007179848, -1757869386001856, 3154421839058041, -1478109572048294,
    -466910988006769, 482069320329485,
)



def poly_sum(a, b):
    zero = Q(0)
    result = [zero for _ in range(max(len(a), len(b)))]
    for p in (a,b):
        for i, value in enumerate(p):
            result[i] += value
    return result


def poly_product(a, b):
    result = [Q(0) for _ in range(len(a)+len(b)-1)]
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            result[i+j] += v*w
    return result


def residual(coefficients, index):
    """Numerator and denominator of (x R_i(x))' after clearing x^3."""
    if index == 0:
        multiplier = [1,-1]
        iterate = [0,1,Q(-1,2)]
        numerator = [0,2,Q(-1,2)]
        denominator = [1,-1,Q(1,4)]
    else:
        multiplier = [1,Q(-2,3)]
        iterate = [0,1,Q(-2,3)]
        numerator = [0,12]
        denominator = [9,-9,2]
    composed = [coefficients[-1]]
    for value in reversed(coefficients[:-1]):
        composed = poly_sum(poly_product(composed,iterate),[value])
    gap = poly_sum(poly_product(multiplier,composed),[-v for v in coefficients])
    derivative = [(i+1)*v for i,v in enumerate(gap)]
    value = poly_sum(numerator,poly_product(denominator,derivative))
    assert all(not v for v in value[:3])
    return value[3:], denominator


def check_residuals():
    """Bernstein signs on [0,1/2] and the two exact leading coefficients."""
    for i, row in enumerate((P0,P1)):
        prefix = [Q(1),Q(1,3)]
        polynomial = prefix + [Q(x,10**16) for x in row]
        num, den = residual(polynomial,i)
        limit = [v*Q(4,5*10**8) for v in den]
        for sign in (-1,1):
            test = poly_sum(limit,[sign*v for v in num])
            n = len(test)-1
            for j in range(n+1):
                assert sum(test[t]*comb(n-t,j-t)/2**t for t in range(j+1)) > 0
        quadratic = Q(5,24) if i == 0 else Q(11,54)
        leading, _ = residual(prefix+[quadratic],i)
        assert leading[0] == 0
        print("scalar polynomial",i,"Bernstein coefficients",2*(n+1))
    half_gap = sum(Q(b-a,10**16 * 2**i) for i,(a,b) in enumerate(zip(P0,P1)))
    assert half_gap > Q(4,10**8)


# An interval stores two integer numerators with the same denominator.
# The scale is divisible by 3, 10^16 and each grid bin count we use.
SCALE = 3 * 10**16 * 2**28


def ceil_ratio(a, b):
    return -((-a) // b)


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    def __repr__(self):
        return f"[{self.lo}, {self.hi}]/{SCALE}"

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, int):
            value = other * SCALE
            return Interval(self.lo + value, self.hi + value)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, int):
            value = other * SCALE
            return Interval(self.lo - value, self.hi - value)
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __rsub__(self, other):
        value = other * SCALE
        return Interval(value - self.hi, value - self.lo)

    def __mul__(self, other):
        if isinstance(other, int):
            if other >= 0:
                return Interval(other * self.lo, other * self.hi)
            return Interval(other * self.hi, other * self.lo)
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        if a >= 0 and c >= 0:
            return Interval(a * c // SCALE, ceil_ratio(b * d, SCALE))
        values = (a*c, a*d, b*c, b*d)
        return Interval(min(values) // SCALE, ceil_ratio(max(values), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            assert other > 0
            return Interval(self.lo // other, ceil_ratio(self.hi, other))
        assert other.lo > 0
        m = other.hi if self.lo >= 0 else other.lo
        n = other.lo if self.hi >= 0 else other.hi
        return Interval(self.lo * SCALE // m, ceil_ratio(self.hi * SCALE, n))

    def __rtruediv__(self, other):
        return Interval(other * SCALE) / self

    def cap(self, lower=0, upper=SCALE):
        return Interval(max(self.lo, lower), min(self.hi, upper))

    def positive(self):
        return Interval(max(0, self.lo), max(0, self.hi))

    def abs_max(self):
        return Interval(max(-self.lo, self.hi))

    def hull(self, other):
        return Interval(min(self.lo, other.lo), max(self.hi, other.hi))


def rat(a, b=1):
    assert b > 0
    return Interval(a * SCALE // b, ceil_ratio(a * SCALE, b))


ZERO, ONE = rat(0), rat(1)
HALF, THIRD = SCALE // 2, SCALE // 3
UNIT = Interval(0, SCALE)
EPS = rat(1, 10**8)


def polynomial(t, coefficients):
    value = ZERO
    derivative = ZERO
    for a in reversed(coefficients):
        derivative = derivative * t + value
        value = value * t + rat(a, 10**16)
    return value, derivative


def small(t):
    # Results for f0(t), D(t), h(t), and an upper bound on t F_t.
    # P0 and P1 list only the coefficients following 1 + t/3.
    assert 0 <= t.lo <= t.hi <= HALF
    p, slope = polynomial(t, P0)
    difference, dh = polynomial(t, [b-a for a,b in zip(P0, P1)])
    f = p + Interval(-2 * EPS.hi, 2 * EPS.hi)
    h = difference + Interval(-4 * EPS.hi, 4 * EPS.hi)
    K = 1 / (4 - 2*t)
    D = K - f
    dotf = t * slope + Interval(-10 * EPS.hi, 10 * EPS.hi)
    # Consequently t D' <= 10 eps and t h' <= t/15 + 20 eps.
    assert (2*K*K - slope).hi < 0
    assert (15*dh).hi <= SCALE
    assert (120*h.abs_max()).hi <= SCALE
    dot_upper = dotf + 10*EPS + (t*dh + 20*EPS).positive() + t*h.abs_max()/2
    return f, D, h, dot_upper, dotf


def large(t):
    assert HALF <= t.lo <= t.hi <= SCALE
    # The first iterate t(1-t/2) is increasing, with maximum 1/2.
    a = 1 - t/2
    left = Interval(t.lo)
    right = Interval(t.hi)
    next_t = Interval((left*(1-left/2)).lo, (right*(1-right/2)).hi).cap(0, HALF)
    v, _, _, _, dotv = small(next_t)
    f = 1/(2-t) - rat(1,2) + t/6 + (1-t)*a*a*v
    dotf = t*(1/((2-t)*(2-t)) + rat(1,6) - a*(2-3*t/2)*v) + (1-t)*(1-t)*a*dotv
    K = 1/(4-2*t)
    D = K - f
    assert (2*t*K*K-dotf).hi < 0
    return f, D, ZERO, dotf


N = 1024
assert SCALE % N == 0


def univariate_table():
    table = []
    for index in range(N):
        t = Interval(index*(SCALE//N), (index+1)*(SCALE//N))
        f, D, h, dot_upper = small(t)[:4] if index < N//2 else large(t)
        assert f.lo > SCALE//5 and (100*f).hi < 67*SCALE
        assert (100*D).lo > -17*SCALE and (100*D).hi < 5*SCALE
        assert dot_upper.lo > -SCALE//8 and (10*dot_upper).hi < 12*SCALE
        assert (f + h).lo > 0
        if index < N//2:
            assert D.lo >= 0
        table.append((f, D, h, dot_upper))
    return table


TABLE = univariate_table()


def merge(left, right):
    return tuple(x.hull(y) for x,y in zip(left, right))


@lru_cache(maxsize=None)
def block(start, length):
    if length == 1:
        return TABLE[start]
    m = length // 2
    return merge(block(start, m), block(start + m, m))


@lru_cache(maxsize=16384)
def span(start, end):
    length = 1 << ((end-start+1).bit_length()-1)
    return merge(block(start, length), block(end+1-length, length))


def shapes(t):
    assert 0 <= t.lo <= t.hi <= SCALE
    start = max(0, (t.lo*N - 1)//SCALE)
    end = min(N-1, t.hi*N//SCALE)
    return span(start,end)


def h_cost(r, u, z, x, sigma, rho, c, d, delta, hr, h, L, T, upper_r):
    """All H = partial_q F contributions after cancellation."""
    # Called only when y >= 1/3, so rho >= y^2 and lambda >= 1/3.
    S = sigma * rho
    q = u*sigma/rho
    if q.lo > THIRD:
        # If r <= 1/2 and u < 1/3 then q <= u.
        return ZERO
    q_small = q.cap(0, THIRD)
    px = ((1-x)-3*q_small*(1-2*x)).cap()
    Hx = 6*h*px
    active = S*(L+z*(q_small-d))*Hx
    if upper_r:
        # r > 1/2, so H(r,u) = 0.
        bound = active + S*Hx/r
        return bound.hull(ZERO) if q.hi >= THIRD else bound

    bounds = []
    if u.lo <= THIRD:
        # Unsaturated at both times. In particular q <= u.
        v = u.cap(0, THIRD)
        pr = ((1-r)-3*v*(1-2*r)).cap()
        Hr = 6*hr*pr
        slope_cost = (r*S/15 + 20*EPS*sigma)*c
        increment = S*r*c*(1-6*v) - 3*sigma*v*delta*(1-2*x)
        difference = 6*(hr*increment - px*slope_cost)
        bounds.append(active - T*Hr + difference)
    if u.hi >= THIRD:
        # Saturated initially but possibly not after the step.
        v = u.cap(THIRD, SCALE)
        jump = 6*(-h).positive()*(S*rho + 3*sigma*v*(-delta).positive()*(1-2*x))
        bounds.append(active - jump)
        if q.hi >= THIRD:
            bounds.append(ZERO)
    assert bounds
    return min(bounds, key=lambda bound: bound.lo)


def bounds(r, y, t, zone, upper_r):
    j = 1-y
    lam = 1-r*j
    if zone == 0:
        # y <= 1/3. Factor the possible zero of lambda by theta = y/lambda.
        theta = UNIT if lam.lo == 0 else (y/lam).cap()
        v = y*t
        u = (1-2*y+v).cap(THIRD, j.hi)
        z = j
        k = u*j/2
        gamma = (r*theta*t/2).cap(0, HALF)
        d = 1-gamma
        c = (j*(1+v)).cap(j.lo, SCALE)
        ratio = (1-2*j*gamma).cap()
        rho = (lam*ratio).cap()
        sigma = (lam+(1-lam)*gamma).cap()
        sigmaL = sigma*ratio*r*k
        # v/lambda and 2 gamma u (1-lambda)/lambda are nonnegative.
        denominator = u+2*lam*y*(1-t)+lam*lam*u
        bracket = 3*u + 6*j*(lam*j - theta*(1-t)*(1-lam)*(1-lam))/denominator
        A = j*bracket/12 + j*j*(1+d+d*d)/6
    else:
        # y >= 1/3.
        z = 2*y
        if zone == 1:
            # Write u = (1-2y) + t*(j^2/(2y) - (1-2y)).
            low = 1-2*y
            width = (low*low + y*y)/z
            v = t*width
            u = (low+v).cap(0, min(j.hi,(j*j/z).hi))
        else:
            scaled_u = t*j/z
            u = j*scaled_u
            v = 2*y-1+u
        v = v.cap(0,y.hi)
        k = (y*u).cap(0,(j*j/2).hi)
        gamma = (r*v/(2*lam)).cap(0, HALF)
        d = 1-gamma
        c = (2*y*j+2*k).cap(j.lo, SCALE-(y*y).lo)
        rho = (1-r*c).cap((y*y).lo,lam.hi)
        sigma = ((1-r)*(1-r*y)/lam + r*r*y*u/lam).cap()
        sigma = sigma.cap(max(0,(1-r*z*d).lo), (1-r*z*d).hi)
        delta = z*(u-y+gamma)
        ratio = (rho/lam).cap()
        L = r*k/lam
        sigmaL = sigma*rho*L
        A = z*((7*j-y+2*u+2*v-3*z/(lam+r*r*k)-2*k*r*(1+2*d))/(12*lam)
               + z*(1+d+d*d)/6)

    # w <= 1 is imposed at z = max(2y,j). In the z derivative it is
    # assumed at the actual z, which implies it at the lower endpoint.
    e = r*r*k
    if rho.lo and lam.lo:
        raw_w = v*(1+e/lam)/rho
        if raw_w.lo > SCALE:
            # All states in this box violate the assumed w <= 1.
            return None
        w = raw_w.cap(v.lo, SCALE)
    else:
        w = Interval(v.lo, SCALE)
    x = r*rho
    f, D, h, dot = shapes(x)
    _, Dr, hr, _ = shapes(r)
    S = sigma*rho
    T = c+z*d*rho
    # W(x,min(3q,1)) >= min(3q,1) on the active branch x <= 1/2.
    w_min = SCALE if zone == 0 else min(SCALE, (3*u*sigma/rho).lo)
    F = f+w*D+h*Interval(w_min,SCALE)
    B = z*r*ratio*rho/2
    continuation = (B-2*z*S)*F-z*S*dot
    # S*(D(x)-D(r))/r >= -10 eps sigma c.
    D_cost = (sigmaL + S*z*(w+gamma))*D - T*Dr - 10*EPS*sigma*c
    if zone == 0:
        # q >= u >= 1/3, so both H values vanish on the interior.
        H_cost = ZERO
    else:
        H_cost = h_cost(r,u,z,x,sigma,rho,c,d,delta,hr,h,L,T,upper_r)
    du = A+continuation+D_cost+H_cost

    # Here z stores only max(2y,j). Now cover all larger z with u*z <= j^2.
    smallest = r*(1-r*(1-y*y))
    all_x = Interval(max(0,smallest.lo),x.hi)
    _, Dz, hz, max_dot = shapes(all_x)
    deficit = (-Dz).positive()
    max_F = 1/(4-2*all_x) + (1-v)*deficit + hz.positive()
    tilt = 2*max_F+max_dot+rat(1,20)+(1+gamma)*deficit
    assert tilt.lo > 0
    denom = 2*lam + r*r*j*j
    slope = 1+d+d*d
    if zone < 3:
        a = lam*j*j/denom
        # A vanishing lower bound on lambda can only occur in zone zero,
        # where the omitted v-term is nonnegative.
        b = v*(7*j-y+2*u)/(12*lam) + y/3 if lam.lo else y/3
        dz = a+b+2*k*slope/3 - d*rho*rho*max_F - S*u*tilt
        scaled = dz/j
    else:
        # Combine d K(r) with the leading terms before dividing by j.
        U = scaled_u
        base = (6-4*r - (16-4*r)*j + U*(1+4*j+2*u+3/(2-r)*r))/(12*lam)
        gain = d*r*(2*y+z*U)*(1+rho)/(4-2*r)
        loss = d*rho*rho*(2-U)*deficit + S*U*(tilt+6*hz.positive())
        scaled = lam*j/denom + base + U*z*slope/3 + gain-loss
    return du, scaled


def rectangles(zone, upper_r):
    y = (Interval(0, THIRD), Interval(THIRD, HALF),
         Interval(HALF, 3*SCALE//4), Interval(3*SCALE//4,SCALE))[zone]
    r = Interval(HALF, SCALE) if upper_r else Interval(0,HALF)
    # The r = 1/2 boundary uses the lower branch. The upper branch
    # only needs to contain limits from r > 1/2.
    stack = [((r,y,UNIT), 0)]
    count = skipped = deepest = 0
    min_u = min_z = SCALE
    while stack:
        box, depth = stack.pop()
        result = bounds(*box,zone,upper_r)
        if result is None:
            skipped += 1
            continue
        u_bound, z_bound = result
        if u_bound.lo > SCALE//32 and z_bound.lo > SCALE//16:
            count += 1
            min_u = min(min_u,u_bound.lo)
            min_z = min(min_z,z_bound.lo)
            deepest = max(deepest,depth)
            continue
        if depth >= 48:
            raise AssertionError((zone, upper_r, box, result))
        weights = (4, 8, 1)
        axis = max(range(3), key=lambda i: weights[i]*(box[i].hi-box[i].lo))
        s = box[axis]
        mid = (s.lo+s.hi)//2
        assert s.lo < mid < s.hi
        for piece in (Interval(s.lo,mid),Interval(mid,s.hi)):
            stack.append((box[:axis]+(piece,)+box[axis+1:],depth+1))
    print("box",zone,int(upper_r),"certified",count,"infeasible",skipped,
          "max depth",deepest,"scaled margins",min_u,min_z,flush=True)
    return count,skipped,min_u,min_z


if __name__ == "__main__":
    check_residuals()
    print("univariate",N,"scale",SCALE,flush=True)
    results = [rectangles(zone, upper_r) for zone in range(4)
               for upper_r in (False,True)]
    print("TOTAL",sum(s[0] for s in results),sum(s[1] for s in results),
          "margins",min(s[2] for s in results),min(s[3] for s in results))
    print("PASS: d_u Phi > 1/32 and d_z Phi / j > 1/16 on smooth intervals")
