"""Finite independent examples for Sections 21 and 22.

The scalar dual functions below are quadratic with jumps of their derivative.
Their truncations use the proposed power correction.  The checks compare
tilted heights, primary supports, the two terms in the convexity estimate,
and a separate rational model for the prescribed-count construction.
No infinite-dimensional or limiting assertion depends on this test.
"""

from fractions import Fraction as Q
from itertools import product
from math import cos, hypot, sin, sqrt

FIRST = 0.024
BLOCKS = 12
TOPS = [FIRST * 2**(-i) for i in range(BLOCKS)]
ENDS = TOPS + [TOPS[-1]/2]
AXES = [(cos(0.09*sin(3*i+1)), sin(0.09*sin(3*i+1))) for i in range(BLOCKS)]
FOLDS = [(0.75*t, t/20) for t in TOPS]
START = ENDS[-1]/100
RADIUS = 0.03
CURVE = 0.80
DELTA = 0.075


def dot(v, w):
    return v[0]*w[0] + v[1]*w[1]


def vector(a, v):
    return a*v[0], a*v[1]


def minus(v, w):
    return v[0]-w[0], v[1]-w[1]


def scalar(s):
    """Value and right derivative of one untruncated scalar dual."""
    t = max(0., s-START)
    value = -START/100 + RADIUS*t + CURVE*t*t/2
    deriv = RADIUS + CURVE*t if s >= START else 0.
    for knot, jump in FOLDS:
        if s >= knot:
            value += jump*(s-knot)
            deriv += jump
    return value, deriv


def scalar_cost(s):
    u, _ = scalar(s)
    return hypot(s, u)


KNOT_COSTS = [scalar_cost(t) for t in ENDS]


def gap(i):
    upper, lower = ENDS[i+1], ENDS[i+2]
    x = 0.6*KNOT_COSTS[i+1]
    y = invert(x)
    return (height(y)-height(lower))/(12*KNOT_COSTS[i+1])


def invert(t):
    left, right = START, FIRST*3
    assert scalar_cost(left) <= t <= scalar_cost(right)
    for _ in range(62):
        mid = (left+right)/2
        if scalar_cost(mid) <= t:
            left = mid
        else:
            right = mid
    return right


def height(t):
    u, derivative = scalar(t)
    return t*derivative-u


def correction(s, power):
    return (DELTA*s)**power/power, DELTA**power*s**(power-1)


def candidate(v, i, power):
    axis = AXES[i]
    t = dot(v, axis)
    s = sqrt((dot(v, v)+3*t*t)/4)
    angle_grad = ((v[0]+3*t*axis[0])/(4*s),
                  (v[1]+3*t*axis[1])/(4*s))
    u, derivative = scalar(min(s, TOPS[i]))
    if s > TOPS[i]:
        w, dw = correction(s-TOPS[i], power)
        u += derivative*(s-TOPS[i])+w
        derivative += dw
    return u, vector(derivative, angle_grad)


def dual(v, power):
    r = hypot(*v)
    base, deriv = correction(r, power)
    choices = [(2*base, vector(2*deriv/r, v))]
    choices.extend(candidate(v, i, power) for i in range(BLOCKS))
    return max(choices, key=lambda p: p[0])


def primary_checks(power):
    checks = 0
    for i, top in enumerate(TOPS):
        axis = AXES[i]
        for j in range(17):
            t = top*(16+j)/32
            v = vector(t, axis)
            exact, _ = scalar(t)
            assert exact >= 2*correction(t, power)[0]
            for k in range(BLOCKS):
                candidate_value, _ = candidate(v, k, power)
                assert candidate_value <= exact+3e-15*t
                if k == i:
                    assert abs(candidate_value-exact) <= 3e-15*t
                checks += 1
    return checks


def arc_checks():
    count = 0
    for i in range(BLOCKS-1):
        bottom, top = ENDS[i+2], ENDS[i+1]
        radial_loss = scalar(top)[1]-scalar(bottom)[1]
        excess = radial_loss-(height(top)-height(bottom))/top
        assert excess >= 2*gap(i) > 0
        for j in range(i+2, BLOCKS):
            start_hi = ENDS[j]
            angular = (1+dot(AXES[i], AXES[j]))/2
            value = scalar(top)[0] - (top*angular*scalar(start_hi)[1]
                                      - height(start_hi))
            assert value >= top*gap(i)
            count += 1
    return count


def envelope_checks(power):
    values = []
    for k, t in enumerate(TOPS):
        for j in range(11):
            angle = 0.54*sin(k+2.13*j)
            v = vector(t*(0.57+0.04*j), (cos(angle), sin(angle)))
            value, y = dual(v, power)
            cost = hypot(hypot(*v), value)
            target = height(invert(cost*(1+1e-13)))
            reached = dot(v, y)-value
            assert reached <= target+1e-14*cost
            values.append((v, value, y))
    least = float("inf")
    for (v, value, y), (w, other, _) in product(values, repeat=2):
        d = minus(w, v)
        size = hypot(*d)
        if not size:
            continue
        error = other-value-dot(y, d)
        assert error >= -1e-14*size
        least = min(least, error/size**power)
    assert least > 0
    return len(values), len(values)*(len(values)-1), least


def orthant_costs():
    """Exact costs of the m-form orthant cuts, with f=(x^2+A^2)/2."""
    count = equal = 0
    for ell in range(1, 8):
        for a_int, x_int in product(range(6), repeat=2):
            a, x = Q(a_int, 100), Q(x_int, 100)
            if not (a or x):
                continue
            z = (a*a+x*x)/2
            squared = x*x+a*a+z*z
            optimal = 1/(1+squared)
            cost_squared = squared/(1+squared)
            for active in range(1, ell+1):
                for ratio in [Q(0), Q(1, 3), Q(1), Q(3, 2)]:
                    for multiplier in [optimal, Q(1), Q(99, 100)]:
                        alpha = [Q(0)]*active
                        alpha += [ratio*multiplier*a]*(ell-active)
                        assert sum(alpha) < 1
                        grad_squared = sum((multiplier*a-c)**2 for c in alpha)
                        value = ((1-multiplier)**2
                                 + multiplier**2*(x*x+z*z) + grad_squared)
                        assert value >= cost_squared
                        if active == 1 and ratio == 1 and multiplier == optimal:
                            assert value == cost_squared
                            equal += 1
                        count += 1
    return count, equal


def main():
    print("additional nonadjacent gaps", arc_checks())
    for power in [2, 3, 4]:
        print("power", power, "primary comparisons", primary_checks(power))
        n, n_pairs, least = envelope_checks(power)
        print("tilted heights", n, "support gaps", n_pairs,
              "least quotient in this sample", format(least, ".8g"))
    n, equal = orthant_costs()
    print("rational orthant costs", n, "prescribed exact equalities", equal)
    print("PASS")


if __name__ == "__main__":
    main()
