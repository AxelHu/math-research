"""Rational enclosures for the scalar example. Only the standard library is used."""
from fractions import Fraction as F
from math import isqrt


def logarithm_near_one(x):
    """For 1 <= x <= 2, use log x = 2 atanh((x-1)/(x+1))."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    power = t
    lower = F(0)
    for j in range(25):
        lower += 2 * power / (2*j + 1)
        power *= t*t
    return lower, lower + 2 * power / (51 * (1 - t*t))


def scale(a, factor):
    values = [factor*x for x in a]
    return min(values), max(values)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def ratio(a, b):
    assert b[0] > 0
    values = [x/y for x in a for y in b]
    return min(values), max(values)


def log(x):
    x = F(x)
    assert x > 0
    shift = 0
    while x < 1:
        shift -= 1
        x *= 2
    while x > 2:
        shift += 1
        x /= 2
    return plus(logarithm_near_one(x), scale(logarithm_near_one(F(2)), shift))


def entropy(t):
    return plus(scale(log(t), -t), scale(log((1-t)/3), t-1))


def cost(t):
    kl = plus(scale(log(t/F('0.7')), t), scale(log((1-t)/F('0.3')), 1-t))
    return ratio(kl, log(3))


def order(t):
    return ratio(log(3*t/(1-t)), log(7))


def enclose(label, interval, lower, upper):
    assert F(lower) < interval[0] <= interval[1] < F(upper)
    print(f'{lower} < {label} < {upper}')


left = F('0.609089767923818')
right = F('0.609089767923819')
assert F(1, 4) < left < right < F('0.7')
assert entropy(left)[0] > log(3)[1]
assert entropy(right)[1] < log(3)[0]
print(f'{left} < t < {right}')
# The order increases in t. The cost decreases on this interval since t < 0.7.
q = order(left)[0], order(right)[1]
phi = cost(right)[0], cost(left)[1]
enclose('q_*', q, '0.792482633534', '0.792482633535')
enclose('D_1', ratio(entropy(F('0.7')), log(3)), '0.856032649876', '0.856032649877')
enclose('D_0', ratio(log(4), log(3)), '1.261859507142', '1.261859507143')
enclose('phi(1)', phi, '0.017056830176', '0.017056830177')
enclose('x_+ image', plus((1, 1), phi), '1.017056830176', '1.017056830177')
enclose('D_{1/2} image', plus((1, 1), scale(phi, -1)), '0.982943169823', '0.982943169824')

# (sqrt(.7) + 3 sqrt(.1))^2 = (8 + 3 sqrt(7))/5.
unit = 10**18
root = isqrt(7 * unit**2)
assert root**2 < 7 * unit**2 < (root+1)**2
low = (8 + 3*F(root, unit))/5
high = (8 + 3*F(root+1, unit))/5
source = ratio((log(low)[0], log(high)[1]), log(3))
enclose('D_{1/2} source', source, '1.055168855142', '1.055168855143')
