#!/usr/bin/env python3
"""First returns of decreases in the active-order maximum.

All comparisons use integers or rational bounds. The first-return
certificate and the frequency enclosures require only the standard library.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

S = 3 * 10**24
BASE = 2 * 10**24
STEP = BASE + 1
P = 10**82
M = ((-9101869462570653042887969, S, 0),
     (-1990257613609791765733082, -7301493916707529924362616, S),
     (-2361378316344351446265699, -6734194670592733164842827, -10577614682914138079965856))
GRID = tuple(product(range(-4, 5), repeat=3))
BINARY = tuple(product((0, 1), repeat=3))
DELTAS = tuple(product(range(-1, 3), repeat=3))
ZERO = (0, 0, 0)
TOP = (100*S,)*3
GAP_WITNESSES = {
    13: 546, 23: 809, 32: 1345, 33: 100810, 35: 193,
    36: 300, 39: 637943, 45: 371, 49: 7412, 52: 213964,
    62: 1458, 67: 619022, 68: 1202, 71: 9584, 72: 121,
    75: 1127, 80: 251422, 81: 1377, 84: 70939, 85: 23240,
    98: 1565, 103: 20160, 107: 689, 108: 5373, 120: 2419,
    130: 416, 143: 3643, 152: 1481311, 153: 303970, 175: 38893,
    188: 939, 215: 145019, 250: 414092,
}


GAP_CENTERS = {
    13: 1251682801903, 23: 980003949673, 32: 942861226902,
    33: 27189342394, 35: 795074813286, 36: 1297644334577,
    39: 2382365154, 45: 2196804365743, 49: 36508517965,
    52: 8546404534, 62: 1430079653746, 67: 2294774161,
    68: 740720423662, 71: 47217648711, 72: 610248425695,
    75: 1150526872576, 80: 1894320384, 81: 259468219629,
    84: 18674621509, 85: 57373226360, 98: 286952129456,
    103: 30154235605, 107: 1431053037514, 108: 127511815194,
    120: 283258979383, 130: 585796056713, 143: 752747289503,
    152: 320558830, 153: 1505510705, 175: 74347508714,
    188: 110759029100, 215: 16298953832, 250: 1948589446,
}


def center(interval, scale):
    a, b = interval
    n = round((a+b)*scale/2)
    assert 2*n-1 < 2*scale*a <= 2*scale*b < 2*n+1
    return n


# Endpoint certificates for the positive roots, in order of addition.
# Each interval extends one unit in the final decimal place to the right.
ROOTS = (
    '3.033956487523551014295989759893122955748032561842627777210270706673194602453152222392967571150574',
    '1.99495396355812368270462069326595429734500745702422235351465168007799399527013783622090574925',
    '1.9774578027087194299540523714244443302502146756799255121291754976935348118551446730240265',
)
RETURNS = (
    16909451355764255089302014767890441412808306122920615259726,
    4616547338757342435538527870899209978623482539148498558331,
    612868913765622806762403234510703952926499679554892854559,
)
FINE = 10**115


def down(x):
    return Q(x*FINE//1, FINE)


def up(x):
    return -down(-x)


def number(x):
    return Q(x), Q(x)


def add(*args):
    return sum(a for a, _ in args), sum(b for _, b in args)


def neg(x):
    return -x[1], -x[0]


def mul(x, y):
    products = [a*b for a in x for b in y]
    return min(products), max(products)


def div(x, y):
    assert 0 < y[0]
    return mul(x, (1/y[1], 1/y[0]))


def norm(x):
    return max(abs(x[0]), abs(x[1]))


@lru_cache(maxsize=None)
def logarithm(x):
    """Enclose log x after inversion and reduction by powers of two."""
    assert x > 0
    if x < 1:
        return neg(logarithm(1/x))
    if x > 2:
        return add(logarithm(x/2), logarithm(Q(2)))
    v = (x-1)/(x+1)
    q = v*v
    assert 0 <= q <= Q(1, 9)
    a, b, s, t = down(v), up(v), Q(0), Q(0)
    for j in range(130):
        s = down(s + a/(2*j+1))
        t = up(t + b/(2*j+1))
        a, b = down(a*q), up(b*q)
    return 2*s, 2*up(t+b/(261*(1-q)))


def log_interval(x):
    return logarithm(x[0])[0], logarithm(x[1])[1]


def vector_product(x, y):
    return tuple(add(mul(x[i], y[j]), neg(mul(x[j], y[i])))
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def determinant(rows):
    crossed = vector_product(rows[1], rows[2])
    return add(*(mul(x, y) for x, y in zip(rows[0], crossed)))


def constants():
    one = number(1)
    counts = [one]
    entropy = number(0)
    slopes = []
    for r, text in zip((3, 2, 1), ROOTS):
        a = Q(text)
        b = a + Q(1, 10**len(text.split('.')[1]))
        assert 0 <= entropy[0] <= entropy[1]
        assert 1 < a < b
        assert logarithm(a)[1]+entropy[1] < 1+1/(r*a)
        assert logarithm(b)[0]+entropy[0] > 1+1/(r*b)
        z = a, b
        mass = add(*counts)
        rz = mul(number(r), z)
        factor = div(mul(rz, z), add(one, rz))
        slopes.append([add(z, mul(factor, add(log_interval(div(c, mass)), entropy)))
                       for c in counts])
        counts.append(mul(mass, z))
        lo = logarithm(1+b)[0] + (entropy[0]-b*logarithm(b)[1])/(1+b)
        hi = logarithm(1+a)[1] + (entropy[1]-a*logarithm(a)[0])/(1+a)
        entropy = down(lo), up(hi)

    (x,), (y, z), last = slopes
    matrix = ((neg(x), one, number(0)), (neg(y), neg(z), one),
              tuple(neg(add(one, a)) for a in last))
    columns = [vector_product(matrix[i], matrix[j]) for i, j in ((1, 2), (2, 0), (0, 1))]
    det = determinant(matrix)
    assert det[1] < 0
    assert all(sum(map(norm, row)) < -det[1]*Q(47, 100) for row in zip(*columns))
    assert all(sum(map(norm, row)) < 7 for row in matrix)
    alpha = tuple(div(c, add(*counts)) for c in counts[:3])
    numerators = tuple(center(x, P) for x in alpha)
    assert all(0 < a < P for a in numerators)
    rounded = tuple(tuple(center(c, S) for c in row) for row in matrix)
    assert rounded == M
    assert all(sum(map(abs, row)) < 7*S for row in rounded)
    print('alpha rounded', numerators, 'denominator', P)
    print('scaled rows', rounded, 'denominator', S)
    return numerators, alpha


def small_translations(alpha):
    vectors = []
    for n in RETURNS:
        v = []
        for a, b in alpha:
            k = round(n*(a+b)/2)
            interval = (n*a-k, n*b-k)
            assert norm(interval) < Q(2, 10**19)
            v.append(interval)
        vectors.append(v)
    det = determinant(vectors)
    assert det[1] < -Q(1, 10**59) or det[0] > Q(1, 10**59)
    print('three independent translations, norm < 2e-19 and |det| > 1e-59')


def dot(x, y):
    return x[0]*y[0] + x[1]*y[1] + x[2]*y[2]


def weight(v):
    return 2*v[0] + v[1] + v[2]


def change(h, z):
    return dot(M[0], z), dot(M[1], z), dot(M[2], z) + S*h


def plus(a, b):
    return a[0]+b[0], a[1]+b[1], a[2]+b[2]


def le(x, y):
    return x[0] <= y[0] and x[1] <= y[1] and x[2] <= y[2]


def floors(alpha, h):
    if h == 0:
        return ZERO
    if h < 0:
        return tuple(-x-1 for x in floors(alpha, -h))
    qr = [divmod(v*h, P) for v in alpha]
    assert all(h < r < P-h for _, r in qr)
    return tuple(q for q, _ in qr)


def separation(alpha):
    """For each time difference check all 26^3 possible shift differences.

    Since the charge difference is integral we can reduce modulo BASE.
    A nonzero multiple of BASE has size at least BASE. A zero residue
    is allowed only at identical physical prefixes.
    """
    least = [BASE]*3
    for h in range(252):
        a, b, c = floors(alpha, h)
        assert a+b+c+39 <= 130
        for x in range(a-12, a+14):
            for y in range(b-12, b+14):
                d = M[0][0]*x + S*y
                r = d % BASE
                if r:
                    least[0] = min(least[0], r, BASE-r)
                else:
                    assert x == 0
                d2 = M[1][0]*x + M[1][1]*y
                d3 = M[2][0]*x + M[2][1]*y + S*h
                for z in range(c-12, c+14):
                    r = (d2+S*z) % BASE
                    if r:
                        least[1] = min(least[1], r, BASE-r)
                    else:
                        assert x == y == 0
                    r = (d3+M[2][2]*z) % BASE
                    if r:
                        least[2] = min(least[2], r, BASE-r)
                    else:
                        assert x == y == z == 0
    assert min(least) > 1000
    print('least nonzero residues', least)


def ceil_div(x, d):
    return -((-x)//d)


def quantum(d, u):
    return sum(max(0, ceil_div(x-y, STEP)) for x, y in zip(d, u))


def splits(n):
    for x in range(n+1):
        for y in range(n+1-x):
            yield x, y, n-x-y


def drop_boxes():
    """Q0(u,0) = J and Q1(u,z) >= J+2 for all 729 shifts."""
    data = [(change(1, v), weight(v)) for v in GRID]
    boxes = []
    moves = (ZERO, (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0))
    for J in range(5):
        cuts = []
        for v in moves:
            d, c = change(1, v), weight(v)
            for k in splits(J+1-c):
                cuts.append(tuple(x-STEP*y for x, y in zip(d, k)))
        cuts.sort(key=lambda b: sum(max(-J*STEP, x) for x in b))
        corners = [TOP]
        for b in cuts:
            kept = []
            new = []
            for t in corners:
                if not le(b, t):
                    kept.append(t)
                    continue
                for i in range(3):
                    v = t[:i]+(b[i]-1,)+t[i+1:]
                    if quantum(ZERO, v) <= J:
                        new.append(v)
            for v in sorted(new, key=sum, reverse=True):
                if not any(le(v, t) for t in kept):
                    kept.append(v)
            corners = kept
        for t in corners:
            assert quantum(ZERO, t) == J
            assert all(c + quantum(d, t) >= J+2 for d, c in data)
            lo = tuple(-STEP * max(0, ceil_div(-v, STEP)) for v in t)
            assert le(lo, t)
            boxes.append((lo, t))
        print('drop charge', J, 'surviving corners', len(corners))
    a = -M[1][0]
    b = -M[2][0]
    expected = [
        (ZERO, (S-1, S-1, S-STEP-1)),
        ((0, -STEP, 0), (S-STEP-1, -1, S-b-1)),
        ((0, -STEP, 0), (S-STEP-1, -a-1, S-STEP-1)),
        ((0, 0, -STEP), (S-STEP-1, S-STEP-1, S-2*STEP-1)),
        ((-STEP, 0, 0), (-1, S-1, S-b-1)),
    ]
    assert sorted(boxes) == sorted(expected)
    return expected


def four_step_boxes():
    """No net gain at lag four forces just one rectangular box.

    The move (1, 1, 1) avoids at least one unit of charge when J > 0.
    At J = 0, (0,0,1) needs charges (0,2,1), and (0,1,1) needs
    (2,0,0). Both requirements are then sufficient.
    """
    p = (1, 1, 1)
    assert weight(p) == 4 and max(change(4, p)) <= -2*STEP
    third = (0, 0, 1)
    last = (0, 1, 1)
    size = 4*S + M[2][2]
    assert S-STEP < size < STEP < S < 2*STEP
    assert change(4, third) == (0, S, size)
    x, y, z = change(4, last)
    assert x == S and y < 0 and z < 0
    t = (S-STEP-1, S-STEP-1, size-1)
    for h, minimum, witness in (
        (0, 0, ZERO), (1, 1, ZERO), (2, 3, ZERO), (3, 3, third), (4, 4, p)
    ):
        assert all(weight(v)+quantum(change(h, v), t) >= minimum for v in GRID)
        if h != 1:
            assert weight(witness)+quantum(change(h, witness), ZERO) == minimum
    mid = (0, 0, S-STEP)
    t0 = (t[0], t[1], S-STEP-1)
    assert quantum(change(1, ZERO), mid) == 1
    assert quantum(change(1, ZERO), ZERO) == 2
    print('four-step ties force a midpoint deficit of one')
    return [(ZERO, t0), (mid, t)]


def subtract(box, cut):
    """Return disjoint pieces of box outside cut, and the intersection."""
    lo, hi = box
    a, b = cut
    if not le(lo, b) or not le(a, hi):
        return [box], None
    kept = []
    x, y = list(lo), list(hi)
    for i in range(3):
        if x[i] < a[i]:
            v = y.copy()
            v[i] = a[i]-1
            kept.append((tuple(x), tuple(v)))
            x[i] = a[i]
        if y[i] > b[i]:
            v = x.copy()
            v[i] = b[i]+1
            kept.append((tuple(v), tuple(y)))
            y[i] = b[i]
    return kept, (tuple(x), tuple(y))


def volume(box):
    (a, b, c), (x, y, z) = box
    return (x-a+1)*(y-b+1)*(z-c+1)


def disjoint_union(boxes):
    result = []
    for box in boxes:
        add = [box]
        for cut in result:
            add = [v for b in add for v in subtract(b, cut)[0]]
        result.extend(add)
    return result


def returns(alpha, boxes):
    # h = 0 tests uniqueness of the winner at a drop.
    for z in DELTAS:
        if z == ZERO:
            continue
        v = change(0, z)
        for a, b in boxes:
            for c, d in boxes:
                assert not (le(plus(a, v), d) and le(c, plus(b, v)))
    remain = disjoint_union(boxes)
    total = sum(map(volume, remain))
    result = {}
    for h in range(1, 251):
        before = sum(map(volume, remain))
        offset = floors(alpha, h)
        removed = 0
        for delta in DELTAS:
            v = change(h, plus(offset, delta))
            if max(map(abs, v)) > S+STEP:
                continue
            for a, b in boxes:
                cut = plus(a, v), plus(b, v)
                holes = []
                for box in remain:
                    rest, hit = subtract(box, cut)
                    holes.extend(rest)
                    if hit:
                        removed += volume(hit)
                remain = holes
        assert before == removed + sum(map(volume, remain))
        if removed:
            result[h] = removed
    assert not remain and sum(result.values()) == total
    assert result.keys() == GAP_WITNESSES.keys()
    print('first return lengths', sorted(result))
    return result


def gain(alpha, h):
    """A 12-shift lower bound on N(T+h)-N(T). Here h may be negative."""
    best = None
    origin = floors(alpha, h)
    for delta in product((0, 1), (0, 1, 2), (0, 1)):
        z = plus(origin, delta)
        error = sum(map(abs, z))
        cost = weight(z)
        for i, a in enumerate(change(h, z)):
            k = max(0, ceil_div(a, BASE))
            if a == BASE*k:
                assert not any(z[:i+1])
            else:
                assert a + error < BASE*k
            cost += k
        if best is None or best < h-cost:
            best = h-cost
    return best


def binary_score(alpha, T, with_winners=False):
    """An integer phase witness with margin greater than 1e-6."""
    f, p = zip(*(divmod(T*x, P) for x in alpha))
    if any(min(x, P-x) <= T+P//10**6 for x in p):
        return None
    error = 3*P + 7*S*T
    margin = S*P//10**6
    costs = {}
    for n in BINARY:
        x = tuple(P*k-v for k, v in zip(n, p))
        cost = weight(n)
        for row in M:
            a = dot(row, x) - S*P
            k = max(0, ceil_div(a, BASE*P))
            if a+error+margin >= k*BASE*P:
                return None
            if k and (k-1)*BASE*P+error+margin >= a:
                return None
            cost += k
        costs[n] = cost
    best = min(costs.values())
    if with_winners:
        return {n for n in BINARY if costs[n] == best}
    return T-weight(f)+4-best


EXTRA_PHASES = (
    705, 913, 914, 940, 981, 1020, 1021, 1173, 1566, 1806,
    1877, 1913, 1947, 1949, 1982, 1987, 2018, 2023, 2072, 2089,
    2092, 2102, 2244, 2351, 3136, 3172, 7418, 7428, 11054, 12489,
    20549, 28353, 28544, 34079, 139829,
)


def check_witnesses(alpha):
    @lru_cache(maxsize=None)
    def score(t):
        return binary_score(alpha, t)

    for h, start in GAP_WITNESSES.items():
        values = [score(t) for t in range(start, start+h+2)]
        assert None not in values
        drops = [k for k in range(h+1) if values[k+1] < values[k]]
        assert drops == [0, h]
    print('strict first-return witnesses', len(GAP_WITNESSES))
    for t, champion in ((121, ZERO), (371, (0, 0, 1)), (1458, (0, 1, 0))):
        assert score(t+1) == score(t)-1
        assert binary_score(alpha, t, with_winners=True) == {champion}
        print('unique champion before a decrease', champion, 'at phase', t)

    for word in ((-1, 0, 1, 0), (0, -1, 1, 0)):
        for t in range(100, 15000):
            vs = [score(t+j) for j in range(5)]
            if None not in vs and tuple(y-x for x, y in zip(vs, vs[1:])) == word:
                print('four-step tie', word, 'at phase', t)
                break
        else:
            raise AssertionError(('missing tie', word))

    starts = (*range(100, 501), *EXTRA_PHASES)
    profiles = []
    for h in range(1, 251):
        low, high = gain(alpha, h), -gain(alpha, -h)
        seen = {}
        for t in starts:
            a, b = score(t), score(t+h)
            if a is not None and b is not None:
                seen.setdefault(b-a, t)
        assert set(seen) == set(range(low, high+1)), (h, low, high, seen)
        profiles.append((low, high))
    assert profiles[:5] == [(-1, 1), (-1, 2), (0, 3), (0, 3), (1, 4)]
    print('sharp increment intervals h=1..250')
    for i in range(0, 250, 10):
        print(f'{i+1:3}-{i+10:3}', ' '.join(f'[{a},{b}]' for a, b in profiles[i:i+10]))
    for delta in (0, 1):
        for t in range(100, 10001):
            vs = [score(t+j) for j in range(4)]
            if None not in vs and all(vs[j+1]-vs[j] == delta for j in range(3)):
                print('three consecutive increments', delta, 'at phase', t)
                break
        else:
            raise AssertionError(('missing run', delta))


def enclosure(x, digits=17):
    base = 10**digits
    lo = x[0]*base//1
    hi = -((-x[1]*base)//1)
    def show(v):
        return f'{v//base}.{v%base:0{digits}d}'
    return f'[{show(lo)}, {show(hi)}]'


def measure_bounds(alpha, boxes, visits, ties):
    """Transport from the orbit group to the whole torus with certified error."""
    pad = S//10**17
    assert Q(pad, S) == Q(1, 10**17)
    assert Q(1000+130, S)+Q(7*3, 10**19) < Q(pad, S)
    assert Q(47, 100)*Q(S+STEP+2*pad, S) < 1

    def size(expansion, domain=boxes):
        extended = []
        for a, b in domain:
            lo = tuple(x-expansion for x in a)
            hi = tuple(x+expansion for x in b)
            assert le(lo, hi)
            extended.append((lo, hi))
        return Q(sum(map(volume, disjoint_union(extended))), S**3)
    error = alpha[0][1]*(size(pad)-size(-pad))
    assert 0 < error < Q(1, 10**17)
    p = add(mul(alpha[0], number(size(0))), (-error, error))
    assert Q('0.0155598500025593') < p[0] <= p[1] < Q('0.0155598500025596')
    slope = add(number(1), neg(alpha[0]), neg(alpha[0]), neg(alpha[1]), neg(alpha[2]))
    print('one-step boundary error bound', enclosure((error, error), 20))
    print('frequency of decreases', enclosure(p))
    print('frequency of flat steps', enclosure(add(number(1), neg(slope), neg(p), neg(p))))
    print('frequency of increases', enclosure(add(slope, p)))
    print('mean gap between decreases', enclosure(div(number(1), p), 13))
    for word, box in zip(((-1, 0, 1, 0), (0, -1, 1, 0)), ties):
        edge = alpha[0][1]*(size(pad, [box])-size(-pad, [box]))
        rate = add(mul(alpha[0], number(size(0, [box]))), (-edge, edge))
        assert rate[0] > 0 and rate[1]-rate[0] < Q(1, 10**17)
        print('frequency of four-step tie', word, enclosure(rate, 18))
    print('h  uniform frequency of a decrease followed by first return at h')
    lower, upper = Q(0), Q(0)
    for h, v in visits.items():
        pad_h = (h+1)*error
        interval = add(mul(alpha[0], number(Q(v, S**3))), (-pad_h, pad_h))
        assert interval[0] > 0
        assert interval[1]-interval[0] < Q(5, 10**15)
        estimate = Q(GAP_CENTERS[h], 10**15)
        assert norm(add(interval, number(-estimate))) < Q(2, 10**15)
        lower += h*interval[0]
        upper += h*interval[1]
        print(f'{h:3}', enclosure(interval, 16))
    assert lower <= 1 <= upper


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    alpha, precise = constants()
    small_translations(precise)
    separation(alpha)
    boxes = drop_boxes()
    visits = returns(alpha, boxes)
    check_witnesses(alpha)
    measure_bounds(precise, boxes, visits, four_step_boxes())
    print('TABLE_DIFFERENCES_PASS')


if __name__ == '__main__':
    main()
