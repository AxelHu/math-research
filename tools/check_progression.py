"""Exact bounds for cos(pi M) using integer Chebyshev polynomials.

Each row gives N, b, then the estimated interior contacts followed by q,
all on the scale D. The seeds need not be trusted. Integer calculations
prove q/D <= cos(pi M) <= (q+1)/D. Only the display uses floating point.
"""

from math import acos, comb, cos, factorial, gcd, pi, sin
from cmath import phase

D = 10**18
CASES = [
    (1, 3, [655888561429479124, -282230442326017413]),
    (1, 3, [854599648667418879, 268082359234930429, -363908016642149878]),
    (1, 3, [921246170275464907, 578564535495496644, 58389736938125609, -401406107272727237]),
    (1, 3, [950882582039692983, 730444433655999557, 367033860517780081, -65014853474471938, -422792103085600649]),
    (2, 5, [872096602184113411, 537008344932641098]),
    (2, 5, [942282892172952857, 729548227344378536, 463622099285848044]),
    (2, 5, [967777477190282754, 844689838805402908, 636569405471823398, 425277209316274960]),
    (2, 5, [979554737089266754, 900453129269648285, 761699085218098377, 575622067147223391, 401999347599067300]),
    (2, 7, [931807710098999013, 657939579391039242]),
    (2, 7, [973642949324283698, 841520038282587475, 644942991314485246]),
    (2, 7, [986204775274309362, 915800156799903511, 789202493247940395, 639039492823980697]),
    (2, 7, [991546385612504675, 948124883047685923, 868600435444434991, 756610539722377348, 635677821862942328]),
    (2, 9, [817324761594822088, 601781775837662957]),
    (2, 9, [870230798646745736, 717751435807680764, 564383569188545225]),
    (2, 9, [892087803701943510, 792892837929393895, 662212796428962464, 546722390557227775]),
    (2, 9, [903673713949521751, 831884483747537703, 738152324090303256, 628665502133606823, 536583601057437336]),
    (2, 11, [876848215038732327, 672931497720003839]),
    (2, 11, [915850570941995299, 798800529878165899, 665556768716113791]),
    (2, 11, [930217600015824820, 857274174269083547, 760098395519843741, 662434271883341392]),
    (2, 11, [937545930643331439, 885637879158386726, 818260782030484440, 737595169956509401, 660718217262773088]),
    (2, 13, [789746148754871827, 631004463333374628]),
    (2, 13, [830408313584884570, 713856147846821932, 606528635126104361]),
    (2, 13, [847356822895375498, 769342127093342587, 674332344940445884, 595516041645470646]),
    (2, 13, [856428443283924875, 798650078125444665, 728785470398446119, 651321494962017903, 589353683715419083]),
    (3, 13, [909741849735341466, 812873835223368043]),
    (3, 13, [935521492396125311, 862889569718876730, 790391593493723205]),
    (3, 13, [946553178950069854, 899062217833811546, 834915404309019985, 779244948471706016]),
    (3, 13, [952461604726016044, 918091525019100785, 872098420419930116, 817565326747175198, 772713903748968180]),
]


def det(rows):
    """Small matrices only (order <= 5)."""
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]))


def chebyshev_basis(n, b, k):
    """Ascending coefficients of D**d * T_m(y/D) for m=n,...,n+kb."""
    d = n + k*b
    a, c = [1], [0, 1]
    for m in range(1, d+1):
        if m >= n and (m-n) % b == 0:
            yield [x * D**(d-j) for j, x in enumerate(c)] + [0] * (d-m)
        following = [0] + [2*x for x in c]
        for j, x in enumerate(a):
            following[j] -= x
        a, c = c, following


def evaluate(polynomial, y):
    result = 0
    for x in reversed(polynomial):
        result = result*y + x
    return result


def bernstein(coefficients, left):
    """Degree-d Bernstein coefficients on [left, D], multiplied by d!."""
    d = len(coefficients) - 1
    powers = []
    for j in range(d+1):
        value = sum(coefficients[k]*comb(k, j)*left**(k-j)
                    for k in range(j, d+1))
        powers.append(value * (D-left)**j * (factorial(d)//comb(d, j)))
    return [sum(powers[j]*comb(i, j) for j in range(i+1)) for i in range(d+1)]


def prove_positive(row, depth=0):
    """Exact de Casteljau subdivision, keeping a common positive factor."""
    if min(row) > 0:
        return depth
    if depth >= 80 or min(row[0], row[-1]) <= 0:
        raise ValueError("positive polynomial certificate failed")
    left, right = [], []
    while row:
        factor = 1 << (len(row)-1)
        left.append(row[0]*factor)
        right.append(row[-1]*factor)
        row = [a+b for a, b in zip(row, row[1:])]
    return max(prove_positive(left, depth+1), prove_positive(right[::-1], depth+1))


def certify(n, b, seeds):
    k, q = len(seeds)-1, seeds[-1]
    points = seeds[:-1] + [q+1, q]
    if not (-D < q < D-1 and D > points[0] and
            all(x > y for x, y in zip(points, points[1:]))):
        raise ValueError("invalid nodes")
    basis = list(chebyshev_basis(n, b, k))
    rows = [[evaluate(p, y) for p in basis] for y in points]

    # Positive dual measure on [q, D], signed maximal minors.
    weights = [(-1)**i * det(rows[:i]+rows[i+1:]) for i in range(k+2)]
    if not (min(weights) > 0 or max(weights) < 0):
        raise ValueError("dual sign")
    if any(sum(w*x for w, x in zip(weights, column)) for column in zip(*rows)):
        raise ValueError("dual equation")

    # Cramer's rule: give each of the first k+1 nodes the same positive value.
    square = rows[:-1]
    target = det(square)
    c = [det([r[:j]+[1]+r[j+1:] for r in square]) for j in range(k+1)]
    if target < 0:
        c = [-x for x in c]
    scale = gcd(*c)
    c = [x//scale for x in c]
    polynomial = [sum(x*y for x, y in zip(c, column)) for column in zip(*basis)]
    depth = prove_positive(bernstein(polynomial, q+1))

    # A separate exact stability check on this nearby strictly positive witness.
    h = b//(2*n)
    schur = [(-1)**(j*h)*x for j, x in enumerate(c)]
    # cos(pi/b) >= 1-5/b**2. Check the unwound half-plane on a larger interval.
    branch = [sum(x*y for x, y in zip(schur, column)) for column in zip(*basis)]
    prove_positive(bernstein(branch, D*(b*b-5)//(b*b)))
    if schur[0] <= 0:
        raise ValueError("normalization")
    while len(schur) > 1:
        a, z = schur[0], schur[-1]
        if abs(a) <= abs(z):
            raise ValueError("Schur reduction")
        reduced = [a*x-z*y for x, y in zip(schur[:-1], schur[:0:-1])]
        scale = gcd(*reduced)
        schur = [x//scale for x in reduced]
    return c, depth


def display(n, b, seeds, coefficients, depth):
    # These angle and derivative residuals do not enter either integer proof.
    h = b//(2*n)
    k = len(seeds)-1
    delta = pi*(0.5-h*n/b)
    samples = []
    for y in seeds:
        angle = acos(y/D)
        s = b*angle-h*pi
        terms = []
        for j, x in enumerate(coefficients):
            m = n+b*j
            beta = m*angle-n*h*pi/b
            terms.append((x/coefficients[0])*complex(cos(beta), sin(beta)))
        z = sum(terms)
        slope = (sum((n+b*j)*x for j, x in enumerate(terms))/(b*z)).real
        sign = 1 if s > 0 else -1
        samples.append((abs(s), sign, sign*phase(z), slope))
    samples.sort()
    residual = max(abs(v-(-1)**(k-i)*delta) for i, (_, _, v, _) in enumerate(samples))
    slope_error = max(abs(x[-1]) for x in samples[:-1])
    signs = ''.join('+' if x[1] > 0 else '-' for x in samples)
    print(f"{n:2} {b:2} {k} {seeds[-1]:>20} {acos(seeds[-1]/D)/pi:.12f}"
          f" {samples[-1][0]/pi:.12f} {signs:>5} {depth:2}"
          f" {residual:.1e} {slope_error:.1e} {samples[-1][-1]:.6f}")


if __name__ == "__main__":
    print(" N  b K          q (integer) M approx       T/pi approx   signs depth err err' end'")
    for case in CASES:
        display(*case, *certify(*case))
    print("certified", len(CASES), "integer brackets")
