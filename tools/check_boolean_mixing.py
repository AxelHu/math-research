"""Exact integer enclosures for the Boolean mixing law.

Python 3 standard library only. Every coefficient h, moment and
partial potential is stored as a pair of integers in units of 1/M.
"""
from argparse import ArgumentParser
from math import isqrt


def linear_term(c, interval, d=1):
    """Enclose c * interval / d using an integer multiplier and positive d."""
    a, b = interval if c >= 0 else interval[::-1]
    return c*a//d, -((-c*b)//d)


def sq(interval, M):
    a, b = interval
    if a < 0:
        raise ArithmeticError("expected a nonnegative interval")
    return a*a//M, -((-b*b)//M)


def enclose_h(limit, M):
    h = [(0, 0), (0, 0)]
    squares = list(h)
    for k in range(2, limit+1):
        row = h if k % 2 else squares
        lo = hi = 0
        coefficient = 1
        for i in range(1, k):
            coefficient = -coefficient*(k-i+1)//i
            a, b = row[i]
            if coefficient < 0:
                a, b = b, a
            lo += a*coefficient
            hi += b*coefficient
        if k % 2 == 0:
            rad_lo = M - 2*hi
            rad_hi = M - 2*lo
            if rad_lo <= 0:
                raise ArithmeticError("lower radicand bound failed")
            lo = M + isqrt(M*rad_lo)
            hi = M + isqrt(M*rad_hi) + 1
        v = lo//2, -((-hi)//2)
        if not h[-1][1] < v[0] <= v[1]:
            raise ArithmeticError(f"inconclusive increment at {k}")
        h.append(v)
        squares.append(sq(v, M))
    return h


def legendre(n, h):
    """Enclose minus the coefficient of the centered tail at odd degree n."""
    lo = hi = 0
    coefficient = -1
    for j in range(n+1):
        a, b = linear_term(coefficient, h[j+1], j+1)
        lo += a
        hi += b
        coefficient = -coefficient*(n-j)*(n+j+1)//((j+1)*(j+1))
    return lo, hi


def display(v, M, places=14):
    def decimal(x):
        a, b = divmod(x, 10**places)
        return f"{a}.{b:0{places}d}"
    lo, hi = linear_term(10**places, v, M)
    return f"[{decimal(lo)}, {decimal(hi)}]"


def ceil_div(a, b):
    return -((-a)//b)


def ratio_bound(i, x, value, upper):
    """One step starting at odd degree i, with M=2m replaced by x."""
    numerator = value * max(0, x - i - 1)
    denominator = x + i + 2
    if upper:
        return ceil_div(numerator, denominator)
    return numerator // denominator


def tail_enclosure(k, n, d_k, d_prev, d_n, partial, places=14):
    """Take outward decimal bounds in units of 10**(-places).

    All products in this step are rounded on a second grid. No input
    beyond the displayed decimal intervals is needed.
    """
    if k % 2 != 1 or n % 2 != 1 or not 1 <= k <= n-4:
        raise ValueError("expected odd degrees 1 <= k <= n-4")
    scale = 10**(3*places)
    unit = 10**(2*places)
    previous_lo, previous_hi = (v*unit for v in d_prev)
    last_lo, last_hi = (v*unit for v in d_n)
    gap_lo = previous_lo - last_hi
    gap_hi = previous_hi - last_lo
    if not (0 < gap_lo <= gap_hi and 0 < last_lo):
        raise ArithmeticError("rounded intervals overlap")
    k_hi = d_k[1] * unit
    lo, hi = (v*unit for v in partial)

    # Jensen for d_n gives the lower bound.
    lower_x = n - 1 + (2*n-1)*last_lo//gap_hi

    # Jensen for the first divided difference gives the upper bound.
    def valid_upper_x(x):
        product = scale
        for i in range(k, n-2, 2):
            product = ratio_bound(i, x, product, True)
        return ((x+n)*(scale-product)*gap_lo
                >= (2*n-1)*product*(k_hi-previous_lo))

    upper_x = n - 1
    outside = max(2*n, n**3)
    while outside > upper_x + 1:
        mid = (upper_x + outside)//2
        if valid_upper_x(mid):
            upper_x = mid
        else:
            outside = mid
    if upper_x > n-1 and not valid_upper_x(upper_x):
        raise ArithmeticError("failed slope test")

    r_lo = r_hi = scale
    last = 20*(n+1)-1
    for j in range(n+2, last+1, 2):
        r_lo = ratio_bound(j-2, lower_x, r_lo, False)
        r_hi = ratio_bound(j-2, upper_x, r_hi, True)
        lower = last_lo*r_lo//scale
        upper = last_hi - (gap_lo*(upper_x-n+1)*(scale-r_hi)
                           // ((2*n-1)*scale))
        if not 0 <= lower <= upper <= last_hi:
            raise ArithmeticError("crossed Legendre coefficient bounds")
        den = scale*(j*(j+1))**2
        lo += (2*j+1)*lower**2//den
        hi += ceil_div((2*j+1)*upper**2, den)
    hi += ceil_div(upper**2, 2*scale*(last+1)**2)
    print("Jensen", "k", k, "n", n, "X", lower_x,
          "Y", upper_x, "J", last, flush=True)
    return lo//unit, ceil_div(hi, unit)


def rounded(text):
    lower = int(text.replace('.', ''))
    return lower, lower+1


def verify_published():
    data = (
        1023, 3071,
        rounded('0.48238380883371'), rounded('0.43200377156069'),
        rounded('0.43197724698024'), rounded('3.12045487419446'))
    result = tail_enclosure(*data)
    print("published bounds in units of 1e-14", result, flush=True)
    if result != (312045488215477, 312045488374632):
        raise ArithmeticError("published enclosure failed")
    return data


def run(limit, digits, data):
    if limit < 6 or limit % 2 or digits < 20:
        raise ValueError("expected an even limit at least 6 and at least 20 digits")
    M = 10**digits
    h = enclose_h(limit, M)
    if h[2][0] > M or h[2][1] < M or 2*h[3][0] > 3*M or 2*h[3][1] < 3*M:
        raise ArithmeticError("initial values excluded")
    print("h", limit, display(h[-1], M), flush=True)

    # Reduce precision after solving the recurrence. All following
    # enclosures are rounded outwards on this smaller scale.
    keep = min(limit+60, digits)
    factor = 10**(digits-keep)
    h = [(a//factor, ceil_div(b, factor)) for a, b in h]
    M = 10**keep
    earlier = 2*(limit//6)-1
    lo = hi = 0
    d = None

    def outward(interval):
        return linear_term(10**14, interval, M)

    for n in range(1, limit, 2):
        moment = legendre(n, h)
        new = linear_term(n*(n+1), moment)
        if new[0] <= 0 or (d is not None and new[1] >= d[0]):
            raise ArithmeticError(f"monotonicity check failed at {n}")
        previous = d
        d = new
        q = sq(moment, M)
        lo += (2*n+1)*q[0]
        hi += (2*n+1)*q[1]
        if n == earlier:
            early_d = d
        if n in (31, 127, 511, earlier, limit-3, limit-1):
            print(n, "d", display(d, M),
                  "partial", display((lo, hi), M), flush=True)
    inputs = (earlier, n, outward(early_d), outward(previous),
              outward(d), outward((lo, hi)))
    if limit == 3072 and inputs != data:
        raise ArithmeticError("failed to recover the displayed inputs")
    enclosure = tail_enclosure(*inputs)
    print("v_infinity", display(enclosure, 10**14), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=3072)
    parser.add_argument("--digits", type=int, default=13600)
    parser.add_argument("--tail-only", action="store_true",
                        help="start from the printed decimals and check only the tail")
    args = parser.parse_args()
    published = verify_published()
    if not args.tail_only:
        run(args.limit, args.digits, published)
