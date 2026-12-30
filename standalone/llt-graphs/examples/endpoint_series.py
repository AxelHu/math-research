"""Exact character calculation from the chain Euler series.

Only symmetric polynomials and integers are used. Intended for small ranks.
Call python3 tools/endpoint_series.py n r p A B c d u. For independent
checks on tensor products and tableaux run tools/endpoint_series_check.py.
"""
from collections import Counter, defaultdict
from functools import cache
from math import comb
from sys import argv

from fusion_rules import partitions, dimension, conjugate


@cache
def shapes(size, n):
    if size < 0:
        return ()
    return tuple(x for x in partitions(size, size) if len(x) <= n)


def trim(rows):
    return tuple(i for i in rows if i)


@cache
def schur(a, b, n):
    """Schur product by admissible row words of b starting at a."""
    if len(a) > n or len(b) > n:
        return {}
    if sum(a) < sum(b):
        return schur(b, a, n)
    states = {(a+(0,)*(n-len(a)), ()): 1}
    for length in b:
        following = defaultdict(int)

        def grow(shape, previous, row, coeff):
            if len(row) == length:
                following[shape, row] += coeff
                return
            low = previous[length-1-len(row)]+1 if previous else 0
            high = row[0] if row else n-1
            for label in range(low, high+1):
                if label > 0 and shape[label] == shape[label-1]:
                    continue
                cur = list(shape)
                cur[label] += 1
                grow(tuple(cur), previous, (label,)+row, coeff)

        for (shape, previous), coeff in states.items():
            grow(shape, previous, (), coeff)
        states = following
    out = Counter()
    for (shape, _), coeff in states.items():
        out[trim(shape)] += coeff
    return out


def twist(a, exponent, n):
    return trim([v+exponent for v in a+(0,)*(n-len(a))])


def scalar(a, b):
    if len(a) > len(b):
        a, b = b, a
    return sum(c*b.get(key, 0) for key, c in a.items())


def expand(a, b, c, n):
    """Multiply three Schur functions, keeping at most n rows."""
    if not c:
        return schur(a, b, n)
    out = Counter()
    for v, k in schur(a, c, n).items():
        for w, z in schur(v, b, n).items():
            out[w] += k*z
    return out


@cache
def gaussian(r, k):
    if not (0 <= k <= r):
        return ()
    if not k or k == r:
        return (1,)
    v = [0]*(k*(r-k)+1)
    for i, t in enumerate(gaussian(r-1, k-1)):
        v[i] += t
    for i, t in enumerate(gaussian(r-1, k)):
        v[i+k] += t
    return tuple(v)


def times(a, b, limit):
    ret = [0]*(limit+1)
    for i, x in enumerate(a[:limit+1]):
        for j, y in enumerate(b[:limit-i+1]):
            ret[i+j] += x*y
    return ret


def divide(a, b):
    assert b[0] == 1
    ret = list(a)
    for i in range(len(a)):
        if ret[i]:
            for j in range(1, min(len(a)-i, len(b))):
                ret[i+j] -= ret[i]*b[j]
    return ret


def multiply_character(hist, key, value, limit):
    series = hist.setdefault(key, [0]*(limit+1))
    for i, v in enumerate(value):
        series[i] += v


def transfer(r, p, c, i, limit):
    """Integrate out all but the last group. A state is a pair
    of Schur functions in the standard and dual variables.
    """
    state = {((1,)*c, (1,)*i, 0): 1}
    for j in range(p):
        n = r+2*j
        # At j=0 the first moment equation cancels Sym(End).
        cuts = [((), 0)] if not j else [
            (x, size) for size in range(min(n*n, limit)+1)
            for x in shapes(size, n) if not x or x[0] <= n]
        nxt = Counter()
        for (a, b, degree), value in state.items():
            for skew, size in cuts:
                for k in range(limit-degree-size+1):
                    l = k+sum(a)-sum(b)
                    for mu in shapes(k, n):
                        pos = expand(a, mu, skew, n)
                        for nu in shapes(l, n):
                            neg = expand(b, nu, conjugate(skew), n)
                            coeff = scalar(pos, neg)
                            if coeff:
                                nxt[nu, mu, degree+size+k] += value*coeff*(-1)**size
        state = {k: v for k, v in nxt.items() if v}
    if not p:
        state = {(mu, mu, k): 1 for k in range(limit+1) for mu in shapes(k, r)}
    return state


@cache
def chain(n, r, p, a, c, i, limit):
    """Single-chain matrix-graded characters with one frame."""
    m = r+2*p
    frame = m*a+c-i
    if frame < 0:
        return {}
    ans = {}
    state = transfer(r, p, c, i, limit)
    for lam in shapes(frame, min(n, m)):
        row = [0]*(limit+1)
        for (pos, neg, deg), value in state.items():
            if p:
                inner = schur(neg, lam, m).get(twist(pos, a, m), 0)
            else:
                positive = {twist(x, a, m): v for x, v in schur(pos, (1,)*c, m).items()}
                inner = scalar(positive, expand(neg, lam, (1,)*i, m))
            row[deg] += inner*value
        for j in range(1, r+1):
            for h in range(limit, j-1, -1):
                row[h] -= row[h-j]
        assert all(x >= 0 for x in row)
        if any(row):
            ans[lam] = row
    return ans


@cache
def lowest(n, r, p, a, b, c, d):
    """Triangular recursion at matrix degree, indexed by characters
    s_alpha(D) s_beta(D*) after dualizing the frame factors.
    """
    bound = (a+b)*(comb(r+p, 2)+comb(p, 2))+comb(c, 2)+comb(d, 2)
    euler = {}
    for i in range(r+1):
        extra = i*(r-i)+comb(i, 2)
        if extra > bound:
            continue
        left = chain(n, r, p, a, c, i, bound-extra)
        right = chain(n, r, p, b, d, i, bound-extra)
        for alpha, rows in left.items():
            for beta, cols in right.items():
                series = divide(times(rows, cols, bound-extra), gaussian(r, i))
                multiply_character(euler, (alpha, beta),
                                   [0]*extra+[(-1)**i*x for x in series], bound)
    for j in range(1, min(c, r-d)+1):
        extra = j*(d-1)
        factors = times(gaussian(r, j), gaussian(r-j, c-j), bound)
        factors = times(factors, gaussian(r-j, d), bound)
        smaller = lowest(n, r-2*j, p+j, a, b, c-j, d-j)
        for key, seq in smaller.items():
            value = times(factors, seq, bound-extra)
            multiply_character(euler, key, [0]*extra+[-x for x in value], bound)
    denom = times(gaussian(r, c), gaussian(r, d), bound)
    return {key: divide(value, denom) for key, value in euler.items() if any(value)}


def simple_product(n, left, right):
    """Dualize the second factor and descend to SL_n."""
    padded = right+(0,)*(n-len(right))
    dual = trim([padded[0]-i for i in padded[::-1]])
    for shape, value in schur(left, dual, n).items():
        row = shape+(0,)*(n-len(shape))
        yield trim([x-row[-1] for x in row]), value


@cache
def fusion(n, r, p, a, b, c, d, u):
    assert n >= 3 and min(a, b, p) >= 0 and 0 <= c <= d <= r
    assert 0 <= u <= min(c, r-d)
    answer = Counter()
    for j in range(u+1):
        shift = j*((r-j)*(a+b)+d)
        for (left, right), value in lowest(n, r-2*j, p+j, a, b, c-j, d-j).items():
            for shape, count in simple_product(n, left, right):
                for i, x in enumerate(reversed(value)):
                    if x:
                        for z, y in enumerate(gaussian(u, j)):
                            answer[shape, shift+i+z] += count*x*y
    assert all(v >= 0 for v in answer.values())
    return +answer


def display(n, r, p, a, b, c, d, u):
    result = fusion(n, r, p, a, b, c, d, u)
    totals = Counter()
    for (lam, grade), value in result.items():
        totals[grade] += value*dimension(lam, n)
    print("n r p A B c d u", n, r, p, a, b, c, d, u, "total", totals.total())
    print("graded dimension", [totals[i] for i in range(max(totals)+1)])
    print("SL_n highest weight (partition with final zeros omitted), multiplicities by grade")
    for lam in sorted({x for x, _ in result}, reverse=True):
        row = [result[lam, i] for i in range(max(totals)+1)]
        while row[-1] == 0:
            row.pop()
        print(lam, row)


if __name__ == "__main__":
    params = list(map(int, argv[1:])) if len(argv) > 1 else [3, 4, 0, 1, 1, 2, 2, 2]
    display(*params)
