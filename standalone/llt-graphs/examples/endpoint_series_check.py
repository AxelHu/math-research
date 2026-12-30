"""Compare chain series with tensor-product calculations and direct LLT counts."""
from collections import Counter
from functools import cache
from itertools import product

from endpoint_fusion import compute, summary, PRIME
from endpoint_series import fusion, trim
from fusion_rules import dimension


@cache
def gt(shape, n):
    """Weight multiplicities by successive horizontal strips."""
    if n == 0:
        return {(): 1}
    lam = shape+(0,)*(n-len(shape)+1)
    ranges = [range(lam[i+1], lam[i]+1) for i in range(n-1)]
    out = Counter()
    for mu in product(*ranges):
        for wt, v in gt(trim(mu), n-1).items():
            out[wt+(sum(shape)-sum(mu),)] += v
    assert out.total() == dimension(shape, n)
    return out


def restrict(wt):
    return tuple(x-y for x, y in zip(wt, wt[1:]))


def series_weights(params, u):
    n, r, a, b, c, d, p = params
    result = Counter()
    for (shape, deg), count in fusion(n, r, p, a, b, c, d, u).items():
        for wt, v in gt(shape, n).items():
            result[deg, restrict(wt)] += count*v
    return result


def compare():
    cases = [
        ((3, 2, 0, 0, 1, 1, 0), 1), ((4, 2, 1, 1, 1, 1, 0), 1),
        ((3, 2, 2, 1, 1, 1, 0), 1), ((3, 3, 1, 0, 1, 2, 0), 1),
        ((3, 3, 0, 1, 1, 1, 0), 1), ((4, 3, 0, 0, 1, 2, 0), 1),
        ((3, 4, 0, 0, 2, 2, 0), 1), ((3, 4, 0, 0, 2, 2, 0), 2),
        ((4, 4, 0, 0, 2, 2, 0), 2), ((3, 5, 0, 0, 2, 3, 0), 2),
        ((3, 2, 1, 1, 1, 1, 1), 1), ((3, 3, 1, 0, 1, 2, 1), 1),
        ((3, 2, 1, 0, 1, 1, 2), 1), ((4, 2, 0, 1, 1, 1, 1), 1),
    ]
    for pars, u in cases:
        a = series_weights(pars, u)
        b, _ = compute(pars, u, True)
        print(pars, u, a.total(), len(a), summary(a), flush=True)
        assert a == b


@cache
def tableaux(shape, n):
    cells = [(x, y) for y, length in enumerate(shape) for x in range(length)]
    choices = []

    def fill(pos, letters):
        if pos == len(cells):
            choices.append(tuple(letters.values()))
            return
        x, y = cells[pos]
        low = max(letters.get((x-1, y), 0), 1+letters.get((x, y-1), -1))
        for z in range(low, n):
            letters[x, y] = z
            fill(pos+1, letters)
        letters.pop((x, y), None)

    fill(0, {})
    return choices


def llt(params):
    n, r, a, b, c, d, p = params
    assert p == 0
    total = (r*(a+b)+c+d,)+(r*b+d,)*(n-2)
    shapes = [trim([(x+r-1-i)//r for x in total]) for i in range(r)]
    cells = [(r*(x-y)+i, y) for i, shape in enumerate(shapes)
             for y, width in enumerate(shape) for x in range(width)]
    edges = [(i, j) for i, (s, y) in enumerate(cells)
             for j, (t, z) in enumerate(cells) if 0 < t-s < r]
    shift = sum(cells[i][1] > cells[j][1] for i, j in edges)
    out = Counter()
    for filling in product(*(tableaux(shape, n) for shape in shapes)):
        word = sum(filling, ())
        wt = [word.count(i) for i in range(n)]
        inv = sum(word[i] > word[j] for i, j in edges)
        out[inv-shift, restrict(wt)] += 1
    return shapes, shift, out


def compare_llt():
    for pars in [(3, 4, 1, 1, 2, 2, 0), (3, 3, 1, 1, 1, 2, 0),
                 (4, 3, 1, 1, 1, 1, 0), (3, 5, 0, 0, 2, 3, 0),
                 (4, 4, 1, 0, 2, 2, 0), (3, 4, 0, 1, 1, 3, 0)]:
        n, r, a, b, c, d, _ = pars
        shapes, shift, direct = llt(pars)
        char = series_weights(pars, min(c, r-d))
        print('LLT', n, shapes, 'shift', shift, 'total', direct.total(),
              'terms', len(direct), 'grades', summary(direct), flush=True)
        assert direct == char


if __name__ == '__main__':
    print("current words mod", PRIME, "with parameters (n r A B c d p) u")
    compare()
    print("semistandard enumeration by inversion, exact over the integers")
    compare_llt()
    print("all comparisons passed")
