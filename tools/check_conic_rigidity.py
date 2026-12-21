"""Boundary cases for the length theorem and the two five-site counts."""
from collections import Counter
from itertools import permutations, product


def root_of_order(n, p):
    return next(t for t in range(1, p)
                if pow(t, n, p) == 1 and len({pow(t, h, p) for h in range(n)}) == n)


def rank(matrix, p):
    rows = [row[:] for row in matrix]
    b = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(b, len(rows)) if rows[i][j] % p), None)
        if i is None:
            continue
        rows[b], rows[i] = rows[i], rows[b]
        unit = pow(rows[b][j], -1, p)
        rows[b] = [unit*x % p for x in rows[b]]
        for i in range(b+1, len(rows)):
            v = rows[i][j]
            if v:
                rows[i] = [(x-v*y) % p for x, y in zip(rows[i], rows[b])]
        b += 1
    return b


def system(m, r, p, sites):
    assert len({s for s, _ in sites}) == len(sites)
    d = r + 1
    matrix = []
    for s, perm in sites:
        assert sorted(perm) == list(range(m))
        form = [pow(s, j, p) if s is not None else int(j == r) for j in range(d)]
        for i, j in enumerate(perm):
            row = [0]*(2*m*d)
            row[d*i:d*(i+1)] = form
            row[d*(m+j):d*(m+j+1)] = [-x for x in form]
            matrix.append(row)
    return matrix


def check_witness(matrix, tables, p):
    vector = [x for table in tables for row in table for x in row]
    assert all(len(row) == len(vector) and sum(x*y for x, y in zip(row, vector)) % p == 0
               for row in matrix)

    def statistic(rows):
        return sum(row[0]*row[-1] for row in rows)
    return (statistic(tables[0])-statistic(tables[1])) % p


def first(m, r, p):
    n = m*(r-1)
    t = root_of_order(n, p)
    z = pow(t, r-1, p)
    sites = [(0, tuple(range(m))), (None, tuple((i-1) % m for i in range(m)))]
    sites.extend((pow(t, h, p), tuple((h-i) % m for i in range(m))) for h in range(n))
    matrix = system(m, r, p, sites)
    quotient_dim = 2*m*(r+1)-rank(matrix, p)-(r+1)
    assert quotient_dim == 2
    cells = Counter((i, j) for _, perm in sites for i, j in enumerate(perm))
    assert all(cells[i, j] == r-1+(j == i or j == (i-1) % m)
               for i, j in product(range(m), repeat=2))

    # Add coefficients, so that the two middle monomials also work at r=2.
    def row(i, j, u, v):
        data = [0]*(r+1)
        data[0] += u*pow(z, i, p)
        data[r-1] += u*pow(z, -i, p)
        data[1] += v*pow(z, j, p)
        data[r] += v*pow(z, 1-j, p)
        return data

    multiplier = m*(z-1) % p
    assert multiplier
    for u, v in product((0, 1, 2, -1), repeat=2):
        tables = [[row(i, i+b, u, v) for i in range(m)] for b in (0, 1)]
        assert check_witness(matrix, tables, p) == multiplier*u*v % p
    print("I", m, r, p, z, len(sites), quotient_dim, multiplier)


def second(m, r, p):
    k = m-1
    n = k*(r-1)
    t = root_of_order(n, p)
    z = pow(t, r-1, p)
    c = next(x for x in range(1, p) if pow(x, n, p) != 1)
    sites = [(pow(t, h, p), tuple((h-i) % k for i in range(k))+(k,)) for h in range(n)]
    sites.extend((pow(z, j, p)*pow(c, -1, p) % p, tuple((i-j) % k for i in range(k))+(k,))
                 for j in range(k))
    matrix = system(m, r, p, sites)
    quotient_dim = 2*m*(r+1)-rank(matrix, p)-(r+1)
    assert quotient_dim == r+2
    X, Y = [], []
    for i in range(k):
        x, y = [0]*(r+1), [0]*(r+1)
        x[0], x[r] = pow(z, i, p), c*pow(z, -i, p)
        y[1] += c*pow(z, i, p)
        y[r-1] += pow(z, -i, p)
        X.append(x)
        Y.append(y)
    X.append(list(range(r+1)))
    Y.append(list(range(r+1)))
    assert check_witness(matrix, (X, Y), p) == k*c % p != 0
    print("II", m, r, p, z, len(sites), quotient_dim, k*c % p)


def five_site_check(p, points):
    """Check all injective first assignments and each single replacement.

    With five sites, frequency rules out any other effective test.
    The kernel is taken modulo translation by setting the last output
    row to zero. The charge is the square of the middle coefficient.
    """
    def kernel(matrix):
        width = 15
        a = [[x % p for x in row[:width]] for row in matrix]
        pivots = []
        for j in range(width):
            k = len(pivots)
            i = next((i for i in range(k, len(a)) if a[i][j]), None)
            if i is None:
                continue
            a[k], a[i] = a[i], a[k]
            inv = pow(a[k][j], -1, p)
            a[k] = [x*inv % p for x in a[k]]
            for i, row in enumerate(a):
                if i != k and row[j]:
                    a[i] = [(x-row[j]*y) % p for x, y in zip(row, a[k])]
            pivots.append(j)
        out = []
        for free in range(width):
            if free in pivots:
                continue
            v = [0]*width
            v[free] = 1
            for i, j in enumerate(pivots):
                v[j] = -a[i][free] % p
            assert all(sum(x*y for x, y in zip(row, v)) % p == 0 for row in matrix)
            out.append(v)
        return out

    def charge(v):
        return (sum(v[i]**2 for i in (1, 4, 7))-v[10]**2-v[13]**2) % p

    def coefficients(perm):
        return [system(3, 2, p, [(t, perm)]) for t in points]

    assert len(points) == len(set(points)) == 5
    symbols = tuple(permutations(range(3)))
    columns = {s: coefficients(s) for s in symbols}
    tally = Counter()
    for assignment in permutations(symbols):
        base = [row for j, s in enumerate(assignment[:5]) for row in columns[s][j]]
        omitted = assignment[5]
        u, v = kernel(base)
        a, c = charge(u), charge(v)
        b = charge([x+y for x, y in zip(u, v)]) - a - c
        # Nonzero square discriminant means two different null lines.
        assert pow(b*b-4*a*c, (p-1)//2, p) == 1
        tally["same"] += 1
        for j, s in enumerate(assignment[:5]):
            extra = columns[omitted][j]
            basis = kernel(base + extra)
            assert len(basis) == 1
            works = charge(basis[0]) != 0
            assert works == (sum(i == k for i, k in zip(s, omitted)) == 1)
            tally["changed" if works else "zero"] += 1
    assert tally == Counter(same=720, changed=2160, zero=1440)
    print("Five sites", p, points, dict(tally))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    print("Type m r p z n quotient_dim defect_coefficient")
    for case in [(3, 2, 7), (4, 3, 17), (5, 4, 31), (5, 5, 41), (6, 6, 31), (3, 6, 31),
                 (4, 2, 5), (5, 3, 11), (6, 3, 13)]:
        first(*case)
    for case in [(4, 2, 7), (5, 2, 13), (5, 3, 17), (6, 4, 31), (7, 5, 73)]:
        second(*case)
    five_site_check(5, (0, 1, 2, 3, 4))
    five_site_check(11, (None, 1, 4, 5, 9))
