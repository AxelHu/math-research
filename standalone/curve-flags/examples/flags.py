"""Reproduce the finite computations in Flags of points and the purity of affine Springer fibers.

Use python3 tools/flags.py for the standard-library checks. Add --integer
to check the Jacobian again using exact integer adjugates (requires SymPy).
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from math import comb

from nested import tableaux, factors


@lru_cache(None)
def tail(a, v):
    if v == 0:
        return -comb(a, 2)
    return max(comb(b, 2) - comb(a-b, 2) + tail(b, v-b)
               for b in range(1, min(a, v)+1))


def flag_dimension(n):
    return max(n - d + comb(d+1, 3) + tail(d, n-comb(d+1, 2))
               for d in range(1, n+1) if comb(d+1, 2) <= n)


def check_dimensions():
    table = [flag_dimension(n) for n in range(1, 23)]
    assert table == [0, 1, 2, 3, 4, 6, 7, 9, 11, 13, 15,
                     17, 19, 22, 24, 27, 29, 32, 35, 38, 41, 44]
    print("Punctual flag dimensions", table)
    k = 2**19
    lower = (k+1)**4 * comb(k+3, 3)
    upper = comb(20*k+6, 6) - comb(12*k+5, 6)
    assert lower > upper
    print("Seven-point dimension surplus at 2^19", lower-upper)


def layers(n):
    start, width = 0, 1
    while start < n:
        count = min(n-start, width)
        yield start, count, width
        start += count
        width += 1


def regular_factors(n):
    """(s degree, Z numerator, Z denominator, multiplicity) at u=1.
    Index -1 represents 1. Only the regular factors are specialized.
    """
    for start, count, width in layers(n):
        for i in range(start, start+count):
            for _ in range(width-1):
                yield 1, -1, i, 1
            for j in range(start, i):
                yield 2, j, i, 1
                yield 1, j, i, -1
                yield 1, j, i, -1
            if i:
                yield (1 if i == start else 2), i-1, i, -1


def shifts(n, d):
    """Collect the Laurent shifts in the regular part, modulo s^(d+1)."""
    rows = [defaultdict(int) for _ in range(d+1)]
    rows[0][(0,)*n] = 1
    for h, i, j, exponent in regular_factors(n):
        # Ascending order for a geometric series, descending for a binomial.
        orders = range(h, d+1) if exponent < 0 else range(d, h-1, -1)
        for r in orders:
            for shift, c in rows[r-h].items():
                v = list(shift)
                if i >= 0:
                    v[i] += 1
                v[j] -= 1
                rows[r][tuple(v)] -= c * exponent
    return {v:c for v,c in rows[d].items() if c}


def weyl(a):
    top, bottom = 1, 1
    for start, count, width in layers(len(a)):
        weight = list(a[start:start+count]) + [0]*(width-count)
        for j in range(width):
            for i in range(j):
                top *= weight[i] - weight[j] + j - i
                bottom *= j - i
    assert top % bottom == 0
    return top // bottom


def seven(k):
    a = tuple(k*i for i in range(7, 0, -1))
    assert minimum(a) == 32*k
    return a


def check_six():
    assert sum(1 for _ in tableaux(6)) == 76
    small = part((16,16,8,8,2,2), 3)
    assert small[:26] == [0]*10 + [2,9,22,37,52,66,77,83,82,75,62,46,29,14,2,-5]
    print("Six-box coefficient (26,25)", small[25])
    expected = [70, 540, 1900, 4496, 8210, 12140, 14280, 11200, -2274]
    for k, mass in enumerate(expected, 1):
        layer = part((3*k,3*k,2*k,2*k,k,k), k+1)
        assert 3*mass == -k*(8*k**4-62*k**3-73*k**2-67*k-16)
        assert len(layer) == 14*k+2 and sum(layer) == mass
    print("Six-box masses for scales 1 through 9", expected)
    assert sum(part((90,75,60,45,30,15), 16)) == -443250


def check_seven():
    assert sum(1 for _ in tableaux(7)) == 232
    terms = shifts(7, 2)
    for k in [*range(3, 11), 15, 19]:
        a = seven(k)
        total = sum(c*weyl([x+y for x,y in zip(a, v)]) for v,c in terms.items())
        poly = k**5 - 7*k**4 - 182*k**3 - 639*k**2 - 751*k - 273
        assert 6*total == -(k+1)*(k+2)*poly
        layer = part(a, 2)
        assert sum(layer) == total
        if k in (15, 19):
            assert layer[16*k+1] == {15: -1860, 19: -1215068}[k]
        print("k", k, "offset two, sum", total, "center", layer[16*k+1])
    assert total == -4920510
    assert minimum(tuple(range(22,0,-1))) == 664


def minimum(a):
    degree = []
    for g in range(len(a)):
        degree.extend([g]*(g+1))
    return sum(i*j for i,j in zip(a,degree))


def sparse_expansion(f, remaining):
    """Factors 1 - s^j u^k with j>0, through the requested s order."""
    row = {(0,0):1}
    for j,k,m in f:
        out = defaultdict(int)
        for (h,r),v in row.items():
            top = (remaining-h)//j
            if m>0:
                top = min(top,m)
            for e in range(top+1):
                b = (-1)**e * comb(m,e) if m>0 else comb(-m+e-1,e)
                out[h+j*e,r+k*e] += v*b
        row = {k:v for k,v in out.items() if v}
    return row


def part(a, offset, generator=True, debug=False):
    """Full t-coefficient list at D+offset in F, or in H including free translation."""
    target = minimum(a)+offset
    answer = defaultdict(int)
    count = 0
    for path in tableaux(len(a)):
        power = sum((r+c)*w for (r,c),w in zip(path,a))
        if power>target:
            continue
        left = sum(r*w for (r,c),w in zip(path,a))
        units, rising = [], []
        sign = 1
        fs = factors(path,generator)
        if not generator:
            fs += [(1,0,-1),(0,1,-1)]
        for i,j,m in fs:
            d=i+j
            if d<0 or (d==0 and i<0):
                power += d*m
                left += i*m
                if m%2:
                    sign=-sign
                d,i=-d,-i
            if d:
                rising.append((d,i,m))
            else:
                units.append((i,m))
        if power>target:
            continue
        count += 1
        row = defaultdict(int)
        for (s,r),v in sparse_expansion(rising,target-power).items():
            if s==target-power:
                row[left+r] += sign*v
        if not row:
            continue
        for i,m in units:
            for _ in range(abs(m)):
                if m>0:
                    for k in range(target+6,min(row)+i-1,-1):
                        row[k] -= row.get(k-i,0)
                else:
                    for k in range(min(row)+i,target+7):
                        row[k] += row.get(k-i,0)
        for k,v in row.items():
            if k<=target+6:
                answer[k]+=v
    assert all(v==0 for k,v in answer.items() if k<0 or k>target)
    values = [answer[i] for i in range(target+1)]
    assert values[::-1]==values
    if debug:
        print("degree",target,"paths",count,"sum",sum(values),"minimum",min(values),
              "at",values.index(min(values)),"central",values[target//2],flush=True)
    return values


def inverse_pivot(matrix, i, size, p):
    """Normalize column i by elementary row operations."""
    k = next(r for r in range(i, size) if matrix[r][i] % p)
    matrix[i], matrix[k] = matrix[k], matrix[i]
    pivot = matrix[i][i] % p
    c = pow(pivot, -1, p)
    matrix[i] = [x*c % p for x in matrix[i]]
    for r in range(size):
        if r != i and matrix[r][i]:
            m = matrix[r][i]
            matrix[r] = [(x-m*y) % p for x,y in zip(matrix[r],matrix[i])]
    return pivot if i == k else -pivot


def coldet(matrix, p):
    m = [list(row) for row in matrix]
    n = len(m)
    assert all(len(row) == n for row in m)
    det = 1
    for i in range(n):
        det = (det * inverse_pivot(m,i,n,p)) % p
    return det


def jacobian():
    """Derivatives of the ratios via row reduction of evaluation matrices."""
    p = 1009
    n = 22
    coords = []
    x = 123
    for _ in range(2*n):
        x = x * 16807 % 2147483647
        coords.append(x % p)
    pts = list(zip(coords[::2],coords[1::2]))
    mons = [(a,d-a) for d in range(7) for a in range(d+1)]
    values = [[pow(x,a,p)*pow(y,b,p)%p for a,b in mons] for x,y in pts]
    derivatives = []
    for x,y in pts:
        derivatives.append([(a * x**(a-1) * y**b if a else 0)%p for a,b in mons])
        derivatives.append([(b * x**a * y**(b-1) if b else 0)%p for a,b in mons])
    rows = []
    dets = []
    for j in range(1,n+1):
        g = sum(mons[j-1])
        first = g*(g+1)//2
        top = first+g+1
        m = [v[:top]+[int(i == r) for r in range(j)]
             for i,v in enumerate(values[:j])]
        det = 1
        for i in range(j):
            det = (det * inverse_pivot(m,i,j,p)) % p
        dets.append(det)
        for b in range(j,top):
            row = []
            for l,v in enumerate(derivatives):
                if l//2 >= j:
                    row.append(0)
                    continue
                res = v[b] - sum(m[i][b]*v[i] for i in range(j))
                row.append(m[first][top+l//2]*res % p)
            rows.append(row)
    assert len(rows)==41
    minor = coldet([v[:41] for v in rows],p)
    assert dets == [1,497,151,225,954,360,378,229,785,215,21,
                    942,1002,335,179,456,53,395,508,436,500,504]
    assert minor == 889
    print('base minors', dets)
    print('first 41 columns', minor)
    return pts, mons, dets, rows

def independent_jacobian():
    """Use integer determinant differentiation directly, replacing one row."""
    from sympy import Matrix
    pts, mons, initial, A = jacobian()
    p = 1009
    a = 0
    # Compute the gradient of each determinant from its cofactors over Z.
    def grad(cols):
        size = len(cols)
        EV = Matrix([[x**j*y**k for j,k in cols] for x,y in pts[:size]])
        from sympy.polys.matrices import DomainMatrix
        EV = DomainMatrix.from_Matrix(EV)
        madj, den = EV.adj_det()
        madj = madj.to_Matrix()
        g = []
        for i,(x,y) in enumerate(pts[:size]):
            for var in [0,1]:
                g.append(sum(madj[h,i] * ((j * x**(j-1)*y**k if j else 0) if var==0
                                 else (k*x**j*y**(k-1) if k else 0))
                             for h,(j,k) in enumerate(cols)))
        return int(den), [int(t) for t in g]+[0]*(44-2*size)
    values=[]
    for j in range(1,len(pts)+1):
        D, dD = grad(mons[:j])
        assert D % p == initial[j-1]
        g=sum(mons[j-1])
        for b in range(j,(g+1)*(g+2)//2):
            v=mons[:j]
            v[g*(g+1)//2] = mons[b]
            E,dE=grad(v)
            row=[(x*D-E*y) for x,y in zip(dE,dD)]
            assert [t*pow(D*D, -1,p) % p for t in row]==A[a]
            a+=1
            values.append(row[:41])
    r = int(Matrix(values).det(method="domain-ge")) % p
    assert a == 41 and r == 599
    print("cleared integer determinant mod 1009", r)
    print("checked",a,"rows")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--integer", action="store_true", help="also check over Z with SymPy")
    args = parser.parse_args()
    check_dimensions()
    check_six()
    check_seven()
    if args.integer:
        independent_jacobian()
    else:
        jacobian()
