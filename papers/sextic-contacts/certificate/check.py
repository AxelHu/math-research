#!/usr/bin/env python3
"""Exact sextic contact enumeration and section checks. Run without -O."""
from itertools import permutations, product
from math import isqrt
from pathlib import Path

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form as hnf

if not __debug__:
    raise RuntimeError("assertions must be enabled")

# Coordinates are x, y, u, v. The 12th root phases on a line are
# coordinate[i] / coordinate[j] = zeta^a in each ordered pair.
pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
lines = [(i, a, b) for i in range(3) for a in range(int(i == 0), 12, 2)
         for b in range(int(i == 0), 12, 2)]


def orbit(line):
    i, a, b = line
    return min((i, k*a % 12, k*b % 12) for k in (1, 5, 7, 11))


def meet(v, w):
    if v[0] == w[0]:
        return -4 if v == w else int(v[1] == w[1] or v[2] == w[2])
    # Distinct matchings form one four-cycle. Solve the phase equations.
    c = {0: 0}
    edges = [(i, j, h) for k, a, b in (v, w)
             for (i, j), h in zip(pairs[k], (a, b))]
    for _ in range(3):
        for i, j, h in edges:
            if i in c and j not in c:
                c[j] = (c[i]-h) % 12
            if j in c and i not in c:
                c[i] = (c[j]+h) % 12
    return int(all((c[i]-c[j]-h) % 12 == 0 for i, j, h in edges))


reps = sorted(set(map(orbit, lines)))
ids = [reps.index(orbit(t)) for t in lines]
M = sp.Matrix([[meet(v, w) for v in lines] for w in lines])
P = sp.Matrix([[int(j == i) for j in range(50)] for i in ids])
assert len(reps) == 50 and M == M.T and M.shape == (108, 108)
piv = M.rref()[1]
assert len(piv) == 62 and len(M.row_join(P).rref()[1]) == 86
B = sp.eye(108)[:, piv]
W = B*(B.T*M*B).inv()*B.T*P
degree = sp.Matrix([[int(i == 0 and a == 1) for i, a, b in lines]])*P
I = hnf(B.T*M).inv()*B.T*P

# The supplied short basis is checked before use.
data = Path(__file__).with_name("basis.txt")
R = sp.Matrix([list(map(int, row.split())) for row in data.read_text().splitlines()])
assert R.shape == (50, 25) and M*W*R == P*R and degree*R == sp.zeros(1, 25)
stack = R.col_join(I*R)
assert all(x.is_Integer for x in stack)
assert hnf(sp.Matrix(stack.T.tolist())) == sp.eye(25)
z = sp.Matrix([M[lines.index(v), 36] for v in reps])
assert P*z == M[:, 36] and (degree*z)[0] == 1
m0 = R.gauss_jordan_solve(sp.ones(50, 1)-6*z)[0]
assert all(x.is_Integer for x in m0)

# Reduce the positive definite square to a sum of integer squares with
# positive integer weights, divided by the common denominator.
A = -R.T*P.T*W*R
T, diag = A.LDLdecomposition()
upper, weights = [], []
for i in range(25):
    scale = sp.ilcm(*(a.q for a in T.T[i, :]))
    upper.append([int(scale*a) for a in T.T[i, :]])
    weights.append(diag[i, i]/scale**2)
den = int(sp.ilcm(*(w.q for w in weights)))
weights = [int(den*w) for w in weights]
U = sp.Matrix(upper)
assert U.is_upper and all(U[i, i] > 0 and weights[i] > 0 for i in range(25))
assert den*A == U.T*sp.diag(*weights)*U

# Symmetry on lines: new coordinate perm[i] = zeta^(-shift[i]) old[i].
def image(line, perm, shift):
    k, a, b = line
    table = {}
    for (i, j), h in zip(pairs[k], (a, b)):
        h += shift[j] - shift[i]
        i, j = perm[i], perm[j]
        table[min(i, j), max(i, j)] = (h if i < j else -h) % 12
    new = tuple(sorted(table))
    return (pairs.index(new), *(table[t] for t in new))


s = (0, 0, 1, 1)
rational = []
for perm in permutations(range(4)):
    if any((s[perm[i]] ^ s[i]) != s[perm[0]] for i in range(4)):
        continue
    for shift in product((0, 6), repeat=3):
        rational.append([reps.index(orbit(image(v, perm, (0,)+shift))) for v in reps])
assert len(rational) == 64

rows = [[(j, int(v)) for j, v in enumerate(row) if v]
        for row in R.tolist()]
tri = [[(j, x) for j, x in enumerate(row) if x and j > i]
       for i, row in enumerate(upper)]
stop = [[] for _ in range(25)]
for row in rows:
    if row:
        stop[row[0][0]].append(row)


def enumerate_degree(d):
    residues = [int(-d*x) % 6 for x in m0]
    v = [0]*25
    initial = (6*d*d+72*(d+1))*den

    def contact(row):
        return d+sum(a*v[j] for j, a in row)

    def visit(i, left):
        if i < 0:
            assert left % (72*den) == 0
            six = [contact(row) for row in rows]
            assert all(0 <= a < 6*d and a % 6 == 0 for a in six)
            x = [a//6 for a in six]
            for perm in rational:
                for j, k in enumerate(perm):
                    if x[j] > x[k]:
                        return
                    if x[j] < x[k]:
                        break
            yield (d, left//(72*den), tuple(x))
            return
        a = upper[i][i]
        b = sum(c*v[j] for j, c in tri[i])
        bound = isqrt(left//weights[i])
        lo = -((bound+b)//a)
        hi = (bound-b)//a
        for y in range(lo + (residues[i]-lo) % 6, hi+1, 6):
            v[i] = y
            if all(0 <= contact(row) < 6*d for row in stop[i]):
                yield from visit(i-1, left-weights[i]*(a*y+b)**2)

    yield from visit(24, initial)


candidates = []
for d in range(2, 8):
    classes = list(enumerate_degree(d))
    assert len(classes) == len(set(classes))
    print("Degree", d, "contact classes", len(classes), flush=True)
    candidates.extend(classes)
x, y, u, v, Z = sp.symbols("x y u v Z")
II = Z**3


def K(a, b):
    return a*a-a*b+b*b


def cubic(a, b):
    return a**3-2*a*b*b


cases = {
    "A": (K(x, u)+K(y, v), [7, 28, 43, 47, 67, 71]),
    "B": (K(x, v)-K(y, u), [36, 57, 79, 83, 103, 107]),
    "C": ((x-u)*K(x, u)-(y-v)*K(y, v),
          [36, 37, 41, 42, 43, 47, 66, 67, 71, 83, 93, 103]),
    "D": (cubic(x, y)-cubic(u, v)+II*(cubic(y, x)+cubic(v, u)),
          [3, 4, 5, 9, 10, 11, 15, 16, 17, 39, 53, 61]),
    "E": (K(x, u)+K(y, v)-u*y+v*x, [7, 28, 43, 71, 89, 97]),
    "F": (K(x, u)+K(y, v)+2*u*y-2*v*x, [7, 28, 43, 71, 75]),
    "G": (K(x, v)-K(y, u)-x*y+u*v, [36, 39, 57, 83, 103]),
    "H": (K(x, u)-K(y, v), [43, 47, 67, 71, 93]),
}


def restrictions(k, index, monomials):
    fam, a, b = lines[index]
    (i, j), (l, _) = pairs[fam]
    return sp.Matrix([[Z**((a*e[i]+b*e[l]) % 12) if e[i]+e[j] == t else 0
                       for e in monomials] for t in range(k+1)])


# The primitive 12th root Z specializes to 8 modulo 109.
cyclo = Z**4-Z**2+1
assert int(cyclo.subs(Z, 8)) % 109 == 0
profiles = {}
for name, (form, indices) in cases.items():
    form = sp.Poly(form, x, y, u, v)
    k = form.total_degree()
    assert form.is_homogeneous and 1 < k <= 3
    mon = [e for e in product(range(k+1), repeat=4) if sum(e) == k]
    coeffs = sp.Matrix([form.coeff_monomial(e) for e in mon])
    rows0 = sp.Matrix.vstack(*(restrictions(k, i, mon) for i in indices))
    # Give an exact form over Q(Z) and prove uniqueness by a nonzero minor.
    assert all(sp.rem(w, cyclo, Z) == 0 for w in rows0*coeffs), name
    reduced = rows0.subs(Z, 8).to_DM().convert_to(sp.GF(109))
    assert reduced.rank() == len(mon)-1, name
    if name == "H":
        assert 72 not in indices and lines[72] == (2, 0, 0)
        assert all(w == 0 for w in restrictions(k, 72, mon)*coeffs)
    assert len(indices) == len(set(indices))
    prof = tuple(map(int, k*sp.ones(108, 1)-sum(
        (M[:, j] for j in indices), sp.zeros(108, 1))))
    assert prof not in profiles
    profiles[prof] = name
    print(name, "unique section of degree", k)

identity = (0, 1, 2, 3)
motions = [(identity, p) for p in ((4, 4, 0), (0, 4, 4), (6, 0, 6), (2, 6, 8))]
motions.append(((0, 3, 2, 1), (0, 6, 8)))
bad = []
for perm, phases in motions:
    shift = tuple(a+s[perm[i]]-s[i] for i, a in enumerate((0,)+phases))
    perm108 = [lines.index(image(v, perm, shift)) for v in lines]
    assert sorted(perm108) == list(range(108))
    bad.append(perm108)

found = []
hyperplanes = moved = 0
for d, genus, contact_vector in candidates:
    full = tuple(contact_vector[i] for i in ids)
    if all(c == 1 for c in full):
        assert (d, genus) == (6, 10)
        hyperplanes += 1
        continue
    if full in profiles:
        name = profiles[full]
        assert d == (6 if name <= "E" else 7)
        print("Orbit", name, len({tuple(contact_vector[i] for i in a) for a in rational}))
        found.append(name)
        continue
    expansion = W*sp.Matrix(contact_vector)
    assert M*expansion == sp.Matrix(full)
    for perm in bad:
        rotated = tuple(full[i] for i in perm)
        if rotated != full and expansion.dot(sp.Matrix(rotated)) < 0:
            moved += 1
            break
    else:
        raise AssertionError((d, genus, contact_vector))
assert hyperplanes == 1 and moved == 6 and sorted(found) == sorted(cases)
print("One hyperplane, six negative moves, and the eight stated sections.")


p = 109
r, t, z, w = sp.symbols("r t z w")
variables = (r, t, z, w)


def line_matrix(j):
    """Columns generating a specified line over the residue field."""
    h, a, b = lines[j]
    result = sp.zeros(4, 2)
    for col, ((first, second), exponent) in enumerate(zip(pairs[h], (a, b))):
        result[first, col] = pow(8, exponent, p)
        result[second, col] = 1
    return result


def reduce(F):
    return sp.Poly(F, *variables, modulus=p)


def line_factor(j, maps):
    # Pull back the two linear equations of a line. Either their common
    # factor is linear in (r,t) or it is linear in (z,w).
    h, a, b = lines[j]
    eqs = [reduce(maps[i]-pow(8, e, p)*maps[l])
           for (i, l), e in zip(pairs[h], (a, b))]
    g = sp.gcd(*eqs)
    assert g.total_degree() == 1
    assert any(g.as_expr().free_symbols <= set(pair) for pair in ((r, t), (z, w)))
    return g


for name in "ABEFG":
    form, indices = cases[name]
    # A parametrization of the quadric by two skew rulings: match
    # orthogonal vectors on two skew lines of the quadric.
    H = sp.hessian(form, (x, y, u, v))
    assert int(H.det()) % p
    i, j = next((i, j) for i, j in permutations(indices, 2) if M[i, j] == 0)
    L1, L2 = line_matrix(i), line_matrix(j)
    h1 = sp.Matrix([r, t])
    g1, g2 = L2.T*H*L1*h1
    h2 = sp.Matrix([g2, -g1])
    maps = [reduce(f).as_expr() for f in z*L1*h1+w*L2*h2]
    assert reduce(form.subs(dict(zip((x, y, u, v), maps)))).is_zero
    mat = sp.Matrix([[f.coeff(m) for m in (r*z, r*w, t*z, t*w)] for f in maps])
    assert int(mat.det()) % p
    F = reduce(sum(f**6 if l < 2 else -f**6 for l, f in enumerate(maps)))
    for j in indices:
        F = F.exquo(line_factor(j, maps))
    bidegrees = {(e[0]+e[1], e[2]+e[3]) for e in F.monoms()}
    assert len(bidegrees) == 1
    h, k = bidegrees.pop()
    assert sorted((h, k)) == ([2, 4] if name in "ABE" else [3, 4])
    for i, j in product((r, t), (z, w)):
        V, W1 = [a for a in variables if a not in (i, j)]
        G = F.as_expr().subs({i: 1, j: 1})
        ideal = sp.groebner([G, G.diff(V), G.diff(W1)], V, W1, modulus=p)
        assert list(ideal) == [1], (name, i, j, list(ideal))
    print(name, "smooth residual of bidegree", (h, k))
print("All sextic checks passed.")
