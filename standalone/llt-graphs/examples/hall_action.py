#!/usr/bin/env python3
"""Small exact evaluations of the positive elliptic Hall action.

Coordinates are ordinary power sums. Arithmetic is in a caller-specified
prime field used for verification, unrelated to any field of point counts.
An exceptional specialization raises Singular. No symbolic Macdonald
polynomial tables or geometric counts are used.
"""
from functools import cache
from itertools import combinations
from math import factorial, gcd, prod
from collections import Counter


class Singular(ValueError):
    """A denominator vanished, or D_0 did not separate the partitions."""


@cache
def partitions(n, bound=None):
    if n == 0:
        return ((),)
    result = []
    for first in range(n if bound is None else min(bound, n), 0, -1):
        for tail in partitions(n-first, first):
            result.append((first,) + tail)
    return tuple(result)


@cache
def join(a, b):
    return tuple(sorted(a+b, reverse=True))


@cache
def z_part(shape):
    return prod(i**count * factorial(count) for i, count in Counter(shape).items())


def omega_sign(shape):
    return (-1)**(sum(shape)-len(shape))


@cache
def monomial(shape, nu):
    """Coefficient of m_nu in p_shape, allowing a composition as nu."""
    if not shape:
        return int(not any(nu))
    step = shape[0]
    return sum(monomial(shape[1:], nu[:i]+(a-step,)+nu[i+1:])
               for i, a in enumerate(nu) if a >= step)


@cache
def splits(shape):
    terms = Counter()
    for size in range(len(shape)+1):
        for chosen in combinations(range(len(shape)), size):
            take = tuple(shape[i] for i in chosen)
            rest = tuple(x for i, x in enumerate(shape) if i not in chosen)
            terms[take, rest] += 1
    return tuple(terms.items())


def add_scaled(out, vec, factor, modulus):
    for index, value in vec.items():
        out[index] = (out.get(index, 0) + factor*value) % modulus


def product(left, right, modulus):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            c = join(a, b)
            result[c] = (result.get(c, 0) + x*y) % modulus
    return result


def apply_matrix(columns, vector, modulus):
    result = {}
    for a, x in vector.items():
        if x:
            add_scaled(result, columns[a], x, modulus)
    return result


def omega(vector, modulus):
    return {a: omega_sign(a)*x % modulus for a, x in vector.items()}


class Hall:
    """Parameters q,t of the shuffle algebra, with q = L^(-1), t = s."""

    def __init__(self, q, t, modulus):
        self.mod = modulus
        self.q = q % modulus
        self.t = t % modulus
        self.m = {}
        self.elementary = {}
        self.gamma = {}
        self.diagonal = {}
        self.spectral = {}

    def inv(self, x):
        if x % self.mod == 0:
            raise Singular("zero denominator")
        return pow(x, -1, self.mod)

    def M(self, i):
        if i not in self.m:
            self.m[i] = ((1-pow(self.q, i, self.mod))
                         * (1-pow(self.t, i, self.mod))) % self.mod
        return self.m[i]

    def elementary_at(self, n):
        if n not in self.elementary:
            self.elementary[n] = {
                a: omega_sign(a)*self.inv(z_part(a)) % self.mod for a in partitions(n)
            }
        return self.elementary[n]

    def gamma_at(self, n, inverse):
        """Coefficient of v^n in Omega[+/-v X/M]."""
        if (n, inverse) not in self.gamma:
            self.gamma[n, inverse] = {
                a: (-1)**(len(a)*inverse) *
                self.inv(z_part(a)*prod(self.M(i) for i in a)) % self.mod
                for a in partitions(n)
            }
        return self.gamma[n, inverse]

    def D(self, step, vector):
        """BHMPS D_step, removing chosen power sums then multiplying by e."""
        result = {}
        for shape, scalar in vector.items():
            for (take, rest), ways in splits(shape):
                degree = sum(take)
                if degree+step < 0:
                    continue
                factor = (scalar * ways * (-1)**degree
                          * prod(self.M(i) for i in take)) % self.mod
                for created, coeff in self.elementary_at(degree+step).items():
                    key = join(rest, created)
                    result[key] = (result.get(key, 0) + factor*coeff) % self.mod
        return result

    def B(self, shape, k):
        return sum(pow(self.q, j*k, self.mod)*pow(self.t, i*k, self.mod)
                   for i, width in enumerate(shape) for j in range(width)) % self.mod

    def eigendata(self, degree):
        if degree not in self.spectral:
            shapes = partitions(degree)
            roots = [(1-self.M(1)*self.B(a, 1)) % self.mod for a in shapes]
            if len(set(roots)) != len(shapes):
                raise Singular("repeated eigenvalue")
            matrix = {a: self.D(0, {a: 1}) for a in shapes}
            self.spectral[degree] = shapes, roots, matrix
        return self.spectral[degree]

    def diagonal_action(self, key, values, degree, vector):
        """Evaluate the interpolating polynomial of D_0 in Newton form."""
        shapes, roots, matrix = self.eigendata(degree)
        if (degree, key) not in self.diagonal:
            table = [values(a) % self.mod for a in shapes]
            for width in range(1, len(shapes)):
                for i in range(len(shapes)-1, width-1, -1):
                    table[i] = ((table[i]-table[i-1]) *
                                self.inv(roots[i]-roots[i-width])) % self.mod
            self.diagonal[degree, key] = table
        coeffs = self.diagonal[degree, key]
        out = {}
        for i in range(len(shapes)-1, -1, -1):
            old = out
            out = apply_matrix(matrix, old, self.mod)
            add_scaled(out, old, -roots[i], self.mod)
            add_scaled(out, vector, coeffs[i], self.mod)
        return out

    def nabla(self, step, degree, vector):
        def eigenvalue(a):
            horizontal = sum(width*(width-1)//2 for width in a)
            vertical = sum(i*width for i, width in enumerate(a))
            return pow(self.q, step*horizontal, self.mod)*pow(self.t, step*vertical, self.mod)

        return self.diagonal_action(("nabla", step), eigenvalue, degree, vector)

    def power(self, d, e, k, degree, vector):
        """Apply p_k[-M X^(d,e)] to a vector of the stated degree."""
        assert d >= 0 and e >= 0 and gcd(d, e) == 1 and k > 0
        if d == 0:
            return {join(a, (k,)): x for a, x in vector.items()}
        if e == 0:
            def horizontal(a):
                return (-1)**(k-1)*(1-self.M(k)*self.B(a, k))
            return self.diagonal_action(("horizontal", k), horizontal, degree, vector)
        if d >= e:
            steps, residue = divmod(d, e)
            inn = self.nabla(-steps, degree, vector)
            mid = self.power(residue, e, k, degree, inn)
            return self.nabla(steps, degree+e*k, mid)

        # On a word of d*k D-generators the top coefficient of
        # Gamma(v) word Gamma(v)^(-1) raises every index by one.
        total = {}
        for j in range(d*k+1):
            inn = product(vector, self.gamma_at(j, True), self.mod)
            mid = self.power(d, e-d, k, degree+j, inn)
            out = product(mid, self.gamma_at(d*k-j, False), self.mod)
            add_scaled(total, out, 1, self.mod)
        return total

    def action(self, d, e, polynomial, degree=0, vector=None):
        """Apply f[-M X^(d,e)], leaving the coefficients of f fixed."""
        if vector is None:
            assert degree == 0
            vector = {(): 1}
        total = {}
        for shape, multiplicity in polynomial.items():
            if multiplicity % self.mod == 0:
                continue
            result = vector
            size = degree
            for k in shape:
                result = self.power(d, e, k, size, result)
                size += e*k
            add_scaled(total, result, multiplicity, self.mod)
        return total

    def transfer(self, e, d, r, vector):
        """Oblomkov's T(L,s) on the power-sum coordinates of the input."""
        assert all(sum(a) == r for a in vector)
        index = (e*d*r*r-(e+d-1)*r)//2
        out = omega(self.action(d, e, omega(vector, self.mod)), self.mod)
        return {a: x*pow(self.q, -index, self.mod) % self.mod for a, x in out.items()}


def interpolate(xs, ys, modulus):
    """Dense low-degree-first coefficients over a prime field."""
    assert len(xs) == len(ys)
    coeffs = [0]*len(xs)
    basis = [1]
    for x, y in zip(xs, ys):
        value = sum(a*pow(x, i, modulus) for i, a in enumerate(coeffs)) % modulus
        scale = sum(a*pow(x, i, modulus) for i, a in enumerate(basis)) % modulus
        factor = (y-value)*pow(scale, -1, modulus) % modulus
        for i, a in enumerate(basis):
            coeffs[i] = (coeffs[i]+factor*a) % modulus
        basis = [(a-x*b) % modulus for a, b in zip([0]+basis, basis+[0])]
    return coeffs


def monomial_coordinates(vector, rank, modulus):
    return {
        nu: sum(x*monomial(a, nu) for a, x in vector.items()) % modulus
        for nu in partitions(rank)
    }
