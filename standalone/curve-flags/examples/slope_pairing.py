#!/usr/bin/env python3
"""Bilinear form, reflected Hall operators and two-ended tests in slopes.tex."""
from math import gcd

from cyclic_checks import PRIMES
from hall_action import Hall, apply_matrix, omega_sign, partitions, product


class Pairing:
    def __init__(self, hall):
        self.hall = hall
        self.products = {}
        self.actions = {}
        self.minus = {}

    def unflagged(self, z):
        return sum(c*omega_sign(a) for a, c in z.items()) % self.hall.mod

    def entry(self, a, b):
        if (a, b) not in self.products:
            for u in [a, b]:
                if u not in self.minus:
                    self.minus[u] = self.hall.nabla(-1, sum(u), {u: 1})
            raw = product(self.minus[a], self.minus[b], self.hall.mod)
            folded = self.hall.nabla(1, sum(a)+sum(b), raw)
            value = self.unflagged(folded)
            self.products[a, b] = self.products[b, a] = value
        return self.products[a, b]

    def apply(self, x, y):
        return sum(u*v*self.entry(a, b) for a, u in x.items() for b, v in y.items()) % self.hall.mod

    def power(self, d, e, k, a):
        key = (d, e, k, a)
        if key not in self.actions:
            self.actions[key] = self.hall.power(d, e, k, sum(a), {a: 1})
        return self.actions[key]

    def word(self, word, v):
        for d, e, k in reversed(word):
            cols = {a: self.power(d, e, k, a) for a in v}
            v = apply_matrix(cols, v, self.hall.mod)
        return v

    def determinant(self, size):
        shapes = partitions(size)
        a = [[self.entry(i, j) for j in shapes] for i in shapes]
        det = 1
        p = self.hall.mod
        for i in range(len(a)):
            pivot = next(j for j in range(i, len(a)) if a[j][i] % p)
            if pivot != i:
                a[i], a[pivot] = a[pivot], a[i]
                det = -det
            det = det*a[i][i] % p
            x = pow(a[i][i], -1, p)
            for row in a[i+1:]:
                mult = row[i]*x % p
                for k in range(i, len(a)):
                    row[k] = (row[k] - mult*a[i][k]) % p
        return det


def reflected_actions(form, bound=7):
    checked = 0
    for d in range(5):
        for e in range(5):
            if gcd(d, e) != 1:
                continue
            for k in range(1, bound//max(d, e)+1):
                for m in range(bound - k*max(d, e)+1):
                    for i in range(m+1):
                        for a in partitions(i):
                            for b in partitions(m-i):
                                left = form.apply({a: 1}, form.power(d, e, k, b))
                                right = form.apply(form.power(e, d, k, a), {b: 1})
                                assert left == right, (a, b, d, e, k, left, right)
                                checked += 1
    return checked


def two_ends(form):
    checked = 0
    words = [
        [(1, 2, 1), (2, 3, 1)],
        [(1, 3, 1), (1, 1, 2)],
        [(1, 2, 1), (2, 1, 1)],
        [(2, 3, 1), (1, 1, 1), (3, 2, 1)],
        [(1, 2, 2), (1, 1, 1)],
    ]
    for word in words:
        rev = [(e, d, k) for d, e, k in reversed(word)]
        for i, j in [(1, 0), (1, 1), (0, 2), (2, 1)]:
            for a in partitions(i):
                for b in partitions(j):
                    left = form.apply({a: 1}, form.word(word, {b: 1}))
                    right = form.apply(form.word(rev, {a: 1}), {b: 1})
                    assert left == right, (word, a, b, left, right)
                    checked += 1
    return checked


def example(form):
    h = form.hall
    s = h.t
    y = h.inv(h.q)
    p = h.mod
    expected = (1 + s*(y*y+y-1) + s*s*(y**3-y)
                + s**3*(y**3-y*y) + s**4*(y**4-y**3)) % p
    word = [(1, 2, 1), (2, 3, 1)]
    assert form.unflagged(form.word(word, {(): 1}))*y**4 % p == expected
    assert form.unflagged(form.word(word[::-1], {(): 1}))*y**4 % p != expected


if __name__ == "__main__":
    for prime in PRIMES:
        for q, s in [(23, 37), (11, 19)]:
            form = Pairing(Hall(q, s, prime))
            print('parameters', prime, q, s, flush=True)
            print('adjunction', reflected_actions(form), flush=True)
            print('paired words', two_ends(form), flush=True)
            print('determinants', [form.determinant(i) for i in range(5)], flush=True)
            example(form)
            print('rank-five scalar and order check passed', flush=True)
