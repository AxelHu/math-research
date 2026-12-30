#!/usr/bin/env python3
"""Check the blowdown rule by three independent lattice enumerations.

The ideal tests use monic plane equations and the normalization tests use
direct sums of monomial branches with arbitrary slopes. No shape count from
the old curve is used to generate a lattice on either of the two new ones.
"""
from collections import Counter
from functools import cache
from math import comb, gcd

from torus_series import composition
from torus_ideals import flag_count, lattice_counts


def series(m, q, limit, data, operator=None):
    args = () if operator is None else (operator,)
    return list(lattice_counts(m, q, limit, data, *args))


def ideal_inputs(m, d, q, limit, terms):
    """Lower terms are tuples (w exponent, z exponent, coefficient)."""
    assert all(0 <= j < m and 0 <= i < d and i+j for j, i, _ in terms)
    # f = w^m - z^d - sum a w^j z^i.
    relation = [(0, d, 1), *terms]
    old = [(i*m + j, a % q) for j, i, a in relation]
    section = [(i*(m+1)+j+1, a % q) for j, i, a in relation]
    # w^d f(w,u/w) = w^(m+d) - u^d - sum a w^(d-i+j) u^i.
    contracted = [(i*(m+d)+d-i+j, a % q) for j, i, a in relation]
    c = comb(d-1, 2)
    return (series(m, q, limit, old), series(m+1, q, limit, section),
            series(m+d, q, limit+c, contracted))


def action(branches):
    """The coordinate x=t^p and the operator w=unit*t^n in each block."""
    out = []
    rank = sum(p for p, _, _ in branches)
    for p, n, unit in branches:
        offset = len(out)
        for i in range(p):
            degree, row = divmod(i+n, p)
            out.append((rank*degree+offset+row, unit))
    return out


def block_operator(v, rank, q, columns):
    result = [0]*len(v)
    for i, a in enumerate(v):
        if a:
            k, j = divmod(i, rank)
            shift, value = columns[j]
            index = k*rank + shift
            if index < len(v):
                result[index] += value*a
    return bytes(x % q for x in result)


def normalization_inputs(m, d, q, limit, branches):
    assert m == sum(p for p, _, _ in branches)
    assert d == sum(n for _, n, _ in branches)
    assert all(gcd(p, n) == 1 and unit % q for p, n, unit in branches)
    section = [*branches, (1, 0, 0)]
    # For the contraction x=wz=unit*t^(p+n), the powers of x in the
    # action of w must be divided by that unit.
    contracted = [(p+n, n, unit) for p,n,unit in branches]
    columns = [(i, a * pow(a, -(i//(m+d)), q) % q)
               for i, a in action(contracted)]
    return (series(m, q, limit, action(branches), block_operator),
            series(m+1, q, limit, action(section), block_operator),
            series(m+d, q, limit, columns, block_operator))


@cache
def elementary(r):
    if not r:
        return [((), 1)]
    return [(nu, (-1)**(r-len(nu)))
            for nu in (composition(mask, r) for mask in range(1 << (r-1)))]


@cache
def skew(shape, nu, r, q):
    return sum(sign*flag_count(shape, nu+parts, q)
               for parts, sign in elementary(r))


def marked(nu):
    for i, part in enumerate(nu):
        yield nu[:i] + ((part-1,) if part > 1 else ()) + nu[i+1:]


def check(m, d, q, limit, data, ideals):
    assert 1 < q < 256 and all(q % x for x in range(2, q))
    if ideals:
        old, section, contracted = ideal_inputs(m, d, q, limit, data)
    else:
        old, section, contracted = normalization_inputs(m, d, q, limit, data)
    c = comb(d-1, 2)
    checks = 0
    for mask in range(1 << m):
        nu = composition(mask, m+1)
        f = [sum(mult*sum(flag_count(shape, v, q) for v in marked(nu))
                 for shape, mult in counts.items()) for counts in old]
        g = [sum(mult*flag_count(shape, nu, q)
                 for shape, mult in counts.items()) for counts in section]
        e = [sum(mult*skew(shape, nu, d-1, q)
                 for shape, mult in counts.items()) for counts in contracted]
        assert all(v >= 0 and v % q**c == 0 for v in e)
        if ideals:
            assert not any(e[:c])
            h = [v//q**c for v in e[c:]]
        else:
            h = [v//q**c for v in e]
        for k in range(limit+1):
            left = g[k] - (g[k-1] if k else 0)
            if ideals:
                right = (q**d*f[k-d] if k >= d else 0) + h[k]
                if k:
                    right -= (q+1)*h[k-1]
                if k >= 2:
                    right += q*h[k-2]
            else:
                right = q**d*f[k] - (q-1)*(h[k]-(h[k-1] if k else 0))
            assert left == right, (m,d,q,data,ideals,k,nu,left,right)
            checks += 1
    tag = 'ideals' if ideals else 'normalization'
    sizes = [sum(row.values()) for row in (old[-1],section[-1],contracted[-1])]
    print(f"{tag} (m,d)=({m},{d}), F_{q}, data={data}, length {limit}, "
          f"final counts {sizes}, {checks} flag checks", flush=True)


if __name__ == '__main__':
    assert __debug__, "Run with assertions enabled"
    for case in [(1,1,3,9,[]), (3,1,3,7,[]), (2,3,3,7,[]),
                 (3,2,5,6,[(1,1,2)]), (3,3,2,8,[(1,1,1),(2,2,1)]),
                 (2,4,3,6,[(1,1,1)]), (4,3,3,6,[(1,1,2),(3,1,1)]),
                 (3,4,2,6,[(2,1,1)]), (4,4,2,6,[(1,2,1),(2,1,1)])]:
        check(*case, True)
    for case in [(1,1,3,6,[(1,1,1)]), (2,3,3,5,[(2,3,1)]),
                 (2,3,3,5,[(1,1,1),(1,2,1)]), (3,3,3,4,[(2,1,2),(1,2,1)]),
                 (3,4,2,4,[(2,3,1),(1,1,1)]), (4,2,3,4,[(3,1,1),(1,1,1)]),
                 (3,5,2,4,[(2,3,1),(1,2,1)])]:
        check(*case, False)
    print("All blowdown checks passed.")
