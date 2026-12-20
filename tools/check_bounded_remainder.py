#!/usr/bin/env python3
"""Finite diagnostics for the circle entropy bound with a bounded remainder.

Only integer and rational operations enter the residue and ray checks.
Entropy identities are independently evaluated in floating point. No
sampled inequality enters the mathematical proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import fsum, gcd, log


def require(value, context):
    if not value:
        raise AssertionError(context)


def close(left, right, context):
    require(abs(left - right) <= 3e-10 * (1 + abs(right)), (context, left, right))


def factors(n):
    out = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1
    if n > 1:
        out[n] += 1
    return out


def private_part(p, q):
    while gcd(p, q) > 1:
        p //= gcd(p, q)
    return p


def adjusted(p, q):
    left, right = factors(p), factors(q)
    ratio = min(Fraction(left[prime], degree) for prime, degree in right.items())
    a, b = ratio.denominator, ratio.numerator
    # Compute from valuations to avoid large intermediate powers.
    exponents = [a * left[t] - b * right[t] for t in left.keys() | right.keys()]
    require(min(exponents) == 0, ("extremal exponent", p, q))
    return p ** a // q ** b


def check_adjustments(limit):
    count, common = 0, 0
    for p in range(2, limit):
        for q in range(2, limit):
            a, b = adjusted(p, q), adjusted(q, p)
            if a == 1 or b == 1:
                require(a == b == 1, ("dependent pair", p, q))
                continue
            require(private_part(a, b) > 1 and private_part(b, a) > 1,
                    ("missing prime", p, q, a, b))
            count += 1
            common += gcd(a, b) > 1
    print(f"independent pairs={count}, still sharing primes after adjustment={common}")


def check_propagation(limit):
    cases = 0
    for p in range(2, limit):
        for b in range(2, limit):
            q = b
            while q <= p or q % gcd(p, q) ** 2:
                q *= b
            g = gcd(p, q)
            P, Q = p // g, q // g
            require(gcd(g, P) == 1 and Q % g == 0, ("split", p, q))
            left = {P * i % p for i in range(p)}
            right = {Q * i % p for i in range(p)}
            # Q n0 = P n_minus and P n0 = Q n_plus modulo p.
            allowed = {i for i in range(p) if Q*i % p in left and P*i % p in right}
            require(allowed == {0}, ("propagation", p, q, allowed))
            cases += 1
    print(f"three-neighbour residue tests={cases}")


def valuation(n, prime):
    degree = 0
    while n % prime == 0:
        n //= prime
        degree += 1
    return degree


def check_ray(p, q, seed, changes, steps=128):
    g = gcd(p, q)
    P, Q = p // g, q // g
    require(q > p and Q % g == 0, ("power adjustment", p, q))
    primes = factors(Q)
    # Q*y[j+1] = P*y[j] + an integer. Vary the activation times.
    y = [Fraction(0), Fraction(seed, Q)]
    for j in range(1, 5 * steps):
        y.append((P * y[j] + changes.get(j, 0)) / Q)
    lines = []
    for prime, a in primes.items():
        activation = next((j for j in range(1, len(y))
                           if y[j].denominator % prime == 0), None)
        if activation is None:
            continue
        b = valuation(p, prime)
        degree = valuation(y[activation].denominator, prime)
        c = a * activation - degree
        require(0 <= c and 1 <= degree <= a, ("activation", p, q, prime))
        lines.append((a, b, c))
        for j in range(1, len(y)):
            require(valuation(y[j].denominator, prime) == max(0, a*j-c),
                    ("denominator", p, q, prime, j))
    require(lines, ("empty envelope", p, q))
    labels = set()
    samples = 0
    for s in range(steps):
        offset, line = min((Fraction(b*s+c, a), (a,b,c)) for a,b,c in lines)
        labels.add(line)
        u, v, _ = line
        require(p ** u * P ** v != Q ** v, ("dependence", p, q, u, v))
        floor = int(offset)
        boundary = (p ** s * y[floor]).denominator
        require(boundary == 1, ("boundary", p, q, s, floor, boundary))
        for distance in range(1, 17):
            j = floor + distance
            z = p ** s * y[j]
            require(1 < z.denominator <= Q ** distance, ("ray", s, distance, z))
            z_next = p ** (s+u) * y[j+v]
            require((Q ** v * z_next - p ** u * P ** v * z).denominator == 1,
                    ("congruence", p, q, s, distance))
            samples += 1
    return samples, len(labels)


def check_rays():
    cases = [
        (6, 20, 5, {17: 1}),           # shared 2 and private 5
        (12, 32, 4, {}),                # a single sloping boundary
        (12, 4320, 180, {11: 5, 37: 1}),
        (6, 324, 27, {5: 1}),           # P=1
        (5, 12, 1, {}),                 # a horizontal boundary
    ]
    results = [check_ray(*case) for case in cases]
    require(max(x[1] for x in results) >= 2, "need a change of slope")
    print(f"rational ray samples={sum(x[0] for x in results)}, active lines={results}")


def entropy(values):
    buckets = Counter(values)
    n = buckets.total()
    return log(n) - fsum(v * log(v) for v in buckets.values()) / n


def conditional(values, given):
    return entropy(zip(values, given)) - entropy(given)


def posterior(values, given):
    table = defaultdict(Counter)
    for value, cond in zip(values, given):
        table[cond][value] += 1
    return table


def entropy_lookup(values, given, size):
    laws = posterior(values, given)
    entropies = {}
    for cond, row in laws.items():
        total = row.total()
        entropies[cond] = -fsum(v / total * log(v / total) for v in row.values()) / log(size)
    return [entropies[key] for key in given]


def weighted_information(labels, scale):
    counts = Counter(labels)
    return {a: max(0.0, 1 + log(v / len(labels)) / scale) for a,v in counts.items()}


def check_stability(R, Rp, T, A, U, full_information):
    require(Counter(R) == Counter(Rp), "word stationarity")
    K, L = log(A), log(U)
    c = weighted_information(R, K)
    n = len(R)
    impurity = fsum(min(c[r], 1-c[r]) for r in R) / n
    err = fsum(abs(c[r]-c[rp]) for r,rp in zip(R,Rp)) / n
    event = [i for i,(r,rp) in enumerate(zip(R,Rp)) if c[r] <= 0.5 < c[rp]]
    other = sum(c[rp] <= 0.5 < c[r] for r,rp in zip(R,Rp))
    require(len(event) == other, "balance")
    if event:
        V = [R[i] for i in event]
        Vp = [Rp[i] for i in event]
        tail = [T[i] for i in event]
        mass = len(V) / n
        before, after = [r % U for r in V], [r % U for r in Vp]
        close(conditional(before, tail), conditional(after, tail), "event transfer")
        require(mass * (entropy(before) - entropy(after)) <=
                full_information + log(2) + 1e-9, "revealing the event")
        require(mass * (K - entropy(V)) <= K * impurity + 1 + 1e-9, "low information")
        require(mass * entropy(Vp) <= K * impurity + 1e-9, "high information")
        require(mass * L <= 2*K*impurity + full_information + log(2)+1 + 1e-9,
                "mismatch")
    require(L*err <= 2*((L+2*K)*impurity + full_information + log(2)+1) + 1e-9,
            "stability")
    return len(event)


def check_restricted(R, Rp, T, p, private, m, full_information):
    # Keep a nonstationary sublaw. A repeated word can contribute to
    # both the retained and discarded part of the sample.
    n = len(R)
    event = [i % 3 != 0 and (x + t) % 5 != 1 for i,(x,t) in enumerate(zip(R,T))]
    V = [x for x, keep in zip(R, event) if keep]
    Vp = [x for x, keep in zip(Rp, event) if keep]
    delta = (Counter(Vp) - Counter(V)).total() / n
    total, moving, restrict = 0.0, 0.0, 0.0
    mass = len(V) / n
    event_info = entropy(R) - conditional(R, event)
    for i in range(m):
        modulus = p ** i

        def table(words):
            suffixes = [r % modulus for r in words]
            digits = [r // modulus % p % private for r in words]
            h = entropy_lookup(digits, suffixes, private)
            return {b: a * log(private) for a,b in zip(h, suffixes)}

        ambient, old, new = table(R), table(V), table(Vp)
        total += fsum((old[r % modulus] - old.get(rp % modulus, 0.0))**2
                      for r,rp in zip(V,Vp)) / n
        moving += fsum((old[r % modulus] - new[rp % modulus])**2
                       for r,rp in zip(V,Vp)) / n
        restrict += fsum((ambient[r % modulus] - old[r % modulus])**2 for r in V) / n
    require(0 <= delta <= mass and 0 < mass < 1, "sublaw size")
    require(restrict <= 4*private*event_info + 1e-9, "restricted profile")
    cost = 48*private*full_information + 24*private*log(2)
    require(moving <= cost+1e-9, "two restricted laws")
    require(total <= cost + 3*m*log(private)**2*delta+1e-9, "one fixed profile")
    return delta


def check_grid():
    cases = 0
    for k in range(1, 18):
        for r in range(k, 65):
            R = (r+k-1) // k
            den = k*R*r
            # Test every boundary from either grid and both sides.
            mesh = {j*r for j in range(k*R)} | {i*k*R for i in range(r)}
            points = sorted({(x+d) % den for x in mesh for d in (-1,0,1)})
            original = [r*x // den for x in points]
            image = [R*(k*x % den) // den for x in points]
            branch = [k*x // den for x in points]
            buckets = posterior(original, list(zip(branch,image)))
            require(all(max(labels)-min(labels) <= 1 for labels in buckets.values()),
                    ("adjacent cells", r, k))
            require(entropy(original) <= entropy(image) + log(k) + log(2)+1e-9,
                    ("entropy pullback", r, k))
            cases += 1
    print(f"grid comparisons={cases}")


def check_sharpness():
    def h(probs):
        return -fsum(t * log(t) for t in probs if t)

    cases = 0
    for k in (1, 5, 7, 11, 31):
        for a in (Fraction(0), Fraction(1, 8), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
            for M in (1, 2, 17, 128, 1024):
                row = [a + (1-a)/M] + [(1-a)/M] * (M-1)
                full = [(1-a)/(k*M) + (a/k if i%M == 0 else 0) for i in range(k*M)]
                require(full == [t/k for t in row] * k, "periodic mixture")
                close(log(k*M) - h(full), log(M) - h(row), "sharp family")
                residual = a*log(M) - (log(M)-h(row))
                require(-1e-9 <= residual <= h([a,1-a])+1e-9, "binary mixing cost")
                cases += 1
    print(f"Haar and atom mixtures={cases}")


def check_transfer(p, q, m, j, denominator):
    require(gcd(denominator, p*q) == 1, ("noninvariant grid", denominator))
    private = private_part(p, q)
    require(private > 1, "no private prime")
    A, B = p ** m, q ** j
    # A nonuniform invariant law with repeated samples.
    points = list(range(denominator)) + [0] * (denominator // 3)
    points += [i for i in range(denominator) if gcd(i, denominator) > 1]
    transformed = [B*x % denominator for x in points]
    require(Counter(points) == Counter(transformed), "invariance")
    R = [A*x // denominator for x in points]
    Rp = [A*x // denominator for x in transformed]
    T = [B*(A*x % denominator) // denominator for x in points]
    require(all((B*r+t) % A == rp for r,rp,t in zip(R,Rp,T)), "whole word")
    U = private ** m
    low, lowp = [r % U for r in R], [r % U for r in Rp]
    close(conditional(low,T), conditional(lowp,T), "whole-word projection")
    full_information = entropy(R) - conditional(R,T)
    entropy_sum = 0.0
    failures = 0
    projected = 0.0
    for n in range(m):
        modulus = p ** n
        digits = [r // modulus % p for r in R]
        suffix = [r % modulus for r in R]
        suffixp = [r % modulus for r in Rp]
        old = [a % private for a in digits]
        new = [r // modulus % p % private for r in Rp]
        both = list(zip(suffix,T))
        inv = posterior(suffix, list(zip(suffixp,T)))
        failures += sum(len(bucket) > 1 for bucket in inv.values())
        for a,b,k,t,y in zip(old,new,suffix,T,suffixp):
            carry, tail = divmod(B*k+t, modulus)
            require(tail == y and (B*a + carry) % private == b,
                    ("carry", p, q, m, j, n))
        close(conditional(old,both), conditional(new,both), "given old suffix and tail")
        close(conditional(old,suffix), conditional(new,suffixp), "stationary projection")
        drop = conditional(old,suffix) - conditional(old,both)
        loss = conditional(digits,suffix) - conditional(digits,both)
        close(drop, conditional(new,suffixp)-conditional(new,both), "two refinements")
        require(-1e-10 <= drop <= loss + 1e-10, ("information loss", drop, loss))
        projected += drop
        entropy_sum += loss
        # |d(-v^2 log v^2)/dv| <= 2 on [0,1]. Cauchy and Hellinger
        # give an explicit squared entropy bound for the two refinements.
        h = entropy_lookup(old, suffix, private)
        hp = entropy_lookup(new, suffixp, private)
        error = fsum((u-v)**2 for u,v in zip(h,hp)) / len(h)
        require(error <= 16 * private * drop / log(private)**2 + 1e-9,
                ("transport", error, drop, private))
    close(entropy_sum, full_information, "reverse chain")
    require(projected <= full_information + 1e-10, "projection budget")
    rises = check_stability(R, Rp, T, A, U, full_information)
    delta = check_restricted(R, Rp, T, p, private, m, full_information)
    return failures, projected, rises, delta


def main():
    check_adjustments(48)
    check_propagation(36)
    check_rays()
    check_grid()
    check_sharpness()
    cases = [(p, q, m, j, denominator)
             for p,q in ((6,10), (10,6), (12,20), (20,12), (2,3), (15,21))
             for m in (2,3,4)
             for j in (1,2,3)
             for denominator in (143, 1009)]
    tests = [check_transfer(*case) for case in cases]
    failures = sum(v[0] for v in tests)
    rises = sum(v[2] for v in tests)
    require(failures > 0 and any(v[1] > 0.01 for v in tests), "insufficient coverage")
    require(rises > 0 and any(v[3] > 0.1 for v in tests), "missing discrepancies")
    print(f"tested sublaws={len(tests)}, upward threshold crossings={rises}")
    print(f"transfer tests={len(tests)}, noninvertible suffix groups={failures}")
    print("finite checks passed")


if __name__ == "__main__":
    main()
