"""Finite checks for #238. Python 3.11+, standard library only.

The residue counts, envelope inequalities and finite code masses use integers
or rational arithmetic. Circle coordinates, variances and logs are numerical.
"""

from cmath import exp
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, exp as real_exp, fsum, log, pi, prod, sqrt, tau


def check_close(x, y, tol=1e-9):
    if abs(x-y) > tol * max(1, abs(x), abs(y)):
        raise AssertionError((x, y))


def character(x):
    return exp(1j * tau * x)


def spectrum(values):
    """Return the normalized discrete Fourier transform for a power of two."""
    n = len(values)
    if n == 1:
        return list(values)
    even = spectrum(values[::2])
    odd = spectrum(values[1::2])
    rotated = [v * character(-k / n) for k, v in enumerate(odd)]
    return ([(a + b) / 2 for a, b in zip(even, rotated)]
            + [(a - b) / 2 for a, b in zip(even, rotated)])


def fourth_moment():
    total = 0
    for b in (2, 3, 4, 5, 9):
        for n in range(3, 37):
            grid = b**n - 1
            counts = Counter((b**i + b**j) % grid for i in range(n) for j in range(n))
            assert sum(c*c for c in counts.values()) == 2*n*n-n
            assert len(counts) == n*(n+1)//2
            total += 1
    print(f"Exact fourth-moment counts on {total} grids")


def valuations(t):
    return (t & -t).bit_length() if t else 0


def normalized(caps, weights):
    """Exact running normalization in the thinning lemma."""
    amounts = []
    reservoirs = [Q(1)]
    critical_sum = Q(0)
    for v, a in zip(caps, weights, strict=True):
        F = reservoirs[-1] + a*v
        p = v/F
        assert 0 <= p <= v
        assert a*p == 1 - reservoirs[-1]/F
        critical_sum += a*p
        assert float(critical_sum) <= log(float(F)) + 1e-12
        reservoirs.append(F)
        amounts.append(p)
    return amounts, reservoirs


def finite_labels(b, levels, step, weight):
    """Mixture of all labelled cycles, with a sharp drop in the envelope."""
    P = 2**levels
    C = Q(40, (b-1)**2)
    assert C > 4*pi*pi/(b-1)**2

    def s(m):
        if m > P:
            return Q(0)
        return (Q(1) if m < step else Q(1, 31)) / m

    caps = [min(Q(1, 2), 2**k*(s(2**k) - s(2**(k+1)))/C)
            for k in range(1, levels+1)]
    if weight == "cap":
        ps, F = caps, [Q(1)] * (levels+1)
    else:
        ps, F = normalized(caps, [k**weight for k in range(1, levels+1)])
    assert all(0 <= p <= Q(1, 2) for p in ps)
    exact_mass = Q(0)
    last = Counter()
    powers = [0.0] * P
    for bits in product((0, 1), repeat=levels):
        probability = prod(p if bit else 1-p for p, bit in zip(ps, bits))
        exact_mass += probability
        last_one = max([0] + [j for j, bit in enumerate(bits, 1) if bit])
        last[last_one] += probability
        digits = [0] + [bits[valuations(t)-1] for t in range(1, P)]
        period = 2**last_one
        assert digits == digits[:period] * (P//period)
        assert period == 1 or digits[period//2] != digits[0]
        denominator = b**P-1
        number = sum(bit * b**(P-t-1) for t, bit in enumerate(digits))
        values = [character((number * pow(b, t, denominator) % denominator) / denominator)
                  for t in range(P)]
        coeff = spectrum(values)
        for k, v in enumerate(coeff):
            powers[k] += float(probability)*abs(v)**2
    assert exact_mass == 1
    for j in range(1, levels+1):
        assert last[j] == ps[j-1]*prod(1-p for p in ps[j:])
    check_close(fsum(powers), 1)
    powers.sort(reverse=True)
    max_ratio = 0.0
    for m in range(1, P+1):
        j = m.bit_length()-1
        bound = C * sum((p / 2**k for k, p in enumerate(ps, 1) if k > j), Q(0))
        assert bound * F[min(j+1, levels)] <= s(2**(j+1)) <= s(m)
        actual = fsum(powers[m:])
        assert actual <= float(bound) + 1e-12
        max_ratio = max(max_ratio, actual/float(s(m)))
    print(f"b={b}, levels={levels}, drop at {step}, weight={weight}, {P} ranks, "
          f"largest observed E_m^2/s_m={max_ratio:.6g}")


def rounding(z):
    def law(a):
        if abs(a) > 2+1e-12:
            raise AssertionError(a)
        p = min(1, abs(a)/2)
        return [(0, 1-p), (2 if a >= 0 else -2, p)]
    for r, pr in law(z.real):
        for i, pi_ in law(z.imag):
            yield complex(r, i), pr*pi_


def mean_sq(v):
    return fsum(abs(x)**2 for x in v)/len(v)


def projection(u, frequencies):
    P = len(u)
    coeff = spectrum(u)
    return [sum(coeff[k] * character(k*t/P) for k in frequencies) for t in range(P)]


def sampling(b, P=8):
    """Enumerate every time, every symbol and all allowed predictions in a round."""
    grid = b**P-1
    words = sorted({x * pow(b, t, grid) % grid
                    for x in (0, 1, 3, b*b+1, grid//2) for t in range(P)})
    vectors = [[character((x*pow(b, t, grid) % grid)/grid) for t in range(P)]
               for x in words]
    L = b/2
    checks = 0
    for u in vectors:
        coeff = spectrum(u)
        axis = sorted(range(P), key=lambda k: -abs(coeff[k]))
        for h in range(P):
            v = u[h:]+u[:h]
            delta = [abs(x-y) for x, y in zip(u, v)]
            for t, d in enumerate(delta):
                assert b*d <= delta[(t+1)%P] + b*(b-1)/2*d*d + 1e-10
            D = mean_sq(delta)
            assert fsum(delta)/P <= L*D + 1e-10
            for m in (1, 2, 4, 8):
                base = projection(u, axis[:m])
                loss = mean_sq([x-y for x, y in zip(u, base)])
                assert D <= m*(L*D)**2+4*loss+1e-10
        for m in (1, 2, 4, 8):
            support = list(range(m))
            g = projection(u, support)
            # Move off the exact projection while remaining in the same subspace.
            g = [0.94*x+complex(0.01, -0.03) for x in g]
            previous_error = mean_sq([x-y for x, y in zip(u, g)])
            predicted = []
            for t in range(P):
                def cost(v):
                    return fsum(abs(v[j]-g[(t+j)%P])**2 / b**j for j in range(P))
                predicted.append(min(vectors, key=cost)[0])
            first_moment = fsum(abs(x-y) for x, y in zip(u, predicted)) / P
            assert first_moment <= 4*L*previous_error + 1e-10

            avg = [0j]*P
            energy = probability = 0.0
            for t in range(P):
                kernel = [sum(character(k*(s-t)/P) for k in support) for s in range(P)]
                check_close(mean_sq(kernel), m)
                diff = u[t]-predicted[t]
                check_close(sum(p*v for v, p in rounding(diff)), diff)
                for w, weight in rounding(diff):
                    probability += (w != 0)*weight/P
                    step = [(predicted[t]+w-g[t])*v for v in kernel]
                    for i in range(P):
                        avg[i] += weight*step[i]/P
                    energy += weight*mean_sq(step)/P
                    checks += 1
            goal = projection(u, support)
            for i in range(P):
                check_close(g[i]+avg[i], goal[i])
            assert probability <= 2*sqrt(2)*L*previous_error + 1e-10
            assert energy <= m*(1+8*sqrt(2)*L)*previous_error + 1e-10
    print(f"b={b}, P={P}, {len(words)} orbit vectors, {checks} time/symbol weights")


def grids(b, levels=3):
    """Check overlapping grids by explicit atom masses and orbit Fourier sums."""
    P = 2**levels
    jumps = [Q(3, 10), Q(1, 5), Q(1, 32)]
    assert len(jumps) == levels
    ps, F = normalized(jumps, [4**k for k in range(1, levels+1)])
    masses = Counter({Q(0): Q(1)-sum(ps)})
    grids = []
    for k, p in enumerate(ps, 1):
        size = b**(2**k)-1
        grid = [Q(i, size) for i in range(size)]
        grids.append(grid)
        for x in grid:
            masses[x] += p/size
    assert sum(masses.values()) == 1
    assert all(masses[x] > 0 for x in masses)
    powers = [0.0]*P
    information = {x: -log(float(p)) for x, p in masses.items()}
    for x, p in masses.items():
        values = [character(float(x*b**t % 1)) for t in range(P)]
        for k, coeff in enumerate(spectrum(values)):
            powers[k] += float(p)*abs(coeff)**2
    for grid in grids:
        assert fsum(information[x] for x in grid)/len(grid) >= log(len(grid)) - 1e-10
    actual = fsum(float(p)*information[x]**2 for x, p in masses.items())
    lower = fsum(float(p)*log(len(g))**2 for p, g in zip(ps, grids))
    assert actual >= lower - 1e-10
    check_close(fsum(powers), 1)
    powers.sort(reverse=True)
    for m in range(1, P+1):
        j = m.bit_length()-1
        bound = sum(ps[j:], Q(0))
        assert bound * F[min(j+1, levels)] <= sum(jumps[j:])
        assert fsum(powers[m:]) <= float(bound) + 1e-10
    print(f"Nested grids b={b}, {len(masses)} atoms, second moment {actual:.7f} >= {lower:.7f}")


def posteriors():
    """Every decoder, two public designs and stochastic private encoders."""
    source = [Q(i, 57) for i in (1, 3, 11, 42)]
    prior = [Q(i, 43) for i in (1, 2, 3, 5, 32)]
    I = [-log(float(p)) for p in source]
    L = [-log(float(q)) for q in prior]
    checks = 0
    for design in (0, 1):
        joint = {}
        for x, p in enumerate(source):
            row = [(1+(x+design+1)*(m+1)) % 7 for m in range(len(prior))]
            for m, weight in enumerate(row):
                joint[x, m] = p*weight/sum(row)
            assert sum(joint[x, m] for m in range(len(prior))) == p
        moments = {beta: fsum(float(p)*max(I[x]-L[m], 0)**beta
                               for (x, m), p in joint.items())
                   for beta in (0.25, 0.5, 1, 2, 4)}
        tails = {t: fsum(float(p) for (x, m), p in joint.items() if I[x] > L[m]+t)
                 for t in (0, 0.3, 0.75, 1.3, 2, 3)}
        for decoder in product(range(len(source)), repeat=len(prior)):
            error = fsum(float(p) for (x, m), p in joint.items() if decoder[m] != x)
            for t, prob in tails.items():
                assert prob <= error + real_exp(-t) + 1e-10
            for beta, moment in moments.items():
                assert moment <= (beta/real_exp(1))**beta + error*max(I)**beta + 1e-10
            checks += 1
    print(f"Tail and positive surplus moments for {checks} decoder/design pairs")


def code_lengths():
    for j in range(6):
        n = 3*2**j
        delta = Q(1, 2**(j+1))
        mass = 1-delta
        for q in range(1, n+1):
            count = comb(n, q)*8**q
            per_string = delta / (n*count)
            mass += per_string*count
        assert mass == 1
    count = 0
    sizes = (1, 2, 4, 8, 16, 32)
    for beta in (1.15, 1.5, 2, 3, 5):
        ratio = 2**(1-beta)
        constant = 2 + (1+beta*log(2))/(1-ratio) + beta*log(2)*ratio/(1-ratio)**2
        for q in product(*(range(n+1) for n in sizes)):
            length = fsum(k*(1+log(n/k)) for k, n in zip(q, sizes) if k)
            M = fsum(n**(beta-1)*k for k, n in zip(q, sizes))**(1/beta)
            assert length <= constant*M + 1e-10
            count += 1
    print(f"Exact mass on six codebooks and {count} count-vector estimates")


if __name__ == "__main__":
    fourth_moment()
    for base in (2, 3, 5, 8):
        for jump in (3, 31, 79):
            for weight in ("cap", 0, 1):
                finite_labels(base, 7, jump, weight)
        sampling(base)
    for base in (2, 3):
        grids(base)
    posteriors()
    code_lengths()
