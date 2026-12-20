"""Independent orbit and clock diagnostics for the rank-two transition.

Standard library only. These computations illustrate the bounds and
are not used in the proofs. The time integral is computed by partial
fractions, including multiple roots. Direct iterates use the internal
density update, without the proposed clock. A late geometric tail is
extrapolated only after its relative error bound is very small.
"""
from collections import Counter
from decimal import Decimal as D, getcontext
from math import prod

getcontext().prec = 64
getcontext().Emin = -999_999_999
getcontext().Emax = 999_999_999
ZERO, ONE = D(0), D(1)


def times_linear(poly, d):
    out = [ZERO] * (len(poly)+1)
    for k, x in enumerate(poly):
        out[k] += d*x
        out[k+1] += x
    return out


def horner(poly, x):
    y = ZERO
    for c in reversed(poly):
        y = x*y+c
    return y


class Clock:
    def __init__(self, gaps):
        self.gaps = gaps
        self.p = [ONE]
        for d in gaps:
            self.p = times_linear(self.p, d)
        self.dp = [k*x for k, x in enumerate(self.p) if k]
        self.ddp = [k*x for k, x in enumerate(self.dp) if k]
        self.residues = []
        # Taylor-expand the nonsingular factors at each pole -d.
        for d, order in Counter(gaps).items():
            c = [ONE] + [ZERO]*(order-1)
            for q in gaps:
                if q == d:
                    continue
                d0 = q-d
                b = [c[0]/d0]
                for j in range(1, order):
                    b.append((c[j]-b[j-1])/d0)
                c = b
            self.residues += [(d, order-j, x) for j, x in enumerate(c)]

    def integral(self, v):
        value = ZERO
        for d, j, x in self.residues:
            if j == 1:
                value -= x*(v+d).ln()
            else:
                value += x/(j-1)/(v+d)**(j-1)
        return value

    def predict(self, g, n, corrected=True):
        A = g*self.dp[0]
        k = -g*(ONE-A).ln()/A if corrected and A else g
        target = k*n
        left, right = D(-1), ZERO
        while self.integral(left.exp()) < target:
            left *= 2
        assert self.integral(right.exp()) <= target
        for _ in range(120):
            mid = (left+right)/2
            if self.integral(mid.exp()) < target:
                right = mid
            else:
                left = mid
        v = ((left+right)/2).exp()
        assert abs(self.integral(v)/target-1) < D("1e-28")
        T = g*v*horner(self.dp[1:], v)
        p = g*g*horner(self.p, v)*horner(self.ddp, v)
        atoms = [g*horner(self.p, v)/(v+d) for d in self.gaps]
        return T, p, atoms


def update(points, dust):
    rest = 1-sum(points)-dust
    return [x*(rest+x) for x in points], dust*rest


def mass_product(points, dust):
    a = points[0]
    return a*prod(1-x/a for x in points[1:])*(-dust/a).exp()


def actual(points, dust, A, n, k):
    # Given K=k and masses at K, either evaluate directly or extend
    # past K by y_{j+1}/y_j in [1-A-T_j, 1-A]. The unknown A lies in
    # [a_K-y_K,a_K], y_K being the sum of all nonleading masses.
    a = points[0]
    y = sum(points[1:], dust)
    if n > k:
        assert y*(n+1/A) < D("1e-23")
        # The residual contribution to log ratios is O(y_K/A).
        decay = ((1-A).ln()*(n-k)).exp()
        y_next = y*decay
        return 2*y_next, 2*A*y_next, [A] + [x*decay for x in points[1:]]
    assert n == k
    p = 2*a*y + y*y-sum(x*x for x in points[1:])
    # T=2y+O(y^2/A) if A>0 and cancellation is severe.
    T = 2*y if y < D("1e-14")*A else (a-A)+y
    return T, p, points


def discrepancy(forecast, truth):
    return max(abs((x/y).ln()) for x, y in zip(forecast, truth))


def examples(gaps, leading, outsider, dust, N, times, shift):
    law = [leading-d for d in gaps] + outsider
    assert sum(law)+dust < 1
    clock = Clock(gaps)
    at = {}
    k = 0
    last = max(times)
    while True:
        if k == N:
            early_mass = mass_product(law, dust)
            residual = sum(law, dust)-2*law[0]+early_mass
            corrected_mass = early_mass*(residual/2).exp()
            v = sum(law[1:], dust)
            e = (v*v - sum(x*x for x in law[1:]))/2
            r = v+law[0]
        if k in times:
            at[k] = (law, dust)
        other = sum(law[1:], dust)
        if k >= N and (k % 64 == 0 or k == last):
            if law[0]-other > 0 and other*(last+1/(law[0]-other)) < D("1e-24"):
                break
        k += 1
        law, dust = update(law, dust)
        assert k < 2_000_000
    # The interval [a_k-y_k,a_k] encloses the surviving mass.
    A = law[0] - other/2
    g = A/clock.dp[0]
    gN = early_mass/clock.dp[0]
    assert 0 < gN <= g*(1+D("1e-19"))
    assert early_mass*(1-D("1e-19")) <= corrected_mass <= A*(1+D("1e-19"))
    if e > 0:
        raw_ratio = (A/early_mass).ln()*r/e
        improved_ratio = (A/corrected_mass).ln()/e
        print(f" cutoff ratios S*r/e={float(raw_ratio):.5g}, (S-R/2)/e={float(improved_ratio):.5g}")
    for n in times:
        if n in at:
            truth = actual(*at[n], A, n, n)
        else:
            truth = actual(law, dust, A, n, k)
        T, p, masses = truth
        ft, fp, fm = clock.predict(g, n)
        err = discrepancy([ft, fp]+fm, [T, p]+masses)
        if shift == "naive":
            candidate = clock.predict(g, n, corrected=False)
            predicted = n*(-(1-A).ln()-A)
        else:
            candidate = clock.predict(gN, n)
            predicted = n*((1-early_mass).ln()-(1-A).ln())
        observed = (candidate[0]/T).ln()
        correction = max(abs((x/y).ln()-predicted)
                         for x, y in zip(candidate[:2], (T, p)))
        extra = ""
        if shift == "cut":
            fixed = clock.predict(corrected_mass/clock.dp[0], n)
            fixed_error = (fixed[0]/T).ln()
            fixed_bias = n*((1-corrected_mass).ln()-(1-A).ln())
            extra = f"  log(T_plus/T)={float(fixed_error):.6g}  plus-bias={float(fixed_bias):.6g}"
        print(f" N={N:5} n={n:12}  all-log-err={float(err):.4g}  "
              f"log(T_alt/T)={float(observed):.6g}  "
              f"exponent={float(predicted):.6g}  residual={float(correction):.4g}"+extra)


def partial_tie(N):
    # A repeated zero gap. The direct product update uses no time
    # integral or partial-fraction identities.
    d = 1/D(N).sqrt()
    a = D("0.23")
    points = [a, a, a-d]
    clock = Clock([ZERO, ZERO, d])
    g = 1/a
    for k in range(1, max(2**16, 4*N)+1):
        a, b, c = points
        g *= 1+b*c/(1-b-c)
        points, _ = update(points, ZERO)
        if k == N:
            actual_points = points
    r = sum(actual_points)
    p = r*r-sum(x*x for x in actual_points)
    ft, fp, fm = clock.predict(g, N)
    err = discrepancy([ft, fp]+fm, [r, p]+actual_points)
    print(f" N={N:5} n={N:10}  all-log-err={float(err):.4g}  "
          f"log(g/g_cut) <= {float(2/((k+1)*(1-D('0.46')+d))):.2g}")


if __name__ == "__main__":
    print("64-digit arithmetic, input and clock evaluated independently.")
    print("Two points only, compare uncorrected g. Here n A^2=2.")
    for N in (64, 256, 1024):
        examples([ZERO, 1/D(N)], D("0.23"), [], ZERO, N, [2*N*N], "naive")
    print("Triple tie, gaps 1/N and 1/sqrt(N), on three time scales.")
    for N in (64, 256, 576):
        examples([ZERO, 1/D(N), 1/D(N).sqrt()], D("0.23"),
                 [D("0.025")], D("0.05"), N, [N, int(N*D(N).sqrt()), N*N], "cut")
    print("Triple tie with a double zero gap, integral has a double pole.")
    for N in (256, 2048, 16384):
        partial_tie(N)
    print("Double tie with a smaller atom and dust. Cut after N factors.")
    for N in (32, 128, 512):
        examples([ZERO, 1/D(N)], D("0.24"), [D("0.10")], D("0.04"), N,
                 [int(N**3/D(N).sqrt()), N**3, 4*N**3, N**4], "cut")
    print("Three points, repeated positive gap. Cut after N factors.")
    for N in (64, 256, 1024):
        d = D("0.35") / D(N).sqrt()
        examples([ZERO, d, d], D("0.23"), [], ZERO, N,
                 [int(N**2/D(N).sqrt()), N*N, 4*N*N, N**3], "cut")
