"""Finite checks of the binary construction for unmatched cyclic blocks.

Run with Python 3.10+ and no dependencies.  The small-scale search is exact
for ordinary-count matches at Hamming distance two at n=2k and n=2k+1.
The larger checks test the explicit construction and its interval witnesses.
They do not purport to prove the asymptotic estimates.
"""
import argparse
from decimal import Decimal, localcontext
from collections import Counter
from math import floor, log, log2
from random import Random


def ordinary(word, length):
    return Counter(word[i:i + length] for i in range(len(word) - length + 1))


def cyclic(word, length):
    n = len(word)
    extended = word * (1 + (length + n - 1) // n)
    return Counter(extended[i:i + length] for i in range(n))


def construct(n, k, budget):
    assert k >= 3 and n >= 2*k and budget >= 2
    B = min(n / k, budget)
    rows = [list("0" * n), list("0" * n)]
    starts = []
    if k < 16 or B < 24:
        p = floor(B / 2)
        for j in range(p):
            lo = j*n // p
            hi = (j+1)*n // p
            assert hi-lo >= 2*k
            for e, row in enumerate(rows):
                for i in (lo, lo + 2*k-1, hi-1, lo + k-1 + e):
                    row[i] = "1"
            starts.append((lo-1) % n)
    else:
        ell = k-8
        m = min(ell // 2, floor(log2(B / 12)))
        L = 2**(m+1)
        p = L * floor(B / (6*L))
        assert 1 <= m and 6*k*p <= n and 2*p <= budget
        active = [i*ell // m for i in range(m)]
        for j in range(p):
            lo = j*n // p
            hi = (j+1)*n // p
            s = j % 2
            left, right = list("0" * ell), list("0" * ell)
            for i, pos in enumerate(active):
                bit = (j >> (i+1)) & 1
                left[pos] = str(bit)
                right[pos] = str(bit ^ s)
                starts.append(lo + k + pos)
            for e, row in enumerate(rows):
                pair = ("10", "01")[s ^ e]
                slot = "".join(left) + "011110" + pair + "".join(right)
                assert lo + k + len(slot) <= hi-k
                row[lo+k:lo+k+len(slot)] = slot
    u, v = ("".join(row) for row in rows)
    return u, v, sorted(starts)


def check_matches(u, v, k, budget, adjacent):
    n = len(u)
    assert len(v) == n
    assert u[:k-1] == v[:k-1] and u[-k+1:] == v[-k+1:]
    changed = [i for i in range(n) if u[i] != v[i]]
    assert 0 < len(changed) <= budget and len(changed) % 2 == 0
    if adjacent:
        for i, j in zip(changed[::2], changed[1::2]):
            assert j == i+1 and u[i:j+1] == v[i:j+1][::-1]
    for m in range(1, k+1):
        assert ordinary(u, m) == ordinary(v, m)
        assert cyclic(u, m) == cyclic(v, m)


def search_minimal(k, n, gap):
    """Exhaust the unordered pairs with the left change at k-1.

    Matching ordinary counts fixes the first and last k-1 letters. At n=2k
    the changed positions must be k-1,k. At n=2k+1 the gap is one or two.
    For gap one, reversal gives the other possible placement bijectively.

    Write u=x0...1... and v=x1...0..., normalizing their order, |x|=k-1.
    The initial k-block x0 of u occurs in v at some positive shift j. Thus
    x=v[j:j+k-1]. Given the tail of v starting at k-1, this determines x
    uniquely, by backward repetition of the first j symbols of the tail.
    Taking only the first occurrence counts each pair exactly once.
    """
    length = n-k+1
    assert (n, gap) in ((2*k, 1), (2*k+1, 1), (2*k+1, 2))
    total = missing = 0
    found = False
    target = set(construct(n, k, 2)[:2])
    for mask in range(1 << (length - 2)):
        bits = format(mask, f"0{length-2}b")
        tail = "1" + bits[:gap-1] + "0" + bits[gap-1:]
        for j in range(1, length):
            if tail[j] != "0":
                continue
            x = (tail[:j] * (1 + (k-1)//j))[-(k-1):]
            v = x + tail
            if v.find(x + "0", 1) != j:
                continue
            u = x + "0" + tail[1:gap] + "1" + tail[gap+1:]
            if sorted(u[i:i+k] for i in range(length)) != sorted(
                v[i:i+k] for i in range(length)
            ):
                continue
            check_matches(u, v, k, 2, gap == 1)
            if n == 2*k:
                assert u == v[::-1]
            total += 1
            if cyclic(u, k+1) != cyclic(v, k+1):
                missing += 1
                if {u, v} == target:
                    found = True
    if gap == 1:
        assert found, (n, k)
    return total, missing


def check_construction(n, k, budget, all_t=False):
    u, v, starts = construct(n, k, budget)
    check_matches(u, v, k, budget, True)
    second = cyclic(v, k+1)
    assert all((u+u)[a:a+k+1] not in second for a in starts)
    gaps = [b-a for a, b in zip(starts, starts[1:] + [n+starts[0]])]
    B = min(n/k, budget)
    slope = B * log(2+B)
    # The size of the union and the comparison function are piecewise
    # linear in t. Check all integer breakpoints and both adjacent integers.
    points = [1, n, n/budget-k, n/slope, *set(gaps)]
    if slope > budget:
        points.append(k*budget / (slope-budget))
    tests = range(1, n+1) if all_t else {
        t for p in points for t in (floor(p), floor(p)+1) if 1 <= t <= n
    }
    worst = 1
    for t in tests:
        covered = sum(min(t, gap) for gap in gaps)
        target = min(n, (k+t)*budget, t*slope)
        assert covered >= target / 256
        worst = min(worst, covered/target)
        if all_t:
            existing = cyclic(v, k+t)
            missing = sum(w for b, w in cyclic(u, k+t).items() if b not in existing)
            assert missing >= covered
    return worst


def check_quadratic():
    """Compare the actual multiplier with its first-order coefficient."""
    def score(t, u):
        # A(t H(u x)) with A = H composed with H.
        def H(x):
            return c + s*x + eta*x*x

        def derivative(x):
            return s + 2*eta*x

        x = Decimal(0)
        for _ in range(500):
            y = H(H(t*H(u*x)))
            if x == y:
                break
            x = y
        else:
            raise AssertionError("fixed-point iteration did not stabilize")
        z = t*H(u*x)
        slope = derivative(H(z)) * derivative(z) * t * derivative(u*x) * u
        return slope.ln()

    with localcontext() as ctx:
        ctx.prec = 100
        for r, k in ((Decimal("0.25"), 40), (Decimal("0.5"), 80),
                     (Decimal("0.8"), 250), (Decimal("0.95"), 1100)):
            c, s, eta = (1-r)/2, r/2, r/8
            assert 0 < 2*eta < s and s+2*eta < r and c+s+eta < 1
            t, u = r**(k-2), r**(k-1)
            actual = (score(t, u) - score(u, t))/(t-u)
            expected = -(4*eta**2*c**2/(s+2*eta*c) + 2*eta**2*c**2/s)
            assert abs(actual / expected - 1) < Decimal("1e-18")
            print(f"r={r}, k={k}: relative coefficient error {abs(actual/expected - 1):.2E}")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--max-k", type=int, default=16)
    args = arg.parse_args()
    if not __debug__ or args.max_k < 3:
        arg.error("run with assertions enabled and --max-k at least 3")
    print("All unordered binary pairs, Hamming distance two")
    print("k   n=2k: matched, different k+1   n=2k+1: matched, different k+1")
    for k in range(3, args.max_k+1):
        a, b = search_minimal(k, 2*k, 1)
        c, d = search_minimal(k, 2*k+1, 1)
        e, f = search_minimal(k, 2*k+1, 2)
        print(f"{k:2}   {a:6} {b:6}                     {2*c+e:6} {2*d+f:6}", flush=True)
    rng = Random(252)
    ratios = []
    for k in range(3, 31):
        for n in (2*k, 2*k+1, 2*k+2, 6*k+1):
            for budget in (2, n):
                ratios.append(check_construction(n, k, budget, True))
    for k in (15, 16, 17, 26, 41):
        for budget in (23, 24, 25, 47, 48, 49, 95, 96, 192):
            for n in (k*budget-1, k*budget, k*(budget+1)+3):
                ratios.append(check_construction(n, k, budget))
    for _ in range(40):
        k = rng.randint(3, 55)
        n = rng.randint(2*k, 6000)
        budget = rng.choice((rng.randint(2, n), rng.randint(2, 256)))
        ratios.append(check_construction(n, k, budget))
    print(f"Construction checks={len(ratios)}, minimum witness ratio={min(ratios):.7f}")
    check_quadratic()
    print("PASS")


if __name__ == "__main__":
    main()
