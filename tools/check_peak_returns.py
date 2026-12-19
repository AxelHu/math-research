"""Independent periodic-orbit checks in the original phase coordinates.

The only optimization inputs are exact repeating words and direct cosine
averages. A long almost-pure word or almost-alternating word locates each
insertion threshold. No inverse-branch value functions are evaluated.
"""

import csv
import itertools
from functools import lru_cache
from pathlib import Path
import mpmath as m

m.mp.dps = 112
S = m.nstr


def rotate(w):
    return min(w[j:] + w[:j] for j in range(len(w)))


@lru_cache(None)
def orbit(s, gaps):
    sigma = tuple((-1 if j % 2 == 0 else 1) for r in gaps for j in range(r))
    den = s ** len(sigma) - 1
    a = 0
    for v in sigma:
        a = s * a + v
    start = a
    x = y = m.mpf(0)
    for v in sigma:
        si = m.sinpi(m.mpf(a) / den)
        co = m.cospi(m.mpf(a) / den)
        x += co
        y += si
        a = s * a - v * den
    assert start == a
    return m.mpc(x / len(sigma), y / len(sigma))


@lru_cache(None)
def parameters(s):
    a = m.pi / (s + 1)
    # Close a very long single odd period against the two-cycle.
    w = 241
    data = w * (m.cos(a) - orbit(s, (w,)))
    delta = m.atan(data.real / data.imag)
    K = abs(data)
    # Recover kappa from a separate pure orbit at the locking angle.
    u = 2 * int(26 / m.log10(s)) + 1
    phase = m.exp(1j * delta)
    kappa = s**u * u * ((m.cos(a) - orbit(s, (u,))) * phase).real
    return phase, K, kappa


def compare(s, r):
    zeta, K, kappa = parameters(s)

    def wave(word):
        return orbit(s, rotate(tuple(word))) * zeta

    n = r + 2
    x, y, xy = wave((r,)), wave((n,)), wave((r, n))

    def cross(a, b):
        return (a - b).real / (a - b).imag

    def score(a, t):
        return a.real - t * a.imag

    def roots(k):
        return (
            cross(y, wave([n] * k + [r])),
            cross(xy, wave([r, n] * k + [n])),
            cross(x, y),
            cross(xy, wave([r, n] * k + [r])),
            cross(x, wave([r] * k + [n])),
        )

    small = roots(7)
    lo, left, center, right, hi = roots(10)
    p = m.mpf(1) / s**r
    z = p / (s * s)
    scale = kappa * (p - z) ** 2 / K
    assert lo < left < center < right < hi, (s, r, lo, left, center, right, hi)
    endpoint_drift = max(
        abs(a - b) for a, b in zip(small, (lo, left, center, right, hi))
    )
    lower_ratio = (left - lo) / (scale * z * (3 * r + 4) / 2)
    upper_ratio = (hi - right) / (scale * p * (3 * r + 2) / 2)
    gain_ratio = (score(xy, center) - score(x, center)) * (2 * r + 2) / (scale * K)
    # A single defect in a long alternating word wins in each tiny gap.
    outside_l = (left + lo) / 2
    outside_r = (right + hi) / 2
    alternate_l = wave([r, n] * 10 + [n])
    alternate_r = wave([r, n] * 10 + [r])
    left_gain = score(alternate_l, outside_l) - score(xy, outside_l)
    right_gain = score(alternate_r, outside_r) - score(xy, outside_r)
    assert left_gain > 0 and right_gain > 0
    words = set()
    for letters, count in [
        ((r, n), 9),
        ((r - 2, r, n, n + 2), 4),
        ((r - 4, r - 2, r, n, n + 2, n + 4), 3),
    ]:
        for length in range(1, count + 1):
            for block in itertools.product(letters, repeat=length):
                if min(block) > 0:
                    words.add(rotate(block))
    tests = [(x, hi), (xy, left), (xy, center), (xy, right), (y, lo)]
    best = m.mpf("-inf")
    violation = None
    for w in words:
        value = wave(w)
        for winner, t in tests:
            excess = score(value, t) - score(winner, t)
            if excess > best:
                best = excess
                violation = (w, t)
    assert best < max(100 * endpoint_drift, m.mpf("1e-96")), (s, r, best, violation)
    return dict(
        s=s,
        r=r,
        words=len(words),
        left_pure=S(lo, 34),
        left_mixed=S(left, 34),
        crossing=S(center, 34),
        right_mixed=S(right, 34),
        right_pure=S(hi, 34),
        gap_ratio_left=S(lower_ratio, 16),
        gap_ratio_right=S(upper_ratio, 16),
        crossing_gain_ratio=S(gain_ratio, 16),
        drift_vs_7=S(endpoint_drift, 6),
        max_excess=S(best, 4),
        left_gap=S(left - lo, 13),
        right_gap=S(hi - right, 13),
        outside_left_gain=S(left_gain, 12),
        outside_right_gain=S(right_gain, 12),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    plans = {
        3: [5, 7, 11, 17, 25, 35],
        4: [5, 9, 15, 23],
        5: [7, 11, 17, 25],
        7: [5, 11, 17, 23],
        11: [7, 11, 17, 23],
    }
    with Path("mixed-periods.tsv").open("w", newline="") as f:
        writer = None
        for s, ranges in plans.items():
            for r in ranges:
                row = compare(s, r)
                if not writer:
                    writer = csv.DictWriter(
                        f, list(row), delimiter="\t", lineterminator="\n"
                    )
                    writer.writeheader()
                writer.writerow(row)
                f.flush()
                print(
                    s,
                    r,
                    "ratios",
                    row["gap_ratio_left"],
                    row["gap_ratio_right"],
                    row["crossing_gain_ratio"],
                    "drift, max",
                    row["drift_vs_7"],
                    row["max_excess"],
                    flush=True,
                )
