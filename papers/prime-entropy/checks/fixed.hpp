#pragma once

// All certified quantities are integers divided by 2^44. The elementary
// routines below use mathematical floor/ceiling, including for negative data.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <limits>
#include <cmath>

#ifdef NDEBUG
#error "Run this verifier with assertions enabled"
#endif

namespace proof {
using Z = std::int64_t;
using Wide = __int128;
using std::min;
using std::max;

constexpr int precision = 44;
constexpr Z one = Z(1) << precision;
constexpr Z half = one / 2;
constexpr Z unit(Z a, Z b) { return Z(Wide(a) * one / b); }
constexpr Z unit_up(Z a, Z b) { return Z((Wide(a) * one + b - 1) / b); }
// Compile once per line of the verification table. A zero period
// represents an order of at least 13 (no wrap in the core sums).
static_assert(FIVE == 0 || FIVE == 1);
constexpr int period = PERIOD;
constexpr bool five = FIVE;
static_assert(period == 0 || period == 11 || period == 7 || (five && period == 5));
constexpr int center = five ? 570979 : 613613;
constexpr int mode_min = five ? 741 : 696;
constexpr int mode_max = five ? 910 : 900;
constexpr Z h_low = unit(center,1000000);
constexpr Z h_high = unit_up(center,1000000);
constexpr Z goal = unit_up(five ? 863600 : 919100, 1000000);

inline Z narrow(Wide x) {
    assert(x >= std::numeric_limits<Z>::min() && x <= std::numeric_limits<Z>::max());
    return Z(x);
}

// In C++20, a signed right shift rounds towards minus infinity.
inline Z down(Z a, Z b) { return narrow((Wide(a) * b) >> precision); }
inline Z up(Z a, Z b) { return narrow(-((-Wide(a) * b) >> precision)); }

inline Z ratio_down(Z a, Z b) {
    assert(a >= 0 && b > 0);
    return narrow(Wide(a) * one / b);
}
inline Z ratio_up(Z a, Z b) {
    assert(a >= 0 && b > 0);
    return narrow((Wide(a) * one + b - 1) / b);
}

struct Interval {
    Z lo = 0, hi = one;
    Z mid() const { return (lo + hi) / 2; }
    Z rad() const { return hi - mid(); }
    bool intersect(Z a, Z b) {
        lo = max(lo, a);
        hi = min(hi, b);
        return lo <= hi;
    }
};

// A proposed dyadic choice, never a certified evaluation.
inline double real(Z x) { return double(x) / double(one); }
inline Z suggest(double x, Z lo, Z hi) {
    assert(lo <= hi);
    if (!std::isfinite(x) || x <= real(lo)) return lo;
    if (x >= real(hi)) return hi;
    return std::clamp(Z(x * double(one)), lo, hi);
}

class Logarithms {
    static constexpr int bits = 12;
    static constexpr int count = 1 << bits;
    static constexpr Z step = one / count;
    struct Entry { Interval value; Z reciprocal; };
    std::array<Entry, count> table;
    std::array<Interval, 64> powers;

    // log(1 + i/4096) = 2 atanh(i/(8192+i)). Use 20 terms at 57 bits.
    // The omitted tail in that scale is at most
    // 2*2^57/(41*3^41*(1-1/9)) < 1.
    static Interval base(int i) {
        constexpr int extra = 57 - precision;
        constexpr Z d = Z(1) << 57;
        const Z den = 2 * count + i;
        const Wide num = Wide(i) * d;
        Interval z{Z(num / den), Z((num + den - 1) / den)};
        auto mul = [](Interval a, Interval b) -> Interval {
            return {Z(Wide(a.lo) * b.lo / d), Z((Wide(a.hi) * b.hi + d - 1) / d)};
        };
        Interval square = mul(z, z), t = z;
        Z lower = 0, upper = 1;
        for (int k = 1; k <= 39; k += 2) {
            lower += 2 * t.lo / k;
            upper += (2 * t.hi + k - 1) / k;
            t = mul(t, square);
        }
        return {lower >> extra, (upper + (Z(1) << extra) - 1) >> extra};
    }

public:
    Logarithms() {
        for (int i = 0; i < count; ++i)
            table[i] = {base(i), ratio_down(one, one + i * step)};
        const auto two = base(count);
        for (int k = 0; k < 64; ++k) {
            Z a = (k - precision) * two.lo, b = (k - precision) * two.hi;
            powers[k] = {min(a,b), max(a,b)};
        }
    }

    Interval operator()(Z x) const {
        assert(x > 0);
        const int k = std::bit_width(std::uint64_t(x)) - 1;
        const Z y = k <= precision ? x << (precision-k) : x >> (k-precision);
        const int i = int((y - one) / step);
        assert(i >= 0 && i < count);
        const auto &e = table[i];
        // True normalized mantissa = (1+i/4096)*(1+z).
        // t <= 2^44 z < t+3 by the three downward roundings.
        const Z t = down(y - one - i * step, e.reciprocal);
        // log(1+z) lies between z-z^2/2 and z-z^2/2+z^3/3.
        // The first polynomial is increasing and 1-Lipschitz here.
        // 2^44/(3*4096^3) < 86.
        const Z v = t - down(t,t)/2;
        return {powers[k].lo + e.value.lo + v - 1,
                powers[k].hi + e.value.hi + v + 3 + 86};
    }
};
inline const Logarithms logarithm;

inline Interval entropy(Z x) {
    assert(x >= 0);
    if (x == 0) return {0,0};
    auto l = logarithm(x);
    return {down(-l.hi, x), up(-l.lo, x)};
}
inline Interval binary(Z x) {
    const auto a = entropy(x), b = entropy(one - x);
    return {a.lo + b.lo, a.hi + b.hi};
}

struct Chord {
    Z slope = 0, intercept = 0;
    explicit Chord(Interval r) {
        assert(0 <= r.lo && r.lo <= r.hi);
        const Z a = entropy(r.lo).lo, b = entropy(r.hi).lo;
        if (r.hi > r.lo) slope = narrow(Wide(b-a) * one / (r.hi-r.lo));
        // The exact slope is irrelevant. Both endpoints are certified.
        intercept = min(a - up(slope, r.lo), b - up(slope, r.hi));
    }
};
} // namespace proof
