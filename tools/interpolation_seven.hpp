// Cubic interpolation at the seven projective representatives in the paper.
#pragma once

#include <algorithm>
#include <array>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace height {
constexpr int first[7] = {1, 0, 1, 1, 2, 1, -2};
constexpr int second[7] = {0, 1, 1, 2, 1, -2, 1};
constexpr int mirror[7] = {1, 0, 2, 4, 3, 6, 5};
constexpr int primes[3] = {2, 3, 5};
constexpr int weights[3][7] = {
    {2, 2, 4, 1, 1, 1, 1},
    {3, 3, 1, 2, 2, 1, 1},
    {5, 5, 5, 2, 2, 2, 2}
};

inline int bracket(int i, int j) {
    return first[i] * second[j] - second[i] * first[j];
}

// Used only for small constants in the one-step transitions.
struct Ratio {
    int num, den;

    Ratio(int a = 1, int b = 1) {
        if (!b) throw std::logic_error("zero denominator");
        int divisor = std::gcd(a, b);
        if (b < 0) divisor = -divisor;
        num = a / divisor;
        den = b / divisor;
    }

    Ratio operator*(const Ratio& x) const { return Ratio(num * x.num, den * x.den); }
    bool operator<(const Ratio& x) const { return num * x.den < x.num * den; }
    bool operator==(const Ratio& x) const { return num == x.num && den == x.den; }
};

inline int prime_part(int p, int x) {
    if (!x) throw std::logic_error("zero coefficient");
    int result = 1;
    while (x % p == 0) {
        result *= p;
        x /= p;
    }
    return result;
}

inline Ratio padic(int p, Ratio x) {
    return Ratio(prime_part(p, x.den), prime_part(p, x.num));
}

struct Basis {
    std::array<int, 4> in{};
    std::array<int, 3> out{};
    int coeff[3][4]{};
    int den = 1;

    // Ratios of normalized p-adic coordinates for each new output.
    Ratio gain[3][3][4];
    Ratio factor[3];

    void prepare() {
        Ratio c[3][4];
        for (int j = 0; j < 3; ++j) {
            for (int i = 0; i < 4; ++i) {
                const int u = in[i], v = out[j];
                for (int k = 0; k < 4; ++k) {
                    if (k == i) continue;
                    int a = bracket(v, in[k]), b = bracket(u, in[k]);
                    if (a == 0 || b == 0 || std::abs(a) > 5 || std::abs(b) > 5)
                        throw std::logic_error("invalid bracket");
                    c[j][i] = c[j][i] * Ratio(a, b);
                }
                den = std::lcm(den, c[j][i].den);
                for (int r = 0; r < 3; ++r) {
                    gain[r][j][i] = padic(primes[r], c[j][i]) * Ratio(weights[r][u], weights[r][v]);
                    factor[r] = std::max(factor[r], gain[r][j][i]);
                }
            }
        }
        if (den > 120) throw std::logic_error("unexpected common denominator");
        for (int j = 0; j < 3; ++j)
            for (int i = 0; i < 4; ++i)
                coeff[j][i] = c[j][i].num * (den / c[j][i].den);
    }
};

inline std::vector<Basis> seven_bases() {
    std::vector<Basis> bases;
    for (int mask = 0; mask < 128; ++mask) {
        if (__builtin_popcount(mask) != 4) continue;
        Basis b;
        int u = 0, v = 0;
        for (int i = 0; i < 7; ++i) {
            if (mask & (1 << i)) b.in[u++] = i;
            else b.out[v++] = i;
        }
        b.prepare();
        bases.push_back(b);
    }
    if (bases.size() != 35) throw std::logic_error("incorrect basis count");
    return bases;
}

inline Basis alternating_basis(bool type_a) {
    Basis b;
    b.in = type_a ? std::array<int, 4>{1, 2, 4, 6} : std::array<int, 4>{0, 1, 4, 6};
    b.out = {type_a ? 0 : 2, 3, 5};
    b.prepare();
    return b;
}
}  // namespace height
