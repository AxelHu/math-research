// Certificate for arbitrary delays in an alternating, three-phase family.
// Feed the output of height_period_weights.py to this program.
#include "interpolation_seven.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = int64_t;
using Big = __int128_t;
using namespace std;

constexpr Z mesh = Z(1) << 35;
constexpr int degree = 21;
constexpr int subsets = 1 << 9;
using height::Basis;
constexpr Z powers[] = {1,       24,        576,        13824,        331776,
                        7962624, 191102976, 4586471424, 110075314176, 2641807540224};
constexpr Z den = powers[9];

void require(bool condition) {
    if (!condition) throw logic_error("certificate failure");
}

Basis phase_basis(bool type_a) {
    Basis b = height::alternating_basis(type_a);
    require(24 % b.den == 0);
    for (auto& row : b.coeff)
        for (int& entry : row) {
            entry *= 24 / b.den;
            require(abs(entry) <= 360);
        }
    b.den = 24;
    return b;
}

// Each input edge goes to the output previously used at that same physical site.
struct Edge {
    int source = -1;
    int exponent = 0;
    int delay = 0;
};
struct Term {
    int mask, k;
    Z coeff;
};
struct Bound {
    Z lo, hi, loss;
};

Z minor_det(const int m[3][3], int n) {
    if (n == 0) return 1;
    if (n == 1) return m[0][0];
    if (n == 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0];
    return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) -
           m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
           m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
}

Z floor_div(Big a) {
    Big q = (a - (a < 0 ? den - 1 : 0)) / den;
    require(q > -(Big(1) << 57) && q < (Big(1) << 57));
    return Z(q);
}

struct Check {
    Basis phase[3];
    int numberA = 0;
    Bound bound[3][degree + 1][degree + 1];
    vector<Edge> options[12];
    array<Edge, 12> choice;
    int bit[12];
    int cases = 0, positive_endpoints = 0, negative_endpoints = 0;
    Z smallest = mesh;

    void read_bounds() {
        for (auto& arc : bound)
            for (auto& b : arc)
                for (auto& r : b) {
                    require(bool(cin >> r.lo >> r.hi >> r.loss));
                    require(-100 * mesh <= r.lo && r.lo <= r.hi && r.hi <= 100 * mesh);
                    require(0 <= r.loss && r.loss <= 100 * mesh);
                }
    }

    // det(I-U) for the nine output symbols. The principal minors can
    // equivalently be taken on the twelve factors in the rank-one
    // expansion U=sum_i u_i e_{s_i}^t. Only balanced minors survive.
    vector<Term> expand() const {
        array<array<Big, degree + 1>, subsets> sums{};
        for (int m = 1; m < 4096; m++) {
            int rows = 0, d = 0, mask = 0, k = 0, inversions = 0;
            bool ok = true;
            for (int t = 0; t < 12; t++)
                if ((m >> t) & 1) {
                    int r = choice[t].source;
                    if (r < 0 || ((rows >> r) & 1)) {
                        ok = false;
                        break;
                    }
                    inversions += __builtin_popcount(rows >> r);
                    rows |= 1 << r;
                    k += choice[t].exponent;
                    mask |= bit[t];
                    d++;
                }
            if (!ok) continue;
            require(d <= 9 && k <= degree);
            Big value = ((inversions + d) & 1) ? -1 : 1;
            for (int t = 0; t < 3; t++) {
                int cols = (m >> (4 * t)) & 15;
                int lines = (rows >> (3 * t)) & 7;
                if (__builtin_popcount(cols) != __builtin_popcount(lines)) {
                    value = 0;
                    break;
                }
                int a[3][3]{}, r = 0;
                for (int j = 0; j < 3; j++)
                    if ((lines >> j) & 1) {
                        int u = 0;
                        for (int i = 0; i < 4; i++)
                            if ((cols >> i) & 1) a[r][u++] = phase[t].coeff[j][i];
                        r++;
                    }
                value *= minor_det(a, r);
            }
            sums[mask][k] += value * powers[9 - d];
        }
        vector<Term> ts;
        for (int mask = 0; mask < subsets; mask++)
            for (int k = 0; k <= degree; k++) {
                Big v = sums[mask][k];
                if (!v) continue;
                require(k > 0 && v > -(Big(1) << 57) && v < (Big(1) << 57));
                ts.push_back({mask, k, Z(v)});
            }
        return ts;
    }

    // Only the final endpoint can need special treatment. Check the
    // entire corresponding determinant separately at each sign.
    void endpoint(const vector<Term>& ts, int active, bool positive) {
        constexpr int other[] = {3, 4, 1, 0, 0, 2, 1, 3, 2, 1, 0, 1};
        constexpr int extremal[] = {5, 1, 5, 1, 3, 0, 1, 5, 2, 1, 3, 1};
        require(numberA == 2);
        for (int i = 0; i < 12; i++) {
            int d = (!bit[i] || (bit[i] & active)) ? choice[i].delay : 0;
            require(d == (positive ? extremal[i] : other[i]));
        }
        constexpr int poly[degree + 1] = {256, -1085, -852, 1500, 396, -285, 200, -130};
        constexpr int quartic[degree + 1] = {256, 1085, -572, -270, 210};
        array<Big, degree + 1> z{};
        z[0] = den;
        for (auto& t : ts)
            if ((t.mask & active) == t.mask) z[t.k] += t.coeff;
        for (int k = 0; k <= degree; k++)
            require(z[k] * 256 == Big(positive ? poly[k] : quartic[k]) * den);
        if (positive) positive_endpoints++;
        else negative_endpoints++;
    }

    // At an inactive Boolean corner the term is replaced by the loss.
    // At an active one it contributes its signed Chebyshev coefficient.
    void verify() {
        int old_exceptions = positive_endpoints + negative_endpoints;
        auto ts = expand();
        cases++;
        for (int arc = 0; arc < 3; arc++)
            for (int i = 0; i <= degree; i++) {
                array<Z, subsets> p{}, n{};
                p[0] = n[0] = mesh;
                Big size = mesh;
                for (auto t : ts) {
                    Bound r = bound[arc][i][t.k];
                    Z c = t.coeff;
                    Z lo = floor_div(Big(c) * (c > 0 ? r.lo : r.hi));
                    Z neg = (t.k & 1) ? floor_div(Big(-c) * (c > 0 ? r.hi : r.lo)) : lo;
                    Z err = -floor_div(-Big(abs(c)) * r.loss);
                    size += max(abs(lo), abs(neg)) + 2 * err;
                    require(size < (Big(1) << 61));
                    p[0] -= err;
                    n[0] -= err;
                    p[t.mask] += lo + err;
                    n[t.mask] += neg + err;
                }
                // Boolean zeta transform. A corner includes exactly the
                // monomials whose optional input set is contained in it.
                for (int d = 1; d < subsets; d *= 2)
                    for (int a = 0; a < subsets; a += 2 * d)
                        for (int j = a; j < a + d; j++) {
                            p[j + d] += p[j];
                            n[j + d] += n[j];
                        }
                for (int j = 0; j < subsets; j++) {
                    if (n[j] <= 0) {
                        require(arc == 2 && i == degree);
                        endpoint(ts, j, false);
                    } else
                        smallest = min(smallest, n[j]);
                    if (p[j] <= 0) {
                        require(arc == 2 && i == degree && p[j] >= -61761453);
                        endpoint(ts, j, true);
                    } else
                        smallest = min(smallest, p[j]);
                }
            }
        require(positive_endpoints + negative_endpoints <= old_exceptions + 1);
    }

    void enumerate(int i) {
        if (i == 12) {
            verify();
            return;
        }
        for (auto e : options[i]) {
            choice[i] = e;
            enumerate(i + 1);
        }
    }

    void run(int a) {
        numberA = a;
        read_bounds();
        for (int t = 0; t < 3; t++) {
            phase[t] = phase_basis(t < a);
        }
        // Fix one fresh input per phase. All other input delays have
        // their first representative in six consecutive positive integers.
        // If no such delay exists the input is identically zero.
        for (int active = 0; active < 8; active++) {
            int count = 0;
            for (int i = 0; i < 12; i++) {
                int t = i / 4, j = i % 4, slot = phase[t].in[j];
                bool fresh = (j == 2 + ((active >> t) & 1));
                bit[i] = fresh ? 0 : 1 << (count++);
                int first = fresh || j < 2 ? 1 : 2;
                options[i].clear();
                for (int d = first; d <= first + (fresh ? 0 : 5); d++) {
                    int r = (t - d + 12) % 3, site = (d & 1) ? height::mirror[slot] : slot;
                    for (int k = 0; k < 3; k++)
                        if (phase[r].out[k] == site)
                            options[i].push_back({3 * r + k, (r + d - t) / 3, d});
                }
                if (options[i].empty()) options[i].push_back(Edge{});
            }
            require(count == 9);
            enumerate(0);
        }
        cout << numberA << " A: " << cases << " words, " << positive_endpoints
             << " positive and " << negative_endpoints
             << " negative endpoints, min positive bound " << smallest << "/" << mesh << endl;
    }
};

int main() {
    for (int i = 1; i <= 9; i++)
        require(powers[i] == powers[i - 1] * 24);
    for (int a : {2, 1, 0}) {
        Check proof;
        proof.run(a);
        require(proof.cases == (a == 2 ? 13824 : a == 1 ? 864 : 216));
        require(proof.positive_endpoints == (a == 2 ? 2 : 0));
        require(proof.negative_endpoints == (a == 2 ? 18 : 0));
        require(proof.smallest >= 28305187 && 15 * proof.smallest > 61761453);
    }
    std::string extra;
    require(!(std::cin >> extra));
}
