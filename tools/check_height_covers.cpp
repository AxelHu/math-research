// Two smaller convex hulls for the alternating theorem.
#include "interpolation_hull.hpp"
#include "interpolation_seven.hpp"

#include <iostream>
#include <queue>
#include <utility>

namespace {
using namespace height;

Basis checked_basis(bool type_a) {
    Basis b = alternating_basis(type_a);
    if (24 % b.den != 0 || !(b.factor[0] == Ratio(type_a ? 8 : 4))
        || !(b.factor[1] == Ratio(1)) || !(b.factor[2] == Ratio(1)))
        throw std::logic_error("unexpected alternating multipliers");
    return b;
}

template<int n>
struct Certificate {
    using Point = typename Hull<n>::Point;

    static Point reverse_sign(const Point& src) {
        Point dest;
        for (int i = 0; i < n; i++) dest[i] = src[i ^ 1];
        return dest;
    }

    static Point step(const Point& v, const Basis& basis, int active, int mask, int a, int b) {
        std::array<Wide, n> bounds{};
        for (int i = 0; i < 14; ++i) {
            Integer old = v[i];
            // When fresh values are distinguished, they become ordinary
            // old values at the end of the row, before the next swap.
            if constexpr (n == 18) {
                if (i / 2 == 4) old = std::max(old, v[14 + i % 2]);
                if (i / 2 == 6) old = std::max(old, v[16 + i % 2]);
            }
            bounds[2 * mirror[i / 2] + i % 2] = Wide(old) * basis.den;
        }
        for (int j = 0; j < 3; ++j) {
            Wide value = 0;
            for (int i = 0; i < 4; ++i) {
                int sign = (mask >> i) & 1;
                int site = basis.in[i], slot = 2 * site;
                if constexpr (n == 18)
                    if (site == active) slot = (site == 4 ? 14 : 16);
                value += Wide(sign ? -1 : 1) * basis.coeff[j][i] * v[slot + sign];
            }
            int site = basis.out[j], target = 2 * mirror[site];
            if constexpr (n == 18) {
                if (site == 3) target = 14;
                if (site == 5) target = 16;
            }
            target += value < 0;
            bounds[target] = std::max(bounds[target], value < 0 ? -value : value);
        }
        Point image;
        for (int j = 0; j < n; ++j)
            image[j] = round_up(bounds[j] * basis.factor[0].num * b, basis.den * a);
        return image;
    }

    static void run(Point start, int a, int b) {
        const Basis A = checked_basis(true), C = checked_basis(false);
        std::vector<std::pair<Basis, int>> choices;
        if constexpr (n == 14) choices = {{A, 0}, {C, 0}};
        else choices = {{A, 4}, {A, 6}};

        for (auto& v : start) v *= grid;
        std::priority_queue<std::pair<double, Point>> pending;
        pending.push({0, start});
        Hull<n> hull;
        while (!pending.empty()) {
            Point x = pending.top().second;
            pending.pop();
            if (hull.covers(x)) continue;
            hull.append(x);
            hull.append(reverse_sign(x));
            for (auto& [basis, active] : choices) {
                for (int s = 0; s < 16; ++s) {
                    Point y = step(x, basis, active, s, a, b);
                    y = std::max(y, reverse_sign(y));
                    if (hull.covers(y)) continue;
                    double score = 0;
                    for (int j = 0; j < n; ++j) score += double(y[j]) / start[j];
                    pending.push({score, y});
                }
            }
            if (hull.size() > 10000) throw std::logic_error("no certificate within resource limit");
        }
        std::cout << "Certified " << a << "/" << b << " in dimension " << n << " with "
                  << hull.size() / 2 << " sign orbits" << std::endl;
    }
};
}  // namespace

int main() {
    Certificate<14>::run({2, 2, 2, 2, 3, 3, 15, 15, 15, 15, 30, 30, 30, 30}, 13, 1);
    Certificate<18>::run({2, 2, 2, 2, 3, 3, 15, 15, 15, 15, 30, 30, 30, 30, 15, 15, 30, 30}, 10606, 1000);
}
