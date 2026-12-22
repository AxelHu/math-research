#pragma once
#include "fixed.hpp"

namespace proof {
constexpr int max_core = period == 5 ? 5 : 7;
constexpr int size = max_core + 1;
constexpr int site[8] = {0, 1, -1, 2, -2, 3, -3, 4};
using Vector = std::array<Z, size>;
using Matrix = std::array<Vector, size>;

// This filter is evaluated only at the lower endpoints, where L is
// coordinatewise increasing. See the large-atom lemma in the paper.
inline Z mode_bound(Z a, Z b) {
    assert(a >= unit(695,1000) && b >= unit(695,1000) && a <= one && b <= one);
    const Z D = up(one-a, one-b);
    const Z z = min(one, up(a,b) + up(half,D));
    assert(z >= half);
    return binary(z).lo + h_low - binary(a).hi
         + down(a, h_low-binary(b).hi) - up(D, logarithm(2*one).hi);
}

struct Law {
    // p[n] is the tail. r[i] bounds the sum from i through n.
    std::array<Interval, size> p, r;
    double guess = 0;
    Law() {
        p[0] = {unit(mode_min,1000), unit_up(mode_max,1000)};
        r[0] = {one,one};
        for (int j = 1; j < size; ++j)
            p[j] = r[j] = {0,one - p[0].lo};
    }

    bool propagate(int n) {
        for (int i = 0; i < n; ++i)
            if (!r[i+1].intersect(r[i].lo-p[i].hi, r[i].hi-p[i].lo)) return false;
        for (int i = n-1; i >= 0; --i) {
            if (!r[i].intersect(p[i].lo+r[i+1].lo,p[i].hi+r[i+1].hi)) return false;
            if (!p[i].intersect(r[i].lo-r[i+1].hi,r[i].hi-r[i+1].lo)) return false;
        }
        p[n] = r[n];
        return true;
    }

    // Minimize a linear form exactly under box and suffix-sum constraints.
    // The minimum cost of each suffix as a function of its mass is convex
    // piecewise linear. Merge in one slope and restrict the domain.
    Z minimize(int n, const Vector &g) const {
        struct Segment { Z price, width; };
        Segment list[size];
        Wide cost = 0;
        Z low = 0;
        int count = 0;
        for (int i = n; i >= 0; --i) {
            low += p[i].lo;
            cost += Wide(p[i].lo) * g[i];
            int pos = count++;
            while (pos && list[pos-1].price > g[i]) {
                list[pos] = list[pos-1];
                --pos;
            }
            list[pos] = {g[i], p[i].hi-p[i].lo};
            Z fill = max(Z(0),r[i].lo-low);
            low += fill;
            Z room = r[i].hi-low;
            assert(room >= 0);
            int kept = 0;
            for (int j = 0; j < count; ++j) {
                const Z take = min(list[j].width,fill);
                fill -= take;
                cost += Wide(list[j].price) * take;
                const Z free = min(list[j].width-take, room);
                if (free > 0) {
                    list[kept++] = {list[j].price,free};
                    room -= free;
                }
            }
            assert(fill == 0);
            count = kept;
        }
        assert(low == one);
        return narrow(cost >> precision);
    }

    bool entropy_test(int n) {
        Vector slope;
        Z intercept = 0;
        for (int i = 0; i <= n; ++i) {
            Chord c(p[i]);
            slope[i] = c.slope;
            intercept += c.intercept;
        }
        const Z lower = minimize(n,slope) + intercept;
        if (lower > h_high) return false;

        // Only a heuristic to choose the location of the next tangent.
        double a = 0, b = 1;
        for (int k = 0; k < 7; ++k) {
            double mid = (a+b)/2, sum = 0;
            for (int i = 0; i <= n; ++i)
                sum += std::clamp(mid,real(p[i].lo),real(p[i].hi));
            if (sum <= 1) a = mid;
            else b = mid;
        }
        const double mu = -1-std::log(b);
        double upper = mu;
        for (int i = 0; i <= n; ++i) {
            const double v = std::clamp(b,real(p[i].lo),real(p[i].hi));
            if (v > 0) upper -= v*(std::log(v)+mu);
        }
        guess = (real(h_high-lower) + max(0.,real(h_high)-upper))/2;
        return true;
    }

    Z support(int n, const Vector &g, Z limit) const {
        // Lower-bound g.p + s*(u-H(p)) for a chosen 0 <= s <= limit.
        // Since u-H(p) >= 0 any such multiplier is admissible.
        assert(limit >= 0);
        const double p0 = real(p[0].mid());
        auto evaluate = [&](Z s) -> Z {
            assert(s >= 0 && s <= limit);
            if (!s) return minimize(n,g);
            const double v = real(s);
            const double mu = real(g[0])+v*(1+std::log(p0));
            Vector h;
            Z mass = 0;
            for (int i = 0; i <= n; ++i) {
                const double exponent = min(.1, (mu-real(g[i]))/v-1);
                const Z t = suggest(std::exp(exponent),max(Z(1),p[i].lo),max(Z(1),p[i].hi));
                // z log z >= (1 + log t) z - t for every t > 0.
                h[i] = g[i] + down(s,one+logarithm(t).lo);
                mass += t;
            }
            return minimize(n,h) + down(s,h_low-mass);
        };
        const double p1 = max(1e-20,real(p[1].mid()));
        const Z other = suggest(real(g[1]-g[0])/std::log(p0/p1),0,limit);
        const Z a = evaluate(limit);
        return other == limit ? a : max(a,evaluate(other));
    }
};

struct Box {
    int n = 2;
    Law law[2];
    Interval V, M;
    bool contract() {
        auto &P = law[0], &Q = law[1];
        auto &p = P.p, &q = Q.p;
        for (int j = 0; j < 3; ++j) {
            if (!P.propagate(n) || !Q.propagate(n)) return false;
            if (!p[1].intersect(q[1].lo,one) || !q[1].intersect(0,p[1].hi)) return false;
            M = {down(p[1].lo,q[0].lo)+down(q[1].lo,p[0].lo),
                 up(p[1].hi,q[0].hi)+up(q[1].hi,p[0].hi)};
            for (int i = 2; i < n; ++i) {
                const Z left = M.hi - down(q[i].lo,p[0].lo);
                if (left < 0 || !p[i].intersect(0,ratio_up(left,q[0].lo))) return false;
                const Z right = M.hi - down(p[i].lo,q[0].lo);
                if (right < 0 || !q[i].intersect(0,ratio_up(right,p[0].lo))) return false;
            }
        }
        if (!P.propagate(n) || !Q.propagate(n)) return false;
        const Z a = p[0].lo, b = q[0].lo;
        if (mode_bound(max(a,b),min(a,b)) >= goal) return false;
        if (!P.entropy_test(n) || !Q.entropy_test(n)) return false;
        V = {down(p[n].lo,b)+down(q[n].lo,a),
             up(p[n].hi,q[0].hi)+up(q[n].hi,p[0].hi)};
        return true;
    }
    void extend() {
        assert(n < max_core);
        for (auto &P : law) {
            P.p[n] = {0,P.r[n].hi};
            P.r[n+1] = P.p[n];
        }
        ++n;
    }
};

struct Form {
    Matrix L{};
    Z base = 0, sx = 0, sy = 0;

    Z lower(const Box &box) const {
        const auto &P = box.law[0], &Q = box.law[1];
        const auto &p = P.p, &q = Q.p;
        const int n = box.n;
        Vector f{},g{};
        Z offset = base;
        for (int i = 0; i <= n; ++i) {
            f[i] = L[i][0];
            g[i] = L[0][i]-L[0][0];
        }
        for (int i = 1; i <= n; ++i) {
            for (int j = 1; j <= n; ++j) {
                const Z z = L[i][j]-L[0][j]-L[i][0]+L[0][0];
                f[i] += down(z,q[j].mid());
                g[j] += down(z,p[i].mid());
                offset -= up(up(z,q[j].mid()),p[i].mid());
                offset -= up(up(std::abs(z),p[i].rad()),q[j].rad());
            }
        }
        return offset + P.support(n,f,sx) + Q.support(n,g,sy);
    }
};
} // namespace proof
