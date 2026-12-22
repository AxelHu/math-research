#pragma once
#include "cap.hpp"
#include "shift.hpp"

namespace proof {
// C is a prefix of site[]. The observed output sites K are C, or C
// without its smallest element. The last label n represents K-complement.
struct Geometry {
    int n, omitted;
    int label[size][size]{};
    bool possible[size][size]{};

    static int residue(int s) {
        if constexpr (period != 0) {
            while (s > period/2) s -= period;
            while (s < -period/2) s += period;
        }
        return s;
    }
    int index(int s) const {
        s = residue(s);
        for (int i = 0; i < n; ++i) if (site[i] == s) return i;
        return n;
    }
    Geometry(int count = 2, bool shifted = false) : n(count), omitted(-1) {
        if (shifted) omitted = int(std::min_element(site,site+n)-site);
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                const int k = index(site[i]+site[j]);
                label[i][j] = k == omitted ? n : k;
                possible[i][j] = index(site[i]-site[j]) == n;
            }
        }
    }
};

struct Cover {
    Geometry geometry[2][size];
    Cover() {
        for (int i = 2; i <= max_core; ++i) {
            geometry[0][i] = Geometry(i,false);
            geometry[1][i] = Geometry(i,true);
        }
    }
};
inline const Cover cover;

struct Prices {
    Form form;
    Z charge = 0;
    Prices(const Box &box, bool shifted) {
        const int n = box.n;
        assert(!shifted || n >= 3);
        const auto &G = cover.geometry[shifted][n];
        const auto &p = box.law[0].p, &q = box.law[1].p;
        Interval out[size];
        for (auto &z : out) z = {0,0};
        // Known outside convolution D, indexed by actual integer sum.
        constexpr int origin = max_core;
        constexpr int span = 2*origin+1;
        Z D[span]{};
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                const int k = G.label[i][j];
                const Z high = up(p[i].hi,q[j].hi);
                out[k].lo += down(p[i].lo,q[j].lo);
                out[k].hi += high;
                if (k == n) D[origin+G.residue(site[i]+site[j])] += high;
            }
        }

        for (int i = 0; i < n; ++i) {
            if (i == G.omitted) continue;
            Z a = 0, b = 0;
            for (int j = 1; j < n; ++j) if (G.possible[i][j]) {
                a = max(a,p[j].hi);
                b = max(b,q[j].hi);
            }
            out[i].hi += up(q[n].hi,a) + up(p[n].hi,b) + up(p[n].hi,q[n].hi);
        }
        Z mass = box.V.lo;   // lower bound for |W|
        if (shifted) mass += down(p[1].lo,q[n].lo)+down(q[1].lo,p[n].lo);
        out[n].lo += mass;
        out[n].hi += p[n].hi + q[n].hi - down(p[n].hi,q[n].hi);
        Z low = 0, high = 0;
        for (int i = 0; i <= n; ++i) {
            low += out[i].lo;
            high += out[i].hi;
        }
        assert(low <= one && one <= high);
        Vector slope{};
        Z best = std::numeric_limits<Z>::max();
        for (int i = 0; i <= n; ++i) {
            if (i == G.omitted) continue;
            const Z lo = max(out[i].lo,one-high+out[i].hi);
            const Z hi = min(out[i].hi,one-low+out[i].lo);
            Chord c({lo,hi});
            form.base += c.intercept;
            slope[i] = c.slope;
            if (i != 0) best = min(best,c.slope);
        }

        // Marginal cost of adding D to W outside the observed output.
        const Z shift_cap = shifted ?
            min(up(p[1].hi,q[n].hi)+up(q[1].hi,p[n].hi),
                up(box.M.hi,max(ratio_up(p[1].hi,p[0].lo),ratio_up(q[1].hi,q[0].lo)))) : 0;
        Z marginal[span]{};
        for (int i = 0; i < span; ++i) {
            if (!D[i]) continue;
            const int z = i-origin;
            Z limit = G.index(z) == n ? box.M.hi : 0;
            if (shifted && G.index(z-1) == n) limit += shift_cap;
            if (limit >= mass) continue;
            const Z gain = entropy(limit+D[i]).lo - entropy(limit).hi
                         - entropy(mass+D[i]).hi + entropy(mass).lo;
            marginal[i] = ratio_down(max(Z(0),gain),D[i]);
        }
        auto &L = form.L;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                const int k = G.label[i][j];
                L[i][j] = slope[k];
                if (k == n) L[i][j] += marginal[origin+G.residue(site[i]+site[j])];
            }
            Z cost = slope[n];
            for (int j = 0; j < n; ++j)
                if (j != G.omitted && G.possible[j][i]) cost = min(cost,slope[j]);
            L[n][i] = L[i][n] = cost;
        }

        // Tail-tail mass costs at least L[n][n]*x*y - charge*J.
        const Z cheap = min(best,slope[0]);
        const Z gamma = ratio_up(up(best-cheap,box.V.hi),4*down(p[0].lo,q[0].lo));
        if (gamma >= one) {
            L[n][n] = cheap;
        } else {
            L[n][n] = (best+cheap) >> 1;
            charge = gamma;
        }
        form.sx = q[0].lo;
        form.sy = p[0].lo;
        if (shifted) {
            const double tx = box.law[0].guess / max(1e-15,real(p[n].mid()));
            const double ty = box.law[1].guess / max(1e-15,real(q[n].mid()));
            const auto a = channel(q[0].lo,q[1].lo,tx);
            const auto b = channel(p[0].lo,p[1].lo,ty);
            // Retain J on a fraction charge. Use the channel on the rest.
            form.sx = down(charge,q[0].lo+q[1].lo) + down(one-charge,a.rate);
            form.sy = down(charge,p[0].lo+p[1].lo) + down(one-charge,b.rate);
            const Z x = down(one-charge,a.offset), y = down(one-charge,b.offset);
            for (int j = 0; j <= n; ++j) {
                L[n][j] += x;
                L[j][n] += y;
            }
        }
    }

    // Only applied to the ordinary output K=C.
    Z capped(const Box &box) const {
        auto f = form;
        const int n = box.n;
        Cap line(box.V,box.M);
        const Z plus = down(one-charge,line.slope);
        const Z minus = up(one-charge,line.penalty);
        f.L[0][n] += plus;
        f.L[n][0] += plus;
        f.L[0][1] -= minus;
        f.L[1][0] -= minus;
        f.sx = down(charge,f.sx);
        f.sy = down(charge,f.sy);
        return f.lower(box);
    }
};
} // namespace proof
