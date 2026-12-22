// A covering proof. No input data or saved floating-point bounds are read.
#include "enclosure.hpp"
#include <cstdio>
#include <cstdlib>

namespace proof {
struct Choice {
    int side = 0, index = 0;
    bool suffix = false;
    double score = -1;
    void offer(int s, int j, bool total, Interval z, double factor) {
        if (z.hi-z.lo <= 1) return;
        const double val = factor*real(z.rad())*real(z.rad())/(real(z.mid())+2e-12);
        if (val > score) {
            side = s;
            index = j;
            suffix = total;
            score = val;
        }
    }
};

struct Proof {
    Z visited = 0, excluded = 0, plain = 0, cap = 0, shifted = 0;
    Z extensions = 0, splits = 0;
    int height = 0;
    bool verify(Box box, int depth = 0) {
        ++visited;
        height = max(height,depth);
        if (!box.contract() || box.M.hi == 0) {
            ++excluded;
            return true;
        }
        const int n = box.n;
        const Prices standard(box,false);
        if (standard.form.lower(box) >= goal) {
            ++plain;
            return true;
        }
        if (box.V.hi > box.M.lo && standard.capped(box) >= goal) {
            ++cap;
            return true;
        }
        if (n >= 3 && Prices(box,true).form.lower(box) >= goal) {
            ++shifted;
            return true;
        }

        // The rest of this function only selects a subdivision.
        Choice c;
        for (int s = 0; s < 2; ++s) {
            const auto &P = box.law[s];
            for (int i = 0; i <= n; ++i)
                c.offer(s,i,i==n,P.p[i],i==0 ? 5 : 1);
            for (int i = 2; i < n; ++i)
                c.offer(s,i,true,P.r[i],.55);
        }
        const double mass = real(box.law[0].p[n].hi + box.law[1].p[n].hi);
        constexpr double threshold[8] = {0,0,.01,.002,.00045,.00065,.0007,0};
        double budget = min(threshold[n],.5*mass);
        if (n >= 4 && real(box.V.lo) > .045) budget *= .20;
        if (depth >= 220 || (c.score < 0 && n == max_core)) {
            std::fprintf(stderr,"Unproved box at depth %d, n=%d\n",depth,n);
            for (const auto &P : box.law) {
                for (int i = 0; i <= n; ++i)
                    std::fprintf(stderr," %.10g..%.10g",real(P.p[i].lo),real(P.p[i].hi));
                std::fprintf(stderr,"\n");
            }
            return false;
        }
        if (n < max_core && c.score <= budget) {
            box.extend();
            ++extensions;
            return verify(box,depth+1);
        }
        auto &P = box.law[c.side];
        Interval &r = c.suffix ? P.r[c.index] : P.p[c.index];
        const Z right = r.hi;
        const Z width = r.hi-r.lo;
        const Z cut = r.lo + max(Z(1),10*r.lo < r.hi ? 8*width/25 : width/2);
        assert(r.lo < cut && cut < right);
        ++splits;
        r.hi = cut;
        if (!verify(box,depth+1)) return false;
        r = {cut,right};
        return verify(box,depth+1);
    }
};
} // namespace proof

int main() {
    using namespace proof;
    assert(binary(unit_up(mode_min,1000)).lo > h_high);
    assert(binary(unit(five ? 742 : 700,1000)).hi < h_low);
    assert(binary(unit(mode_min-1,1000)).hi < h_low + unit(1,100));
    assert(logarithm(2*one).lo > half);
    assert(mode_bound(unit(mode_max,1000),unit(mode_min,1000)) >= goal);

    // Shared endpoints cover the full range of the distinguished p_1.
    constexpr int edges[] = {
        0, 50, 60, 70, 80, 90, 95, 100, 103, 106, 109, 112, 115, 120,
        125, 130, 137, 145, 160, 175, 190, 205, 220, 235, 250, 305
    };
    constexpr int tasks = int(std::size(edges))-1;
    static_assert(edges[0] == 0 && unit(edges[tasks],1000) >= one-unit(mode_min,1000));
    Proof results[tasks];
    bool success[tasks]{};
    std::printf("Center %d / 1000000, period %d (0 means >= 13)\n",center,period);
    std::puts("p1 per mille   nodes    eliminated    ordinary    cap    shifted    depth");
    std::fflush(stdout);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic,1)
#endif
    for (int i = 0; i < tasks; ++i) {
        Box root;
        const Z lo = unit(edges[i],1000), hi = unit(edges[i+1],1000);
        assert(lo < hi);
        const bool present = root.law[0].p[1].intersect(lo,hi);
        assert(present);
        Proof &p = results[i];
        success[i] = p.verify(root);
        if (success[i]) {
            assert(p.visited == 2*p.splits + p.extensions + 1);
            assert(p.plain + p.excluded + p.cap + p.shifted == p.splits + 1);
        }
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            std::printf("%3d..%3d  %11lld %11lld %11lld %11lld %11lld %3d  %s\n",
                edges[i],edges[i+1],(long long)p.visited,(long long)p.excluded,
                (long long)p.plain,(long long)p.cap,(long long)p.shifted,
                p.height,success[i] ? "pass" : "FAIL");
            std::fflush(stdout);
        }
    }
    Z visited = 0, leaves = 0;
    for (int i = 0; i < tasks; ++i) {
        if (!success[i]) return EXIT_FAILURE;
        visited += results[i].visited;
        leaves += results[i].splits + 1;
    }
    std::printf("PASS: all %d intervals, %lld nodes, %lld leaves, target %lld / %lld\n",
        tasks,(long long)visited,(long long)leaves,(long long)goal,(long long)one);
}
