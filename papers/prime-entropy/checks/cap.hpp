#pragma once
#include "law.hpp"

namespace proof {
// For masses of total V, each <= M, the homogeneous entropy is at
// least M*phi(V/M), phi(s)=s log s - {s} log {s}. On [k,k+1],
// phi is concave. Elsewhere it dominates s log s.
struct Cap {
    Z slope, penalty;
    Cap(Interval V, Interval M) {
        assert(M.hi > 0);
        const Z a = V.lo + V.hi, b = M.lo + M.hi;
        const Z k = std::clamp(a/b,Z(1),Z(8));
        const Z left = k*one, right = (k+1)*one;
        // Intersect the chosen unit interval with the possible ratios.
        // If they do not meet in a nontrivial interval, use the full chord.
        Z x = left, y = right;
        if (V.lo < (k+1)*M.hi) x = max(x,ratio_down(V.lo,M.hi));
        if (M.lo > 0 && V.hi < (k+1)*M.lo) y = ratio_up(V.hi,M.lo);
        if (x >= y) { x = left; y = right; }
        auto value = [left](Z s) { return entropy(s-left).lo - entropy(s).hi; };
        const Z fx = value(x), fy = value(y);
        // Any slope gives an affine minorant on [x,y] after the intercept
        // adjustment. At a full endpoint, compare with the tangent to
        // s log s there to cover the whole exterior half-line.
        slope = std::clamp(narrow(Wide(fy-fx)*one/(y-x)),Z(0),64*one);
        if (x == left) slope = max(slope,one+logarithm(left).hi);
        if (y == right) slope = min(slope,one+logarithm(right).lo);
        penalty = max(up(slope,x)-fx,up(slope,y)-fy);
    }
};
} // namespace proof
