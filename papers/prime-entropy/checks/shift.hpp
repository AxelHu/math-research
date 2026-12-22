#pragma once
#include "law.hpp"

namespace proof {
struct Channel {
    // A line rate*t + offset for the entropy after mixing with a shift,
    // multiplied by the sum of the two mixture weights.
    Z rate, offset;
};

inline Interval odds(Z x) {
    const auto a = logarithm(one-x), b = logarithm(x);
    return {a.lo-b.hi, a.hi-b.lo};
}

// Tangent of the binary entropy transform at B(r), including its
// continuation beyond log 2. r can be any dyadic in (0,1/2).
inline Channel tangent(Z b, Z q, Z r) {
    const Z v = b+q;
    assert(0 < r && r < half && 0 < q && q < b);
    // w = (q+(b-q)r)/(b+q).
    const Z wl = ratio_down(q+down(b-q,r),v);
    const Z wh = ratio_up(q+up(b-q,r),v);
    const auto d = odds(r);
    if (wl <= 0 || wh >= half || d.lo <= 0) return {v,0};
    const Z rate = ratio_down(down(b-q,max(Z(0),odds(wh).lo)),d.hi);
    const Z upper = min(v,ratio_up(up(b-q,odds(wl).hi),d.lo));
    assert(rate <= upper && upper <= v);
    const Z intercept = down(v,binary(wl).lo)-up(upper,binary(r).hi);
    return intercept > 0 ? Channel{rate,intercept} : Channel{v,0};
}

// This bisection merely selects a tangent. Its accuracy is immaterial.
inline Z choose_atom(double t) {
    double lo = 0, hi = .5;
    for (int i = 0; i < 15; ++i) {
        const double r = (lo+hi)/2;
        const double value = -r*std::log(r)-(1-r)*std::log(1-r);
        if (value > t) hi = r;
        else lo = r;
    }
    return suggest(hi,1,half-1);
}

inline Channel channel(Z b, Z q, double guess) {
    const Z v = b+q;
    Channel best{v,0};
    if (q == 0) return best;
    assert(0 < q && q < b);
    const Z beta = ratio_down(2*down(b,q),v);
    auto consider = [&](Channel line) {
        assert(0 <= line.rate && line.rate <= v);
        if (real(line.rate-best.rate)*guess + real(line.offset-best.offset) > 0)
            best = line;
    };
    if (guess < .694) consider(tangent(b,q,choose_atom(guess)));
    if (guess > .24 && guess < 1.4 && beta > 0) {
        for (int percent : {45,59,72,85}) {
            const Z m = unit(percent,100);
            const double t = guess/(2-real(m));
            if (t >= .692) continue;
            const auto h = tangent(b,q,choose_atom(t));
            if (!h.offset) continue;
            // Combine the adjacent-pair bound and the TV bound at m.
            // The residual coefficient of the unknown total variation is
            // (1-w)*2*beta*m - w*h.offset >= 0.
            const Z d = 2*down(beta,m);
            const Z w = ratio_down(d,d+h.offset);
            consider({v-up(w,v-h.rate),
                      2*down(w,h.offset)-up(one-w,up(up(beta,m),m))});
        }
    }
    return best;
}
} // namespace proof
