// Closed-cube proof for "Priority chains and sharp stability for indicator tests".
// Example: g++ -std=c++20 -O3 -DCLOCK_LABELS=4 check_priority_chains.cpp -o check
// All inequalities use signed integers. A failed enclosure forces a split.
// For the jet invariant, corner tests and overflow bounds see the paper.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

#ifndef CLOCK_LABELS
#define CLOCK_LABELS 5
#endif

namespace exact {
constexpr int labels = CLOCK_LABELS;
static_assert(2<=labels && labels<=5);
constexpr int dim = labels-1;
constexpr int count = 1+dim+dim*(dim+1)/2;
constexpr int groups = 1<<labels;
constexpr int all = groups-1;
using Z = std::int64_t;
using W = __int128_t;
constexpr int bits = 54;
constexpr Z unit = Z{1} << bits;
constexpr Z limit = Z{1} << 60;
struct Wide {};

Z checked(W a) {
    if (a < -limit || a > limit) throw Wide{};
    return Z(a);
}
Z down(W a) { return checked(a >> bits); }
Z up(W a) { return -down(-a); }

// All values, including interval endpoints, are in units of 2^-54.
// Binary search gives floor(sqrt(a * unit)) by integer comparisons.
Z root(Z a) {
    if (a < 0) throw Wide{};
    W n = W(a) * unit;
    Z lo = 0, hi = Z{1} << 58;
    while (hi-lo > 1) {
        Z mid = lo + (hi-lo)/2;
        if (W(mid)*mid <= n) lo = mid;
        else hi = mid;
    }
    return lo;
}

struct I {
    Z lo, hi;
    I() : lo(0), hi(0) {}
    I(Z a, Z b) : lo(a), hi(b) {}
    static I point(Z a) { return {a,a}; }
    Z magnitude() const { return std::max(hi,-lo); }
};
I operator+(I x, I y) {
    return {checked(x.lo+y.lo),checked(x.hi+y.hi)};
}
I operator-(I x) { return {-x.hi,-x.lo}; }
I operator-(I x, I y) { return x + (-y); }
I operator*(I x, I y) {
    W a = W(x.lo)*y.lo, b = W(x.lo)*y.hi;
    W c = W(x.hi)*y.lo, d = W(x.hi)*y.hi;
    return {down(std::min({a,b,c,d})),up(std::max({a,b,c,d}))};
}
I inv(I x) {
    if (x.lo <= 0) throw Wide{};
    const W u2 = W(unit)*unit;
    return {checked(u2/x.hi),checked((u2+x.lo-1)/x.lo)};
}
I sqrtI(I x) {
    Z a=root(x.lo), b=root(x.hi);
    return {a,b+(W(b)*b < W(x.hi)*unit)};
}

// The coefficients are ordered by degree. Quadratic terms use pairs i <= j.
// Each true polynomial coefficient belongs to its interval. At any argument
// of infinity norm r <= 1 the remaining error has magnitude <= error * r^3.
struct J {
    I c[count];
    Z error = 0;
    J() = default;
    J(int n) { c[0]=I::point(checked(W(n)*unit)); }
    static J affine(Z a,int i,Z h) {
        J t;
        t.c[0]=I::point(a);
        t.c[i+1]=I::point(h);
        return t;
    }
    Z linear() const {
        Z m=0;
        for(int j=1; j<=dim; ++j) m+=c[j].magnitude();
        return checked(m);
    }
    Z quadratic() const {
        Z m=0;
        for(int j=dim+1; j<count; ++j) m=checked(m+c[j].magnitude());
        return checked(m);
    }
    Z lower() const { return checked(c[0].lo-linear()-quadratic()-error); }
    Z upper() const { return checked(c[0].hi+linear()+quadratic()+error); }
};
J operator+(const J &f,const J &g) {
    J t;
    for(int i=0; i<count; ++i) t.c[i]=f.c[i]+g.c[i];
    t.error=checked(f.error+g.error);
    return t;
}
J operator-(const J &f,const J &g) {
    J t;
    for(int i=0; i<count; ++i) t.c[i]=f.c[i]-g.c[i];
    t.error=checked(f.error+g.error);
    return t;
}
// Terms of degree >= 3 and products with an earlier remainder.
Z product_error(const J &f,const J &g) {
    Z a=f.c[0].magnitude(), b=f.linear(), c=f.quadratic();
    Z A=g.c[0].magnitude(), B=g.linear(), C=g.quadratic();
    return up(W(f.error)*(A+B+C+g.error)+W(g.error)*(a+b+c)+W(c)*(B+C)+W(b)*C);
}
J operator*(const J &f,const J &g) {
    J t;
    t.c[0]=f.c[0]*g.c[0];
    for(int i=1; i<=dim; ++i) t.c[i]=f.c[i]*g.c[0]+g.c[i]*f.c[0];
    int k=dim+1;
    for(int i=1; i<=dim; ++i) for(int j=i; j<=dim; ++j,++k) {
        t.c[k]=f.c[k]*g.c[0]+g.c[k]*f.c[0]+f.c[i]*g.c[j];
        if(i!=j) t.c[k]=t.c[k]+f.c[j]*g.c[i];
    }
    t.error=product_error(f,g);
    return t;
}
Z rounded_quotient(Z n,Z d) {
    if (d<=0 || n<0) throw Wide{};
    return checked((W(n)*unit+d-1)/d);
}
// Solve f*t=1 through order two, then divide the residual by a lower
// bound for f itself. Square roots use the factor sqrt(f)+t instead.
J reciprocal(const J &f) {
    J t;
    t.c[0]=inv(f.c[0]);
    for(int i=1; i<=dim; ++i) t.c[i]=-f.c[i]*t.c[0]*t.c[0];
    int k=dim+1;
    for(int i=1; i<=dim; ++i) for(int j=i; j<=dim; ++j,++k) {
        I r=f.c[k]*t.c[0]+f.c[i]*t.c[j];
        if(i!=j) r=r+f.c[j]*t.c[i];
        t.c[k]=-r*t.c[0];
    }
    t.error=rounded_quotient(product_error(f,t),f.lower());
    return t;
}
J square_root(const J &f) {
    J t;
    t.c[0]=sqrtI(f.c[0]);
    I r=inv(t.c[0]+t.c[0]);
    for(int i=1; i<=dim; ++i) t.c[i]=f.c[i]*r;
    int k=dim+1;
    for(int i=1; i<=dim; ++i) for(int j=i; j<=dim; ++j,++k) {
        I a=t.c[i]*t.c[j];
        if(i!=j) a=a+a;
        t.c[k]=(f.c[k]-a)*r;
    }
    t.error=rounded_quotient(checked(f.error+product_error(t,t)),root(f.lower())+t.lower());
    return t;
}
J sq(const J &a) { return a*a; }
J fifth(const J &a) { return a*sq(sq(a)); }

} // namespace exact

namespace proof {
using namespace exact;
using Cube=std::array<Z,dim>;

// A nonzero bit mask is a set of available labels. The least set bit
// is its largest scale. rate[i][j] represents z_j/z_i for i <= j.
// first and weight are the starting factor and the factor for an edge.
struct Parameters {
    J rate[labels][labels], sum[groups], speed[groups], norm[groups], invnorm[groups];
    J first[groups], step[groups], weight[groups][labels], ratio[groups][groups], stay[groups][groups];
    int base[groups];

    explicit Parameters(const J (&u)[dim]) {
        for(int i=0; i<labels; ++i) {
            rate[i][i]=1;
            for(int j=i+1; j<labels; ++j) rate[i][j]=rate[i][j-1]*u[j-1];
        }
        for(unsigned a=1; a<=all; ++a) {
            int i=base[a]=std::countr_zero(a);
            J q;
            for(int j=i; j<labels; ++j) if(a & (1<<j)) {
                auto z=rate[i][j];
                sum[a]=sum[a]+z;
                speed[a]=speed[a]+z*sq(z);
                q=q+sq(sq(z));
            }
            norm[a]=square_root(q);
            invnorm[a]=reciprocal(norm[a]);
            J iq=reciprocal(q);
            first[a]=sum[a]*speed[a]*iq;
            step[a]=speed[a]*sq(iq);
            for(int j=i; j<labels; ++j) if(a & (1<<j))
                weight[a][j]=fifth(rate[i][j])*step[a];
        }
        for(int a=1; a<all; ++a) for(int b=a+1; b<=all; ++b) if((a&b)==a) {
            ratio[a][b]=sq(rate[base[b]][base[a]])*norm[a]*invnorm[b];
            stay[a][b]=reciprocal(1+ratio[a][b]);
        }
    }

    J edge(int a,int b) const {
        return weight[b][std::countr_zero(unsigned(b^a))];
    }

    // Extend one increasing chain. b[i][j] stores the normalized square-root
    // difference B_ij. c[j] stores the inverse-square-root difference F_0j.
    // The new column is overwritten before use. Recursive calls only write
    // columns to its right, so the arrays can be reused across the whole tree.
    J accumulate(int level, int path[], const J &v, J b[][labels], J c[]) const {
        int a=path[level];
        if(a==all) return v*sq(c[level]);
        if(level>=labels-1) throw std::logic_error("invalid chain length");
        J out;
        const int j=level+1;
        for(int mask=all^a; mask; mask=mask&(mask-1)) {
            int next=a|(mask & -mask);
            path[j]=next;
            c[j]=0;
            for(int i=j-1; i>=0; --i) {
                J sum=(i==j-1 ? 1 : 0);
                for(int k=i+1; k<j; ++k)
                    sum=sum+ratio[path[k]][next]*b[i][k]*b[k][j];
                b[i][j]=stay[path[i]][next]*sum;
                c[j]=c[j]+c[i]*b[i][j];
            }
            out=out+accumulate(j,path,v*edge(a,next),b,c);
        }
        return out;
    }
    J value() const {
        J total;
        int path[labels];
        J b[labels][labels],c[labels];
        c[0]=1;
        for(int a=1; a<=all; ++a) {
            path[0]=a;
            total=total+first[a]*accumulate(0,path,1,b,c);
        }
        return total;
    }
};

struct Estimates {
    J flat, triangular;
};
Estimates evaluate(const J (&u)[dim], I kappa) {
    J raw=Parameters(u).value();
    J flat, triangular;
    for(auto a:u) {
        J d=sq(1-a);
        flat=flat+d;
        triangular=triangular+d*reciprocal(1+a);
    }
    J k;
    k.c[0]=kappa;
    return {raw+J::affine((labels==2 ? 10 : (labels==3 ? 12 : 15))*(unit/32),0,0)*flat,raw+k*triangular};
}

struct Run {
    Z lower;
    I kappa;
    std::uint64_t boxes[32]{}, pass[32]{}, wide[32]{}, visited=0;
    int depth=0;
    bool corner=false, origin=false;
    Run() {
        J one[dim];
        for(auto &a:one) a=1;
        J eq=Parameters(one).value();
        kappa=(eq.c[0]-I::point(labels*unit))*inv(I::point(dim*unit));
        lower=eq.c[0].lo;
        std::cout << "equal " << lower << " " << eq.c[0].hi << " divided by " <<unit<<std::endl;
    }
    // At the all-one endpoint the value and zero linear part are known
    // analytically. Coordinates point into the cube, so mixed terms are harmless
    // once their upper endpoints are nonpositive.
    bool at_corner(Z width) {
        J u[dim];
        for(int i=0; i<dim; ++i) u[i]=J::affine(unit,i,-width);
        auto p=evaluate(u,kappa);
        for(auto t:{p.flat,p.triangular}) {
            for(int i=1; i<=dim; ++i) if(t.c[i].lo>0 || t.c[i].hi<0)
                throw std::runtime_error("stationary point check failed");
            Z m=-limit;
            int k=dim+1;
            for(int i=0; i<dim; ++i) for(int j=i; j<dim; ++j,++k) {
                if(i==j) m=std::max(m,t.c[k].hi);
                else if(t.c[k].hi>0) return false;
            }
            if(m+t.error>=0) return false;
            std::cout << "corner width " << width << " diagonal " <<m<< " error " <<t.error<<std::endl;
        }
        corner=true;
        return true;
    }
    // At the all-zero endpoint the triangular penalty is tight. Negative
    // linear coefficients dominate the entire quadratic and cubic tail.
    bool at_origin(Z width) {
        J u[dim];
        for(int i=0; i<dim; ++i) u[i]=J::affine(0,i,width);
        auto p=evaluate(u,kappa);
        J t=p.triangular;
        Z m=-limit;
        for(int i=1; i<=dim; ++i) m=std::max(m,t.c[i].hi);
        if(m+t.quadratic()+t.error>=0 || p.flat.upper()>=lower) return false;
        std::cout << "origin width " << width << " slope "<<m<<" quadratic "<<t.quadratic()<<" error "<<t.error<<std::endl;
        origin=true;
        return true;
    }
    // Each nonterminal call recursively checks all 2^dim children, including
    // every common face. The depth limit never grants a successful return.
    void cover(Cube lo,Z w,int d) {
        ++visited;
        if (visited%8192==0) std::cerr << "processed " << visited << std::endl;
        ++boxes[d];
        depth=std::max(depth,d);
        try {
            if(*std::min_element(lo.begin(),lo.end())+w==unit && at_corner(w)) {
                ++pass[d];
                return;
            }
            if(*std::max_element(lo.begin(),lo.end())==0 && at_origin(w)) {
                ++pass[d];
                return;
            }
            J u[dim];
            for(int i=0; i<dim; ++i) u[i]=J::affine(lo[i]+w/2,i,w/2);
            auto p=evaluate(u,kappa);
            if(p.flat.upper()<lower && p.triangular.upper()<lower) {
                ++pass[d];
                return;
            }
            if(std::max(p.flat.c[0].lo,p.triangular.c[0].lo)>lower+unit/10000000) {
                std::cerr << "counterexample candidate" << std::endl;
                throw std::runtime_error("center too high");
            }
        } catch(const Wide&) {
            ++wide[d];
        }
        if(d>=24) {
            std::cerr << "unresolved ";
            for(auto z:lo) std::cerr<<z<<" ";
            std::cerr<<"width "<<w<<std::endl;
            throw std::runtime_error("cover incomplete");
        }
        for(int i=0; i<(1<<dim); ++i) {
            Cube next=lo;
            for(int j=0; j<dim; ++j) if(i & (1<<j)) next[j]+=w/2;
            cover(next,w/2,d+1);
        }
    }
    void report() {
        std::cout << "depth visited passed wide" << std::endl;
        for(int i=0; i<=depth; ++i)
            std::cout << i << " " << boxes[i] << " " << pass[i] << " " <<wide[i]<<std::endl;
        std::cout << "visited " << visited << std::endl;
    }
};
}
#ifdef PRIORITY_POINT_TEST
// Dyadic point evaluation for the independent rational check.
// Standard input gives one row of labels-1 scaled integer ratios per point.
int main() {
    using namespace exact;
    for (;;) {
        J u[dim];
        for (int j = 0; j < dim; ++j) {
            Z x;
            if (!(std::cin >> x)) return j == 0 && std::cin.eof() ? 0 : 1;
            if (x <= 0 || x > unit) return 1;
            u[j] = J::affine(x, j, 0);
        }
        I result = proof::Parameters(u).value().c[0];
        std::cout << result.lo << " " << result.hi << "\n";
    }
}
#else
int main() {
    proof::Run r;
    try {
        r.cover({},exact::unit,0);
        if(!r.corner || !r.origin) throw std::runtime_error("missing equality corner");
    } catch(const std::exception &e) {
        std::cerr << e.what() << std::endl;
        r.report();
        return 1;
    }
    r.report();
    std::cout << "PASS" << std::endl;
}
#endif
