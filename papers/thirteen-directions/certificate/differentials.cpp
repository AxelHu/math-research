// Test a complete intersection for the adjoint obstruction.
// Input lines: case, degree of G, reduced coefficients of G in ascending
// lexicographic order, omitting exponents of x >= 5. Preserve rows that pass.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <cstdint>
#ifdef NDEBUG
#error Run this check with assertions enabled.
#endif

namespace {
using namespace std;
using M = array<int,4>;
constexpr int D=5, P=P0, K=K0;
static_assert(P == 7 || P == 13);
static_assert(2 <= K && K <= 9);
constexpr int R=2048;
int code(M u) { return ((u[0]*24+u[1])*24+u[2])*24+u[3]; }
int addr[24*24*24*24];
vector<M> mon[22];
vector<int> mult[22][22];
int mod(int a) { return (a%P+P)%P; }
int inv(int a) {
    assert(mod(a));
    int b=1;
    while (mod(a*b) != 1) ++b;
    return b;
}

struct Row { uint8_t c[R]{}; };
Row basis[R];
bool seen[R];
int dim, width;

void clear_basis(int n) {
    assert(0 < n && n <= R);
    width=n;
    fill(seen,seen+width,false);
    dim=0;
}

void reduce_row(Row& a, bool insert=true) {
    for (int k=0; k<width; ++k) if (int h=a.c[k]) {
        if (!seen[k]) {
            if (!insert) continue;
            int v=inv(h);
            for (int j=k; j<width; ++j) basis[k].c[j]=mod(a.c[j]*v);
            seen[k]=true;
            ++dim;
            return;
        }
        for (int j=k; j<width; ++j)
            a.c[j]=unsigned(a.c[j]+P*P-h*basis[k].c[j])%P;
    }
}

void init() {
    for (int d=0; d<22; ++d) {
        for (int i=0; i<=d; ++i)
        for (int j=0; j<=d-i; ++j)
        for (int k=0; k<=d-i-j; ++k) {
            M u={i,j,k,d-i-j-k};
            addr[code(u)]=mon[d].size();
            mon[d].push_back(u);
        }
    }
    // No carries: all sums used below have total degree at most 21.
    for (int d : {K,D,K+D-2}) for (int a=0; a<22-d; ++a)
        if (mult[a][d].empty()) {
            for (auto v : mon[a]) for (auto u : mon[d])
                mult[a][d].push_back(addr[code(v)+code(u)]);
        }
}

// Add to the degree n row space all monomial multiples of G of degree n.
void add(const vector<int>& G, int d, int n) {
    int i=0;
    for (int j=0; j<int(mon[n-d].size()); ++j) {
        Row u;
        for (int t : G) u.c[mult[n-d][d][i++]]=mod(t);
        reduce_row(u);
    }
}

bool test(const vector<int>& F,const vector<int>& G,int n) {
    clear_basis(mon[n].size());
    add(F,D,n);
    add(G,K,n);
    for (int i=0; i<4; ++i) for (int j=0; j<i; ++j) {
        // The 2 by 2 minors, with the common factor 5 omitted.
        vector<int> A(mon[D+K-2].size());
        for (int t=0; t<int(G.size()); ++t) for (int l : {i,j}) {
            M v=mon[K][t];
            if (!G[t] || !v[l]) continue;
            int c=(l==i?1:-1)*v[l]*G[t];
            v[l]--;
            v[i+j-l]+=D-1;
            A[addr[code(v)]]+=c;
        }
        add(A,D+K-2,n);
    }
    const int a=D+K-4, genus=1+D*K*a/2;
    if (width-dim < genus) return false; // saturated Hilbert function is nondecreasing
    vector<vector<int>> columns;
    for (int i=0; i<4; ++i) {
        M w={};
        w[i]=n-a;
        vector<Row> images;
        for (auto v : mon[a]) {
            Row u;
            u.c[addr[code(w)+code(v)]]=1;
            reduce_row(u,false);
            images.push_back(u);
        }
        for (int k=0; k<width; ++k) if (!seen[k]) {
            vector<int> b;
            for (const auto& v: images) b.push_back(v.c[k]);
            columns.push_back(b);
        }
    }
    clear_basis(mon[a].size());
    for (const auto& v : columns) {
        Row u;
        copy(v.begin(),v.end(),u.c);
        reduce_row(u);
    }
    return dim == genus;
}
} // namespace

int main(int argc,char** argv) {
    init();
    assert(argc == 2);
    int n=atoi(argv[1]);
    assert(n >= D+K-2 && n<22 && mon[n].size()<=R);
    vector<int> F(mon[D].size());
    for (int i=0; i<4; ++i) {
        M z={};
        z[i]=D;
        F[addr[code(z)]]=1;
    }
    int a,k,num=0,yes=0;
    while (cin>>a>>k) {
        assert(k == K);
        vector<int> G(mon[K].size());
        for (int i=0; i<int(G.size()); ++i) if (mon[K][i][0]<D) cin>>G[i];
        assert(cin);
        num++;
        if (!test(F,G,n)) continue;
        ++yes;
        cout<<a<<' '<<K;
        for (int i=0; i<int(G.size()); ++i) if (mon[K][i][0]<D) cout<<' '<<G[i];
        cout<<'\n';
    }
    assert(cin.eof());
    cerr<<"degree "<<n<<": "<<num<<" -> "<<yes<<endl;
}
