// Koszul matrices, cyclotomic test and linear systems. See README.
// Include once with D (surface degree), P (prime) and SGN defined.
#pragma once
#include <cstdlib>
#include <numeric>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error This computation requires assertions enabled.
#endif

using namespace std;
using M = array<int, 4>;

int md(int x) { return (x % P + P) % P; }
int inv(int x) {
    assert(md(x));
    int t = 1;
    while (md(x * t) != 1) ++t;
    return t;
}

// Exponents in G^(P-1) are <= 112. For each total degree we need only
// store the first three coordinates, in a code additive without carries.
int id(int a, int b, int c) { return (a * 113 + b) * 113 + c; }

int K, d;  // degree of G and size of the full Koszul matrix
vector<M> V, Q;
vector<int> mon[113];
vector<pair<int, int>> prod[364][364];
int a[364][364], f[365][365];
int A[113 * 113 * 113], B[113 * 113 * 113];

void precomp() {
    V.clear();
    Q.clear();
    for (auto& row : prod) for (auto& col : row) col.clear();
    for (auto& t : mon) t.clear();
    for (int i = 1; i <= K+D-3; i++)
        for (int j = 1; j <= K+D-2-i; j++)
            for (int k = 1; k <= K+D-1-i-j; k++)
                V.push_back({i, j, k, K+D-i-j-k});
    d = int(V.size());
    assert(d <= 364);
    for (int i = 0; i <= min(D-1,K); i++)
        for (int j = 0; j <= K-i; j++)
            for (int k = 0; k <= K-i-j; k++)
                Q.push_back({i,j,k,K-i-j-k});
    for (int n = 0; n <= (P-1)*K; n++)
        for (int i = 0; i <= n; i++)
            for (int j = 0; j <= n-i; j++)
                for (int k = 0; k <= n-i-j; k++)
                    mon[n].push_back(id(i,j,k));

    // Convolution weights for [X^(P I-J)] (FG)^(P-1).
    int fac[P] = {1};
    for (int i = 1; i <= P-1; i++) fac[i] = md(i*fac[i-1]);
    vector<M> L;
    for (int i = 0; i <= P-1; i++)
        for (int j = 0; j <= P-1-i; j++)
            for (int k = 0; k <= P-1-i-j; k++)
                L.push_back({i,j,k,P-1-i-j-k});
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        for (const auto& e : L) {
            M r;
            int coeff = fac[P-1];
            bool ok = true;
            for (int l = 0; l < 4; l++) {
                r[l] = P*V[i][l]-V[j][l]-e[l]*D;
                if (r[l] < 0) ok = false;
                coeff = md(coeff*inv(fac[e[l]]));
            }
            if (SGN<0 && (e[2]+e[3])%2) coeff=md(-coeff);
            if (ok) prod[i][j].push_back({id(r[0],r[1],r[2]),coeff});
        }
    }
}

// Hessenberg reduction followed by the last-column recurrence for
// leading principal characteristic polynomials. Coefficients ascending.
void charpoly() {
    for (int j = 0; j < d-1; j++) {
        int r = j+1;
        while (r < d && !a[r][j]) ++r;
        if (r == d) continue;
        if (r != j+1) {
            swap(a[r],a[j+1]);
            for (int l = 0; l < d; l++) swap(a[l][r],a[l][j+1]);
        }
        int h = inv(a[j+1][j]);
        for (int i = j+2; i < d; i++) if (a[i][j]) {
            int c = md(a[i][j]*h);
            for (int l = j; l < d; l++) a[i][l] = md(a[i][l]-c*a[j+1][l]);
            for (int l = 0; l < d; l++) a[l][j+1] = md(a[l][j+1]+c*a[l][i]);
        }
    }
    f[0][0] = 1;
    for (int i = 0; i < d; i++) {
        for (int j = 0; j <= i+1; j++) f[i+1][j] = j ? f[i][j-1] : 0;
        int g = 1;
        for (int h = i; h >= 0; h--) {
            int c = md(g*a[h][i]);
            for (int j = 0; j <= h; j++) f[i+1][j] -= c*f[h][j];
            if (h > 0) g = md(g*a[h][h-1]);
        }
        for (int j = 0; j <= i+1; j++) f[i+1][j] = md(f[i+1][j]);
    }
}

// After P-1 (even) swaps, coefficients of G^(P-1) are in array A.
void hw(const vector<int>& q) {
    assert(q.size() == Q.size());
    vector<pair<int,int>> L;
    for (int i = 0; i < int(Q.size()); i++)
        if (q[i]) L.push_back({id(Q[i][0],Q[i][1],Q[i][2]),q[i]});
    int *x = A, *y = B;
    x[0] = 1;
    for (int k = 0; k < P-1; k++) {
        for (int j : mon[K*k+K]) y[j] = 0;
        for (int j : mon[K*k]) if (x[j])
            for (auto [h,c] : L) y[j+h] += c*x[j];
        for (int j : mon[K*k+K]) y[j] = md(y[j]);
        swap(x,y);
    }
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        int s = 0;
        for (auto [h,c] : prod[i][j]) s += x[h]*c;
        a[i][j] = md(s);
    }
    charpoly();
}

int cls;
vector<vector<int>> factors;
// Compute the second target in the leading rg-by-rg corner.
// The recurrence overwrites only rows 0 through rg of f, not row d.
int target() {
    vector<M> T;
    for (int i = 1; i <= K-3; ++i)
        for (int j = 1; j <= K-2-i; ++j)
            for (int k = 1; k <= K-1-i-j; ++k)
                T.push_back({i,j,k,K-i-j-k});
    int rg = int(T.size());
    if (!rg) return 0;
    assert(rg < d);
    for (int i = 0; i < rg; ++i) for (int j = 0; j < rg; ++j) {
        M r;
        bool ok = true;
        for (int l = 0; l < 4; ++l) {
            r[l] = P*T[i][l]-T[j][l];
            if (r[l] < 0) ok = false;
        }
        a[i][j] = ok ? A[id(r[0],r[1],r[2])] : 0;
    }
    swap(d,rg);
    charpoly();
    swap(d,rg);
    return rg;
}


vector<int> fchar;
// Characteristic polynomial of the target contributed by F.
void Fmatrix(){
 vector<M> T;
 for(int i=1;i<=D-3;++i)for(int j=1;j<=D-2-i;++j)for(int k=1;k<=D-1-i-j;++k)T.push_back({i,j,k,D-i-j-k});
 int n=T.size();
 int fac[P]={1};for(int i=1;i<P;++i)fac[i]=md(i*fac[i-1]);
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){
    int c=fac[P-1];
    for(int l=0;l<4;++l){
        int r=P*T[i][l]-T[j][l];if(r<0||r%D){c=0;break;}
        c=md(c*inv(fac[r/D]));if(l>=2&&(r/D)%2)c=md(SGN*c);
    }
    a[i][j]=c;
 }
 swap(n,d);charpoly();swap(n,d);
 fchar=vector<int>(f[n],f[n]+n+1);
}
// Exact monic division, checking the entire remainder.
void dividepoly(int&degree,int n,int* pol){
 if(!n)return;
 assert(pol[n]==1);
 for (int j=degree;j>=n;--j) {
    int v=f[d][j];
    for(int t=0;t<n;t++)f[d][j-n+t]=md(f[d][j-n+t]-v*pol[t]);
 }
 for(int j=0;j<n;++j)assert(!f[d][j]);
 degree-=n;
 for(int j=0;j<=degree;++j)f[d][j]=f[d][j+n];
}
bool test(const vector<int>& q) {
    if(fchar.empty())Fmatrix();
    hw(q);
    int degree=d;
    dividepoly(degree,fchar.size()-1,fchar.data());
    int rg=target();
    dividepoly(degree,rg,f[rg]);
    assert(degree==1+D*K*(K+D-4)/2);
    int H[365];
    copy(f[d],f[d]+degree+1,H);
    assert(H[degree] == 1);
    for (const auto& v : factors) {
        int m = int(v.size())-1;
        while (degree >= m) {
            int temp[365], quotient[365];
            copy(H,H+degree+1,temp);
            for (int j = degree; j >= m; j--) {
                int h = quotient[j-m] = temp[j];
                for (int z = 0; z < m; z++) temp[j-m+z] = md(temp[j-m+z]-v[z]*h);
            }
            if (any_of(temp,temp+m,[](int t){return t != 0;})) break;
            degree -= m;
            copy(quotient,quotient+degree+1,H);
        }
    }
    if (degree) return false;
    cout << cls << ' ' << K;
    for (int h : q) cout << ' ' << h;
    cout << '\n';
    return true;
}

struct Act {int idx[10], mu[10];};
vector<Act> group;

bool minOrbit(const vector<int>& q) {
    assert(q.size() == 10);
    int x = 0;
    while (x < 10 && !q[x]) ++x;
    assert(x < 10);
    int c = inv(q[x]);
    for (const auto& t : group) {
        int b = 0;
        for (int i = 0; i < 10; ++i) {
            int u = md(q[t.idx[i]]*t.mu[i]);
            if (!b && u) b = inv(u);
            int v = md(q[i]*c)-md(u*b);
            if (v > 0) return false;
            if (v < 0) break;
        }
    }
    return true;
}

void systems(int sg,int nt) {
    int ns, old = 0;
    int tries[10] = {}, pass[10] = {};
    cin >> ns;
    assert(cin && ns > 0);
    for (int row = 0; row < ns; ++row) {
        int r, n, s;
        cin >> cls >> K >> r >> n >> s;
        assert(cin && 2 <= K && K <= 9 && K*(P-1)<=112 && r > 0 && r <= 13);
        if (K != old) {
            precomp();
            old = K;
        }
        assert(n == int(Q.size()));
        group.resize(s);
        for (auto& t : group) {
            for (int& i : t.idx) cin >> i;
            for (int& i : t.mu) cin >> i;
        }
        vector<vector<int>> basis(r,vector<int>(n));
        for (auto &v : basis) for (int& z : v) cin >> z;
        assert(cin);
        long long N=1;
        for (int i = 0; i < r; ++i) N *= P;
        vector<int> v(n);
        for (long long u = 1; u < N; ++u) {
            long long h=u;
            while (h%P == 0) h /= P;
            if (h%P != 1) continue;
            fill(v.begin(),v.end(),0);
            h = u;
            for (auto &b : basis) {
                int z = h%P;
                h /= P;
                if (z) for (int i = 0; i < n; ++i) v[i] = md(v[i]+z*b[i]);
            }
            if (!group.empty() && !minOrbit(v)) continue;
            if(tries[K]++%nt!=sg)continue;

            if (test(v)) ++pass[K];
        }
    }
    for (int k = 2; k <= 9; ++k)
        cerr << "k = " << k << ": tested " << tries[k] << ", retained " << pass[k] << '\n';
}

void factors_in() {
    int n;
    cin >> n;
    assert(cin && n > 0);
    for (int i = 0; i < n; i++) {
        int m;
        cin >> m;
        assert(m > 0 && m <= 364);
        vector<int> v(m+1);
        for (int& x : v) cin >> x;
        assert(cin && v.back() == 1);
        factors.push_back(v);
    }
}
