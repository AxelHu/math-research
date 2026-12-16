// Frobenius sieve for Rational trees on a Fermat sextic.
// Standard input: the output of prepare.py.  Build with assertions enabled.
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

constexpr int P = 13;
int md(int x) { return (x % P + P) % P; }
int inv(int x) {
    assert(md(x));
    int t = 1;
    while (md(x * t) != 1) ++t;
    return t;
}

// Exponents in G^12 are <= 72. For each total degree we need only
// store the first three coordinates, in a code additive without carries.
int id(int a, int b, int c) { return (a * 73 + b) * 73 + c; }

int K, d;  // degree of G and size of the full Koszul matrix
vector<M> V, Q;
vector<int> mon[73];
vector<pair<int, int>> prod[165][165];
int a[165][165], f[166][166];
int A[73 * 73 * 73], B[73 * 73 * 73];

void precomp() {
    V.clear();
    Q.clear();
    for (auto& row : prod) for (auto& col : row) col.clear();
    for (auto& t : mon) t.clear();
    for (int i = 1; i <= K+3; i++)
        for (int j = 1; j <= K+4-i; j++)
            for (int k = 1; k <= K+5-i-j; k++)
                V.push_back({i, j, k, K+6-i-j-k});
    d = int(V.size());
    assert(d <= 165);
    for (int i = 0; i <= min(5,K); i++)
        for (int j = 0; j <= K-i; j++)
            for (int k = 0; k <= K-i-j; k++)
                Q.push_back({i,j,k,K-i-j-k});
    for (int n = 0; n <= 12*K; n++)
        for (int i = 0; i <= n; i++)
            for (int j = 0; j <= n-i; j++)
                for (int k = 0; k <= n-i-j; k++)
                    mon[n].push_back(id(i,j,k));

    // Convolution weights for [X^(13I-J)] F^12 G^12.
    int fac[13] = {1};
    for (int i = 1; i <= 12; i++) fac[i] = md(i*fac[i-1]);
    vector<M> D;
    for (int i = 0; i <= 12; i++)
        for (int j = 0; j <= 12-i; j++)
            for (int k = 0; k <= 12-i-j; k++)
                D.push_back({i,j,k,12-i-j-k});
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        for (const auto& e : D) {
            M r;
            int coeff = fac[12];
            bool ok = true;
            for (int l = 0; l < 4; l++) {
                r[l] = P*V[i][l]-V[j][l]-e[l]*6;
                if (r[l] < 0) ok = false;
                coeff = md(coeff*inv(fac[e[l]]));
            }
            if ((e[2]+e[3])%2) coeff=md(-coeff);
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

void removeEigenvalue(int& degree, int h) {
    assert(f[d][degree] == 1);
    for (int j = degree-1; j >= 0; j--) f[d][j] = md(f[d][j]+h*f[d][j+1]);
    assert(f[d][0] == 0);
    for (int j = 0; j < degree; j++) f[d][j] = f[d][j+1];
    --degree;
}

// Coefficients of G^12; after twelve swaps these are in array A.
void hw(const vector<int>& q) {
    assert(q.size() == Q.size());
    vector<pair<int,int>> L;
    for (int i = 0; i < int(Q.size()); i++)
        if (q[i]) L.push_back({id(Q[i][0],Q[i][1],Q[i][2]),q[i]});
    int *x = A, *y = B;
    x[0] = 1;
    for (int k = 0; k < 12; k++) {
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

bool test(const vector<int>& q) {
    hw(q);
    int degree = d;
    // First target: 4 entries (6,2,2,2), 6 entries (4,4,2,2).
    auto fact = [](int z) {
        int x = 1;
        while (z > 1) x = md(x*z--);
        return x;
    };
    int h1 = md(fact(12)*inv(fact(6)*8));
    int h2 = md(fact(12)*inv(fact(4)*fact(4)*4));
    for (int j = 0; j < 10; ++j) removeEigenvalue(degree,j < 4 ? h1 : h2);
    int rg = target();
    if (rg) {
        assert(f[rg][rg] == 1);
        for (int j = degree; j >= rg; --j) {
            int v = f[d][j];
            for (int t = 0; t < rg; ++t) f[d][j-rg+t] = md(f[d][j-rg+t]-v*f[rg][t]);
        }
        for (int j = 0; j < rg; ++j) assert(f[d][j] == 0);
        degree -= rg;
        for (int j = 0; j <= degree; ++j) f[d][j] = f[d][j+rg];
    }
    assert(degree == 1+3*K*(K+2));
    int H[166];
    copy(f[d],f[d]+degree+1,H);
    assert(H[degree] == 1);
    for (const auto& v : factors) {
        int m = int(v.size())-1;
        while (degree >= m) {
            int temp[166], quotient[166];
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

void systems() {
    int ns, old = 0;
    int tries[7] = {}, pass[7] = {};
    cin >> ns;
    assert(cin && ns > 0);
    for (int row = 0; row < ns; ++row) {
        int r, n, s;
        cin >> cls >> K >> r >> n >> s;
        assert(cin && 2 <= K && K <= 6 && r > 0 && r <= 7);
        if (K != old) {
            precomp();
            old = K;
        }
        assert(n == int(Q.size()) && (!s || (s == 48 && K == 2)));
        group.resize(s);
        for (auto& t : group) {
            for (int& i : t.idx) cin >> i;
            for (int& i : t.mu) cin >> i;
        }
        vector<vector<int>> basis(r,vector<int>(n));
        for (auto &v : basis) for (int& z : v) cin >> z;
        assert(cin);
        int N = 1;
        for (int i = 0; i < r; ++i) N *= P;
        vector<int> v(n);
        for (int u = 1; u < N; ++u) {
            int h = u;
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
            ++tries[K];
            if (test(v)) ++pass[K];
        }
    }
    for (int k = 2; k <= 6; ++k)
        cerr << "k = " << k << ": tested " << tries[k] << ", retained " << pass[k] << '\n';
}

int main() {
    int n;
    cin >> n;
    assert(cin && n > 0);
    for (int i = 0; i < n; i++) {
        int m;
        cin >> m;
        assert(m > 0 && m <= 145);
        vector<int> v(m+1);
        for (int& x : v) cin >> x;
        assert(cin && v.back() == 1);
        factors.push_back(v);
    }
    systems();
}
