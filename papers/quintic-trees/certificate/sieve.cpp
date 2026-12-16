// Frobenius sieve for Rational trees on a Fermat quintic, section 4.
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

constexpr int P = 11;
int md(int x) { return (x % P + P) % P; }
int inv(int x) {
    assert(md(x));
    int t = 1;
    while (md(x * t) != 1) ++t;
    return t;
}

// Exponents in G^10 are <= 40. For each total degree we need only
// store the first three coordinates, in a code additive without carries.
int id(int a, int b, int c) { return (a * 41 + b) * 41 + c; }

int K, d;  // degree of G and size of the full Koszul matrix
vector<M> V, Q;
vector<int> mon[41];
vector<pair<int, int>> prod[56][56];
int a[56][56], f[57][57];
int A[41 * 41 * 41], B[41 * 41 * 41];

void precomp() {
    V.clear();
    Q.clear();
    for (auto& row : prod) for (auto& col : row) col.clear();
    for (auto& t : mon) t.clear();
    for (int i = 1; i <= K+2; i++)
        for (int j = 1; j <= K+3-i; j++)
            for (int k = 1; k <= K+4-i-j; k++)
                V.push_back({i, j, k, K+5-i-j-k});
    d = int(V.size());
    assert(d <= 56);
    if (K == 2) {
        for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) {
            M t{};
            t[i]++;
            t[j]++;
            Q.push_back(t);
        }
    } else {
        for (int i = 0; i <= K; i++)
            for (int j = 0; j <= K-i; j++)
                for (int k = 0; k <= K-i-j; k++)
                    Q.push_back({i,j,k,K-i-j-k});
    }
    for (int n = 0; n <= 10*K; n++)
        for (int i = 0; i <= n; i++)
            for (int j = 0; j <= n-i; j++)
                for (int k = 0; k <= n-i-j; k++)
                    mon[n].push_back(id(i,j,k));

    // Convolution weights for [X^(11I-J)] F^10 G^10.
    int fac[11] = {1};
    for (int i = 1; i <= 10; i++) fac[i] = md(i*fac[i-1]);
    vector<M> D;
    for (int i = 0; i <= 10; i++)
        for (int j = 0; j <= 10-i; j++)
            for (int k = 0; k <= 10-i-j; k++)
                D.push_back({i,j,k,10-i-j-k});
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        for (const auto& e : D) {
            M r;
            int coeff = fac[10];
            bool ok = true;
            for (int l = 0; l < 4; l++) {
                r[l] = P*V[i][l]-V[j][l]-e[l]*5;
                if (r[l] < 0) ok = false;
                coeff = md(coeff*inv(fac[e[l]]));
            }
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

// Coefficients of G^10; after ten swaps these are in array A.
void hw(const vector<int>& q) {
    assert(q.size() == Q.size());
    vector<pair<int,int>> L;
    for (int i = 0; i < int(Q.size()); i++)
        if (q[i]) L.push_back({id(Q[i][0],Q[i][1],Q[i][2]),q[i]});
    int *x = A, *y = B;
    x[0] = 1;
    for (int k = 0; k < 10; k++) {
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

vector<vector<int>> factors;
bool test(const vector<int>& q) {
    hw(q);
    int degree = d;
    // Targets of dimensions four and (only for quartics) one.
    for (int j = 0; j < 4; j++) removeEigenvalue(degree,2);
    if (K == 4) removeEigenvalue(degree,A[id(10,10,10)]);
    assert(degree == (K == 4 ? 51 : K == 3 ? 31 : 16));

    int H[57];
    copy(f[d],f[d]+degree+1,H);
    assert(H[degree] == 1);
    for (const auto& v : factors) {
        int m = int(v.size())-1;
        while (degree >= m) {
            int temp[57], quotient[57];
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
    cout << K;
    for (int h : q) cout << ' ' << h;
    cout << '\n';
    return true;
}

// The first k diagonal entries are nonzero, of which s are -1.
// Work projectively on the off-diagonal entries only if k=0.
void quadrics() {
    K = 2;
    precomp();
    int pairID[4][4], z = 0;
    for (int i = 0; i < 4; i++)
        for (int j = i+1; j < 4; j++)
            pairID[i][j] = pairID[j][i] = z++;
    int num = 0, ok = 0;
    for (int k = 0; k <= 4; k++) for (int s = 0; s <= k/2; s++) {
        vector<char> seen(1771561);  // 11^6
        M diag, p = {0,1,2,3};
        for (int i = 0; i < 4; i++) diag[i] = i < k ? (i < s ? 10 : 1) : 0;
        struct act { int idx[6], mul[6]; };
        vector<act> acts;
        do {
            for (int sign = 1; sign <= 10; sign += 9) {
                bool keep = true;
                for (int i = 0; i < 4; i++)
                    if (diag[i] != md(sign*diag[p[i]])) keep = false;
                if (!keep) continue;
                for (int j = 0; j < 625; j++) {
                    int u = j;
                    M lambda{};
                    for (int i = 3; i >= 0; i--) {
                        lambda[i] = array<int,5>{1,3,4,5,9}[u%5];
                        u /= 5;
                    }
                    bool good = true;
                    for (int i = 0; i < max(k,1); i++) if (lambda[i] != 1) good = false;
                    if (!good) continue;
                    act a;
                    for (int i = 0; i < 4; i++) for (int l = i+1; l < 4; l++) {
                        int t = pairID[i][l];
                        a.idx[t] = pairID[p[i]][p[l]];
                        a.mul[t] = md(sign*lambda[i]*lambda[l]);
                    }
                    acts.push_back(a);
                }
            }
        } while (next_permutation(p.begin(),p.end()));
        int ct = 0, g = 0;
        for (int n = (k == 0); n < 1771561; n++) {
            if (seen[n]) continue;
            int b[6], v = n;
            for (int j = 5; j >= 0; j--) { b[j] = v%11; v /= 11; }
            if (k == 0) {
                int i = 0;
                while (b[i] == 0) i++;
                if (b[i] != 1) continue;
            }
            for (const act& a : acts) {
                int y = 0, l = k == 0 ? 0 : 1;
                for (int j = 0; j < 6; j++) {
                    int t = md(b[a.idx[j]]*a.mul[j]);
                    if (!l && t) l = inv(t);
                    y = 11*y+md(t*l);
                }
                seen[y] = 1;
            }
            vector<int> q;
            for (int i = 0; i < 4; i++)
                for (int j = i; j < 4; j++)
                    q.push_back(i == j ? diag[i] : b[pairID[i][j]]);
            ct++;
            if (test(q)) g++;
        }
        num += ct;
        ok += g;
        cerr << "quadrics " << k << ' ' << s << ' ' << ct << ' ' << g << endl;
    }
    assert(num == 889811 && ok == 34);
}

void systems() {
    for (K = 3; K <= 4; K++) {
        precomp();
        int r;
        cin >> r;
        assert(r == (K == 3 ? 4 : 2));
        vector<vector<int>> basis(r,vector<int>(Q.size()));
        for (auto& p : basis) for (auto& x : p) cin >> x;
        assert(cin);
        int N = 1;
        for (int i = 0; i < r; i++) N *= P;
        int n = 0, g = 0;
        for (int k = 1; k < N; k++) {
            vector<int> q(Q.size(),0);
            int t = k, s = 0;
            for (auto& p : basis) {
                int c = t%P;
                t /= P;
                if (!s && c) s = c;
                for (int j = 0; j < int(q.size()); j++) q[j] = md(q[j]+c*p[j]);
            }
            if (s != 1) continue;
            n++;
            if (test(q)) g++;
        }
        cerr << "system " << K << ' ' << n << ' ' << g << endl;
        assert(n == (N-1)/(P-1) && g == (K == 3 ? 5 : 1));
    }
}

int main() {
    int n;
    cin >> n;
    assert(cin && n > 0);
    for (int i = 0; i < n; i++) {
        int m;
        cin >> m;
        assert(m > 0 && m <= 51);
        vector<int> v(m+1);
        for (int& x : v) cin >> x;
        assert(cin && v.back() == 1);
        factors.push_back(v);
    }
    quadrics();
    systems();
}
