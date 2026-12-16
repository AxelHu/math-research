// Exact ellipsoid enumeration for degrees 8 through 11. See lattice.py.
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using Wide = __int128_t;
constexpr int n = 25;
int U[n][n], R[50][n], perm[64][50], m0[n];
int v[n], x[50], residue[n], degree, count0;
Wide den, weight[n];
vector<int> stop[n];

int mod6(int a) { return (a % 6 + 6) % 6; }

Wide readWide() {
    string t;
    cin >> t;
    Wide r = 0;
    for (char c : t) {
        assert('0' <= c && c <= '9');
        r = r * 10 + (c - '0');
    }
    assert(r > 0);
    return r;
}

void search(int i, Wide left) {
    if (i < 0) {
        for (auto &p : perm)
            for (int j = 0; j < 50; ++j) {
                if (x[j] > x[p[j]]) return;
                if (x[j] < x[p[j]]) break;
            }
        assert(left % (72 * den) == 0);
        cout << degree << ' ' << (int)(left / (72 * den));
        for (int t : x) {
            assert(t % 6 == 0);
            cout << ' ' << t / 6;
        }
        cout << '\n';
        ++count0;
        return;
    }
    int a = U[i][i], b = 0;
    for (int j = i+1; j < n; ++j) b += U[i][j]*v[j];
    // The estimate is not trusted, even for a one-sided inequality.
    long long q = (long long)(left / weight[i]);
    int h = int(sqrt(double(q)));
    assert(1LL*h*h <= q && q < 1LL*(h+1)*(h+1));
    int first = (-h-b)/a; // truncation toward zero
    if (first*a + b < -h) ++first;
    assert((first-1)*a+b < -h && first*a+b >= -h);
    for (int y = first+mod6(residue[i]-first); a*y+b <= h; y += 6) {
        v[i] = y;
        bool ok = true;
        for (int j : stop[i]) {
            int t = degree;
            for (int k = i; k < n; ++k) t += R[j][k]*v[k];
            if (t < 0 || t >= 6*degree) {
                ok = false;
                break;
            }
            x[j] = t;
        }
        if (ok) {
            int t = a*y+b;
            search(i-1, left-weight[i]*t*t);
        }
    }
}

int main() {
    den = readWide();
    for (auto &w : weight) w = readWide();
    for (auto &row : U) for (int &t : row) cin >> t;
    for (auto &row : R) for (int &t : row) cin >> t;
    for (int &t : m0) cin >> t;
    for (auto &p : perm) for (int &t : p) cin >> t;
    assert(cin);
    for (int j = 0; j < 50; ++j) {
        int k = 0;
        while (k < n && !R[j][k]) ++k;
        assert(k < n);
        stop[k].push_back(j);
    }
    for (degree = 8; degree <= 11; ++degree) {
        count0 = 0;
        for (int i = 0; i < n; ++i) residue[i] = mod6(-degree*m0[i]);
        search(n-1, den*(6*degree*degree+72*(degree+1)));
        cout.flush();
        cerr << "Degree " << degree << ": " << count0 << '\n';
    }
}
