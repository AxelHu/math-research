// Enumerate necessary patterns for four cubics on the twelfth roots.
// Standard C++20. Output lines contain the characteristic (0 for universal
// coplanarity), followed by sixteen triple masks in row-major order.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
// Arithmetic in the basis 1,w,w^2,w^3 with w^4=w^2-1.
using Z = int64_t;
struct K {
    Z a = 0, b = 0, c = 0, d = 0;
    bool operator==(const K &) const = default;
    bool zero() const {
        return !(a || b || c || d);
    }
};
K operator-(K v) {
    return {-v.a, -v.b, -v.c, -v.d};
}
K operator+(K x, K y) {
    return {x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d};
}
K operator-(K x, K y) {
    return x + (-y);
}
K operator*(K x, K y) {
    Z h4 = x.b * y.d + x.c * y.c + x.d * y.b;
    Z h5 = x.c * y.d + x.d * y.c;
    Z h6 = x.d * y.d;
    return {x.a * y.a - h4 - h6, x.b * y.a + x.a * y.b - h5,
            x.c * y.a + x.b * y.b + x.a * y.c + h4,
            x.d * y.a + x.c * y.b + x.b * y.c + x.a * y.d + h5};
}
K bar(K x) {
    return {x.a + x.c, x.b, -x.c, -x.d - x.b};
}
Z norm(K x) {
    auto y = x * bar(x);
    assert(y.b == -2 * y.d && !y.c);
    return y.a * y.a - 3 * y.d * y.d;
}
using Poly = array<K, 4>;
constexpr int N = 220, M = N * 84, ALL = 4095;
array<Poly, N> f;
array<int, N> mask;
int code[4096];
int image[48][N];
bool disjoint(int i, int j) {
    return !(mask[i] & mask[j]);
}
void init() {
    K w[12] = {{1}};
    for (int j = 1; j < 12; j++)
        w[j] = w[j - 1] * K{0, 1};
    int i = 0;
    for (int h = 1; h <= ALL; h++)
        if (popcount(unsigned(h)) == 3) {
            code[h] = i;
            mask[i] = h;
            auto &r = f[i];
            r[0] = K{1};
            for (int k = 0; k < 12; k++)
                if ((h >> k) & 1) {
                    for (int j = 3; j >= 0; j--)
                        r[j] = (j ? r[j - 1] : K{}) - w[k] * r[j];
                }
            i++;
        }
    assert(i == N);
    int g = 0;
    for (int s : {1, 5, 7, 11})
        for (int c = 0; c < 12; c++) {
            for (int i = 0; i < N; i++) {
                int h = 0;
                for (int a = 0; a < 12; a++)
                    if ((mask[i] >> a) & 1)
                        h |= 1 << ((s * a + c) % 12);
                image[g][i] = code[h];
            }
            g++;
        }
}
// Two triples in a column encode two monic cubics. Their exterior
// product is used for all 4-by-4 coplanarity tests involving this column.
struct Cell {
    int a, b;
    array<K, 6> wedge;
};
Cell cells[M];
int idx[N][N];
vector<int> source;

void setup() {
    int t = 0;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (disjoint(i, j)) {
                auto &c = cells[t];
                c.a = i;
                c.b = j;
                int h = 0;
                for (int r = 0; r < 4; r++)
                    for (int s = r + 1; s < 4; s++)
                        c.wedge[h++] = f[i][r] * f[j][s] - f[i][s] * f[j][r];
                idx[i][j] = t++;
            }
    assert(t == M);
    vector<bool> seen(M);
    for (int t = 0; t < M; t++) {
        if (seen[t])
            continue;
        source.push_back(t);
        for (int g = 0; g < 48; g++) {
            int h = idx[image[g][cells[t].a]][image[g][cells[t].b]];
            seen[h] = true;
        }
    }
}
K det(const Cell &x, const Cell &y) {
    auto &a = x.wedge;
    auto &b = y.wedge;
    return a[0] * b[5] - a[1] * b[4] + a[2] * b[3] + a[3] * b[2] - a[4] * b[1] + a[5] * b[0];
}
using Quad = array<int, 4>;
using Pattern = array<Quad, 4>;
vector<Quad> leaders;
// Canonical unordered partition in the first row, modulo D_12.
void makeleaders() {
    for (int a = 0; a < N; a++)
        for (int b = a + 1; b < N; b++)
            if (disjoint(a, b))
                for (int c = b + 1; c < N; c++)
                    if (disjoint(a, c) && disjoint(b, c)) {
                        int d = code[ALL ^ mask[a] ^ mask[b] ^ mask[c]];
                        if (d < c)
                            continue;
                        Quad A = {a, b, c, d};
                        bool good = true;
                        for (int i = 0; i < 24; i++) {
                            int g = i < 12 ? i : i + 24;
                            Quad t;
                            for (int j = 0; j < 4; j++)
                                t[j] = image[g][A[j]];
                            sort(t.begin(), t.end());
                            if (t < A) {
                                good = false;
                                break;
                            }
                        }
                        if (good)
                            leaders.push_back(A);
                    }
}
int prime, h;
bool okay(const K &z) {
    if (prime == 0)
        return z.zero();
    return (z.a - z.c - h * z.d) % prime == 0 && (z.b + h * z.c + 2 * z.d) % prime == 0;
}
vector<int> partners[N];
using Flag = array<array<bool, N>, N>;
Flag allow[4][4];
bool pairwise(const Quad &A, const Quad &B) {
    for (int j = 0; j < 4; j++)
        for (int k = 0; k < j; k++) {
            if (!okay(det(cells[idx[A[j]][B[j]]], cells[idx[A[k]][B[k]]])))
                return false;
        }
    return true;
}
bool orthogonal(const Quad &A, const Quad &B) {
    for (int j = 0; j < 4; j++)
        if (!disjoint(A[j], B[j]))
            return false;
    return true;
}
// Permit a transposition of the array, dihedral changes of exponents,
// and independent relabeling of rows and columns. For a proposed first
// row its entries are distinct, so sorting them fixes the column order.
Pattern canonical(const Pattern &P) {
    Pattern best = P;
    for (int sw = 0; sw <= 1; sw++)
        for (int s = 0; s < 24; s++) {
            int g = s < 12 ? s : s + 24;
            Pattern T;
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++)
                    T[i][j] = image[g][sw ? P[j][i] : P[i][j]];
            for (int a = 0; a < 4; a++) {
                Quad order = {0, 1, 2, 3};
                sort(order.begin(), order.end(),
                     [&](int x, int y) { return T[a][x] < T[a][y]; });
                Pattern U;
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++)
                        U[i][j] = T[i][order[j]];
                sort(U.begin(), U.end());
                best = min(best, U);
            }
        }
    return best;
}
long counts[8] = {};
set<Pattern> classes;
void evaluate(const Quad &A) {
    counts[0]++;
    vector<Quad> frames;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < i; j++)
            for (int b : partners[A[i]])
                for (int a : partners[A[j]])
                    allow[i][j][b][a] =
                        disjoint(a, b) && okay(det(cells[idx[A[i]][b]], cells[idx[A[j]][a]]));
    // A compatible second row is also a partition. The last entry is forced.
    for (int a : partners[A[0]])
        for (int b : partners[A[1]])
            if (allow[1][0][b][a])
                for (int c : partners[A[2]])
                    if (allow[2][0][c][a] && allow[2][1][c][b]) {
                        int d = code[ALL ^ mask[a] ^ mask[b] ^ mask[c]];
                        if (disjoint(A[3], d) && allow[3][0][d][a] && allow[3][1][d][b] &&
                            allow[3][2][d][c]) {
                            frames.push_back({a, b, c, d});
                            counts[1]++;
                        }
                    }
    // Choose two distinct further rows. The last row is forced columnwise.
    sort(frames.begin(), frames.end());
    for (int i = 0; i < int(frames.size()); i++) {
        auto &B = frames[i];
        for (int j = i + 1; j < int(frames.size()); j++) {
            auto &C = frames[j];
            if (!orthogonal(B, C))
                continue;
            Quad D;
            for (int k = 0; k < 4; k++)
                D[k] = code[ALL ^ mask[A[k]] ^ mask[B[k]] ^ mask[C[k]]];
            if (D < C || !binary_search(frames.begin() + j + 1, frames.end(), D))
                continue;
            counts[2]++;
            if (!pairwise(B, C) || !pairwise(B, D) || !pairwise(C, D))
                continue;
            counts[3]++;
            classes.insert(canonical(Pattern{A, B, C, D}));
        }
    }
}
// Find every possible characteristic-specific coplanarity. First reduce the
// first cell by the affine permutations of the twelve exponents. Norms are
// preserved because the operation is a unitary substitution and a conjugation.
vector<int> needed_primes() {
    set<Z> norms;
    for (int i : source)
        for (const auto &c : cells) {
            if (!disjoint(c.a, cells[i].a) || !disjoint(c.b, cells[i].b))
                continue;
            Z z = norm(det(cells[i], c));
            assert(z >= 0);
            if (z)
                norms.insert(z);
        }
    Z high = *norms.rbegin();
    assert(high == 16777216 && norms.size() == 600);
    cerr << "Nonzero norms: " << norms.size() << ", maximum " << high << "\n";
    vector<int> result{0};
    // The theorem assumes d odd and d>1, hence p=12d-1 is 11 mod 24
    // and exceeds 11. A zero modulo p entails p^2 dividing the norm.
    for (int p = 35; Z(p) * p <= high; p += 24) {
        bool prime = true;
        for (int q = 2; q * q <= p; q++)
            if (p % q == 0) {
                prime = false;
                break;
            }
        if (!prime)
            continue;
        for (Z z : norms)
            if (z % (p * p) == 0) {
                result.push_back(p);
                break;
            }
    }
    assert(result.size() == 20);
    return result;
}

int main() {
    init();
    setup();
    makeleaders();
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (disjoint(i, j))
                partners[i].push_back(j);
    for (int q : needed_primes()) {
        prime = q;
        h = 0;
        if (prime)
            while ((h * h - 3) % prime && h < prime)
                h++;
        assert(!prime || h < prime);
        classes.clear();
        fill(counts, counts + 8, 0);
        for (const auto &A : leaders)
            evaluate(A);
        cerr << "p=" << prime << " partitions=" << counts[0] << " second rows=" << counts[1]
             << " layouts=" << counts[3] << " classes=" << classes.size() << "\n";
        for (auto &p : classes) {
            cout << prime;
            for (auto &t : p)
                for (int v : t)
                    cout << " " << mask[v];
            cout << "\n";
        }
    }
}
