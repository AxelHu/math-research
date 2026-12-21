// Enumerate every saturated, disjoint pair of quintic tables over F_19,
// up to the normalizations in the paper. Each line gives the eight rows
// of a matching, with coefficients in ascending order.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
constexpr int p = 19, e = 5, n = 20;
constexpr int powers[7] = {
    1, p, p * p, p * p * p, p * p * p * p, p * p * p * p * p, p * p * p * p * p * p};
using Poly = array<int, e + 1>;
using Values = array<int, n>;
int inv[p];

int mod(int x) {
    return (x % p + p) % p;
}
int eval(const Poly &f, int t) {
    if (t == p)
        return f[e];
    int y = f[e];
    for (int i = e - 1; i >= 0; i--)
        y = (y * t + f[i]) % p;
    return y;
}
Values values(const Poly &f) {
    Values r;
    for (int t = 0; t < n; t++)
        r[t] = eval(f, t);
    return r;
}
bool rootless(const Poly &f) {
    for (int t = 0; t < n; t++)
        if (eval(f, t) == 0)
            return false;
    return true;
}
Poly decode(int u) {
    Poly c;
    for (int &a : c) {
        a = u % p;
        u /= p;
    }
    return c;
}
int encode(const Poly &a) {
    int u = 0;
    for (int i = e; i >= 0; i--)
        u = u * p + a[i];
    return u;
}
int normalize(const Poly &a) {
    assert(a[e] != 0);
    int u = 0;
    for (int i = e - 1; i >= 0; i--)
        u = u * p + a[i] * inv[a[e]] % p;
    return u;
}
void show(Poly a) {
    for (int v : a)
        cout << v << ",";
}
Poly sub(const Poly &a, const Poly &b) {
    Poly c;
    for (int i = 0; i <= e; i++)
        c[i] = (a[i] + p - b[i]) % p;
    return c;
}
using U = uint32_t;
constexpr U ALL = (1u << n) - 1;
struct Row {
    U left, right;
    Poly c;
    Values vals;
};
struct Change {
    array<Poly, 6> basis;
};
vector<Change> subgroup;
void projectivities() {
    for (int a = 1; a < p; a++)
        for (int b = 1; b < p; b++)
            if (a * b % p == 1)
                inv[a] = b;
    for (int a = 0; a < p; a++)
        for (int b = 0; b < p; b++)
            for (int c = 0; c < p; c++)
                for (int d = 0; d < p; d++) {
                    if (mod(a * d - b * c) == 0)
                        continue;
                    if (a ? a != 1 : b != 1)
                        continue;
                    Change g;
                    for (int j = 0; j <= e; j++) {
                        auto &f = g.basis[j];
                        f = {1};
                        for (int i = 0; i < e; i++) {
                            int s = i < j ? c : a, t = i < j ? d : b;
                            for (int k = i + 1; k >= 0; k--)
                                f[k] = (s * f[k] + (k ? t * f[k - 1] : 0)) % p;
                        }
                    }
                    subgroup.push_back(g);
                }
    assert(subgroup.size() == 6840);
}
vector<pair<Poly, int>> reps;
Poly transform(const Poly &f, const Change &g) {
    Poly h{};
    for (int j = 0; j <= e; j++)
        for (int i = 0; i <= e; i++)
            h[i] += f[j] * g.basis[j][i];
    for (int &v : h)
        v %= p;
    return h;
}
// Normalize the second input word to a rootless monic quintic and take
// representatives for the full projective action on the sites.
void roots() {
    vector<char> done(powers[5]);
    int count = 0;
    for (int q = 0; q < powers[5]; q++) {
        Poly f = decode(q + powers[5]);
        if (!rootless(f))
            continue;
        count++;
        if (done[q])
            continue;
        int size = 0;
        for (const auto &g : subgroup) {
            int h = normalize(transform(f, g));
            if (!done[h])
                size++;
            done[h] = 1;
        }
        reps.emplace_back(f, size);
    }
    assert(count == 885096 && reps.size() == 131);
    cerr << "rootless " << count << " orbits " << reps.size() << "\n";
}
vector<U> zeroSet(powers[6]);
vector<Row> split;
void build_split() {
    for (U mask = 0; mask <= ALL; mask++) {
        if (popcount(mask) != e)
            continue;
        Poly f = {1};
        for (int t = 0; t < p; t++)
            if (mask & (1u << t)) {
                for (int i = e; i >= 0; i--)
                    f[i] = mod((i ? f[i - 1] : 0) - t * f[i]);
            }
        for (int c = 1; c < p; c++) {
            Poly x;
            for (int i = 0; i <= e; i++)
                x[i] = f[i] * c % p;
            zeroSet[encode(x)] = mask;
            split.push_back({mask, 0, x, values(x)});
        }
    }
    assert(split.size() == 279072);
    cerr << "split " << split.size() << "\n";
}
Poly L[6];
void makeInterpolation() {
    for (int i = 0; i <= e; i++) {
        L[i][0] = 1;
        for (int j = 0; j <= e; j++)
            if (i != j) {
                for (int h = e; h >= 0; h--)
                    L[i][h] = mod(((h ? L[i][h - 1] : 0) - j * L[i][h]) * inv[mod(i - j)]);
            }
        for (int j = 0; j <= e; j++)
            assert(eval(L[i], j) == (i == j));
    }
}
Poly q;
Values Q;
vector<Row> cand;

array<int, 4> selected;
long long leaves = 0, solutions = 0;

using Table = array<Poly, 4>;
// Subtract known X_0=0 and X_1=q from the four output symbols. At each
// site the other inputs can only use the remaining two symbols. Assign
// six sites, fixing the sixth assignment up to a swap of X_2 and X_3.
void verify() {
    leaves++;
    Table Y;
    for (int i = 0; i < 4; i++)
        Y[i] = cand[selected[i]].c;
    array<array<int, 2>, n> vals;
    for (int i = 0; i < n; i++) {
        int h = 0;
        for (int k : selected) {
            auto a = cand[k].vals[i];
            if (a != Q[i] && a != 0)
                vals[i][h++] = a;
        }
        assert(h == 2);
    }
    for (int mask = 0; mask < 32; mask++) {
        Poly r{}, s{};
        for (int h = 0; h <= e; h++) {
            int b = mask >> h & 1;
            for (int j = 0; j <= e; j++) {
                r[j] += vals[h][b] * L[h][j];
                s[j] += vals[h][1 - b] * L[h][j];
            }
        }
        for (int &v : r)
            v %= p;
        for (int &v : s)
            v %= p;
        bool valid = true;
        for (int t = e + 1; t < n; t++) {
            auto a = eval(r, t), b = eval(s, t);
            if ((a != vals[t][0] || b != vals[t][1]) && (a != vals[t][1] || b != vals[t][0])) {
                valid = false;
                break;
            }
        }
        if (!valid)
            continue;
        solutions++;
        Table X = {Poly{}, q, r, s};
        cout << "M ";
        for (auto &f : X)
            show(f);
        for (auto &f : Y)
            show(f);
        cout << "\n";
    }
}
bool compatible(int i, int j) {
    auto &x = cand[i];
    auto &y = cand[j];
    if ((x.left & y.left) || (x.right & y.right))
        return false;
    for (int t = 0; t < n; t++)
        if (x.vals[t] == y.vals[t])
            return false;
    return true;
}
// Build the outputs in the order of the first uncovered zero of Y_j.
void search(int dep, U missing, const vector<int> &live) {
    U bit = missing & -missing;
    for (int j : live) {
        auto &row = cand[j];
        if (!(bit & row.left))
            continue;
        selected[dep] = j;
        if (dep == 3) {
            verify();
            continue;
        }
        vector<int> next;
        for (int k : live)
            if (compatible(j, k))
                next.push_back(k);
        if (int(next.size()) >= 3 - dep)
            search(dep + 1, missing ^ row.left, next);
    }
}
int main() {

    projectivities();
    makeInterpolation();
    roots();
    build_split();

    for (auto &[f, s] : reps) {
        q = f;
        Q = values(q);
        cand.clear();
        for (const auto &x : split) {
            U r = zeroSet[encode(sub(x.c, q))];
            if (r) {
                cand.push_back(x);
                cand.back().right = r;
            }
        }
        vector<int> ids;
        for (int i = 0; i < int(cand.size()); i++)
            ids.push_back(i);

        search(0, ALL, ids);
    }
    cerr << "complete " << leaves << " solutions " << solutions << "\n";
    assert(leaves == 1777 && solutions == 146);
}
