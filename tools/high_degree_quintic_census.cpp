// Enumerate disjoint quintic matches on Cayley images of the 20th roots via projective
// lines spanned by disjoint blocks. p = 59 or 139. For each block pair A,B
// a compatible X1 is on the line spanned by F_A and F_B. A rotation lets
// us pin the direction of the second Fourier coefficient of X1.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
#ifndef PRIME
#define PRIME 59
#endif
constexpr int p = PRIME, n = 20, d = 5, count5 = 15504;
static_assert(p == 59 || p == 139);
using Mask = uint32_t;
constexpr Mask full = (1u << 20) - 1;
using Poly = array<int, d + 1>;
using Values = array<int, n>;
int inv[p], square[p];
int mod(int a) {
    return (a % p + p) % p;
}
struct K {
    int a = 0, b = 0;
    bool operator==(const K &) const = default;
};
K operator+(K x, K y) {
    return {mod(x.a + y.a), mod(x.b + y.b)};
}
K operator*(K x, K y) {
    return {mod(x.a * y.a - x.b * y.b), mod(x.b * y.a + x.a * y.b)};
}
K power(K x, int k) {
    K y{1};
    while (k--)
        y = y * x;
    return y;
}
int direction(K x) {
    assert(x.a || x.b);
    return x.a ? x.b * inv[x.a] % p : p;
}
K unit(int t) {
    return t == p ? K{0, 1} : K{1, t};
}
int det(K x, K y) {
    return mod(x.a * y.b - x.b * y.a);
}
array<int, n> sites;
array<K, 6> weights;
vector<K> allowed;
void setup() {
    fill(square, square + p, -1);
    for (int j = 1; j < p; ++j) {
        for (int k = 1; k < p; ++k)
            if (j * k % p == 1)
                inv[j] = k;
        square[j * j % p] = j;
    }
    K w;
    for (int a = 0; a < p; ++a)
        for (int b = 0; b < p; ++b) {
            K r{a, b};
            if (mod(a * a + b * b) == 1 && power(r, 20) == K{1} && power(r, 10) != K{1} &&
                power(r, 4) != K{1})
                w = r;
        }
    assert(w.b);
    sites[0] = p;
    for (int j = 1; j < n; ++j) {
        K z = power(w, j);
        sites[j] = z.b * inv[mod(1 - z.a)] % p;
    }
    // In (z-1)^5 q(i (z+1)/(z-1)), the coefficient of z^2
    // transforms under z -> w^k z by s_k w^(2k) where
    // bar(s_k)/s_k = w^(5k).  Any such choice has the same direction.
    for (int j = 0; j <= d; ++j) {
        array<K, 6> poly{};
        poly[0] = {1};
        for (int r = 0; r < d; ++r) {
            K a = r < j ? K{0, 1} : K{1}, b = r < j ? K{0, 1} : K{p - 1};
            for (int k = r + 1; k >= 0; --k)
                poly[k] = poly[k] * b + (k ? poly[k - 1] * a : K{});
        }
        weights[j] = poly[2];
    }
    K s;
    for (int a = 0; a < p; ++a)
        for (int b = 0; b < p; ++b) {
            K c{a, b};
            if (c != K{} && c * power(w, 5) == K{a, mod(-b)})
                s = c;
        }
    K step = s * power(w, 2);
    set<int> seen;
    for (int j = 0; j <= p; ++j)
        if (!seen.contains(j)) {
            allowed.push_back(unit(j));
            for (int k = 0; k < 20; ++k)
                seen.insert(direction(unit(j) * power(step, k)));
        }
    assert(allowed.size() * 20 == p + 1);
    cout << "sites ";
    for (int t : sites)
        cout << t << " ";
    cout << "\n";
    cerr << "directions ";
    for (auto t : allowed)
        cerr << direction(t) << " ";
    cerr << "\n";
}
int eval(const Poly &q, int t) {
    if (t == p)
        return q[d];
    int x = q[d];
    for (int j = d - 1; j >= 0; --j)
        x = (x * t + q[j]) % p;
    return x;
}
Values values(const Poly &q) {
    Values r;
    for (int j = 0; j < n; ++j)
        r[j] = eval(q, sites[j]);
    return r;
}
struct Block {
    Mask mask;
    Poly f;
    K second;
};
vector<Block> blocks;
void makeBlocks() {
    for (Mask m = 0; m <= full; ++m)
        if (popcount(m) == 5) {
            Poly f{1};
            for (int j = 1; j < n; ++j)
                if (m >> j & 1) {
                    for (int i = d; i >= 0; --i)
                        f[i] = mod((i ? f[i - 1] : 0) - sites[j] * f[i]);
                }
            K b;
            for (int j = 0; j <= d; ++j)
                b = b + K{f[j]} * weights[j];
            blocks.push_back({m, f, b});
        }
    assert(blocks.size() == count5);
}
// One monic polynomial in 36 bits, then the two block indices in 14 bits each.
struct Record {
    uint64_t data;
    uint64_t key() const {
        return data >> 28;
    }
    int a() const {
        return (data >> 14) & 16383u;
    }
    int b() const {
        return data & 16383u;
    }
    auto operator<=>(const Record &) const = default;
};
static_assert(1ull * p * p * p * p * p < 1ull << 36 && count5 < 1 << 14);
vector<Record> records;
// A root at infinity is forbidden. Otherwise normalize F_A + beta F_B to monic.
void save(int a, int b, int beta) {
    auto &A = blocks[a].f, &B = blocks[b].f;
    int c = inv[(A[d] + beta * B[d]) % p];
    if (!c)
        return;
    uint64_t key = 0;
    for (int i = d - 1; i >= 0; --i)
        key = p * key + (A[i] + beta * B[i]) * c % p;
    records.push_back({(key << 28) | (uint64_t(a) << 14) | uint64_t(b)});
}
void assemble() {
    records.reserve(1200000ull * allowed.size() * 20);
    for (int a = 0; a < count5; ++a)
        for (int b = a + 1; b < count5; ++b) {
            if (blocks[a].mask & blocks[b].mask)
                continue;
            K u = blocks[a].second, v = blocks[b].second;
            // The direction condition is linear in beta. In the dependent
            // case it either holds for the entire pencil or forces u+beta v=0.
            if (det(u, v) == 0) {
                K z = u == K{} ? v : u;
                bool any = false;
                for (K h : allowed)
                    any |= det(z, h) == 0;
                if (any) {
                    for (int beta = 1; beta < p; ++beta)
                        save(a, b, beta);
                } else if (u != K{} && v != K{}) {
                    int beta = v.a ? mod(-u.a * inv[v.a]) : mod(-u.b * inv[v.b]);
                    save(a, b, beta);
                }
            } else
                for (K h : allowed) {
                    int i = det(u, h), j = det(h, v);
                    if (i && j)
                        save(a, b, i * inv[j] % p);
                }
        }
    cerr << "records " << records.size() << "\n";
    sort(records.begin(), records.end());
    assert(adjacent_find(records.begin(), records.end()) == records.end());
}
struct Row {
    Mask a, b;
    Poly f;
    Values vals;
};
vector<Row> rows;
array<int, 4> current;
Poly q;
Values Q;
long long groups = 0, leaves = 0, solutions = 0;
void show(const Poly &f) {
    for (int x : f)
        cout << x << ",";
}
void finish() {
    ++leaves;
    // D = 2*(sum Y^2 - q^2) - (sum Y - q)^2 = (X2-X3)^2.
    Poly sum{};
    array<int, 11> D{};
    for (int k = 0; k <= d; ++k) {
        sum[k] = -q[k];
        for (int r : current)
            sum[k] += rows[r].f[k];
        sum[k] = mod(sum[k]);
    }
    for (int j = 0; j <= d; ++j)
        for (int k = 0; k <= d; ++k) {
            int v = -q[j] * q[k];
            for (int r : current)
                v += rows[r].f[j] * rows[r].f[k];
            D[j + k] = mod(D[j + k] + 2 * v - sum[j] * sum[k]);
        }
    Poly root;
    root[d] = square[D[10]];
    assert(root[d] > 0);
    int t = inv[2 * root[d] % p];
    for (int j = d - 1; j >= 0; --j) {
        int s = D[j + d];
        for (int k = j + 1; k < d; ++k)
            s -= root[k] * root[j + d - k];
        root[j] = mod(t * s);
    }
    for (int j = 0; j < d; ++j) {
        int s = D[j];
        for (int k = 0; k <= j; ++k)
            s -= root[k] * root[j - k];
        if (mod(s))
            return;
    }
    Poly x, y;
    for (int j = 0; j <= d; ++j) {
        x[j] = mod(inv[2] * (sum[j] + root[j]));
        y[j] = mod(inv[2] * (sum[j] - root[j]));
    }
    ++solutions;
    cout << "M ";
    show({});
    show(q);
    show(x);
    show(y);
    for (int r : current)
        show(rows[r].f);
    cout << "\n";
}
void selectRows(int j, Mask a, Mask b) {
    if (j == 4) {
        finish();
        return;
    }
    Mask first = (full ^ a) & -(full ^ a);
    for (int r = 0; r < int(rows.size()); ++r) {
        auto &w = rows[r];
        if ((w.a & a) || (w.b & b) || !(w.a & first))
            continue;
        bool ok = true;
        for (int k = 0; k < j && ok; ++k)
            for (int t = 0; t < n; ++t)
                if (w.vals[t] == rows[current[k]].vals[t]) {
                    ok = false;
                    break;
                }
        if (!ok)
            continue;
        current[j] = r;
        selectRows(j + 1, a | w.a, b | w.b);
    }
}
// Work within one normalized q. Both orientations of each pair
// must be kept. A valid covering may use both.
void group(size_t i, size_t j) {
    if (j - i < 2)
        return;
    Mask cover = 0;
    for (size_t k = i; k < j; ++k)
        cover |= blocks[records[k].a()].mask | blocks[records[k].b()].mask;
    if (cover != full)
        return;
    uint64_t key = records[i].key();
    for (int a = 0; a < d; ++a) {
        q[a] = key % p;
        key /= p;
    }
    q[d] = 1;
    Q = values(q);
    for (int v : Q)
        if (!v)
            return;
    ++groups;
    rows.clear();
    for (size_t k = i; k < j; ++k) {
        int a = records[k].a(), b = records[k].b();
        for (int h = 0; h < 2; ++h) {
            auto &A = blocks[a], &B = blocks[b];
            int t = countr_zero(B.mask);
            int c = Q[t] * inv[eval(A.f, sites[t])] % p;
            auto f = A.f;
            for (auto &r : f)
                r = r * c % p;
            auto vals = values(f);
            for (int m = 0; m < n; ++m)
                assert((vals[m] == Q[m]) == bool(B.mask >> m & 1));
            rows.push_back({A.mask, B.mask, f, vals});
            swap(a, b);
        }
    }
    selectRows(0, 0, 0);
}
int main() {
    setup();
    makeBlocks();
    assemble();
    for (size_t i = 0; i < records.size();) {
        size_t j = i + 1;
        while (j < records.size() && records[j].key() == records[i].key())
            ++j;
        group(i, j);
        i = j;
    }
    cout << "counts " << records.size() << " " << groups << " " << leaves << " " << solutions
         << "\n";
}
