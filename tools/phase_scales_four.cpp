// Exhaust the four-copy matching spaces in "Three scales for permutation moments".
// Build under GCC with -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all.
// Run: ./phase_scales_four dets.txt
//
// The companion phase_scales_verify.py reconstructs selected certificates
// using the original rows and exact integer determinants, with no dependence
// on the elimination pivots or rescalings used by this program.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

#include <boost/multiprecision/cpp_int.hpp>

#ifdef NDEBUG
#error "Keep consistency assertions enabled"
#endif

using Z = std::int64_t;
using W = __int128;
using Row = std::array<int, 4>;
using Routing = std::array<int, 7>;
using Vector = std::array<Z, 12>;
using Matrix = std::array<Vector, 12>;
using Basis = std::vector<Vector>;

std::array<Row, 24> permutations;
std::array<int, 24> reverse;
int conjugate[24][24];

int index_of(Row p) {
    auto pos = std::find(permutations.begin(), permutations.end(), p);
    assert(pos != permutations.end());
    return int(pos - permutations.begin());
}

void init() {
    Row p{0, 1, 2, 3};
    int i = 0;
    do {
        permutations[i++] = p;
    } while (std::next_permutation(p.begin(), p.end()));
    for (int q = 0; q < 24; ++q) {
        Row inv;
        for (int j = 0; j < 4; ++j) {
            inv[permutations[q][j]] = j;
        }
        reverse[q] = index_of(inv);
        for (int s = 0; s < 24; ++s) {
            Row r;
            for (int j = 0; j < 4; ++j) {
                r[j] = permutations[q][permutations[s][inv[j]]];
            }
            conjugate[q][s] = index_of(r);
        }
    }
}

// Coordinates are the values at the last four sites. Fixed rescaling
// by nonzero rationals leaves the matching and equality tests unchanged.
constexpr int forms[7][4] = {{-1, 2, -1, -2}, {2, -1, -2, -1}, {3, 3, 1, 1}, {1, 0, 0, 0},
                             {0, 1, 0, 0},    {0, 0, 1, 0},    {0, 0, 0, 1}};
constexpr int coefficients[2][4] = {{-1, 8, 1, 8}, {8, -1, 8, 1}};

Z checked(W x) {
    if (x < -W(INT64_MAX) || x > W(INT64_MAX)) {
        throw std::overflow_error("integer limit");
    }
    return Z(x);
}

void normalize(Vector &x, int n) {
    Z g = 0;
    for (int i = 0; i < n; ++i) {
        g = std::gcd(g, x[i]);
    }
    if (g > 1) {
        for (int i = 0; i < n; ++i) {
            x[i] /= g;
        }
    }
}

struct Words {
    Routing p;
    Basis variables;
    int d;
    std::array<std::array<Vector, 4>, 7> in{};
    Matrix A{}, B{};
    std::vector<Vector> equalities;
    std::vector<int> equality_id;
    bool relevant = false;

    // Fix input row 3 to zero. The last four site permutations reconstruct
    // the outputs. Only three independent row indices per other site are needed.
    explicit Words(const Routing &perm) : p(perm) {
        Matrix m{};
        for (int j = 0; j < 3; ++j) {
            for (int i = 0; i < 3; ++i) {
                int a = permutations[p[j]][i];
                for (int b = 0; b < 4; ++b) {
                    int c = permutations[p[b + 3]][i];
                    if (c < 3) {
                        m[3 * j + i][3 * b + c] += forms[j][b];
                    }
                    if (a < 3) {
                        m[3 * j + i][3 * b + a] -= forms[j][b];
                    }
                }
            }
        }
        variables = kernel(m, 9, 12);
        d = variables.size();
        for (int j = 0; j < 7; ++j) {
            for (int i = 0; i < 3; ++i) {
                for (int h = 0; h < d; ++h) {
                    for (int b = 0; b < 4; ++b) {
                        in[j][i][h] += forms[j][b] * variables[h][3 * b + i];
                    }
                }
            }
        }
        if (!defect(0, A) || !defect(1, B)) {
            return;
        }
        relevant = true;
        // Identifiers 1,...,42 are in (site,lower row,higher row) order.
        // Two proportional equations cut out the same hyperplane.
        int id = 0;
        for (int j = 0; j < 7; ++j) {
            for (int i = 0; i < 4; ++i) {
                for (int l = i + 1; l < 4; ++l) {
                    ++id;
                    Vector v{};
                    int first = 0;
                    for (int h = 0; h < d; ++h) {
                        v[h] = in[j][i][h] - in[j][l][h];
                    }
                    while (first < d && !v[first]) {
                        ++first;
                    }
                    if (first == d) {
                        continue;
                    }
                    if (v[first] < 0) {
                        for (int h = 0; h < d; ++h) {
                            v[h] = -v[h];
                        }
                    }
                    normalize(v, d);
                    if (std::find(equalities.begin(), equalities.end(), v) == equalities.end()) {
                        equalities.push_back(v);
                        equality_id.push_back(id);
                    }
                }
            }
        }
    }

    // Exact elimination over Q. Clear denominators separately for each
    // free variable, keeping an integral basis of the rational subspace.
    static Basis kernel(Matrix &m, int height, int width) {
        int rank = 0;
        int piv[12] = {};
        bool fixed[12] = {};
        for (int j = 0; j < width && rank < height; ++j) {
            int best = -1;
            for (int i = rank; i < height; ++i) {
                if (m[i][j] != 0 && (best < 0 || std::abs(m[i][j]) < std::abs(m[best][j]))) {
                    best = i;
                }
            }
            if (best < 0) {
                continue;
            }
            std::swap(m[rank], m[best]);
            fixed[j] = true;
            piv[rank] = j;
            Z a = m[rank][j];
            for (int i = 0; i < height; ++i) {
                if (i == rank || m[i][j] == 0) {
                    continue;
                }
                Z b = m[i][j], g = std::gcd(a, b);
                for (int k = 0; k < width; ++k) {
                    m[i][k] = checked(W(a / g) * m[i][k] - W(b / g) * m[rank][k]);
                }
                normalize(m[i], width);
            }
            ++rank;
        }
        Basis result;
        for (int j = 0; j < width; ++j) {
            if (!fixed[j]) {
                Z factor = 1;
                for (int k = 0; k < rank; ++k) {
                    Z a = m[k][piv[k]], b = m[k][j];
                    Z denom = std::abs(a) / std::gcd(a, b);
                    factor = checked(W(factor / std::gcd(factor, denom)) * denom);
                }
                Vector v{};
                v[j] = factor;
                for (int k = 0; k < rank; ++k) {
                    v[piv[k]] = checked(-W(m[k][j]) * factor / m[k][piv[k]]);
                }
                result.push_back(v);
            }
        }
        return result;
    }

    // Each displayed middle coefficient was multiplied by 60. This
    // rescales the entire defect by a rational square.
    bool defect(int coordinate, Matrix &M) const {
        bool any = false;
        for (int i = 0; i < 4; ++i) {
            Vector x{}, y{};
            for (int h = 0; h < d; ++h) {
                for (int b = 0; b < 4; ++b) {
                    int j = b + 3;
                    x[h] += coefficients[coordinate][b] * in[j][i][h];
                    y[h] += coefficients[coordinate][b] * in[j][permutations[p[j]][i]][h];
                }
            }
            for (int k = 0; k < d; ++k) {
                for (int l = 0; l < d; ++l) {
                    M[k][l] = checked(W(M[k][l]) + W(x[k]) * x[l] - W(y[k]) * y[l]);
                }
            }
        }
        for (int k = 0; k < d; ++k) {
            for (int l = 0; l < d; ++l) {
                if (M[k][l] != 0) {
                    any = true;
                }
            }
        }
        return any;
    }
};

std::int64_t count_all = 0;
Routing current{};
using Choices = std::vector<int>;
void process(const Words &w);

// Start with the first permutation fixed to the identity. Keep precisely
// the lexicographically smallest tuple under simultaneous conjugation and
// simultaneous inversion. "active" holds transformations tying the prefix.
void generate(int depth, const Choices &active) {
    if (depth == 7) {
        ++count_all;
        process(Words(current));
        return;
    }
    for (int i = 0; i < 24; ++i) {
        bool keep = true;
        Choices next;
        for (int t : active) {
            int value = conjugate[t % 24][t < 24 ? i : reverse[i]];
            if (value < i) {
                keep = false;
                break;
            }
            if (value == i) {
                next.push_back(t);
            }
        }
        if (keep) {
            current[depth] = i;
            generate(depth + 1, next);
        }
    }
}

void all() {
    init();
    Choices v;
    for (int i = 1; i < 48; ++i) {
        v.push_back(i);
    }
    generate(1, v);
}

using Big = boost::multiprecision::cpp_int;
using Key = std::pair<Z, Z>;
using U = __uint128_t;

struct Hash {
    size_t operator()(const Key &p) const {
        return uint64_t(p.first) * 0x9e3779b97f4a7c15ULL +
               uint64_t(p.second) * 0x84222325cbf29ce5ULL;
    }
};

using Code = std::uint64_t;
std::unordered_map<Key, Code, Hash> ratios;
Z visited[8]{}, calls[8]{};

// Pairs of coefficients in Z[sqrt(2)]. The largest minors have
// unbounded-precision entries. For the small minors and coordinate
// changes the build uses trapping arithmetic and checked narrowing.
template <class T> struct Number {
    T a = 0, b = 0;

    bool zero() const { return a == 0 && b == 0; }

    Number operator-(const Number &o) const { return {a - o.a, b - o.b}; }

    Number operator+(const Number &o) const { return {a + o.a, b + o.b}; }

    Number operator*(const Number &o) const { return {a * o.a + 2 * b * o.b, b * o.a + a * o.b}; }
};

using Small = Number<Z>;
using Wide = Number<W>;
using Huge = Number<Big>;
using Form = std::array<std::array<Small, 7>, 7>;

U gcd_wide(U x, U y) {
    while (y) {
        U rem = x % y;
        x = y;
        y = rem;
    }
    return x;
}

// Store one routing per primitive pair. Zero determinants and determinants
// on one coordinate axis do not contribute an odd norm prime.
void record_ratio(W a, W b, Code route) {
    if (!a || !b) {
        return;
    }
    if (a < 0) {
        a = -a;
        b = -b;
    }
    U g = a, t = (b < 0 ? -b : b);
    if ((g | t) <= INT64_MAX) {
        g = std::gcd(uint64_t(g), uint64_t(t));
    } else {
        g = gcd_wide(g, t);
    }
    const Key key{checked(a / W(g)), checked(b / W(g))};
    ratios.try_emplace(key, route);
}

void save(const Huge &n, Code route) {
    if (!n.a || !n.b) {
        return;
    }
    Big g = boost::multiprecision::gcd(n.a, n.b);
    Big a = n.a / g, b = n.b / g;
    if (abs(a) > INT64_MAX || abs(b) > INT64_MAX) {
        throw std::overflow_error("ratio");
    }
    record_ratio(a.convert_to<Z>(), b.convert_to<Z>(), route);
}

Wide wide(const Small &x) {
    return {x.a, x.b};
}

Wide scale(Small s, W m) {
    return {s.a * m, s.b * m};
}

template <class T> Number<T> det2(Number<T> x, Number<T> y, Number<T> z) {
    return x * z - y * y;
}

void save3(const Form &f, Code route) {
    Wide a = wide(f[0][0]), b = wide(f[0][1]), c = wide(f[0][2]);
    Wide d = wide(f[1][1]), e = wide(f[1][2]), g = wide(f[2][2]);
    Wide m = det2(d, e, g);
    Wide value = a * m - b * (b * g - c * e) + c * (b * e - c * d);
    record_ratio(value.a, value.b, route);
}

Huge minor(const Form &f, int rows, int cols) {
    if (rows == 0) {
        return {1, 0};
    }
    int i = __builtin_ctz(unsigned(rows));
    Huge a;
    bool pos = true;
    for (int bits = cols; bits; bits &= bits - 1) {
        int j = __builtin_ctz(unsigned(bits));
        auto v = f[i][j];
        if (!v.zero()) {
            auto b = Huge{v.a, v.b} * minor(f, rows ^ (1 << i), cols ^ (1 << j));
            if (pos) {
                a = a + b;
            } else {
                a = a - b;
            }
        }
        pos = !pos;
    }
    return a;
}

// A common integer factor on the form has no effect on the primitive
// ratio. If a component form vanishes, all further restrictions lie on
// the same coordinate axis.
bool reduce_wide(const Wide entries[7][7], int d, Form &f) {
    U h = 0;
    bool real = false, irr = false;
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j <= i; ++j) {
            Wide t = entries[i][j];
            real |= t.a != 0;
            irr |= t.b != 0;
            h = gcd_wide(h, t.a < 0 ? -t.a : t.a);
            h = gcd_wide(h, t.b < 0 ? -t.b : t.b);
        }
    }
    if (!real || !irr) {
        return false;
    }
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j <= i; ++j) {
            Wide t = entries[i][j];
            f[i][j] = f[j][i] = {checked(t.a / W(h)), checked(t.b / W(h))};
        }
    }
    return true;
}

using Eq = std::array<Z, 7>;
using Eqs = std::array<Eq, 42>;
using Ids = std::array<int, 42>;

// Recursively impose additional independent equalities. The current
// form may be singular even when some of its sections are nonsingular.
// In two dimensions, (v,-u) spans the kernel of (u,v).
void solve(int d, const Form &f, int n, const Eqs &rows, const Ids &ids, Code route, int pos) {
    ++calls[d];
    if (d == 2) {
        Wide a = wide(f[0][0]), b = wide(f[0][1]), c = wide(f[1][1]);
        Wide disc = det2(a, b, c);
        record_ratio(disc.a, disc.b, route);
        calls[1] += n;
        for (int i = 0; i < n; ++i) {
            W u = rows[i][0], v = rows[i][1];
            Wide m = scale(f[0][0], v * v) - scale(f[0][1], 2 * u * v) + scale(f[1][1], u * u);
            record_ratio(m.a, m.b, route | (Code(ids[i]) << pos));
        }
        return;
    }
    if (d == 3) {
        save3(f, route);
    } else {
        save(minor(f, (1 << d) - 1, (1 << d) - 1), route);
    }
    Ids keep;
    Eqs other;
    Form block;
    for (int i = 0; i < n; ++i) {
        const auto &r = rows[i];
        int p = -1;
        for (int h = 0; h < d; ++h) {
            if (r[h] && (p < 0 || std::abs(r[h]) < std::abs(r[p]))) {
                p = h;
            }
        }
        assert(p >= 0);
        // Pivot at p. The new basis vectors are x[k] e_idx[k]+y[k] e_p.
        // Restrict the two components of the form by the same congruence.
        int idx[7];
        Z x[7], y[7];
        Wide m[7][7];
        for (int k = 0; k < d - 1; ++k) {
            int c = idx[k] = k + (k >= p);
            Z g = std::gcd(r[p], r[c]);
            x[k] = r[p] / g;
            y[k] = -r[c] / g;
            for (int j = 0; j <= k; ++j) {
                int e = idx[j];
                m[k][j] = scale(f[c][e], W(x[k]) * x[j]) + scale(f[c][p], W(x[k]) * y[j]) +
                          scale(f[p][e], W(y[k]) * x[j]) + scale(f[p][p], W(y[k]) * y[j]);
            }
        }
        if (!reduce_wide(m, d - 1, block)) {
            continue;
        }
        // Project the suffix. If two equations coincide up to scale,
        // taking the earlier one leaves all needed suffix choices available.
        int size = 0;
        for (int a = i + 1; a < n; ++a) {
            Eq v;
            Z g = 0, sign = 0;
            for (int j = 0; j < d - 1; ++j) {
                v[j] = checked(W(rows[a][idx[j]]) * x[j] + W(rows[a][p]) * y[j]);
                if (!sign && v[j]) {
                    sign = (v[j] < 0 ? -1 : 1);
                }
                if (g != 1) {
                    g = std::gcd(g, v[j]);
                }
            }
            if (!g) {
                continue;
            }
            g *= sign;
            for (int j = 0; j < d - 1; ++j) {
                v[j] /= g;
            }
            bool found = false;
            for (int b = 0; b < size && !found; ++b) {
                found = std::equal(v.begin(), v.begin() + d - 1, other[b].begin());
            }
            if (!found) {
                keep[size] = ids[a];
                std::copy_n(v.begin(), d - 1, other[size++].begin());
            }
        }
        solve(d - 1, block, size, other, keep, route | (Code(ids[i]) << pos), pos + 6);
    }
}

void process(const Words &w) {
    if (!w.relevant) {
        return;
    }
    assert(3 <= w.d && w.d <= 7);
    ++visited[w.d];
    Form f;
    Wide m[7][7];
    for (int i = 0; i < w.d; ++i) {
        for (int j = 0; j <= i; ++j) {
            m[i][j] = {w.A[i][j], w.B[i][j]};
        }
    }
    bool valid = reduce_wide(m, w.d, f);
    assert(valid);
    Eqs eq;
    int n = 0;
    for (const auto &r : w.equalities) {
        std::copy_n(r.begin(), w.d, eq[n++].begin());
    }
    // The six permutation indices use less than 28 bits in base 24.
    // Six 6-bit slots encode an increasing sequence of equation IDs.
    Code code = 0;
    for (auto k : w.p) {
        code = code * 24 + k;
    }
    assert(code < (Code(1) << 28));
    Ids ids;
    std::copy(w.equality_id.begin(), w.equality_id.end(), ids.begin());
    solve(w.d, f, n, eq, ids, code << 36, 0);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "usage: phase_scales_four output.txt\n";
        return 2;
    }
    all();
    assert(count_all == 4207183);
    assert(ratios.size() == 3614307);
    assert(visited[3] == 1693129 && visited[4] == 128074 && visited[5] == 13908 &&
           visited[6] == 670 && visited[7] == 4);
    std::cout << "orbits " << count_all << " ratios " << ratios.size() << "\n";
    for (int d = 1; d <= 7; ++d) {
        std::cout << d << " visited " << visited[d] << " spaces " << calls[d] << "\n";
    }
    std::vector<std::pair<Key, Code>> v(ratios.begin(), ratios.end());
    std::sort(v.begin(), v.end());
    std::ofstream out(argv[1]);
    for (auto &item : v) {
        out << item.first.first << " " << item.first.second << " " << item.second << "\n";
    }
    out.close();
    if (!out) {
        return 1;
    }
    return 0;
}
