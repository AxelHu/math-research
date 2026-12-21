// Enumerate all primitive circuits on four ternary pages, up to redundant symmetry.
// A circuit extends inside [3]^4 to a rank-nine ten-row table. Zero entries in
// the extended relation are allowed. Compile with g++ -std=c++17 -O3.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
using Triple = array<int, 3>;
using Rows = array<int, 10>;
using Action = array<int, 27>;
using Mask = unsigned;

static_assert(sizeof(int) >= 4);

void require(bool ok) {
    if (!ok) throw logic_error("ternary certificate failed");
}

Triple decode(int x) { return {x/9, (x/3)%3, x%3}; }
int encode(Triple t) { return 9*t[0]+3*t[1]+t[2]; }

vector<Action> actions() {
    vector<Triple> permutations;
    Triple p{0,1,2};
    do { permutations.push_back(p); } while (next_permutation(p.begin(),p.end()));
    vector<Action> group;
    for (auto q : permutations) for (auto a : permutations)
        for (auto b : permutations) for (auto c : permutations) {
            Action g{};
            for (int x = 0; x < 27; ++x) {
                auto t = decode(x);
                g[x] = encode({a[t[q[0]]], b[t[q[1]]], c[t[q[2]]]});
            }
            group.push_back(g);
        }
    return group;
}

struct Statistics {
    long long supports = 0, projections = 0, cases = 0, rank9 = 0;
    int maximum = 0;
    Rows point{}, page{}, relation{};

    void check(int k) const {
        const array<long long,5> expected[] = {
            {846, 27412, 57335936, 54096336, 6},
            {1984, 49752, 188482688, 170901266, 48},
            {4023, 31005, 195486525, 170542431, 66},
            {7074, 6587, 61456710, 51317579, 74}
        };
        const array<long long,5> actual{supports, projections, cases, rank9, maximum};
        require(actual == expected[k-7]);
        int divisor = 0;
        int length = 0;
        int sums[4][3]{};
        for (int i = 0; i < 10; ++i) {
            auto v = decode(point[i]);
            divisor = gcd(divisor, relation[i]);
            length += abs(relation[i]);
            for (int j = 0; j < 3; ++j) sums[j][v[j]] += relation[i];
            sums[3][page[i]] += relation[i];
        }
        require(divisor == 1 && length == maximum);
        for (auto& row : sums) {
            for (int total : row) require(total == 0);
        }
    }

    void show(int k) const {
        cout << "Distinct triples " << k << ", orbits " << supports
             << ", projections " << projections << ", cases " << cases
             << ", rank nine " << rank9 << ", maximum " << maximum << endl;
        for (int j = 0; j < 3; ++j) {
            for (int x : point) cout << decode(x)[j];
            cout << " ";
        }
        for (int x : page) cout << x;
        cout << endl;
        for (int x : relation) cout << x << ' ';
        cout << endl;
    }
};

struct Projection {
    Rows point{};
    int distinct;
    Statistics& count;

    // Nullspace basis for the first three pages. Seven columns in the
    // transpose must be independent. All basis entries are signed minors
    // of order seven, by the fraction-free elimination below.
    array<Triple,10> basis{};
    bool reduce() {
        int a[7][10]{}, pivot[7]{}, rank = 0;
        bool chosen[10]{};
        for (int i = 0; i < distinct; ++i) {
            a[0][i] = 1;
            auto t = decode(point[i]);
            for (int j = 0; j < 3; ++j) if (t[j]) a[2*j+t[j]][i] = 1;
        }
        int prev = 1;
        for (int c = 0; c < distinct && rank < 7; ++c) {
            int r = rank;
            while (r < 7 && !a[r][c]) ++r;
            if (r == 7) continue;
            swap(a[r],a[rank]);
            int lead = a[rank][c];
            for (int i = 0; i < 7; ++i) if (i != rank) {
                int m = a[i][c];
                for (int j = 0; j < distinct; ++j) {
                    int z = a[i][j]*lead - m*a[rank][j];
                    require(z%prev == 0);
                    a[i][j] = z / prev;
                    require(abs(a[i][j]) <= 1024);
                }
            }
            prev = lead;
            chosen[c] = true;
            pivot[rank++] = c;
        }
        if (rank != 7) return false;
        int d = 0;
        for (int i = 0; i < distinct; ++i) if (!chosen[i]) {
            basis[i][d] = prev;
            for (int j = 0; j < 7; ++j) basis[pivot[j]][d] = -a[j][i];
            ++d;
        }
        return true;
    }

    void test() {
        ++count.projections;
        // Every extra occurrence gives an independent difference vector.
        auto b = basis;
        for (int i = distinct; i < 10; ++i) {
            int j = int(find(point.begin(), point.begin()+distinct, point[i])-point.begin());
            b[i][i-7] = 1;
            b[j][i-7] = -1;
        }
        for (int r = 0; r < 3; ++r) {
            int sums[3][3]{};
            for (int i = 0; i < 10; ++i) {
                auto t = decode(point[i]);
                require(abs(b[i][r]) <= 64);
                for (int j = 0; j < 3; ++j) sums[j][t[j]] += b[i][r];
            }
            for (auto& page : sums)
                for (int x : page) require(!x);
        }
        // Precompute the sum of basis rows on every subset.
        Triple sum[1024]{};
        for (int m = 1; m < 1024; ++m) {
            int i = __builtin_ctz(m);
            for (int j = 0; j < 3; ++j) sum[m][j] = sum[m&(m-1)][j]+b[i][j];
        }
        // Duplicate positions in the first three pages need different final labels.
        int forbidden[10]{};
        for (int i = distinct; i < 10; ++i)
            for (int j = 0; j < i; ++j) if (point[i] == point[j]) forbidden[i] |= 1<<j;
        auto visit = [&](auto& self, int i, int r, int s, int t) -> void {
            if (i < 10) {
                int flag = 1<<i;
                if (!(r & forbidden[i])) self(self, i+1, r|flag, s, t);
                if (r && !(s & forbidden[i])) self(self, i+1, r, s|flag, t);
                if (s && !(t & forbidden[i])) self(self, i+1, r, s, t|flag);
                return;
            }
            if (!t) return;
            ++count.cases;
            auto& u = sum[r];
            auto& v = sum[s];
            int x = u[1]*v[2]-u[2]*v[1], y = u[2]*v[0]-u[0]*v[2], z = u[0]*v[1]-u[1]*v[0];
            if (!(x|y|z)) return;
            ++count.rank9;
            Rows w{};
            int len = 0;
            for (int j = 0; j < 10; ++j) {
                w[j] = x*b[j][0]+y*b[j][1]+z*b[j][2];
                len += abs(w[j]);
            }
            if (len <= count.maximum) return;
            int d = 0;
            for (int n : w) {
                d = gcd(d,n);
                if (d == 1) break;
            }
            if (len/d <= count.maximum) return;
            count.maximum = len/d;
            count.point = point;
            for (int j = 0; j < 10; ++j) {
                count.relation[j] = w[j]/d;
                count.page[j] = ((s>>j)&1)+2*((t>>j)&1);
            }
        };
        visit(visit,1,1,0,0);
    }

    // Append repeats in increasing order, with at most three copies total.
    void append(int pos, int first) {
        if (pos == 10) { test(); return; }
        for (int i = first; i < distinct; ++i) {
            if (pos >= distinct+2 && point[pos-2] == point[i]) continue;
            point[pos] = point[i];
            append(pos+1,i);
        }
    }
};

bitset<1u<<27> visited;

void scan(int k, const vector<Action>& group) {
    Statistics count;
    for (Mask m = (1u<<k)-1; m < (1u<<27); ) {
        if (!visited[m]) {
            ++count.supports;
            Projection p{{}, k, count};
            Mask subset = m;
            for (int i = 0; i < k; ++i) {
                p.point[i] = __builtin_ctz(subset);
                subset &= subset-1;
            }
            for (auto& g : group) {
                Mask image = 0;
                for (int i = 0; i < k; ++i) image |= 1u<<g[p.point[i]];
                visited[image] = true;
            }
            if (p.reduce()) p.append(k,0);
        }
        // The next subset of the same size.
        Mask d = m & -m, e = m+d;
        m = e | (((e^m)/d)>>2);
    }
    count.check(k);
    count.show(k);
}
} // namespace

int main() {
    auto group = actions();
    require(group.size() == 1296);
    for (int k = 10; k >= 7; --k) scan(k,group);
}
