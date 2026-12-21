// Exact lifts for ten-row circuits on four pages with at most four questions each.
// C++17. The calculation uses no floating point or search-specific libraries.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
using Row = array<int, 6>;
using Weight = array<int, 10>;
using Exterior = array<int, 64>;
using Page = vector<int>;       // sorted list of masks, one per question
using Letter = array<int, 10>;  // labels of ten rows, numbered in the page

void require(bool ok) {
    if (!ok) throw logic_error("ten-row certificate failed");
}

// The four signed patterns on the distinguished page, in six free variables.
// A sign reversal and a permutation of rows reduce to one of these.
vector<array<Row, 10>> patterns() {
    Row a{1}, b{0,1}, c{0,0,1}, d{0,0,0,1}, e{0,0,0,0,1}, f{0,0,0,0,0,1};
    Row na{-1}, nb{0,-1}, nc{0,0,-1}, ne{0,0,0,0,-1}, nf{0,0,0,0,0,-1};
    Row ndef{0,0,0,-1,-1,-1}, ndef2{0,0,0,-1,-1,1};
    Row ncd{0,0,-1,-1}, nef{0,0,0,0,-1,-1}, ef{0,0,0,0,1,1};
    return {
        {a,b,c,d,e,f, na,nb,nc,ndef},
        {a,b,c,d,e,   na,nb,nc,nf,ndef2},
        {a,b,c,d,e,f, na,nb,ncd,nef},
        {a,b,c,d,ef,  na,nb,ncd,ne,nf}
    };
}

struct Candidates {
    array<Row, 10> signs{};
    vector<Row> forms;
    set<Weight> pool;

    void add(const Row& x, int positive) {
        int divisor = 0;
        for (int t : x) divisor = gcd(divisor, t);
        if (x[0] < 0) divisor = -divisor;
        Weight w{};
        for (int i = 0; i < 10; ++i) {
            w[i] = inner_product(signs[i].begin(), signs[i].end(), x.begin(), 0) / divisor;
            if ((i < positive ? w[i] : -w[i]) <= 0) return;
        }
        sort(w.begin(), w.end());
        if (positive == 5) {
            Weight other{};
            for (int i = 0; i < 10; ++i) other[i] = -w[9-i];
            w = min(w, other);
        }
        pool.insert(w);
    }

    // Wedge the first four rows, then form the six signed maximal minors
    // as linear functions of the fifth row. Each minor has magnitude <= 120.
    template<int level>
    void extend(const Exterior& w, int first, int positive) {
        if constexpr (level == 4) {
            array<Row, 6> co{};
            for (int j = 0; j < 6; ++j)
                for (int k = 0; k < 6; ++k) if (j != k) {
                    int m = 63 ^ (1<<j) ^ (1<<k);
                    int inversions = __builtin_popcount(m >> (k+1));
                    co[j][k] = (inversions+j)%2 ? -w[m] : w[m];
                }
            for (int i = first; i < int(forms.size()); ++i) {
                Row x{};
                int j = 0;
                for (; j < 6; ++j) {
                    x[j] = inner_product(co[j].begin(), co[j].end(), forms[i].begin(), 0);
                    if (!x[j] || (x[j] < 0) != (x[0] < 0)) break;
                }
                if (j == 6) add(x, positive);
            }
        } else {
            for (int i = first; i <= int(forms.size())-(5-level); ++i) {
                Exterior z{};
                for (int m = 0; m < 64; ++m) if (w[m]) {
                    for (int k = 0; k < 6; ++k) if (!(m & (1<<k))) {
                        int t = w[m] * forms[i][k];
                        z[m | (1<<k)] += __builtin_parity(m >> (k+1)) ? -t : t;
                    }
                }
                if (z != Exterior{}) extend<level+1>(z, i+1, positive);
            }
        }
    }

    void run() {
        int type = 0;
        for (auto pattern : patterns()) {
            signs = pattern;
            set<Row> equations;
            // A block and its complement give opposite rows.
            for (int m = 1; m < 512; ++m) {
                Row v{};
                for (int j = 0; j < 9; ++j) if (m & (1<<j))
                    for (int k = 0; k < 6; ++k) v[k] += signs[j][k];
                if (*min_element(v.begin(), v.end()) >= 0 ||
                    *max_element(v.begin(), v.end()) <= 0) continue;
                for (int t : v) if (t != 0) {
                    if (t < 0) for (int& x : v) x = -x;
                    break;
                }
                equations.insert(v);
            }
            forms.assign(equations.begin(), equations.end());
            cout << "Equation types: " << forms.size() << endl;
            extend<0>(Exterior{1}, 0, type%2 ? 5 : 6);
            ++type;
        }
    }
};

struct Refinements {
    vector<int> atoms;
    set<Page> all;

    void cover(int left, Page& chosen) {
        if (!left) {
            Page v = chosen;
            sort(v.begin(), v.end());
            if (v.size() <= 4) {
                all.insert(v);
            } else {
                require(v.size() == 5);
                for (int i = 0; i < 5; ++i)
                    for (int j = i+1; j < 5; ++j) {
                        Page p = v;
                        p[i] |= p[j];
                        p.erase(p.begin()+j);
                        sort(p.begin(), p.end());
                        all.insert(p);
                    }
            }
            return;
        }
        for (int a : atoms) if ((a & left) == a && (a & (left & -left))) {
            chosen.push_back(a);
            cover(left ^ a, chosen);
            chosen.pop_back();
        }
    }

    explicit Refinements(const Weight& w) {
        for (int m = 1; m < 1024; ++m) {
            int sum = 0;
            for (int i = 0; i < 10; ++i) if (m & (1<<i)) sum += w[i];
            if (sum) continue;
            bool minimal = true;
            for (int a : atoms) if ((a & m) == a) { minimal = false; break; }
            if (minimal) atoms.push_back(m);
        }
        Page v;
        cover(1023, v);
        require(all.size() >= 4);
    }
};


using Table = array<Letter, 4>;

// Keep the all-one row and drop, per page, the block containing position 0.
// The latter rows vanish at position 0, so rank nine is equivalent to rank
// eight after removing the all-one row and column 0. Eight-row minors are
// bounded by 8^4 < 10007, a prime. The given relation precludes larger rank.
bool full_rank(const Table& t) {
    int a[12][9]{};
    for (int j = 0; j < 4; ++j)
        for (int i = 1; i < 10; ++i)
            if (t[j][i]) a[3*j + t[j][i]-1][i-1] = 1;
    int rank = 0;
    for (int c = 0; c < 9; ++c) {
        int k = rank;
        while (k < 12 && !a[k][c]) ++k;
        if (k == 12) continue;
        swap(a[k], a[rank]);
        for (int i = rank+1; i < 12; ++i) if (a[i][c]) {
            int q = a[i][c];
            for (int j = c; j < 9; ++j)
                a[i][j] = (a[i][j]*a[rank][c] - q*a[rank][j]) % 10007;
        }
        ++rank;
    }
    return rank == 8;
}

struct Witness {
    const Weight& w;
    const Table& t;
    Weight remaining{};
    int stock[4][4]{}, stack[4][256]{}, height[4]{}, word[256]{};
    int length = 0, first = 0, calls = 0;

    Witness(const Weight& weights, const Table& table) : w(weights), t(table) {
        for (int i = 0; i < 10; ++i) {
            remaining[i] = abs(w[i]);
            length += remaining[i];
            if (w[i] <= 0) continue;
            if (w[first] < 0 || w[first] > w[i]) first = i;
            for (int j = 0; j < 4; ++j) stock[j][t[j][i]] += w[i];
        }
        require(length <= 256);
    }

    // One push consumes one of the available pairs. Prefer rows which
    // shorten many stacks. These heuristics affect only the search time.
    bool find(int pos) {
        require(++calls < 1000000);
        if (pos == length) return true;
        pair<int,int> options[10];
        int n = 0;
        for (int i = 0; i < 10; ++i) {
            if (!remaining[i] || (w[i] < 0) != (pos%2 != 0)) continue;
            if (!pos && i != first) continue;
            bool ok = true;
            int gain = 0;
            for (int j = 0; j < 4; ++j) {
                int x = t[j][i];
                if (height[j] && stack[j][height[j]-1] == x) gain += 1+height[j];
                else if (!stock[j][x]) ok = false;
            }
            if (ok) options[n++] = {-gain, i};
        }
        require(n <= 6);
        for (int k = 0; k < n; ++k) {
            swap(options[k], *min_element(options+k, options+n));
            int i = options[k].second;
            --remaining[i];
            word[pos] = i;
            int popped = 0;
            for (int j = 0; j < 4; ++j) {
                int x = t[j][i];
                if (height[j] && stack[j][height[j]-1] == x) {
                    --height[j];
                    popped |= 1<<j;
                } else {
                    --stock[j][x];
                    stack[j][height[j]++] = x;
                }
            }
            if (find(pos+1)) return true;
            ++remaining[i];
            for (int j = 0; j < 4; ++j) {
                int x = t[j][i];
                if (popped & (1<<j)) stack[j][height[j]++] = x;
                else { --height[j]; ++stock[j][x]; }
            }
        }
        return false;
    }

    // Independently check the signed count and delete adjacent pairs.
    void verify() const {
        Weight count{};
        for (int k = 0; k < length; ++k) count[word[k]] += k%2 ? -1 : 1;
        require(count == w);
        for (auto& page : t) {
            vector<int> v;
            for (int k = 0; k < length; ++k) v.push_back(page[word[k]]);
            while (!v.empty()) {
                auto it = adjacent_find(v.begin(), v.end());
                require(it != v.end());
                v.erase(it, it+2);
            }
        }
    }
};

struct Counts {
    long long weights = 0, tuples = 0, full = 0;
    int longest = 0, largest_search = 0;

    void show() {
        cout << "Weights " << weights << ", tuples " << tuples << ", rank-nine " << full
             << ", max length " << longest << ", max search " << largest_search << endl;
    }
};


struct Enumeration {
    const Weight& w;
    const bool uniform;
    Counts& counts;
    vector<Page> pages;
    vector<Letter> labels;
    vector<vector<int>> symmetries;
    set<int> first_images;
    Letter perm{};
    array<int, 4> chosen{};

    int image(const Page& p) const {
        Page transformed;
        for (int a : p) {
            int b = 0;
            for (int i = 0; i < 10; ++i) if (a & (1<<i)) b |= 1<<perm[i];
            transformed.push_back(b);
        }
        sort(transformed.begin(), transformed.end());
        auto it = lower_bound(pages.begin(), pages.end(), transformed);
        require(it != pages.end() && *it == transformed);
        return int(it - pages.begin());
    }

    void permutations(int sign, int index, int used) {
        if (index == 10) {
            if (uniform) {
                int first = image(pages[0]);
                first_images.insert(first);
                if (first) return;
            }
            vector<int> g;
            for (auto& p : pages) g.push_back(image(p));
            symmetries.push_back(g);
            return;
        }
        for (int i = 0; i < 10; ++i) if (!(used & (1<<i)) && w[i] == sign*w[index]) {
            perm[index] = i;
            permutations(sign, index+1, used | (1<<i));
        }
    }

    // A smaller sorted image of a prefix forces a smaller full image.
    template<int n>
    bool canonical() const {
        for (auto& g : symmetries) {
            array<int, n> v{};
            for (int i = 0; i < n; ++i) v[i] = g[chosen[i]];
            sort(v.begin(), v.end());
            if (lexicographical_compare(v.begin(), v.end(), chosen.begin(), chosen.begin()+n))
                return false;
        }
        return true;
    }

    template<int level>
    void visit(int first) {
        if constexpr (level == 4) {
            ++counts.tuples;
            Table table{};
            for (int j = 0; j < 4; ++j) table[j] = labels[chosen[j]];
            if (!full_rank(table)) return;
            ++counts.full;
            Witness proof(w, table);
            require(proof.find(0));
            proof.verify();
            counts.longest = max(counts.longest, proof.length);
            counts.largest_search = max(counts.largest_search, proof.calls);
        } else {
            for (int i = first; i <= int(pages.size())-(4-level); ++i) {
                if (!level && uniform && i > 0) break;
                chosen[level] = i;
                if (canonical<level+1>()) visit<level+1>(i+1);
            }
        }
    }

    Enumeration(const Weight& weight, bool same, Counts& stats)
        : w(weight), uniform(same), counts(stats) {
        ++counts.weights;
        Refinements list(w);
        pages.assign(list.all.begin(), list.all.end());
        for (auto& p : pages) {
            Letter r{};
            int next = 0, rest = 1023;
            while (rest) {
                int bit = rest & -rest;
                int a = *find_if(p.begin(), p.end(), [bit](int b){ return b & bit; });
                for (int i = 0; i < 10; ++i) if (a & (1<<i)) r[i] = next;
                rest ^= a;
                ++next;
            }
            require(next <= 4 && !r[0]);
            labels.push_back(r);
        }
        permutations(1, 0, 0);
        permutations(-1, 0, 0);
        if (uniform) require(first_images.size() == pages.size());
        visit<0>(0);
    }
};
}  // namespace

int main() {
    Candidates c;
    c.run();
    cout << "Weight pool: " << c.pool.size() << endl;
    Counts ordinary, equal;
    for (auto& w : c.pool) {
        bool same = all_of(w.begin(), w.end(), [](int x){ return abs(x) == 1; });
        Enumeration check(w, same, same ? equal : ordinary);
    }
    ordinary.show();
    equal.show();
}
