// Check the last layer of the plane nonic in preprint 182, Section 5.
// Build: c++ -O3 -std=c++17 tools/check_nonic_rank.cpp -o check_nonic_rank
// Run:   ./check_nonic_rank
// Optional: ./check_nonic_rank first stop   (0 <= first < stop <= 63).
// A partial run reports the chosen weights only and never certifies the total.
// The curve x^9 + y^8 z + y z^8 is invariant under cyclic weights 1,9,0.
// All ranks are computed over one small prime field. Only lower bounds
// for ranks of integer matrices over the rationals are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

void require(bool ok, const char *message) {
    if (!ok) throw runtime_error(message);
}

constexpr int order = 63;
constexpr int prime = 1009;
using Code = uint32_t;
using Pair = pair<int, int>;
using Row = vector<Pair>;
using Monomial = vector<int>;

int weight(int w) {
    return (w % order + order) % order;
}

struct Section {
    int x, y;
    int z() const { return 7-x-y; }
    int character() const { return weight(x+9*y); }
    int score() const { return 11*x*x + 10*y*y + 10*z()*z(); }
};

vector<Section> basis;
vector<int> exchanged;

void sections() {
    // Degree seven, excluding y^7. The sole additional section is x^8/y.
    for (int a = 0; a <= 7; ++a)
        for (int b = 0; b <= 7-a && b < 7; ++b)
            basis.push_back({a,b});
    basis.push_back({8,-1});
    require(basis.size() == 36, "basis size");
    // Index 0 is z^7, indices 1..34 span W_0, and 35 is x^8/y.
    exchanged.assign(36, -1);
    for (int i = 1; i <= 34; ++i) {
        for (int j = 1; j <= 34; ++j)
            if (basis[i].x == basis[j].x && basis[i].y == basis[j].z())
                exchanged[i] = j;
        require(exchanged[i] != -1, "exchange failed");
        require(basis[exchanged[i]].character() == weight(-8*basis[i].character()),
                "exchange weight");
    }
    for (int i = 1; i <= 34; ++i)
        require(exchanged[exchanged[i]] == i, "exchange is not an involution");
}

struct Quad {
    int character;
    vector<array<int,3>> terms;
};

vector<Quad> relations() {
    // Clearing y in each section makes ordinary homogeneous octics.
    // Reduce their products modulo x^9 + y^8 z + y z^8, monic in x.
    map<Pair, Quad> by_coefficient;
    for (int i = 0; i < 36; ++i) {
        for (int j = i; j < 36; ++j) {
            int a = basis[i].x + basis[j].x;
            int b = basis[i].y + basis[j].y + 2;
            int c = (i == j ? 1 : 2);
            auto add = [&](int x, int y, int coeff) {
                Quad &q = by_coefficient[{x,y}];
                q.character = weight(x+9*(y-2));
                require(q.character == weight(basis[i].character() + basis[j].character()),
                        "nonhomogeneous relation");
                q.terms.push_back({i,j,coeff});
            };
            if (a < 9) add(a,b,c);
            else {
                add(a-9,b+1,-c);
                add(a-9,b+8,-c);
            }
        }
    }
    vector<Quad> result;
    for (auto &[ab,q] : by_coefficient) result.push_back(move(q));
    require(result.size() == 99, "number of coefficient quadrics");
    return result;
}

template<class Fn>
void enumerate(int first, int last, int degree, Fn emit) {
    Monomial m;
    auto visit = [&](auto &&self, int low, int w) -> void {
        if (int(m.size()) == degree) {
            emit(m,weight(w));
            return;
        }
        for (int i = low; i <= last; ++i) {
            m.push_back(i);
            self(self, i, w+basis[i].character());
            m.pop_back();
        }
    };
    visit(visit,first,0);
}

// Five indices, six bits each. We use this key only in degree five.
Code code(Monomial m) {
    require(m.size() == 5, "degree of key");
    sort(m.begin(),m.end());
    Code id = 0;
    for (int i : m) id = (id << 6) | i;
    return id;
}

struct Catalogue {
    array<vector<Monomial>,order> degree3, degree4;
    array<vector<pair<int,Code>>,order> degree5;
    vector<Quad> quadrics = relations();

    Catalogue() {
        enumerate(0,35,3,[&](const Monomial &m,int w) {degree3[w].push_back(m);});
        enumerate(1,34,4,[&](const Monomial &m,int w) {degree4[w].push_back(m);});
        enumerate(0,35,5,[&](const Monomial &m,int w) {
            int score = 0;
            for (int i : m) score += basis[i].score();
            degree5[w].push_back({score,code(m)});
        });
        for (auto &m : degree5) sort(m.begin(),m.end());
    }
};

struct Elimination {
    vector<Row> pivots;
    vector<int64_t> scratch;
    vector<int> inverse;
    int rank = 0;
    int source_rows = 0;
    explicit Elimination(int n) : pivots(n), scratch(n), inverse(prime) {
        // In any one column, each earlier pivot adds at most 1008^2
        // in absolute value. Fewer than 25,000 such updates occur,
        // so a signed 64-bit accumulator is sufficient.
        require(n > 0 && n < 25000, "unexpected block size");
        inverse[1] = 1;
        for (int i = 2; i < prime; ++i) {
            inverse[i] = prime - (prime/i)*inverse[prime%i]%prime;
            require((i*inverse[i])%prime == 1, "noninvertible divisor");
        }
    }

    void insert_row(const Row &row) {
        require(!row.empty() && is_sorted(row.begin(),row.end()), "row order");
        ++source_rows;
        int start = row.front().first, last = start;
        for (auto [col,v] : row) {
            require(abs(v) <= 2, "input coefficient");
            scratch.at(col) += v;
            last = max(last,col);
        }
        for (int j = start; j <= last; ++j) {
            if (scratch[j] == 0) continue;
            int a = int(scratch[j] % prime);
            scratch[j] = 0;
            if (a == 0) continue;
            if (a < 0) a += prime;
            Row &pivot = pivots[j];
            if (!pivot.empty()) {
                // Entry 0 is the leading unit. The current coordinate
                // is already clear, so subtract only the tail.
                for (size_t i = 1; i < pivot.size(); ++i)
                    scratch[pivot[i].first] -= a*pivot[i].second;
                last = max(last,pivot.back().first);
                continue;
            }
            pivot.push_back({j,1});
            for (int k = j+1; k <= last; ++k) {
                if (!scratch[k]) continue;
                int b = int((scratch[k] % prime)*inverse[a] % prime);
                scratch[k] = 0;
                if (b) pivot.push_back({k,b});
            }
            ++rank;
            return;
        }
    }
};

struct Block {
    unordered_map<Code,int> index;
    Block(const Catalogue &cat, int w, int offset) {
        for (auto [score,m] : cat.degree5[w])
            require(index.emplace(m,offset++).second, "repeated column");
    }
    void fill(const Catalogue &cat, int w, Elimination &e) const {
        vector<Row> rows;
        for (auto &q : cat.quadrics) {
            for (const Monomial &t : cat.degree3[weight(w-q.character)]) {
                Row row;
                for (auto [i,j,a] : q.terms) {
                    Monomial m = t;
                    m.push_back(i);
                    m.push_back(j);
                    row.push_back({index.at(code(m)),a});
                }
                sort(row.begin(),row.end());
                rows.push_back(move(row));
            }
        }
        sort(rows.begin(),rows.end(),[](const Row &a,const Row &b){
            if (a.size()!=b.size()) return a.size()<b.size();
            // This is a sparsity heuristic. It does not change the row span.
            if (a.front().first != b.front().first)
                return a.front().first > b.front().first;
            return a < b;
        });
        for (auto &r : rows) e.insert_row(r);
    }
    int lift(Monomial m,bool swap) const {
        if (swap) for (int &i:m) i = exchanged[i];
        m.push_back(35);
        return index.at(code(m));
    }
};

struct Totals {
    int columns1 = 0, columns2 = 0, rows = 0, pairs = 0;
    int rank1 = 0, rank2 = 0, augmented = 0;
};

void measure(const Catalogue &cat, int w, Totals &total) {
    int w1 = weight(w-1), w2 = weight(-8*w-1);
    Block a(cat,w1,0);
    Block b(cat,w2,int(a.index.size()));
    Elimination e(int(a.index.size()+b.index.size()));
    a.fill(cat,w1,e);
    int r1 = e.rank;
    b.fill(cat,w2,e);
    int r2 = e.rank-r1;
    for (const Monomial &m : cat.degree4[w])
        e.insert_row({{a.lift(m,false),1}, {b.lift(m,true),1}});
    int n1 = int(a.index.size());
    int n2 = int(b.index.size());
    int pairs = int(cat.degree4[w].size());
    total.columns1 += n1;
    total.columns2 += n2;
    total.rows += e.source_rows;
    total.pairs += pairs;
    total.rank1 += r1;
    total.rank2 += r2;
    total.augmented += e.rank;
    cout << w << " " << w1 << " " << w2 << " " << n1 << " " << n2
         << " " << r1 << " " << r2 << " " << e.rank << " " << pairs
         << " " << e.rank-r1-r2 << endl;
}

int main(int argc, char **argv) {
    try {
        require(argc == 1 || argc == 3, "usage: check_nonic_rank [first stop]");
        int first = argc == 3 ? stoi(argv[1]) : 0;
        int stop = argc == 3 ? stoi(argv[2]) : order;
        require(0 <= first && first < stop && stop <= order, "invalid weight interval");
        sections();
        Catalogue cat;
        Totals total;
        array<bool,order> seen1{}, seen2{};
        cout << "w w1 w2 dim1 dim2 rank1 rank2 augmented pairs increment" << endl;
        for (int w = first; w < stop; ++w) {
            int i = weight(w-1), j = weight(-8*w-1);
            require(!seen1[i] && !seen2[j], "overlapping weight blocks");
            seen1[i] = true;
            seen2[j] = true;
            measure(cat,w,total);
        }
        if (first != 0 || stop != order) {
            cout << "Partial run, no conclusion on the sum.\n";
            return 0;
        }
        // dim Sym^5(36) = C(40,5), dim Sym^3(36) = C(38,3).
        // The pairs are indexed by a basis of Sym^4(34).
        require(total.columns1 == 658008 && total.columns2 == 658008, "total columns");
        require(total.pairs == 66045, "total pairs");
        require(total.rows == 2*99*8436 + total.pairs, "total rows");
        cout << "Ranks over F_" << prime << ": " << total.rank1 << " + "
             << total.rank2 << " before adjoining pairs, " << total.augmented
             << " after adjoining pairs.\n";
        // Subtract the known characteristic-zero relation dimension, not
        // a modular estimate of it. This distinction matters for an upper bound.
        constexpr int relation_dimension = 2*(658008-98280);
        int bound = 20475 + relation_dimension - total.augmented;
        cout << "Upper bound for H_24: " << bound << "\n";
        require(total.rank1 == 559728 && total.rank2 == 559728,
                "unexpected separate modular ranks");
        require(bound == 1, "unexpected augmented rank");
        cout << "Together with H_24 >= 1, length = " << 15771484507250LL + bound << "\n";
    } catch (const exception &e) {
        cerr << e.what() << "\n";
        return 1;
    }
}
