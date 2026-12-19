// Preprint 188. Binary rank lower bound for the degree-eleven transverse layer.
// Build with c++ -std=c++20 -O3 tools/check_eleven_rank.cpp -o check_eleven_rank
// A full run takes no arguments. A half-open label interval [first,stop)
// checks only involution representatives in that interval.
// Masks represent squarefree monomials, bit i marking the i-th variable.
// Rows over F_2 are lists of masks or packed bit vectors as indicated.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;

using Mask = uint64_t;
using Poly = vector<Mask>;
constexpr int labelCount = 99;
constexpr int variables = 55;
constexpr Mask mark = Mask{1} << (variables - 1);
constexpr Mask vbit = 1;

void require(bool value, const char *message) {
    if (!value) throw runtime_error(message);
}

int residue(int value) {
    return (value % labelCount + labelCount) % labelCount;
}

// Stopping hints only. A rank bound uses the pivots actually produced.
constexpr array<int, labelCount> quotientHint5 = {
    15889,15961,15965,15915,15822,15706,15611,15558,15569,
    15637,15786,15927,16053,16092,16071,15958,15821,15674,
    15572,15545,15647,15824,16017,16170,16234,16186,16052,
    15858,15665,15529,15541,15669,15897,16112,16284,16314,
    16241,16043,15801,15575,15479,15515,15695,15945,16178,
    16317,16325,16190,15950,15685,15505,15436,15525,15725,
    15989,16186,16300,16242,16064,15806,15586,15434,15417,
    15528,15740,15971,16145,16198,16104,15921,15712,15527,
    15427,15434,15552,15733,15937,16050,16066,15974,15838,
    15667,15532,15459,15470,15562,15715,15865,15946,15977,
    15932,15840,15716,15608,15531,15517,15573,15672,15786
};
constexpr array<int, labelCount> quotientHint6 = {
    81442,82040,82694,83189,83337,83121,82596,81916,81326,
    81033,81094,81467,82047,82608,82993,83067,82828,82335,
    81787,81345,81139,81229,81563,82054,82507,82820,82865,
    82680,82306,81910,81549,81367,81408,81667,82038,82433,
    82727,82833,82766,82553,82208,81863,81620,81567,81692,
    82014,82369,82728,82952,83030,82851,82530,82103,81767,
    81589,81667,81951,82395,82862,83227,83333,83158,82738,
    82218,81738,81510,81552,81917,82462,83069,83441,83546,
    83277,82753,82096,81585,81322,81458,81940,82609,83216,
    83587,83580,83200,82550,81851,81309,81153,81399,81996,
    82676,83270,83534,83429,82930,82249,81548,81116,81081
};

constexpr array<int, labelCount> pairedHint = {
    12224,12418,12543,12579,12508,12354,12160,11980,11869,
    11879,12045,12267,12496,12635,12674,12572,12392,12160,
    11965,11869,11941,12137,12391,12623,12760,12758,12629,
    12404,12160,11980,11949,12046,12274,12525,12751,12841,
    12809,12629,12392,12160,12039,12022,12146,12364,12604,
    12780,12841,12758,12572,12354,12185,12080,12093,12207,
    12414,12604,12751,12760,12674,12508,12347,12189,12109,
    12109,12207,12364,12525,12623,12635,12579,12473,12329,
    12198,12109,12093,12146,12274,12391,12496,12543,12540,
    12450,12329,12189,12080,12022,12046,12137,12267,12418,
    12519,12540,12473,12347,12185,12039,11949,11941,12045
};

struct Basis {
    vector<pair<int,int>> powers;
    array<int, variables> weight{}, cost{};
    array<int, labelCount> last{};

    Basis() {
        for (int i = 0; i <= 9; ++i)
            for (int j = 0; i + j <= 9 && j < 9; ++j)
                powers.emplace_back(i, j);
        powers.emplace_back(10, -1);
        require(powers.size() == variables, "basis size");
        last.fill(-1);
        for (int i = 0; i < variables; ++i) {
            auto [a,b] = powers[i];
            int c = 9 - a - b;
            weight[i] = residue(a + 11*b);
            require(last[weight[i]] == -1, "basis labels");
            last[weight[i]] = i;
            cost[i] = 11*a*a + 10*b*b + 10*c*c - 50*b;
            if (i == variables-1) cost[i] += 100000;
        }
    }
    int label(Mask m) const {
        int w = 0;
        for (; m; m &= m-1) w += weight[countr_zero(m)];
        return w % labelCount;
    }
    int score(Mask m) const {
        int s = 0;
        for (; m; m &= m-1) s += cost[countr_zero(m)];
        return s;
    }

    // All squarefree m of a given degree and label, disjoint from 'blocked'.
    // The last index is uniquely determined by the remaining label.
    template<class Func>
    void enumerate(int d, int w, Mask blocked, const Func &emit) const {
        auto visit = [&](auto &&self, int lo, int r, int target, Mask used) -> void {
            if (r == 1) {
                int i = last[target];
                if (i >= lo && !(blocked & (Mask{1} << i)))
                    emit(used | (Mask{1} << i));
                return;
            }
            for (int i = lo; i <= variables-r; ++i) {
                Mask bit = Mask{1} << i;
                if (!(blocked & bit))
                    self(self, i+1, r-1, residue(target-weight[i]), used | bit);
            }
        };
        visit(visit, 0, d, w, 0);
    }

    // Clear y in degree nine and reduce x^11 = -y^10 z - y z^10.
    // Each mixed coefficient is +/-2. Its sign disappears after division
    // by two and reduction. Combining equal square rows gives the XOR
    // of their mixed terms, represented by concatenation of the lists.
    vector<Poly> quadrics() const {
        struct Row { int square = -1; Poly terms; };
        map<pair<int,int>,Row> rows;
        for (int i = 0; i < variables; ++i) {
            for (int j = i; j < variables; ++j) {
                int a = powers[i].first + powers[j].first;
                int b = powers[i].second + powers[j].second + 2;
                auto include = [&](int x, int y) {
                    auto &row = rows[{x,y}];
                    if (i == j) {
                        require(row.square == -1, "two squares");
                        row.square = i;
                    } else {
                        row.terms.push_back((Mask{1} << i) | (Mask{1} << j));
                    }
                };
                if (a < 11) include(a,b);
                else {
                    include(a-11,b+1);
                    include(a-11,b+10);
                }
            }
        }
        require(rows.size() == 154, "coefficient count");
        map<int,Poly> squares;
        vector<Poly> result;
        for (auto &[power, row] : rows) {
            if (row.square < 0) result.push_back(row.terms);
            else if (squares.contains(row.square)) {
                auto &pivot = squares.at(row.square);
                row.terms.insert(row.terms.end(), pivot.begin(), pivot.end());
                result.push_back(row.terms);
            } else squares[row.square] = row.terms;
        }
        require(squares.size() == 55 && result.size() == 99, "binary quadratic count");
        for (const Poly &q : result) {
            require(!q.empty(), "empty coefficient");
            for (Mask m : q) require(label(m) == label(q.front()), "mixed labels");
        }
        return result;
    }
};

// All terms belong to the ideal as a single polynomial. The head leads
// in increasing additive cost, breaking ties by decreasing integer mask.
struct Rule {
    Mask head;
    int weight;
    int size;
    Poly terms;
};

struct Pair {
    int left, right;
    Mask lcm;
    int cost;
};

struct Statistics {
    int width = 0, prior = 0, fresh = 0;
    Statistics &operator+=(const Statistics &b) {
        width += b.width;
        prior += b.prior;
        fresh += b.fresh;
        return *this;
    }
};

struct Packed {
    vector<Mask> bits;
    explicit Packed(int n) : bits((n+63)/64) {}
    void toggle(int i) { bits[i/64] ^= Mask{1} << (i%64); }
    template<class Func>
    void extract(int lo, const Func &emit) {
        for (int j = lo; j < int(bits.size()); ++j) {
            for (Mask word = bits[j]; word; word &= word-1)
                emit(64*j + countr_zero(word));
            bits[j] = 0;
        }
    }
};

// A block is indexed by all but the last variable of a squarefree monomial.
// Given the weight, the omitted variable is unique. Use the colex rank of
// the remaining subset, with a final exact mask check for every lookup.
struct Columns {
    array<array<int,7>,65> choose{};
    vector<int> table;
    const vector<Mask> &masks;
    int d;
    Columns(const vector<Mask> &m, int degree) : masks(m), d(degree) {
        for (int i=0; i<=55; ++i) {
            choose[i][0] = 1;
            for (int k=1; i>0 && k<=6; ++k)
                choose[i][k] = choose[i-1][k]+choose[i-1][k-1];
        }
        table.assign(choose[55][d-1],-1);
    }
    int slot(Mask m) const {
        if ((m >> variables) || popcount(m) != d)
            throw runtime_error("column degree");
        int key = 0;
        if (d == 6) {
            key += countr_zero(m);
            m &= m-1;
            key += choose[countr_zero(m)][2];
            m &= m-1;
            key += choose[countr_zero(m)][3];
            m &= m-1;
            key += choose[countr_zero(m)][4];
            m &= m-1;
            key += choose[countr_zero(m)][5];
        } else {
            for (int j=1; j<d; ++j) {
                key += choose[countr_zero(m)][j];
                m &= m-1;
            }
        }
        return key;
    }
    void emplace(Mask m, int i) {
        int &entry = table.at(slot(m));
        require(entry == -1,"colex collision");
        entry = i;
    }
    int at(Mask m) const {
        int i = table[slot(m)];
        if (i < 0 || masks[i] != m) throw runtime_error("column not found");
        return i;
    }
};

struct Block {
    const Basis &basis;
    const vector<Rule> &rules;
    int d, w;
    vector<Mask> monomials;
    Columns index;
    vector<int> assignment;
    vector<vector<int>> rows;
    Statistics totals;
    vector<Rule> discovered;
    vector<vector<Mask>> dense;
    vector<int> locator;

    Block(const Basis &b, const vector<Rule> &lower, int deg, int label)
        : basis(b), rules(lower), d(deg), w(label), index(monomials,deg) {
        vector<pair<int,Mask>> order;
        basis.enumerate(d, w, 0, [&](Mask m) {order.emplace_back(basis.score(m), ~m);});
        sort(order.begin(), order.end());
        monomials.reserve(order.size());
        for (auto [score, inverse] : order) {
            index.emplace(~inverse, monomials.size());
            monomials.push_back(~inverse);
        }
        totals.width = monomials.size();
        assignment.assign(totals.width, -1);
        if (d <= 5) {
            rows.resize(totals.width);
            locator.assign(totals.width, -1);
        }
    }

    // Choose a short inherited row at each leading mask divisible by an
    // earlier head.  All these products are triangular in the global order.
    void prepare(const vector<int> &byLength) {
        for (int ri : byLength) {
            auto &r = rules[ri];
            basis.enumerate(d-r.size, residue(w-r.weight), r.head, [&](Mask t) {
                int i = index.at(t | r.head);
                if (assignment[i] < 0) {
                    assignment[i] = ri;
                    ++totals.prior;
                }
            });
        }
    }

    void expand(int i) {
        auto &row = rows[i];
        auto &r = rules[assignment[i]];
        Mask t = monomials[i] ^ r.head;
        for (Mask m : r.terms)
            if (!(t & m)) {
                int j = index.at(t | m);
                require(j >= i, "non-triangular lift");
                row.push_back(j);
            }
    }

    void reduce(Packed &v) {
        for (int word = 0; word < int(v.bits.size()); ++word) {
            while (v.bits[word]) {
                int i = 64*word + countr_zero(v.bits[word]);
                if (assignment[i] < 0) {
                    Rule r{monomials[i], w, d, {}};
                    if (d >= 5) {
                        locator[i] = dense.size();
                        dense.push_back(v.bits);
                    }
                    v.extract(word, [&](int j) {
                        rows[i].push_back(j);
                        r.terms.push_back(monomials[j]);
                    });
                    assignment[i] = int(rules.size()) + int(discovered.size());
                    ++totals.fresh;
                    discovered.push_back(move(r));
                    return;
                }
                if (locator[i] >= 0) {
                    const auto &a = dense[locator[i]];
                    for (int k = word; k < int(a.size()); ++k) v.bits[k] ^= a[k];
                } else {
                    if (rows[i].empty()) expand(i);
                    for (int j : rows[i]) v.toggle(j);
                }
            }
        }
    }

    void solve(const vector<Pair> &candidates, int64_t expected) {
        Packed v(totals.width);
        auto product = [&](int ri, Mask t) {
            if (ri < 0) return;
            for (Mask m : rules[ri].terms)
                if (!(m & t)) v.toggle(index.at(m | t));
        };
        if (d == 2) {
            for (auto &q : basis.quadrics()) {
                if (basis.label(q.front()) != w) continue;
                for (Mask m : q) v.toggle(index.at(m));
                reduce(v);
            }
        }
        for (auto &p : candidates) {
            if (expected >= 0 && totals.width-totals.prior-totals.fresh <= expected)
                break;
            if (p.right < 0) product(p.left,p.lcm);
            else {
                product(p.left,p.lcm ^ rules[p.left].head);
                product(p.right,p.lcm ^ rules[p.right].head);
            }
            reduce(v);
        }
    }
};

using Groups = array<vector<Pair>, labelCount>;

// Every candidate is either a multiple of an earlier row or the sum of
// two multiples with matching leading monomial. Completeness is unnecessary.
Groups critical(const Basis &basis, const vector<Rule> &rules, int d) {
    Groups groups;
    for (int i = 0; i < int(rules.size()); ++i) {
        auto &u = rules[i];
        if (u.size == d-1)
            for (Mask m = u.head; m; m &= m-1) {
                Mask bit = m & -m;
                int w = residue(u.weight+basis.label(bit));
                groups[w].push_back({i,-1,bit,int(u.terms.size())});
            }
        for (int j = 0; j < i; ++j) {
            auto &v = rules[j];
            if (!(u.head & v.head)) continue;
            Mask lcm = u.head | v.head;
            if (popcount(lcm) != d) continue;
            int w = basis.label(lcm);
            groups[w].push_back({i,j,lcm,int(u.terms.size()+v.terms.size())});
        }
    }
    for (auto &group : groups)
        sort(group.begin(),group.end(),[](const Pair &a,const Pair &b) {
            return tie(a.cost,a.lcm,a.left,a.right) < tie(b.cost,b.lcm,b.left,b.right);
        });
    if (d == 6) for (auto &seq : groups) {
        // Shuffling the longer rows avoids processing many very similar ones.
        uint64_t s = 188;
        const size_t start = 1250;
        for (size_t i = seq.size(); i > start+1; --i) {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            swap(seq[i-1],seq[start + s % (i-start)]);
        }
    }
    return groups;
}

// Project the quotient by selected triangular rows to a small binary space.
// The lower bound uses the measured rank of the projected rows only.
struct Compression {
    int words;
    int rank = 0;
    Mask state;
    vector<Mask> pivots;
    vector<Mask> scratch;
    explicit Compression(int need)
        : words((need+63)/64 + 1), state(188), pivots(64*words*words), scratch(words) {}

    // A fixed stream of words for the free columns. The proof does not
    // require independence, a distributional hypothesis or a lucky draw.
    Mask next() {
        Mask z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    void assign(Mask *v) {
        for (int k=0; k<words; ++k) v[k] = next();
    }
    void add(Mask *dest, const Mask *src) const {
        for (int k=0; k<words; ++k) dest[k] ^= src[k];
    }
    void consume() {
        for (int i=0; i<words; ++i) {
            while (scratch[i]) {
                int lead = i*64+countr_zero(scratch[i]);
                Mask *p = pivots.data()+lead*words;
                if (!p[i]) {
                    copy(scratch.begin()+i,scratch.end(),p+i);
                    fill(scratch.begin()+i,scratch.end(),0);
                    ++rank;
                    return;
                }
                for (int k=i; k<words; ++k) scratch[k] ^= p[k];
            }
        }
    }
};

struct Projection {
    Compression &test;
    vector<Mask> images;
    Projection(Compression &t, size_t n) : test(t), images(n*t.words) {}
    Mask *row(int i) {return images.data()+i*test.words;}

    void lift(Mask *v, const Block &block, int i) {
        auto &rule = block.rules[block.assignment[i]];
        const Mask current = block.monomials[i];
        Mask t = current ^ rule.head;
        require((t & rule.head) == 0 && rule.terms.front() == rule.head, "lead term");
        for (size_t k=1; k<rule.terms.size(); ++k) {
            Mask m = rule.terms[k];
            if (m & t) continue;
            int j = block.index.at(m | t);
            require(j > i, "substitution must be triangular");
            test.add(v,row(j));
        }
    }
    void solve(const Block &block, bool copied) {
        for (int i = int(block.monomials.size())-1; i>=0; --i) {
            if (copied && (block.monomials[i] & mark)) continue;
            if (block.assignment[i] < 0) test.assign(row(i));
            else lift(row(i),block,i);
        }
    }
    void evaluate(const Block &block, const vector<Pair> &pairs, int goal) {
        auto product = [&](int ri, Mask t) {
            for (Mask m : block.rules[ri].terms)
                if (!(m & t)) {
                    test.add(test.scratch.data(),row(block.index.at(m | t)));
                }
        };
        for (auto &probe : pairs) {
            if (test.rank >= goal) break;
            if (probe.right < 0) product(probe.left,probe.lcm);
            else {
                product(probe.left,probe.lcm ^ block.rules[probe.left].head);
                product(probe.right,probe.lcm ^ block.rules[probe.right].head);
            }
            test.consume();
        }
    }
};

Mask reflect(const Basis &basis, Mask m) {
    require((m & mark) != 0, "expected marked column");
    // v is index zero. Adjoining a pair involving v is redundant since uv
    // is a singleton relation in both sides. Fix v in this extended pairing.
    Mask result = mark | (m & vbit);
    for (m &= ~(mark | vbit); m; m &= m-1) {
        auto [x,y] = basis.powers[countr_zero(m)];
        auto it = find(basis.powers.begin(), basis.powers.end(), pair{x,9-x-y});
        require(it != basis.powers.end(), "reflection");
        result |= Mask{1} << (it-basis.powers.begin());
    }
    return result;
}

// The independent initial rows are the inherited rows of B, the paired
// rows, and the inherited rows of A with unmarked heads. The projection
// kills all of them, so each projected pivot counts as an extra row.
pair<int,int> certify(const Basis &basis, const vector<Rule> &rules, const vector<int> &byLength,
                     const Groups &sixth, int focus) {
    int partner = residue(-10*focus);
    int u = residue(focus-1), v = residue(partner-1);
    Block A(basis,rules,6,u), B(basis,rules,6,v);
    A.prepare(byLength);
    B.prepare(byLength);
    int common = 0, markedInherited = 0;
    for (int i=0; i<int(A.monomials.size()); ++i) {
        if (!(A.monomials[i] & mark)) continue;
        ++common;
        if (A.assignment[i] >= 0) ++markedInherited;
    }
    auto countMarked = [](Mask m) {return bool(m & mark);};
    require(common == count_if(B.monomials.begin(),B.monomials.end(),countMarked),
            "incompatible numbers of marked columns");
    require(any_of(rules.begin(),rules.end(),[](const Rule &r) {
        return r.head == (mark | vbit) && r.terms.size() == 1;
    }), "uv singleton");
    int base = A.totals.prior - markedInherited + B.totals.prior + common;
    int goal = A.totals.width + B.totals.width - quotientHint6[u] - quotientHint6[v]
             + pairedHint[focus];
    int need = goal-base;
    require(need >= 0 && need < 6000, "projection size");
    Compression test(need);
    Projection pa(test,A.totals.width);
    {
        Projection pb(test,B.totals.width);
        pb.solve(B,false);
        for (int i=0; i<int(A.monomials.size()); ++i) {
            Mask m = A.monomials[i];
            if (m & mark) {
                int j = B.index.at(reflect(basis,m));
                copy_n(pb.row(j),test.words,pa.row(i));
            }
        }
        pb.evaluate(B,sixth[v],min<int>(need,B.totals.width-B.totals.prior-quotientHint6[v]));
    }
    pa.solve(A,true);
    // Test the omitted rows. Their inclusion in the starting basis was not assumed.
    for (int i=0; i<int(A.monomials.size()) && test.rank<need; ++i) {
        if ((A.monomials[i]&mark) && A.assignment[i]>=0) {
            test.add(test.scratch.data(),pa.row(i));
            pa.lift(test.scratch.data(),A,i);
            test.consume();
        }
    }
    if (test.rank < need) {
        pa.evaluate(A,sixth[u],need);
    }
    cout << "certificate " << focus << " " << partner << " " << base << " "
         << test.rank << " " << base+test.rank << " " << need-test.rank << endl;
    return {base + test.rank, A.totals.width + B.totals.width};
}

vector<int> orderByLength(const vector<Rule> &rules) {
    vector<int> order(rules.size());
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int i, int j) {
        if (rules[i].terms.size() != rules[j].terms.size())
            return rules[i].terms.size() < rules[j].terms.size();
        return i < j;
    });
    return order;
}

vector<Rule> lowerRules(const Basis &basis) {
    vector<Rule> rules;
    for (int d = 2; d <= 5; ++d) {
        auto groups = critical(basis, rules, d);
        auto byLength = orderByLength(rules);
        Statistics total;
        vector<Rule> newRules;
        for (int w = 0; w < labelCount; ++w) {
            Block block(basis, rules, d, w);
            block.prepare(byLength);
            block.solve(groups[w], d == 5 ? quotientHint5[w] : -1);
            total += block.totals;
            for (auto &r : block.discovered) newRules.push_back(move(r));
        }
        cout << "degree " << d << " columns " << total.width
             << " inherited " << total.prior << " new " << total.fresh << endl;
        for (auto &r : newRules) rules.push_back(move(r));
    }
    return rules;
}

int main(int argc, char **argv) try {
    require(argc == 1 || argc == 3, "usage: check_eleven_rank [first stop]");
    int first = argc == 3 ? stoi(argv[1]) : 0;
    int stop = argc == 3 ? stoi(argv[2]) : labelCount;
    require(0 <= first && first < stop && stop <= labelCount, "invalid interval");

    const Basis basis;
    auto rules = lowerRules(basis);
    auto byLength = orderByLength(rules);
    auto sixth = critical(basis, rules, 6);
    array<bool,labelCount> seen{};
    int orbits = 0;
    int64_t sum = 0;
    int64_t widths = 0;
    for (int w = first; w < stop; ++w) {
        int partner = residue(-10*w);
        if (w > partner) continue;
        require(residue(-10*partner) == w, "involution");
        require(!seen[w] && !seen[partner], "overlap");
        seen[w] = seen[partner] = true;
        int copies = w == partner ? 1 : 2;
        ++orbits;
        auto [rank, width] = certify(basis, rules, byLength, sixth, w);
        sum += copies * rank;
        widths += copies * width;
    }
    if (first != 0 || stop != labelCount) {
        cout << "Partial run. Weighted subtotal " << sum << endl;
        return 0;
    }
    require(orbits == 55 && all_of(seen.begin(), seen.end(), [](bool b) {return b;}),
            "incomplete coverage");
    require(widths == 2*28989675, "squarefree column count");
    cout << "Squarefree lower bound " << sum << endl;
    // In characteristic zero the two degree-six ideals have total dimension
    // 2*(C(60,6)-C(45,6)). The square pivots already account for
    // 2*(C(60,6)-C(55,6)) columns, leaving the following subtraction.
    constexpr int64_t baseline = 2*(28989675-8145060);
    int64_t image = sum - baseline;
    cout << "Rank lower bound on the two arrows " << image << endl;
    cout << "Upper bound on H_40 " << 1221759-image << endl;
    require(sum == 42910988 && image == 1221758, "certificate total");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
