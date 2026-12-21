// The unrestricted upper bound 107/10. See the README for build flags.
// A successful run expands every uncovered template and exhausts the queue.
#include "interpolation_hull.hpp"
#include "interpolation_seven.hpp"

#include <iostream>
#include <queue>
#include <utility>

namespace {
using namespace height;
using Point = Hull<14>::Point;
constexpr int classes2[] = {3, 3, 3, 2, 1, 2, 1};
constexpr int classes5[] = {3, 3, 3, 2, 1, 1, 2};

struct Update {
    int next;
    int divisor;
};

// The normalized p-adic box equals one on the named class and one
// half outside it. Class zero is the box with all seven entries one.
Ratio box(int h, int group) {
    return (h == 0 || h == group) ? Ratio(1) : Ratio(1, 2);
}

Update transition(const Basis& b, int prime_index, const int* groups, int h) {
    int group = 0;
    bool multiple = false;
    for (int j = 0; j < 7; ++j) {
        Ratio size = box(h, groups[j]);
        for (int r = 0; r < 3; ++r) {
            if (b.out[r] != j) continue;
            for (int i = 0; i < 4; ++i)
                size = std::max(size, b.gain[prime_index][r][i] * box(h, groups[b.in[i]]));
        }
        if (b.factor[prime_index] < size) throw std::logic_error("box bound");
        if (b.factor[prime_index] < size * Ratio(2)) {
            if (group && group != groups[j]) multiple = true;
            group = groups[j];
        }
    }
    return {multiple ? 0 : group, group ? 1 : 2};
}

struct Rule {
    Basis basis;
    Ratio multiplier;
    Update update[16];

    explicit Rule(const Basis& b) : basis(b) {
        multiplier = b.factor[0] * b.factor[1] * b.factor[2];
        for (int h = 0; h < 16; ++h) {
            auto a = transition(b, 0, classes2, h / 4);
            auto c = transition(b, 2, classes5, h % 4);
            update[h] = {4 * a.next + c.next, a.divisor * c.divisor};
        }
    }

    Point apply(const Point& v, int choice, int h) const {
        std::array<Wide, 14> raw;
        for (int i = 0; i < 14; ++i) raw[i] = Wide(v[i]) * basis.den;
        for (int j = 0; j < 3; ++j) {
            Wide value = 0;
            for (int i = 0; i < 4; ++i) {
                int negative = (choice >> i) & 1;
                Wide input = v[2 * basis.in[i] + negative];
                value += (negative ? -1 : 1) * basis.coeff[j][i] * input;
            }
            int k = 2 * basis.out[j] + (value < 0);
            raw[k] = std::max(raw[k], value < 0 ? -value : value);
        }
        Point result;
        Wide denominator = Wide(107) * multiplier.den * basis.den * update[h].divisor;
        for (int j = 0; j < 14; ++j)
            result[j] = round_up(raw[j] * multiplier.num * 10, denominator);
        return result;
    }
};

int flip(int group) {
    return (group == 1 || group == 2) ? 3 - group : group;
}

int mirror_state(int h) {
    return 4 * flip(h / 4) + flip(h % 4);
}

// Bit zero exchanges S and T. Bit one negates every signal.
Point transform(const Point& v, int bits) {
    Point image;
    for (int j = 0; j < 7; ++j) {
        int source = (bits & 1) ? mirror[j] : j;
        for (int k = 0; k < 2; ++k)
            image[2 * j + k] = v[2 * source + (k ^ (bits >> 1))];
    }
    return image;
}

struct Family {
    Hull<14> hull[16];
    int count = 0;

    // A template at state zero for one prime also covers all narrower
    // states for that prime. Store every allowed image at its target state.
    bool covered(Point v, int h, bool add_if_missing = false) {
        if (h > mirror_state(h)) {
            h = mirror_state(h);
            v = transform(v, 1);
        }
        v = std::max(v, transform(v, 2));
        if (h == mirror_state(h)) {
            auto original = v;
            for (int k = 1; k < 4; ++k) v = std::max(v, transform(original, k));
        }
        if (hull[h].covers(v)) return true;
        if (!add_if_missing) return false;
        ++count;
        for (int k = 0; k < 4; ++k) {
            Point image = transform(v, k);
            int source = (k & 1) ? mirror_state(h) : h;
            for (int target = 0; target < 16; ++target) {
                if (target > mirror_state(target)) continue;
                if (source % 4 && source % 4 != target % 4) continue;
                if (source / 4 && source / 4 != target / 4) continue;
                hull[target].append(image);
            }
        }
        return false;
    }
};
}  // namespace

int main() {
    std::vector<Rule> rules;
    for (const auto& b : seven_bases()) rules.emplace_back(b);
    Family family;
    Point start = {2, 2, 2, 2, 3, 3, 15, 15, 15, 15, 30, 30, 30, 30};
    for (auto& v : start) v *= grid;

    // Priorities affect processing order only. Every candidate is either
    // covered by an integer certificate or expanded along all 560 edges.
    std::priority_queue<std::pair<double, std::pair<Point, int>>> pending;
    pending.push({0, {start, 0}});
    while (!pending.empty()) {
        auto [v, h] = pending.top().second;
        pending.pop();
        if (family.covered(v, h, true)) continue;
        for (const auto& rule : rules) {
            Point envelope{};
            Point children[16];
            int next = rule.update[h].next;
            for (int s = 0; s < 16; ++s) {
                children[s] = rule.apply(v, s, h);
                for (int j = 0; j < 14; ++j)
                    envelope[j] = std::max(envelope[j], children[s][j]);
            }
            // Downward closure makes one cover of the envelope sufficient.
            if (family.covered(envelope, next)) continue;
            for (const auto& child : children) {
                if (family.covered(child, next)) continue;
                double score = 0;
                for (int j = 0; j < 14; ++j) score += double(child[j]) / start[j];
                pending.push({score, {child, next}});
            }
        }
        if (family.count % 500 == 0)
            std::cout << "templates " << family.count << ", pending " << pending.size() << std::endl;
        if (family.count > 41000) throw std::logic_error("no certificate within resource limit");
    }
    std::cout << "Certified 107/10 with " << family.count << " template orbits" << std::endl;
}
