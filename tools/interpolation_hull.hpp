// Certificates in the coordinatewise downward closure of a convex hull.
// All accepted inequalities are checked in integer arithmetic. The search
// uses doubles only to propose small sets of vertices and barycentric weights.
#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace height {
using Integer = std::int64_t;
using Wide = __int128_t;
constexpr Integer grid = 1000000000;
constexpr Integer mass = 10000000000;
constexpr Integer cap = 10000 * grid;

inline Integer round_up(Wide numerator, Wide denominator) {
    if (denominator <= 0 || numerator < 0 || numerator > Wide(cap) * denominator)
        throw std::logic_error("coordinate out of range");
    return Integer((numerator + denominator - 1) / denominator);
}

template<int n>
class Hull {
public:
    using Point = std::array<Integer, n>;

private:
    using Row = std::array<double, n>;
    using Indices = std::array<int, n>;

    std::vector<Point> vertices;
    std::vector<Row> normals;
    Indices best{};  // Index attaining each coordinate maximum.

    static Row normalize(const Point& v) {
        Row r;
        for (int i = 0; i < n; ++i) r[i] = double(v[i]) / grid;
        return r;
    }

    static double dot(const Row& x, const Row& y) {
        double result = 0;
        for (int i = 0; i < n; ++i) result += x[i] * y[i];
        return result;
    }

    static bool dominates(const Point& u, const Point& v) {
        for (int i = 0; i < n; ++i)
            if (u[i] < v[i]) return false;
        return true;
    }

    // A search tree for a prefix of the vertices. Recent additions are
    // checked separately. No box is itself used as a covering vertex.
    struct Box {
        Point high{};
        Row upper{};
        int first, last;
        int left = -1, right = -1;
    };
    std::vector<int> order;
    std::vector<Box> tree;

    int build(int first, int last) {
        Box box;
        box.first = first;
        box.last = last;
        Point low = vertices[order[first]];
        for (int j = first; j < last; ++j) {
            const auto& x = vertices[order[j]];
            for (int i = 0; i < n; ++i) {
                box.high[i] = std::max(box.high[i], x[i]);
                low[i] = std::min(low[i], x[i]);
            }
        }
        box.upper = normalize(box.high);
        if (last - first > 32) {
            int split = 0;
            double widest = 0;
            for (int i = 0; i < n; ++i) {
                double width = double(box.high[i] - low[i]) / vertices[best[i]][i];
                if (width > widest) {
                    widest = width;
                    split = i;
                }
            }
            int mid = (first + last) / 2;
            std::nth_element(order.begin() + first, order.begin() + mid, order.begin() + last,
                [&](int i, int j) { return vertices[i][split] > vertices[j][split]; });
            box.left = build(first, mid);
            box.right = build(mid, last);
        }
        tree.push_back(box);
        return int(tree.size()) - 1;
    }

    void refresh() {
        if (vertices.size() < order.size() + std::max(std::size_t(128), order.size() / 13))
            return;
        order.resize(vertices.size());
        std::iota(order.begin(), order.end(), 0);
        tree.clear();
        build(0, int(order.size()));
    }

    bool lookup(int index, const Point& v) const {
        const auto& box = tree[index];
        if (!dominates(box.high, v)) return false;
        if (box.left >= 0) return lookup(box.left, v) || lookup(box.right, v);
        for (int j = box.first; j < box.last; ++j)
            if (dominates(vertices[order[j]], v)) return true;
        return false;
    }

    // Suggest the next vertex to add to the small LP.
    void price(int index, const Row& x, double& value, int& id) const {
        const auto& box = tree[index];
        if (box.left < 0) {
            for (int j = box.first; j < box.last; ++j) {
                int k = order[j];
                double score = dot(normals[k], x);
                if (score > value) {
                    value = score;
                    id = k;
                }
            }
            return;
        }
        int first = box.left, second = box.right;
        double a = dot(tree[first].upper, x), b = dot(tree[second].upper, x);
        if (a < b) {
            std::swap(a, b);
            std::swap(first, second);
        }
        if (a > value) price(first, x, value, id);
        if (b > value) price(second, x, value, id);
    }

    // Round each proposed weight up to a multiple of 1/mass. Any leftover
    // mass goes to vertex zero. This is the only LP acceptance test.
    bool exact_cover(const Point& v, const Row& objective,
                     const std::array<Row, n>& directions, const Indices& active) const {
        std::array<Wide, n> weighted{};
        Integer used = 0;
        for (int k = 0; k < n; ++k) {
            if (active[k] < 0) continue;
            double q = -dot(directions[k], objective);
            if (!std::isfinite(q) || q > 1.01) return false;
            Integer amount = Integer(std::ceil(std::max(0., q) * mass));
            used += amount;
            for (int j = 0; j < n; ++j)
                weighted[j] += Wide(vertices[active[k]][j]) * amount;
        }
        if (used > mass) return false;
        for (int j = 0; j < n; ++j) {
            weighted[j] += Wide(vertices[0][j]) * (mass - used);
            if (weighted[j] < Wide(v[j]) * mass) return false;
        }
        return true;
    }

    // Maximize <objective,x> with x >= 0 and <normal[i],x> <= 1 for
    // i in the current working set. Negative indices encode x_j >= 0.
    bool propose(const Point& v, const Row& objective,
                 const std::vector<int>& pick, Row& x) const {
        x = {};
        std::array<Row, n> dirs{};
        Indices active{};
        for (int j = 0; j < n; ++j) {
            dirs[j][j] = 1;
            active[j] = -j - 1;
        }
        for (int step = 0; step < 90; ++step) {
            int entering = -1;
            double peak = 1e-11;
            for (int i = 0; i < n; ++i) {
                double gain = dot(dirs[i], objective);
                if (gain > peak) {
                    peak = gain;
                    entering = i;
                }
            }
            if (entering < 0) return exact_cover(v, objective, dirs, active);

            Row r = dirs[entering];
            double limit = 1e50;
            int id = -1;
            for (int i = 0; i < n; ++i) {
                if (r[i] >= -1e-9) continue;
                double t = -x[i] / r[i];
                if (t < limit) {
                    limit = t;
                    id = -i - 1;
                }
            }
            for (int i : pick) {
                double slope = dot(normals[i], r);
                if (slope < 1e-9) continue;
                double t = (1 - dot(normals[i], x)) / slope;
                if (t < limit) {
                    limit = t;
                    id = i;
                }
            }
            if (limit > 1e30) return false;
            for (int i = 0; i < n; ++i) x[i] += limit * r[i];
            Row u{};
            if (id < 0) u[-id - 1] = -1;
            else u = normals[id];
            double pivot = dot(u, r);
            for (int i = 0; i < n; ++i) {
                double t = (i == entering ? 1. : dot(u, dirs[i])) / pivot;
                for (int j = 0; j < n; ++j)
                    dirs[i][j] = (i == entering ? 0. : dirs[i][j]) - t * r[j];
            }
            active[entering] = id;
        }
        return false;
    }

public:
    int size() const { return int(vertices.size()); }

    void append(const Point& v) {
        int id = size();
        for (Integer c : v)
            if (c < 0 || c > cap || (!id && !c))
                throw std::logic_error("invalid template");
        vertices.push_back(v);
        normals.push_back(normalize(v));
        for (int i = 0; i < n; ++i)
            if (v[i] > vertices[best[i]][i]) best[i] = id;
    }

    bool covers(const Point& v) {
        if (vertices.empty()) return false;
        for (int i = 0; i < n; ++i)
            if (v[i] > vertices[best[i]][i]) return false;
        if (dominates(vertices[0], v)) return true;
        refresh();
        if (!tree.empty() && lookup(int(tree.size()) - 1, v)) return true;
        for (std::size_t i = order.size(); i < vertices.size(); ++i)
            if (dominates(vertices[i], v)) return true;

        std::vector<int> pick{0};
        for (int i = 0; i < n; ++i)
            if (v[i] > vertices[0][i] &&
                std::find(pick.begin(), pick.end(), best[i]) == pick.end())
                pick.push_back(best[i]);
        Row objective = normalize(v), x;
        for (int k = 0; k < 26; ++k) {
            if (propose(v, objective, pick, x)) return true;
            double value = 1.00000000001;
            int id = -1;
            if (!tree.empty()) price(int(tree.size()) - 1, x, value, id);
            for (int j = int(order.size()); j < size(); ++j) {
                double score = dot(normals[j], x);
                if (score > value) {
                    value = score;
                    id = j;
                }
            }
            if (id < 0 || std::find(pick.begin(), pick.end(), id) != pick.end()) return false;
            pick.push_back(id);
        }
        return false;
    }
};
}  // namespace height
