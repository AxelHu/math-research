// Enumerate partitions of F_p minus {0,1} into the root sets of P,Q,R
// of degree m = (p-2)/3 with P+Q=R. Normalize R monic with root 2.
// Leading coefficients are recovered exactly in verify.py.
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Mask = unsigned;
constexpr int bound = 30;

struct Pencils {
    int p;
    int m;
    int count = 0;
    std::array<int, bound> inverse{};

    explicit Pencils(int prime) : p(prime), m((prime - 2) / 3) {
        assert(p >= 5 && p < bound && 3*m == p-2);
        for (int i = 1; i < p; ++i) {
            for (int j = 1; j < p; ++j) {
                if (i*j % p == 1) inverse[i] = j;
            }
            assert(inverse[i] != 0);
        }
    }

    void check(Mask roots) {
        // Use the first m+1 remaining samples for interpolation. Each value
        // is either zero or R(t). Force the first one to be zero to remove
        // the exchange symmetry between P and Q.
        std::vector<int> samples;
        std::array<int, bound> values{};
        for (int t = 2; t < p; ++t) {
            if (roots & (1u << t)) continue;
            samples.push_back(t);
            int value = 1;
            for (int z = 2; z < p; ++z) {
                if (roots & (1u << z)) value = value*(t-z+p) % p;
            }
            values[t] = value;
        }
        assert(int(samples.size()) == 2*m);

        // Lagrange contributions of nonzero choices to the remaining nodes.
        int weight[bound][bound];
        for (int j = m+1; j < 2*m; ++j) {
            const int t = samples[j];
            for (int i = 1; i <= m; ++i) {
                const int r = samples[i];
                int c = values[r];
                for (int k = 0; k <= m; ++k) {
                    if (k == i) continue;
                    const int z = samples[k];
                    c = c*(t-z+p) % p * inverse[(r-z+p)%p] % p;
                }
                weight[j][i] = c;
            }
        }

        for (Mask mask = 2; mask < (1u << (m+1)); mask += 2) {
            Mask nonzero = mask;
            bool consistent = true;
            for (int j = m+1; j < 2*m; ++j) {
                int value = 0;
                for (Mask bits = mask; bits; bits &= bits-1) {
                    value += weight[j][__builtin_ctz(bits)];
                }
                value %= p;
                if (value == values[samples[j]]) {
                    nonzero |= 1u << j;
                } else if (value != 0) {
                    consistent = false;
                    break;
                }
            }
            if (!consistent) continue;
            assert(__builtin_popcount(nonzero) == m);
            ++count;
            std::printf("%d", p);
            for (int i = 2; i < p; ++i) {
                if (roots & (1u << i)) std::printf(" %d", i);
            }
            for (Mask bit : {0u,1u}) {
                for (int i = 0; i < 2*m; ++i) {
                    if (((nonzero >> i)&1u) == bit) std::printf(" %d", samples[i]);
                }
            }
            std::puts("");
        }
    }

    void choose(Mask roots, int first, int left) {
        if (left == 0) {
            check(roots);
            return;
        }
        for (int i = first; i+left <= p; ++i) {
            choose(roots | (1u << i), i+1, left-1);
        }
    }
};

int main(int argc, char** argv) {
    for (int i = 1; i < argc; ++i) {
        Pencils instance(std::atoi(argv[i]));
        instance.choose(1u << 2, 3, instance.m-1);
        std::fprintf(stderr, "%d -> %d partitions\n", instance.p, instance.count);
    }
}
