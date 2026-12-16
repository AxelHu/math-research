// Projective systems: process classes in increasing cutting degree.
constexpr int D = 5, SGN = 1, P = P0;
static_assert(P == 7 || P == 11 || P == 13);
#include "frobenius.hpp"

int main(int argc, char **argv) {
    assert(argc == 3);
    int s = atoi(argv[1]), n = atoi(argv[2]);
    assert(0 <= s && s < n && n <= 1000);
    factors_in();
    systems(s,n);
    assert(cin);
}
