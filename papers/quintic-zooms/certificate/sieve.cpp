// Modes 0: projective systems; 34,35: two affine systems at 7.
constexpr int D = 5, SGN = 1, P = P0;
static_assert(P == 7 || P == 11 || P == 13);
#include "../../septic-sections/certificate/frobenius.hpp"

namespace affine_systems {
vector<M> quadrics;
int sign_flip[24], perm[24][10], group_size = 0;
int b[10], powers[20][10], extra[20];

void prepare() {
    for (int i = 0; i <= 2; ++i)
        for (int j = 0; j <= 2-i; ++j)
            for (int k = 0; k <= 2-i-j; ++k)
                quadrics.push_back({i,j,k,2-i-j-k});
    M v = {0,1,2,3};
    do {
        if (cls == 34 && v[0]%2 != v[2]%2) continue;
        for (int i = 0; i < 10; ++i) {
            M z;
            for (int j = 0; j < 4; j++) z[j] = quadrics[i][v[j]];
            perm[group_size][i] = find(quadrics.begin(),quadrics.end(),z) - quadrics.begin();
        }
        sign_flip[group_size++] = cls == 34 && v[0]%2;
    } while (next_permutation(v.begin(),v.end()));
    assert(group_size == (cls == 34 ? 8 : 24));
    // All cubics W Q + R. Multiplication by W gives powers;
    // R is (x+z-y-w)*sigma_2 or sigma_3.
    for (int j = 0; j < 20; j++) {
        M z = Q[j];
        if (cls == 35 && *max_element(z.begin(),z.end()) == 1) extra[j] = 1;
        for (int l = 0; l < 4; l++) if (z[l]) {
            z[l]--;
            int t = find(quadrics.begin(),quadrics.end(),z) - quadrics.begin();
            powers[j][t]++;
            if (cls == 34 && *max_element(z.begin(),z.end()) == 1)
                extra[j] = md(extra[j] + (l%2 ? -1 : 1));
            z[l]++;
        }
    }
}

bool least() {
    for (int g = 1; g < group_size; ++g) {
        for (int j = 0; j < 10; ++j) {
            int t = b[perm[g][j]];
            if (sign_flip[g] && t) t = P-t;
            if (t < b[j]) return false;
            if (t > b[j]) break;
        }
    }
    return true;
}

void run(int s, int n) {
    assert(P == 7 && (cls == 34 || cls == 35));
    K = 3;
    precomp();
    prepare();
    int cnt = 0, yes = 0;
    vector<int> cubic(20);
    for (int z = 0; z < 282475249; ++z) { // 7^10
        int a = z;
        for (int j = 0; j < 10; j++) {
            b[j] = a%P;
            a /= P;
        }
        if (!least() || cnt++%n != s) continue;
        for (int j = 0; j < 20; ++j)
            cubic[j] = md(inner_product(b,b+10,powers[j],extra[j]));
        if (test(cubic)) ++yes;
        if ((cnt-1-s) % (n*1000000) == 0) cerr << cnt << ' ' << yes << '\n';
    }
    cerr << "total " << cls << ' ' << cnt << ' ' << yes << '\n';
}
}  // namespace affine_systems

int main(int argc, char** argv) {
    assert(argc == 4);
    cls = atoi(argv[1]);
    int s = atoi(argv[2]), n = atoi(argv[3]);
    assert(0 <= s && s < n && n <= 1000);
    factors_in();
    if (cls == 0) systems(s,n);
    else affine_systems::run(s,n);
    assert(cin);
}
