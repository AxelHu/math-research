// Frobenius sieve for degree twelve and thirteen. See README.
// Standard input: the output of prepare.py. Build with assertions enabled.
constexpr int D = D0, P = D == 6 ? 13 : 19, SGN = D == 6 ? -1 : 1;
static_assert(D == 6 || D == 7);
#include "frobenius.hpp"

namespace quadrics {
using Code=array<int,10>;
vector<Code> group;
int ix[1024][10][12], gap[1024][10];
int pp[12];
vector<Code> perms, offset0;

// Store shifts on the ten quadratic monomials (exponents base 2 mod 12).
// gap[m][i] is the period still available at i while the shifts vanish
// on m. ix supplies one witness for each available residue.
void prepare(){
 int v=1;
 for(int i=0;i<12;++i){pp[i]=v;v=2*v%13;}
 for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int c=0;c<6;c++)for(int s=0;s<12;s++){
    M h={0,a,b,c};
    Code z;
    for(int j=0;j<10;++j) z[j]=(s+2*inner_product(Q[j].begin(),Q[j].end(),h.begin(),0))%12;
    group.push_back(z);
 }
 for(int m=0;m<1024;++m){
    for(int i=0;i<10;++i){
       gap[m][i]=12;
       for(int j=0;j<12;++j)ix[m][i][j]=-1;
    }
    for(int g=0;g<int(group.size());++g){
       bool ok=true;
       for(int j=0;j<10;++j)if((m>>j&1)&&group[g][j]){ok=false;break;}
       if(!ok)continue;
       for(int j=0;j<10;++j){
          int t=group[g][j];if(t && t<gap[m][j])gap[m][j]=t;
          ix[m][j][t]=g;
       }
    }
    for(int i=0;i<10;++i)for(int j=0;j<12;++j)assert((j%gap[m][i]==0)==(ix[m][i][j]>=0));
 }
 M perm={0,1,2,3};
 do{
    Code I,H;
    for(int j=0;j<10;++j){
       M w;
       int h=0;
       for(int l=0;l<4;++l){w[perm[l]]=Q[j][l];h+=Q[j][l]*(int(perm[l]>=2)-int(l>=2));}
       I[j]=find(Q.begin(),Q.end(),w)-Q.begin();
       H[j]=(h+12)%12;
    }
    perms.push_back(I);offset0.push_back(H);
 }while(next_permutation(perm.begin(),perm.end()));
}
Code q;
// Test a diagonally normalized tuple against every nonidentity permutation.
// Each permuted tuple is again minimized on its diagonal orbit, greedily.
bool minimal(){
 for(int i=1;i<24;++i){
    int m=0;Code h=offset0[i];
    for(int j=0;j<10;++j){
       int t=q[perms[i][j]];
       if(t<0){ if(q[j]>=0)return false;continue; }
       if(q[j]<0)break;
       t=(t+h[j])%12;
       int u=t%gap[m][j];
       if(u<q[j])return false;
       if(u>q[j])break;
       int g=ix[m][j][(12+u-t)%12];assert(g>=0);
       for(int l=j+1;l<10;++l)h[l]+=group[g][l];
       m|=1<<j;
    }
 }
 return true;
}
long long num,yes,all0;int seg,tot;
// Emit each diagonally normalized nonzero tuple once (zero code = -1).
void rec(int j,int m){
 if(j==10){
    if(!m)return;
    ++all0;
    if(!minimal())return;
    if(num++%tot!=seg)return;
    vector<int> w;
    for(int z:q)w.push_back(z<0?0:pp[z]);
    if(test(w))++yes;

    return;
 }
 q[j]=-1;rec(j+1,m);
 for(int t=0;t<gap[m][j];++t){q[j]=t;rec(j+1,m|(1<<j));}
}
}  // namespace quadrics

int main(int argc, char** argv) {
    // Shard s of n, zero-based. Mode 1 is the full sextic quadric system.
    assert(argc == 4);
    int mode = atoi(argv[1]), s = atoi(argv[2]), n = atoi(argv[3]);
    assert(0 <= s && s < n && n < 100000);
    factors_in();
    if (mode == 0) systems(s,n);
    else {
        assert(mode == 1 && D == 6);
        K=2; cls=6; precomp();
        quadrics::prepare();
        quadrics::seg=s;
        quadrics::tot=n;
        quadrics::rec(0,0);
        cerr << "quadric total " << quadrics::num
             << ", retained " << quadrics::yes
             << ", diagonal " << quadrics::all0 << '\n';
    }
    assert(cin);
}
