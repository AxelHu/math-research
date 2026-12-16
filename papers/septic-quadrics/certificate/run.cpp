// Complete intersections of a quadric and the Fermat septic over F_11.
// The vectorized prefilter and the independent scalar check use ascending
// monomial indices; see the README for the quotient and orbit rules.
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
constexpr int D=7, P=11, SGN=1;
#include "frobenius.hpp"
using Vec=array<int,10>;
vector<Vec> sigma;
using Word=__m256i;
using Byte=unsigned char;
struct alignas(32) Pack {
    Byte v[32]{};
    Word read() const {return _mm256_load_si256(reinterpret_cast<const Word*>(v));}
    void write(Word w){_mm256_store_si256(reinterpret_cast<Word*>(v),w);}
};
int iv[11];
Pack mult[11];
inline Word mul(Word x,int k){return _mm256_shuffle_epi8(mult[k].read(),x);}
inline Word add(Word x,Word y){return _mm256_add_epi8(x,y);}
template<int m> inline Word subif(Word x){
    return _mm256_min_epu8(x,_mm256_sub_epi8(x,_mm256_set1_epi8(m)));
}
inline Word red(Word x){return subif<11>(x);}

inline int dot(Word a,Word b) {
    Word v=_mm256_madd_epi16(_mm256_maddubs_epi16(a,b),_mm256_set1_epi16(1));
    __m128i w=_mm_add_epi32(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));
    w=_mm_add_epi32(w,_mm_srli_si128(w,8));
    return _mm_cvtsi128_si32(_mm_add_epi32(w,_mm_srli_si128(w,4)));
}
struct alignas(32) Row {
    Byte v[64]{};
    Word read(int i=0) const {return _mm256_load_si256(reinterpret_cast<const Word*>(v+i));}
    void write(int i,Word w){_mm256_store_si256(reinterpret_cast<Word*>(v+i),w);}
    int scalar(const Row &t) const {return dot(read(),t.read()) + dot(read(32),t.read(32));}
    void plus(const Row &t,int a){
        write(0,red(add(read(),mul(t.read(),a))));
        write(32,red(add(read(32),mul(t.read(32),a))));
    }
};
constexpr int N=36;
struct Mat{Row a[N];};
// Only determinants 0, 1 and -1 need further testing.
bool large_det(Mat m){
    int g=1;
    Row *a=m.a;
    for(int i=0;i<N;++i){
        if(!a[i].v[i]){
            int j=i+1;while(j<N&&!a[j].v[i])++j;
            if(j==N)return false;
            swap(a[i],a[j]);
        }
        int t=a[i].v[i];
        g=g*t%P;
        int c=P-iv[t];
        for(int l=i+1;l<N;++l)a[l].plus(a[i],a[l].v[i]*c%P);
    }
    return g!=1&&g!=P-1;
}
// Conjugate to Hessenberg form, then obtain the leading characteristic
// polynomials by last-column expansion. No division by small degrees.
Row characteristic(Mat m){
    Row *a=m.a;
    for(int i=1;i<N;++i){
        int j=i-1,r=i;
        while(r<N&&!a[r].v[j])++r;
        if(r==N)continue;
        if(i!=r){
           swap(a[i],a[r]);
           for(int h=0;h<N;++h)swap(a[h].v[i],a[h].v[r]);
        }
        int h=iv[a[i].v[j]];
        Row y{};
        for(int l=i+1;l<N;++l){
            int v=a[l].v[j]*h%P;
            y.v[l]=v;
            a[l].plus(a[i],md(-v));
        }
        y.v[i]=1;
        for(int l=0;l<N;++l)a[l].v[i]=a[l].scalar(y)%P;
    }
    Row v[N+1];v[0].v[0]=1;
    for(int i=0;i<N;++i){
        Row &w=v[i+1];memcpy(w.v+1,v[i].v,N);
        int g=P-1;
        for(int h=i;h>=0;--h){
            w.plus(v[h],g*a[h].v[i]%P);
            if(h)g=g*a[h].v[h-1]%P;
        }
    }
    return v[N];
}
bool reciprocal(const Row& poly){
    int b=0;
    while(b<N&&!poly.v[b])++b;
    int s=poly.v[b];
    if(s!=1&&s!=P-1)return false;
    for(int j=1;b+2*j<=N;++j)
        if(poly.v[b+j]!=s*poly.v[N-j]%P)return false;
    return true;
}
// A compact table for monomial powers, and two quotient bases according
// as the leading monomial is a square or a product of distinct variables.
int reindex[113*113*113];
struct Term{int h,c;};
struct Reduction{int x[10];};
struct Data {
    int free[N];
    Reduction r[56];
    vector<Term> coef[56][N];
} dataq[2];
struct PowerRule{int i[10];};
vector<PowerRule> powers[11];
void prepare(){
    K=2;cls=7;
    precomp();Fmatrix();
    assert(d==56&&Q.size()==10);
    for(int x=0;x<11;++x){
        if(x)iv[x]=inv(x);
        for(int j=0;j<11;++j)
            mult[x].v[j]=mult[x].v[j+16]=x*j%11;
    }
    M m={0,1,2,3};
    do {
        Vec a;
        for(int i=0;i<10;++i){
            M e;
            for(int j=0;j<4;++j)e[j]=Q[i][m[j]];
            a[i]=find(Q.begin(),Q.end(),e)-Q.begin();
        }
        sigma.push_back(a);
    }while(next_permutation(m.begin(),m.end()));
    // Power rules index source monomials from 1, reserving 0 for a zero term.
    for(int h=1;h<=10;++h){
        vector<M> dst;
        for(int i=0;i<=2*h;++i)for(int j=0;j<=2*h-i;++j)
        for(int k=0;k<=2*h-i-j;++k)dst.push_back({i,j,k,2*h-i-j-k});
        for(int i=0;i<(int)mon[2*h-2].size();++i)reindex[mon[2*h-2][i]]=i+1;
        for(auto e:dst){
            PowerRule z{};
            for(int i=0;i<10;++i){
                M l;for(int j=0;j<4;++j)l[j]=e[j]-Q[i][j];
                if(*min_element(l.begin(),l.end())>=0)z.i[i]=reindex[id(l[0],l[1],l[2])];
            }
            powers[h].push_back(z);
        }
    }
    assert(mon[20].size()==1771);
    for(int i=0;i<1771;++i)reindex[mon[20][i]]=i+1;
    // The ascending order of Q starts with X4^2 and X3*X4.
    for(int p=0;p<2;++p){
        Data &q=dataq[p];

        int k=0;
        for(int i=0;i<56;++i){
            M e;for(int l=0;l<4;++l)e[l]=V[i][l]-Q[p][l];
            if(*min_element(e.begin(),e.end())<1){
                q.free[k++]=i;q.r[i].x[p]=-1;
            }else{
                for(int j=p;j<10;++j){
                    M w;for(int l=0;l<4;++l)w[l]=e[l]+Q[j][l];
                    int h=find(V.begin(),V.end(),w)-V.begin();
                    assert((j==p?h==i:h>i)&&h<56);
                    q.r[i].x[j]=h;
                }
            }
        }
        assert(k==N);
        for(int i=0;i<56;++i)for(int j=0;j<N;++j)
            for(auto [h,c]:prod[i][q.free[j]])q.coef[i][j].push_back({reindex[h],c});
        for(auto &row:q.coef)for(auto &v:row)assert(v.size()<=10);
    }
}
// Sixteen simultaneous sections, using nonnegative 16-bit lanes.
inline Word plus16(Word a,Word b){return _mm256_add_epi16(a,b);}
inline Word times16(Word a,Word b){return _mm256_mullo_epi16(a,b);}
inline Word vmod(Word a){
    // 5958 * 11 = 65538. This computes floor(x/11) for x<32768.
    Word q=_mm256_mulhi_epu16(a,_mm256_set1_epi16(5958));
    return _mm256_sub_epi16(a,times16(q,_mm256_set1_epi16(11)));
}
struct alignas(32) Block{
   Word v[1772],w[1772],a[56][N];
};
bool minimal(const Vec& u){
    for(int k=1;k<24;++k){
        int a=0;
        for(int j=0;j<10;++j){
            int v=u[sigma[k][j]];
            if(!a&&v)a=iv[v];
            int c=v*a%P;
            if(c>u[j])return false;
            if(c<u[j])break;
        }
    }
    return true;
}
struct Job {
    Block b;
    Vec x[16];
    int p,cur=0;
    long long it=0, survivors=0;
    void flush(){
        if(!cur)return;
        const Data& q=dataq[p];
        Word co[10],neg[10];
        for(int i=0;i<10;++i){
            alignas(32) unsigned short t[16]{};
            for(int k=0;k<cur;++k)t[k]=x[k][i];
            co[i]=_mm256_load_si256((Word*)t);
            neg[i]=_mm256_sub_epi16(_mm256_set1_epi16(11),co[i]);
        }
        Word *a=b.v,*w=b.w;
        a[0]=w[0]=_mm256_setzero_si256();a[1]=_mm256_set1_epi16(1);
        for(int h=1;h<=10;++h){
            int n=0;
            for(auto&z:powers[h]){
                Word v=_mm256_setzero_si256();
                for(int i=0;i<10;++i)v=plus16(v,times16(co[i],a[z.i[i]]));
                w[++n]=vmod(v);
            }
            swap(a,w);
        }
        // This is the coefficient formula in the 56 x 36 rectangular basis.
        for(int i=0;i<56;++i){
            for(int j=0;j<N;++j){
                Word v=_mm256_setzero_si256();
                for(auto t:q.coef[i][j])
                    v=plus16(v,times16(a[t.h],_mm256_set1_epi16(t.c)));
                b.a[i][j]=v;
            }
        }
        // Reduce the 56 output monomials in the quotient by the quadric.
        for(int i=0;i<56;++i)if(q.r[i].x[p]>=0){
            for(int j=0;j<N;++j)b.a[i][j]=vmod(b.a[i][j]);
            for(int l=p+1;l<10;++l){
                Word *y=b.a[q.r[i].x[l]];
                for(int j=0;j<N;++j)y[j]=plus16(y[j],times16(neg[l],b.a[i][j]));
            }
        }
        Mat m[16];
        for(int i=0;i<N;++i){
            for(int j=0;j<N;++j){
                alignas(32) unsigned short u[16];
                _mm256_store_si256((Word*)u,vmod(b.a[q.free[i]][j]));
                for(int k=0;k<16;++k)m[k].a[i].v[j]=u[k];
            }
        }
        for(int k=0;k<cur;++k){
            Vec z=x[k];
            if(it>256&&large_det(m[k]))continue;
            Row r=characteristic(m[k]);
            if(it>256&&!reciprocal(r))continue;
            vector<int> y(z.begin(),z.end());
            if(test(y)){assert(reciprocal(r)&&!large_det(m[k]));++survivors;}
            for(int i=0;i<=N;++i)assert(r.v[i]==f[d][i]);
        }
        cur=0;
    }
    void add(const Vec& u){
        ++it;
        x[cur++]=u;
        if(cur==16)flush();
    }
};
long long lim=0;
int shard,shards;
const auto st=chrono::steady_clock::now();
Job job;
void report(){
    auto t=chrono::duration<double>(chrono::steady_clock::now()-st).count();
    cerr << "id "<<shard<<" T "<<t<<" tested "<<job.it<<" retained "<<job.survivors<<'\n';
}
void step(Vec &u,int i){
    if(i==10){
        if(!minimal(u))return;
        job.add(u);
        if(job.it%500000==0){report();cout.flush();}
        if(job.it==lim){job.flush();report();exit(0);}
        return;
    }
    int start=i==9?(shard+22*shards-u[7]-u[8])%shards:0;
    for(int x=start;x<11;x+=i==9?shards:1){
        u[i]=x;step(u,i+1);
    }
}
int main(int argc,char**argv){
    assert(argc==3||argc==4);
    shard=atoi(argv[1]);shards=atoi(argv[2]);lim=argc==4?atol(argv[3]):0;
    assert(0<=shard&&shard<shards);
    factors_in();prepare();
    for(int p=1;p>=0;--p){
        Vec x{};
        x[p]=1;job.p=p;
        step(x,p+1);job.flush();
    }
    report();
}
