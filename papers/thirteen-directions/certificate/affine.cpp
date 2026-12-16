#include <cstring>
// Affine cubic sieve in characteristic 7. Requires AVX2.
#include <immintrin.h>
#include <cstdint>
#include <map>
#include <chrono>
constexpr int P=7, D=5, SGN=1;
#include "frobenius.hpp"
using Word=__m256i;
constexpr int N=26;
struct alignas(32) Row {
  unsigned char t[32]{};
  Word read() const {return _mm256_load_si256(reinterpret_cast<const Word*>(t));}
  void write(Word w){_mm256_store_si256(reinterpret_cast<Word*>(t),w);}
};
struct Mat {Row a[N];};
Row mult[7]; int iv[7];
inline Word mul(Word x,int k) {return _mm256_shuffle_epi8(mult[k].read(),x);}
inline Word add(Word x,Word y){return _mm256_add_epi8(x,y);}
template<int m> inline Word subif(Word x) {
  return _mm256_min_epu8(x,_mm256_sub_epi8(x,_mm256_set1_epi8(m)));
}
inline Word mod42(Word x){return subif<7>(subif<14>(subif<28>(x)));}
inline Word mod168(Word x){return mod42(subif<56>(subif<112>(x)));}
inline int dot(Word a,Word b) {
  Word v=_mm256_madd_epi16(_mm256_maddubs_epi16(a,b),_mm256_set1_epi16(1));
  __m128i w=_mm_add_epi32(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));
  w=_mm_add_epi32(w,_mm_srli_si128(w,8));
  return _mm_cvtsi128_si32(_mm_add_epi32(w,_mm_srli_si128(w,4)));
}
inline Row characteristic(Mat M) {
  Row* A=M.a;
  for(int j=0;j<N-1;++j) {
    int i=j+1,r=i;
    while(r<N&&!A[r].t[j])++r;
    if(r==N)continue;
    if(r!=i) {
      swap(A[i],A[r]);
      for(int l=0;l<N;++l)swap(A[l].t[r],A[l].t[i]);
    }
    int h=iv[A[i].t[j]];
    Row y{};
    Word p=A[i].read();
    for(int l=i+1;l<N;++l) {
      int v=A[l].t[j]*h%7;
      y.t[l]=v;
      A[l].write(subif<7>(add(A[l].read(),mul(p,md(-v)))));
    }
    y.t[i]=1;
    Word t=y.read();
    for(int l=0;l<N;++l)A[l].t[i]=dot(t,A[l].read())%7;
  }
  Row V[N+1]; V[0].t[0]=1;
  for(int i=0;i<N;++i){
    Word w=V[i].read();
    w=_mm256_alignr_epi8(w,_mm256_permute2x128_si256(w,w,8),15);
    int g=6;
    for(int h=i;h>=0;--h){
      w=add(w,mul(V[h].read(),g*A[h].t[i]%7));
      if(h>0)g=g*A[h].t[h-1]%7;
    }
    V[i+1].write(mod168(w));
  }
  return V[N];
}
inline bool reciprocal(const Row& poly) {
  int b=0;
  while(b<N&&!poly.t[b])++b;
  int s=poly.t[b];
  if(s!=1&&s!=6)return false;
  for(int j=1;b+2*j<=N;++j)
    if(poly.t[b+j]!=s*poly.t[N-j]%7)return false;
  return true;
}
using Ten=array<int,10>;
struct Action {Ten perm;int c;};
struct Orbit {int id,idx;int H[N][35],piv[N];int B[10][20];int v[20];vector<Action> group;};
vector<Orbit> orbits;
void init() {
  factors_in(); K=3;precomp();
  assert(d==35&&Q.size()==20);
  for(int u=0;u<7;++u) {
    if(u)iv[u]=inv(u);
    for(int v=0;v<7;++v)mult[u].t[v]=mult[u].t[v+16]=(u*v)%7;
  }
  for(int q=0;q<2;++q) {
    Orbit o;
    int m;
    cin>>o.id>>m;
    assert(o.id==34+q);
    for(int i=0;i<N;++i){
      int j=0;
      for(auto &a:o.H[i])cin>>a;
      while(j<35&&!o.H[i][j])++j;
      assert(j<35&&o.H[i][j]==1);
      o.piv[i]=j;
    }
    for(auto &r:o.B)for(auto&a:r)cin>>a;
    for(int j=0;j<m;++j){
      int x,y,z,g;
      cin>>x>>y>>z>>g;
      for(auto &a:o.v)cin>>a;
      o.idx=j;
      o.group.resize(g);
      for(auto &r:o.group){
        for(auto&i:r.perm)cin>>i;
        cin>>r.c;
      }
      orbits.push_back(o);
    }
  }
  assert(cin);
}
vector<int> section(const Orbit&o,const Ten& x){
  vector<int> v(20);
  for(int l=0;l<20;++l){
    int c=o.v[l];for(int j=0;j<10;++j)c+=x[j]*o.B[j][l];
    v[l]=md(c);
  }
  return v;
}
Mat full(const Orbit&o,const Ten&x){
  // Same as hw() but stop before the Hessenberg reduction.
  vector<int> q=section(o,x);
  vector<pair<int,int>> L;
  for(int i=0;i<20;++i)if(q[i])L.push_back({id(Q[i][0],Q[i][1],Q[i][2]),q[i]});
  int *u=A,*v=B; u[0]=1;
  for(int k=0;k<6;++k){
    for(int j:mon[3*k+3])v[j]=0;
    for(int j:mon[3*k])if(u[j])for(auto [h,c]:L)v[j+h]+=c*u[j];
    for(int j:mon[3*k+3])v[j]=md(v[j]);
    swap(u,v);
  }
  int R[35][35];
  for(int i=0;i<35;++i)for(int j=0;j<35;++j){
    int h=0;for(auto [a,c]:prod[i][j])h+=u[a]*c;
    R[i][j]=md(h);
  }
  Mat t{};
  for(int i=0;i<N;++i) {
    int r[35]={};
    for(int j=0;j<35;++j)if(int b=o.H[i][j])for(int l=0;l<35;++l)r[l]+=b*R[l][j];
    for(int j=0;j<N;++j) {
      int b=t.a[i].t[j]=md(r[o.piv[j]]);
      if(b)for(int l=0;l<35;++l)r[l]-=b*o.H[j][l];
    }
    for(int h:r)assert(md(h)==0);
  }
  return t;
}
bool least(const Orbit&o,const Ten&x){
  for(int k=1;k<int(o.group.size());++k){
    const auto &a=o.group[k];
    for(int j=0;j<10;++j){
      int z=a.c*x[a.perm[j]]%7;if(z<x[j])return false;
      if(z>x[j])break;
    }
  }
  return true;
}
struct Step{int n;int src[7],w[7];};
vector<Ten> points[11];
vector<Step> plan[10][7];
vector<Mat> poly[11];
void compose(int j,Ten&x,int i,int e){
  if(i==10){points[j].push_back(x);return;}
  for(int h=0;h<=e;++h){x[i]=h;compose(j,x,i+1,e-h);}
  x[i]=0;
}
int choose(int n,int m){
  int b=1;
  for(int i=1;i<=m;++i)b=b*(n-i+1)/i;
  return b%7;
}
void differences(){
  map<Ten,int> idx;
  for(int i=0;i<int(points[0].size());++i)idx.emplace(points[0][i],i);
  for(int j=0;j<10;++j)for(int i=int(points[0].size())-1;i>=0;--i){
    Ten y=points[0][i];int b=y[j];
    for(int k=0;k<b;++k){
      y[j]=k;int sign=md((b-k)%2?-choose(b,k):choose(b,k));
      const Mat& u=poly[0][idx.at(y)];
      for(int r=0;r<N;++r) {
        auto& t=poly[0][i].a[r];
        t.write(subif<7>(add(t.read(),mul(u.a[r].read(),sign))));
      }
    }
  }
}
void prepare_plan(){
  for(int j=10;j>=0;--j) {
    Ten z{};compose(j,z,j,6);
    poly[j].resize(points[j].size());
    if(j==10)continue;
    map<Ten,int> idx;
    for(int t=0;t<int(points[j].size());++t)idx.emplace(points[j][t],t);
    for(int h=0;h<7;++h)for(Ten y:points[j+1]){
      int m=7-accumulate(y.begin(),y.end(),0);
      Step q{};
      q.n=min(m,h+1);
      for(int i=0;i<q.n;++i) {
        y[j]=i;q.src[i]=idx.at(y);q.w[i]=choose(h,i);
      }
      plan[j][h].push_back(q);
    }
  }
}
inline void child(int j,int h) {
  Mat* t=poly[j+1].data();const Mat* src=poly[j].data();
  for(const Step& q:plan[j][h]){
    if(q.n==1){*t++=src[q.src[0]];continue;}
    Mat& z=*t++;
    for(int i=0;i<N;++i){
      Word w=mul(src[q.src[0]].a[i].read(),q.w[0]);
      for(int m=1;m<q.n;++m)w=add(w,mul(src[q.src[m]].a[i].read(),q.w[m]));
      z.a[i].write(mod42(w));
    }
  }
}
long long tries=0,passed=0,recs=0;
int shard,number;
long long limit;
Ten v{};
void walk(const Orbit&o,int j){
  if(j==10){
    if(!least(o,v))return;
    ++tries;
    Mat& t=poly[j][0];
    Row y=characteristic(t);
    if(tries<=20||tries%100003==0) {
      Mat u=full(o,v);assert(!memcmp(&t,&u,sizeof(t)));
      for(int i=0;i<N;++i)for(int j=0;j<N;++j)a[i][j]=t.a[i].t[j];
      d=N;charpoly();
      for(int i=0;i<=N;++i)assert(f[N][i]==y.t[i]);
      d=35;cerr<<o.id<<":"<<o.idx<<" "<<tries<<" "<<recs<<" "<<passed<<"\n";
    }
    if(reciprocal(y)) {
      ++recs;cls=o.id;
      if(test(section(o,v)))++passed;
    }
    return;
  }
  for(int h=0;h<7;++h){
    if(limit>0&&tries>=limit)return;
    v[j]=h;
    if(j==2&&(49*v[0]+7*v[1]+h)%number!=shard)continue;
    child(j,h);walk(o,j+1);
  }
}
int main(int argc,char**argv){
  assert(argc==6);
  int i=atoi(argv[1]),j=atoi(argv[2]);shard=atoi(argv[3]);number=atoi(argv[4]);limit=atoll(argv[5]);
  init();prepare_plan();
  assert(0<=i&&i<j&&j<=int(orbits.size())&&0<=shard&&shard<number);
  for(;i<j;++i){
    auto s=chrono::steady_clock::now();
    const auto &o=orbits[i];
    for(int t=0;t<int(points[0].size());++t)poly[0][t]=full(o,points[0][t]);
    differences();
    tries=passed=recs=0;
    walk(o,0);
    cerr<<"done "<<o.id<<" "<<o.idx<<" "<<tries<<" "<<recs<<" "<<passed<<" seconds "
      <<chrono::duration<double>(chrono::steady_clock::now()-s).count()<<"\n";
  }
}
