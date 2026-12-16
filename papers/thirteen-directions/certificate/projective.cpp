// Newton interpolation on a projective chart, in a restricted adjoint system.
#include <map>
#include <cstdint>
#include <chrono>
constexpr int P=P0,D=5,SGN=1;
static_assert(P==7||P==13);
#include "frobenius.hpp"

constexpr int MAXDIM=24; // genus + 4
struct Matrix {
  uint8_t t[MAXDIM*MAXDIM]{};
};
using Point=array<int,6>;
int r,n,m,h,order;
vector<vector<int>> section_basis,contact;
vector<int> piv;
vector<vector<pair<int,int>>> sub;
int choose(int i,int j){
 int c=1;
 for(int a=1;a<=j;++a)c=c*(i-a+1)/a;
 return c%P;
}
void setup(){
 cin>>cls>>K>>r>>n>>m>>h;
 assert(cin&&3<=K&&K<=9&&r>=2&&r<=7&&m<=MAXDIM);
 precomp();
 assert(n==int(Q.size()));
 order=d;
 section_basis.assign(r,vector<int>(n));
 for(auto& row:section_basis)for(auto& e:row)cin>>e;
 contact.assign(m,vector<int>(h));
 piv.clear();
 for(auto& row:contact){
    for(auto& e:row)cin>>e;
    int i=0;
    while(i<h&&!row[i])++i;
    assert(i<h&&row[i]==1);
    piv.push_back(i);
 }
 for(int i=0;i<m;++i)for(int j=0;j<m;++j)assert(contact[i][piv[j]]==(i==j));
 sub.assign(order,{});
 for(int i=0;i<order;++i)if(V[i][0]>5) {
    for(int j=1;j<=3;++j){
      auto a=V[i];a[0]-=5;a[j]+=5;
      int k=find(V.begin(),V.end(),a)-V.begin();
      assert(k<h);
      sub[i].push_back({k,-1});
    }
 } else {
    assert(i<h);sub[i].push_back({i,1});
 }
 assert(cin&&V[h-1][0]<=5&&V[h][0]>5);
}
int xp;
vector<int> section(const Point& z){
 auto q=section_basis[xp];
 for(int j=0;j<r-xp-1;++j)if(z[j])for(int i=0;i<n;++i)q[i]+=section_basis[xp+1+j][i]*z[j];
 for(auto& e:q)e=md(e);
 return q;
}
Matrix restricted(const Point& z){
 auto q=section(z);
 // hw, stopping before charpoly().
 vector<pair<int,int>> L;
 for(int i=0;i<n;++i)if(q[i])L.push_back({id(Q[i][0],Q[i][1],Q[i][2]),q[i]});
 int *u=A,*v=B;u[0]=1;
 for (int j=0;j<P-1;++j){
   for(int i:mon[(j+1)*K])v[i]=0;
   for(int i:mon[j*K])if(u[i])for(auto [a,b]:L)v[i+a]+=u[i]*b;
   for(int i:mon[(j+1)*K])v[i]=md(v[i]);
   swap(u,v);
 }
 int T[364][364];
 for(int i=0;i<h;++i)fill_n(T[i],h,0);
 for(int i=0;i<order;++i)for(int j=0;j<h;++j){
    int s=0;
    for(auto [a,b]:prod[i][j])s+=u[a]*b;
    int t=md(s);
    for(auto [l,eps]:sub[i])T[l][j]+=eps*t;
 }
 Matrix R;
 for(int i=0;i<m;++i){
   int y[364]{};
   for(int j=0;j<h;++j)if(int b=contact[i][j])for(int l=0;l<h;++l)y[l]+=T[l][j]*b;
   for(int j=0;j<m;++j){
     int b=R.t[m*i+j]=md(y[piv[j]]);
     if(b)for(int l=0;l<h;++l)y[l]-=contact[j][l]*b;
   }
   for(int j=0;j<h;++j)assert(md(y[j])==0);
 }
 return R;
}
bool reciprocal(const Matrix& R){
 d=m;
 for(int i=0;i<m;i++)for(int j=0;j<m;++j)a[i][j]=R.t[m*i+j];
 charpoly();
 d=order;
 int b=0;
 while(b<m&&!f[m][b])++b;
 int s=f[m][b];
 if(s!=1 && s!=P-1)return false;
 for(int i=1;b+2*i<=m;++i)if(f[m][b+i]!=md(s*f[m][m-i]))return false;
 return true;
}

vector<Point> keys[7];
vector<Matrix> poly[7];
map<Point,int> addr[7];
int w;
void compose(int j,Point& z,int a,int e){
 if(a==w){
   addr[j][z]=keys[j].size();
   keys[j].push_back(z);return;
 }
 for(int t=0;t<=e;++t){
   z[a]=t;
   compose(j,z,a+1,e-t);
 }
 z[a]=0;
}
void prepare(){
 w=r-xp-1;
 for(int j=0;j<=w;++j){
   Point z{};
   keys[j].clear();addr[j].clear();compose(j,z,j,P-1);
   poly[j].resize(keys[j].size());
 }
 for(int i=0;i<int(keys[0].size());++i)poly[0][i]=restricted(keys[0][i]);
 for(int j=0;j<w;++j)for(int i=int(keys[0].size())-1;i>=0;--i){
   Point z=keys[0][i];int t=z[j];
   Matrix& u=poly[0][i];
   for(int k=0;k<t;++k){
     z[j]=k;int sign=md((t-k)%2?-choose(t,k):choose(t,k));
     const Matrix& v=poly[0][addr[0].at(z)];
     for(int l=0;l<m*m;++l)u.t[l]=(u.t[l]+sign*v.t[l])%P;
   }
 }
}
void child(int j,int x){
 int row=0;
 for(auto z:keys[j+1]){
   int t=min(x,P-1-accumulate(z.begin(),z.end(),0));
   auto& u=poly[j+1][row++];
   if(!t){u=poly[j][addr[j].at(z)];continue;}
   int a[MAXDIM*MAXDIM]{};
   for(int k=0;k<=t;++k) {
     z[j]=k;int c=choose(x,k);
     const auto& v=poly[j][addr[j].at(z)];
     for(int l=0;l<m*m;++l)a[l]+=c*v.t[l];
   }
   for(int l=0;l<m*m;++l)u.t[l]=a[l]%P;
 }
}
long long tries,passed,recs;
Point z{};
void walk(int j) {
 if(j==w){
   ++tries;
   const Matrix& u=poly[j][0];
   if(tries<10||tries%5003==0){
     Matrix v=restricted(z);
     assert(equal(u.t,u.t+m*m,v.t));
   }
   if(reciprocal(u)){++recs;if(test(section(z)))++passed;}
   return;
 }
 for(int k=0;k<P;++k){
   z[j]=k;child(j,k);walk(j+1);
 }
 z[j]=0;
}
int main(int argc,char**argv) {
 factors_in();int cnt;cin>>cnt;
 for(int i=0;i<cnt;++i){
   setup(); if(argc>1&&cls!=atoi(argv[1]))continue;
   auto start=chrono::steady_clock::now();
   tries=passed=recs=0;
   for(xp=0;xp<r;++xp) {
      prepare();
      walk(0);
      cerr<<cls<<" pivot "<<xp<<" "<<tries<<" "<<recs<<" "<<passed<<" seconds "
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
   }
 }
}
