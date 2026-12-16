// C++17. No generated executable or computer-algebra dependency.
// The two input tables are witnesses, not assumptions. Run in this directory.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include "data.hpp"
using namespace std;
using i64 = long long;
static void check(bool ok, const char *msg) {
    if (!ok) { cerr << "FAIL: " << msg << '\n'; exit(1); }
}

// Label 25i + 5a + b, with equations x_j + zeta^a x_k = 0, etc.
const int L[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
int M[75][75], blockOf[75];
int mod5(int a) { return (a%5+5)%5; }
int block(int i,int a,int b) {
    if (!a || !b) return 6*i+int(a||b);
    for(int r=1;r<=4;r++) if(a*r%5==b) return 6*i+1+r;
    abort();
}
struct Twist {
    array<int,4> perm;
    bool plain;
    array<int,75> image;
};
vector<Twist> moves;
vector<array<int,18>> permutations;
set<array<int,3>> planes;

void incidence() {
    for(int k=0;k<75;k++) {
        blockOf[k]=block(k/25,k/5%5,k%5);
        for(int l=0;l<75;l++) if(k/25==l/25)
            M[k][l]=k==l ? -3 : int(k/5==l/5 || k%5==l%5);
    }
    array<int,4> p={0,1,2,3};
    do {
        for(int w=0;w<125;w++) {
            array<int,4> z={0,w/25,w/5%5,w%5};
            // The phase hyperplane contains a line of each family.
            if(p==array<int,4>{0,1,2,3}) {
                array<int,3> a,b;
                for(int i=0;i<3;i++) {
                    auto t=L[i];
                    a[i]=25*i+5*mod5(z[t[1]]-z[t[0]])+mod5(z[t[3]]-z[t[2]]);
                    b[i]=blockOf[a[i]];
                }
                for(int i:a) for(int j:a) if(i!=j) M[i][j]=1;
                planes.insert(b);
            }
            // Act on the two equations of every line.
            Twist g; g.perm=p; g.plain=(w==0);
            array<int,18> a; a.fill(-1);
            for(int k=0;k<75;k++) {
                int next[4]={}, sign[4]={};
                auto t=L[k/25];
                for(int j=0;j<4;j+=2) {
                    int u=t[j],v=t[j+1], c=(j?k%5:k/5%5)+z[v]-z[u];
                    next[p[u]]=p[v]; next[p[v]]=p[u];
                    sign[p[u]]=mod5(c); sign[p[v]]=mod5(-c);
                }
                int r=next[0]-1;
                g.image[k]=25*r+5*sign[0]+sign[L[r][2]];
                if(g.plain) {
                    int &s=a[blockOf[k]], b=blockOf[g.image[k]];
                    check(s==-1 || s==b,"orbit permutation");
                    s=b;
                }
            }
            moves.push_back(g);
            if(g.plain) permutations.push_back(a);
        }
    } while(next_permutation(p.begin(),p.end()));
}

int U(int i,int j) { return j==0? z0[i]: S[i][j-1]; }

// Fraction-free checks of MW=PU, QPU=I, QM integral, and the positive squares.
void checkData() {
    for(int i=0;i<75;i++) for(int j=0;j<10;j++) {
        i64 s=0;
        for(int k=0;k<75;k++) s+=i64(M[i][k])*W[k][j];
        check(s==U(blockOf[i],j),"MW=PU");
    }
    for(int i=0;i<10;i++) {
        for(int j=0;j<75;j++) {
            i64 s=0;
            for(int k=0;k<75;k++) s+=i64(Q25[i][k])*M[k][j];
            check(s%25==0,"QM");
        }
        for(int j=0;j<10;j++) {
            i64 s=0;
            for(int k=0;k<75;k++) s+=i64(Q25[i][k])*U(blockOf[k],j);
            check(s==25*(i==j),"QPU");
        }
        check(U(0,i)+4*U(1,i)==(i==0),"degree");
    }
    for(int i=0;i<18;i++) {
        int s=5*z0[i];
        for(int k=0;k<9;k++) s+=S[i][k]*m0[k];
        check(s==1,"hyperplane");
    }
    check(D0>0,"denominator");
    for(int i=0;i<9;i++) {
        check(wt[i]>0 && U0[i][i]>0,"positivity");
        for(int j=0;j<i;j++) check(U0[i][j]==0,"upper triangular");
        for(int j=0;j<9;j++) {
            i64 s=0,t=0;
            for(int k=0;k<75;k++) s-=i64(W[k][i+1])*S[blockOf[k]][j];
            for(int k=0;k<9;k++) t+=i64(U0[k][i])*wt[k]*U0[k][j];
            check(D0*s==4*t,"squares");
        }
    }
    // Rank [M P] at least 45 over Q, witnessed modulo 31.
    int a[75][93]={}, r=0;
    for(int i=0;i<75;i++) {
        for(int j=0;j<75;j++) a[i][j]=(M[i][j]+31)%31;
        a[i][75+blockOf[i]]=1;
    }
    for(int j=0;j<93 && r<75;j++) {
        int k=r; while(k<75 && a[k][j]==0) k++;
        if(k==75) continue;
        swap(a[k],a[r]);
        for(int i=r+1;i<75;i++) {
            int c=a[i][j];
            for(int l=j;l<93;l++)
                a[i][l]=(a[i][l]*a[r][j]-c*a[r][l]+31*31)%31;
        }
        r++;
    }
    check(r==45,"rank");
}

// Triangular jets evaluated over F_31, zeta -> 2.
const int p=31, root5=2;
int red(int a) { return (a%p+p)%p; }
int power(int a,int b) {
    check(red(a)!=0,"unit");
    int s=1;
    b=(b%(p-1)+(p-1))%(p-1);
    while(b--) s=red(a*s);
    return s;
}
int choose(int a,int b) {
    int ans=1;
    for(int i=0;i<b;++i) ans=red(ans*(a-i)*power(i+1,-1));
    return ans;
}
using Word=uint16_t;
using Row=vector<Word>;
using Matrix=vector<Row>;
vector<array<int,4>> mon;
int deg;

void genblock(int lidx,int r, Matrix& out) {
    int n=mon.size();
    auto pair=L[lidx/25];
    int c1=red(-power(root5,lidx/5%5)), c2=red(-power(root5,lidx%5));
    int start=out.size();
    out.resize(start+deg+5*r+1,Row(n));
    int cb[40][31]={};
    for(int v=0;v<=deg;v++) for(int s=0;s<=r;s++) {
        int z=0;
        for(int j=0;j<=s;j++)
            z=red(z+(j%2?-1:1)*choose(s,j)*choose(v+5*j,r));
        cb[v][s]=red(z*power(c1,v-r));
    }
    for(int j=0;j<n;j++) {
        auto e=mon[j];
        int v=e[pair[0]],u=e[pair[2]],h=u+e[pair[3]];
        int fac=power(c2,u);
        for(int s=0;s<=r;s++) {
            if(s) fac=red(fac*(u-5*(s-1))*power(5*s,-1));
            out[start+h+5*(r-s)][j]=red(fac*cb[v][s]);
        }
    }
}

bool fullRank(Matrix& mat) {
    int n=mon.size(),r=0;
    Matrix E(n);
    vector<pair<int,int>> order;
    for(int i=0;i<(int)mat.size();i++) {
        auto it=find_if(mat[i].begin(),mat[i].end(),[](Word x){return x!=0;});
        if(it!=mat[i].end()) order.emplace_back((int)(mat[i].end()-it),i);
    }
    sort(order.begin(),order.end());
    for(auto [cnt,idx]:order) {
        Row& a=mat[idx];
        for(int j=n-cnt;j<n;j++) if(a[j]) {
            if(E[j].empty()) {
                int t=power(a[j],-1);
                for(int k=j;k<n;k++) a[k]=a[k]*t%p;
                swap(E[j],a);
                r++;
                break;
            }
            const unsigned short c=p-a[j];
            for(int k=j;k<n;k++) {
                unsigned short z=(unsigned short)(a[k]+E[j][k]*c);
                a[k]=z%p;
            }
        }
        if(r==n) return true;
    }
    return false;
}

bool excludeBySections(int k,const array<int,75>& a) {
    check(k>0 && k<=35,"k");
    deg=k;
    mon.clear();
    for(int i=0;i<=min(4,k);i++) for(int j=0;j<=k-i;j++)
        for(int l=0;l<=k-i-j;l++) mon.push_back({i,j,l,k-i-j-l});
    Matrix mat;
    for(int i=0;i<75;i++) {
        check(0<=a[i] && a[i]<p,"jet range");
        for(int r=0;r<a[i];r++) genblock(i,r,mat);
    }
    return fullRank(mat);
}

ifstream forms("forms.txt");
int d,g,v[9],rem5[9];
i64 countAll, countAux, countMove, countFixed, countRank;
void candidate() {
    int x[18];
    for(int i=0;i<18;i++) {
        int u=d;
        for(int j=0;j<9;j++) u+=v[j]*S[i][j];
        check(u%5==0,"congruences");
        if(u<0 || u>=5*d) return;
        x[i]=u/5;
    }
    for(const auto &r:planes) if(x[r[0]]+x[r[1]]+x[r[2]]>d) return;
    for(const auto &a:permutations) {
        for(int i=0;i<18;i++) {
            if(x[i]<x[a[i]]) break;
            if(x[i]>x[a[i]]) return;
        }
    }
    ++countAll;
    if(d<=7) {
        check(d==5 && g==6,"unexpected small class");
        for(int y:x) check(y==1,"hyperplane class");
        return;
    }
    string word;
    check(bool(forms>>word) && word.size()==75,"witness length");
    array<int,75> a;
    int k=d;
    for(int i=0;i<75;i++) {
        char c=word[i];
        int j=(c>='0' && c<='9') ? c-'0' : (c>='A' && c<='B' ? 10+c-'A' : -1);
        check(j>=0 && j<31,"witness alphabet");
        a[i]=j; k+=j;
    }
    check(k%5==0,"degree witness");
    k/=5;
    for(int i=0;i<75;i++) {
        int y=k;
        for(int j=0;j<75;j++) y-=M[i][j]*a[j];
        check(y==x[blockOf[i]],"linear equivalence witness");
    }
    for(const auto &m:moves) {
        auto contact=[&](int i) { return x[blockOf[m.image[i]]]; };
        int q=d-contact(0)-contact(25)-contact(50);
        int e1=4*d-2*(contact(25)+contact(50)), e2=4*d-2*q;
        for(int i=1;i<=4;i++) for(int j=1;j<=4;j++)
            ((i==j || i+j==5) ? e1 : e2)-=contact(5*i+j);
        if(e1<0 || e2<0) { ++countAux; return; }
    }
    for(const auto &m:moves) {
        int z=k*d;
        bool same=true;
        for(int i=0;i<75;i++) {
            int c=x[blockOf[m.image[i]]];
            z-=a[i]*c;
            if(c!=x[blockOf[i]]) same=false;
        }
        if(z>=0) continue;
        if(!same) { ++countMove; return; }
        if(m.plain) {
            for(int i=0;i<3;i++) {
                auto t=L[i];
                if(m.perm[t[0]]==t[1] && m.perm[t[1]]==t[0] &&
                   m.perm[t[2]]==t[3] && m.perm[t[3]]==t[2] &&
                   x[6*i]>2*g+2) { ++countFixed; return; }
            }
        }
    }
    if(!excludeBySections(k,a)) {
        cerr<<"unresolved "<<d<<" "<<g<<":";
        for(int z:x) cerr<<" "<<z;
        cerr<<'\n';
        exit(2);
    }
    ++countRank;
}

i64 isq(i64 n) {
    i64 k=(i64)sqrt((double)n);
    while(k*k>n) --k;
    while((k+1)*(k+1)<=n) ++k;
    return k;
}
void enumerate(int i,i64 budget) {
    i64 a=U0[i][i],b=0;
    for(int j=i+1;j<9;j++) b+=i64(U0[i][j])*v[j];
    i64 k=isq(budget/wt[i]);
    if(i==0) {
        if(wt[i]*k*k!=budget) return;
        for(int z:{-1,1}) {
            i64 m=z*k-b;
            if((m-a*rem5[i])%(5*a)==0) {
                check(abs(m/a)<1000000,"range");
                v[i]=int(m/a);
                candidate();
            }
            if(k==0) break;
        }
        return;
    }
    i64 bot=(-k-b)/a-1;
    bot+=mod5(rem5[i]-int(bot%5));
    for(i64 j=bot;j*a+b<=k;j+=5) {
        i64 t=j*a+b;
        if(t < -k) continue;
        check(abs(j)<1000000,"range");
        v[i]=int(j);
        enumerate(i-1,budget-wt[i]*t*t);
    }
}
int main() {
    incidence();
    checkData();
    check(bool(forms),"open forms.txt");
    cout<<"degree classes auxiliary conjugate fixed rank"<<endl;
    i64 total=0;
    for(d=3;d<=44;d++) {
        countAll=countAux=countMove=countFixed=countRank=0;
        for(int j=0;j<9;j++) rem5[j]=mod5(-m0[j]*d);
        int top=(d<=7 ? 1+(d*d+5*d)/10 : 4);
        for(g=0;g<=top;g++) {
            i64 val=5*d*d+25*(d+2-2*g);
            if(val<0 || val%4) continue;
            enumerate(8,val/4*D0);
        }
        if(d>7) {
            total+=countAll;
            check(countAll==countAux+countMove+countFixed+countRank,"counts");
        }
        cout<<d<<' '<<countAll<<' '<<countAux<<' '<<countMove<<' '
            <<countFixed<<' '<<countRank<<endl;
    }
    string extra;
    check(!(forms>>extra) && forms.eof(),"end of witnesses");
    cout<<"Verified: "<<total<<" classes in the second range."<<endl;
}
