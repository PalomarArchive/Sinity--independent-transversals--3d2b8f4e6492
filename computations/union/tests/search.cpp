// Search for counterexamples to Conjecture 1.1: independent choices, one label type per row, conflicts between rows,
// mass(N(x) u N(y)) <= 1 for every conflict xy  =>  P(no conflict) >= n!/n^n.
// Row i has k label types with integer weights of sum D (weights all 1 and k = D: plain labels). Counts are exact integers.
// Annealing from structured starts. Compile: g++ -O2 -std=c++20 -march=native search.cpp -o search. Usage: search n k D weighted(0/1) start seconds seed temperature
// starts: 0 empty, 1 symbol matrix with small permanent (cliques), 2 ring of halves, 3 ring minus some conflicts,
//         4 Latin square graph (conflict if equal symbol or equal i+a or i+2a mod k), 5 cliques on some rows and ring on the rest,
//         6 random complete multipartite pieces of mass > 1 thinned to the condition, 7 mixture: random pick of 1-6 per restart
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef long long ll;
int n,k,D,V,wtd; u N[64]; int W[64]; mt19937_64 g;
int R(int m){return g()%m;} double U01(){return (g()>>11)*0x1p-53;}
int mass(u b){int s=0;while(b){s+=W[__builtin_ctzll(b)];b&=b-1;}return s;}
ll rec(int i,u bad){u row=(((1ull<<k)-1)<<(i*k))&~bad;if(i==n-1)return mass(row);ll s=0;while(row){int v=__builtin_ctzll(row);row&=row-1;if(W[v])s+=W[v]*rec(i+1,bad|N[v]);}return s;}
ll cnt(){return rec(0,0);}
void add(int x,int y){N[x]|=1ull<<y;N[y]|=1ull<<x;} void del(int x,int y){N[x]&=~(1ull<<y);N[y]&=~(1ull<<x);}
// a violated conflict at x, or -1
int viol(int x){u m=N[x];while(m){int y=__builtin_ctzll(m);m&=m-1;if(mass(N[x]|N[y])>D)return y;}return -1;}
int bit(u b){int c=R(__builtin_popcountll(b));while(c--)b&=b-1;return __builtin_ctzll(b);}
// delete random conflicts until the condition holds everywhere
void repair(int kx=-1,int ky=-1){for(;;){vector<pair<int,int>>bad;for(int x=0;x<V;x++){int y=viol(x);if(y>=0)bad.push_back({x,y});}
  if(bad.empty())return;auto[x,y]=bad[R(bad.size())];u b=N[x]|N[y];int z=bit(b);int o=(N[x]>>z&1)?x:y;
  if(o==kx&&z==ky||o==ky&&z==kx){if(R(4))continue;}del(o,z);}}
void fillup(){vector<pair<int,int>>E;for(int x=0;x<V;x++)for(int y=x+1;y<V;y++)if(x/k!=y/k&&!(N[x]>>y&1))E.push_back({x,y});shuffle(E.begin(),E.end(),g);
  for(auto[x,y]:E){add(x,y);bool ok=viol(x)<0&&viol(y)<0;if(ok){u m=N[x]|N[y];while(m&&ok){int z=__builtin_ctzll(m);m&=m-1;ok=viol(z)<0;}}if(!ok)del(x,y);}}
void start(int s){memset(N,0,sizeof N);
 for(int i=0;i<n;i++){if(!wtd)for(int a=0;a<k;a++)W[i*k+a]=1;else{for(int a=0;a<k;a++)W[i*k+a]=1;for(int t=D-k;t>0;t--)W[i*k+R(k)]++;}}
 if(wtd&&R(2))for(int i=0;i<n;i++)for(int a=0;a<k;a++)W[i*k+a]=D/k+(a<D%k);
 auto ring=[&](int lo,int m,int miss){if(m<2)return;for(int i=0;i<m;i++){int j=(i+1)%m;if(m==2&&i)break;for(int a=0;a<k/2;a++)for(int b=k/2;b<k;b++)if(R(100)>=miss)add((lo+i)*k+a,(lo+j)*k+b);}};
 auto cliques=[&](int lo,int m){ // m rows, m symbols: matrix with row sums k, column sums <= k, permanent lowered by switches
   vector<vector<int>>A(m,vector<int>(k));for(int i=0;i<m;i++)for(int a=0;a<k;a++)A[i][a]=(i+a+(R(3)==0))%m;
   auto per=[&]{map<int,ll>P{{0,1}};for(auto&r:A){map<int,ll>Q;for(auto[S,v]:P)for(int c:r)if(!(S>>c&1))Q[S|1<<c]+=v;P=Q;}return P.count((1<<m)-1)?P[(1<<m)-1]:0;};
   for(int i=0;i<m;i++)for(int a=0;a<k;a++)A[i][a]=(i+a)%m; ll p=per();
   for(int t=0;t<300;t++){int i=R(m),j=R(m),a=R(k),b=R(k);swap(A[i][a],A[j][b]);ll q=per();if(q<=p||R(50)==0)p=q;else swap(A[i][a],A[j][b]);}
   for(int i=0;i<m;i++)for(int j=0;j<i;j++)for(int a=0;a<k;a++)for(int b=0;b<k;b++)if(A[i][a]==A[j][b])add((lo+i)*k+a,(lo+j)*k+b);};
 if(s==7)s=1+R(6);
 if(s==1)cliques(0,n); if(s==2)ring(0,n,0); if(s==3)ring(0,n,5+R(30));
 if(s==4)for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int a=0;a<k;a++)for(int b=0;b<k;b++)if(a==b||(i+a)%k==(j+b)%k||(R(2)&&(i+2*a)%k==(j+2*b)%k))add(i*k+a,j*k+b);
 if(s==5&&n>2){int m=1+R(n-1);cliques(0,m);ring(m,n-m,0);}
 if(s==6){int c=1+R(n),q=2+R(3);vector<int>C(V),P(V);for(int v=0;v<V;v++)C[v]=R(c),P[v]=R(q);for(int x=0;x<V;x++)for(int y=0;y<x;y++)if(x/k!=y/k&&C[x]==C[y]&&P[x]!=P[y])add(x,y);}
 repair();if(R(2))fillup();}
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);D=atoi(v[3]);wtd=atoi(v[4]);int st=atoi(v[5]);double T=atof(v[6]);g.seed(atoi(v[7]));double t0=atof(v[8]);V=n*k;
 double b=1;for(int i=1;i<=n;i++)b*=double(D)*i/n;ll best=4e18;u B[64];int BW[64];auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};int runs=0;ll sb=4e18;
 while(el()<T){runs++;start(st);double cur=log((double)cnt());ll c0=cnt();sb=min(sb,c0);if(c0<best){best=c0;memcpy(B,N,sizeof N);memcpy(BW,W,sizeof W);}
  int L=n<=4?20000:n==5?8000:3000;
  for(int it=0;it<L&&(it&63||el()<T);it++){double t=t0*pow(.03,(double)it/L);u S[64];int SW[64];memcpy(S,N,sizeof N);memcpy(SW,W,sizeof W);
   int mv=R(wtd?4:3);
   if(mv==3){int i=R(n),a=R(k),b2=R(k);if(a==b2||W[i*k+a]==0)continue;W[i*k+a]--;W[i*k+b2]++;repair();}
   else if(mv==2){int x=R(V);if(!N[x])continue;int y=bit(N[x]);int z=y/k*k+R(k);if(N[x]>>z&1)continue;del(x,y);add(x,z);repair(x,z);}
   else{int x=R(V),y=R(V);if(x/k==y/k)continue;if(N[x]>>y&1)del(x,y);else{add(x,y);repair(x,y);}}
   ll q=cnt();if(q<=0){puts("ZERO");}double e=log((double)max(q,1ll));if(e<=cur||U01()<exp((cur-e)/t)){cur=e;if(q<best){best=q;memcpy(B,N,sizeof N);memcpy(BW,W,sizeof W);}}else{memcpy(N,S,sizeof N);memcpy(W,SW,sizeof W);}}}
 // is the best graph a disjoint union of cliques (conflict = same symbol)?
 bool clq=true;for(int x=0;x<V;x++)for(int y=0;y<V;y++)if(BW[x]&&BW[y]&&(B[x]>>y&1))for(int z=0;z<V;z++)if(BW[z]&&(B[y]>>z&1)&&z/k!=x/k&&!(B[x]>>z&1))clq=false;
 printf("n=%d k=%d D=%d start=%d t=%.2f runs=%d startbest=%lld best=%lld bound=%.2f ratio=%.4f %s\n",n,k,D,st,t0,runs,sb,best,b,best/b,clq?"cliques":"NOT-cliques");
 if(best<b-1e-6){puts("COUNTEREXAMPLE");for(int x=0;x<V;x++){printf("%d.%d w%d:",x/k,x%k,BW[x]);for(int y=0;y<V;y++)if(B[x]>>y&1)printf(" %d.%d",y/k,y%k);puts("");}}
}
