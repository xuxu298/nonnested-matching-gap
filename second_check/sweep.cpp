// Sweeps the vertices from left to right. A matching is nonnested <=> every right end is matched to the
// EARLIEST opened vertex that is still open (a queue).
// State: (vertex v, edges opened, edges closed). Branches: skip v | open v | close the head of the queue at v.
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
namespace {
struct Q {
  int m,n; const int8_t* col; int c; int id[64][64];
  int op[32], e[32];
  vector<int32_t> out; int64_t count=0; int64_t cap; bool store;
  Q(int m_,int n_):m(m_),n(n_){int k=0;for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)id[a][b]=k++;}
  void go(int v,int opened,int closed){
    if(closed==n){count++; if(store&&(cap<0||count<=cap)) out.insert(out.end(),e,e+n); return;}
    if((n-opened)+(n-closed)>m-v) return;       // not enough vertices left
    go(v+1,opened,closed);                      // skip
    if(opened>closed){ int k=id[op[closed]][v]; // close the head of the queue
      if(!col||col[k]==c){e[closed]=k; go(v+1,opened,closed+1);} }
    if(opened<n){op[opened]=v; go(v+1,opened+1,closed);}  // open
  }
};
}
extern "C" {
// counts / lists every nonnested matching with n edges in K_m (buf may be NULL to count only)
int64_t list_all(int m,int n,int32_t* buf){
  Q q(m,n); q.col=nullptr;q.c=0;q.cap=-1;q.store=buf!=nullptr; q.go(0,0,0);
  if(buf) copy(q.out.begin(),q.out.end(),buf);
  return q.count;
}
// finds monochromatic matchings of any color; shuffles them and returns at most k,
// using no edge more than `reuse` times in one round
int64_t find_mono(int m,int n,int r,const int8_t* col,int64_t k,int reuse,uint32_t seed,int32_t* buf,int64_t* total){
  Q q(m,n); q.col=col;q.cap=-1;q.store=true;
  for(int c=0;c<r;c++){q.c=c;q.go(0,0,0);}
  *total=q.count; int64_t N=q.count; vector<int64_t> p(N); for(int64_t i=0;i<N;i++)p[i]=i;
  mt19937 g(seed); shuffle(p.begin(),p.end(),g);
  vector<int> d(m*m,0); int64_t w=0;
  for(int64_t i=0;i<N&&w<k;i++){ const int32_t* x=&q.out[p[i]*n]; bool ok=true;
    for(int j=0;j<n;j++) if(d[x[j]]>=reuse) ok=false;
    if(!ok) continue; for(int j=0;j<n;j++){d[x[j]]++; buf[w*n+j]=x[j];} w++; }
  return w;
}
}
