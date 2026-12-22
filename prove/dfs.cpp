// Plain exhaustive search without libraries, used for calibration boxes that have no weight certificate.
// It takes the lexicographically first empty cell and tries every cube size with its lowest corner there.
// This is complete: in any tiling, the first empty cell is the lowest corner of the cube that covers it.
// Usage: dfs n k a b c
#include <cstdio>
#include <cstdlib>
#include <vector>
int n,k,A,B,C; std::vector<char> g; int left_[16]; long long nodes=0;
inline char& at(int x,int y,int z){return g[(x*B+y)*C+z];}
bool rec(int p){
  while(p<A*B*C&&g[p])p++; if(p==A*B*C) return true; nodes++;
  int z=p%C,y=p/C%B,x=p/C/B;
  for(int s=n;s>=1;s--){ if(!left_[s]||x+s>A||y+s>B||z+s>C) continue; bool ok=true;
    for(int i=0;i<s&&ok;i++)for(int j=0;j<s&&ok;j++)for(int l=0;l<s;l++)if(at(x+i,y+j,z+l)){ok=false;break;}
    if(!ok) continue;
    for(int i=0;i<s;i++)for(int j=0;j<s;j++)for(int l=0;l<s;l++)at(x+i,y+j,z+l)=s;
    left_[s]--; if(rec(p+s)) return true; left_[s]++;
    for(int i=0;i<s;i++)for(int j=0;j<s;j++)for(int l=0;l<s;l++)at(x+i,y+j,z+l)=0; }
  return false;}
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);A=atoi(v[3]);B=atoi(v[4]);C=atoi(v[5]);g.assign(A*B*C,0);
  for(int s=1;s<=n;s++)left_[s]=k; bool r=rec(0); printf("%d %d %d %d %d %s nodes=%lld\n",n,k,A,B,C,r?"feasible":"infeasible",nodes);}
