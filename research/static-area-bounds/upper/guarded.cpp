#include <cstdint>
#include <vector>
#include <algorithm>
using Int=std::int64_t;
extern "C" void guarded(int n,int m,const std::int32_t* guard,const Int* costs,const Int* probs,const Int* old,Int* result,std::int32_t* which){
 const int nn=m*m;
 std::vector<Int> cum(nn),a(nn),b(nn),c(nn);
 constexpr Int G=1000000000;
 for(int s=0;s<n;s++){
  const Int* p=probs+s*nn; const Int* u=costs+s*2*m;const Int* v=u+m;
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){
   int t=i*m+j;
   cum[t]=p[t]+(i?cum[t-m]:0)+(j?cum[t-1]:0)-(i&&j?cum[t-m-1]:0);
  }
  for(int i=m-1;i>=0;i--)for(int j=m-1;j>=0;j--){
   int t=i*m+j;
   c[t]=p[t]*old[t]+(i+1<m?c[t+m]:0)+(j+1<m?c[t+1]:0)-(j+1<m&&i+1<m?c[t+m+1]:0);
   a[t]=(cum[t]-(i?cum[t-m]:0))*old[t]+(i+1<m?a[t+m]:0);
   b[t]=(cum[t]-(j?cum[t-1]:0))*old[t]+(j+1<m?b[t+1]:0);
   Int pay=cum[t]*old[t]+(i+1<m?a[t+m]:0)+(j+1<m?b[t+1]:0)+(i+1<m&&j+1<m?c[t+m+1]:0);
   Int candidate=u[i]+v[j]+(pay+G-1)/G;
   if(i>=guard[2*s] && j>=guard[2*s+1] && candidate<result[t]){result[t]=candidate;which[t]=s;}
  }
 }
}
