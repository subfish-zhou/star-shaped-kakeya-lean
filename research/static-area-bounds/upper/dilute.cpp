#include <cstdint>
#include <vector>
#include <algorithm>
using I=std::int64_t;using J=__int128_t;
extern "C" void scan(int A,int M,I rate,I unit,const I*C,const I*W,const I*U,I*V,std::int32_t*best){
 // V in unit, C in unit, rates in rate. All stored nonnegative. Exact 128-bit products and sums.
 std::vector<J> vertical(A*M),row(A);
 for(int i=M-1;i>=0;i--){
    std::fill(row.begin(),row.end(),0);
    for(int j=M-1;j>=0;j--){
       int x=i*M+j;
       if(i+j<M-1){
        for(int a=0;a<A;a++){
          int off=a*2*M,op=off+M;
          J den=rate+U[off+i]+U[op+j];
          J num=J(rate)*(C[off+i]+C[op+j])+vertical[a*M+j]+row[a];
          I next=I((num+den-1)/den);
          if(next<V[x]){V[x]=next;best[x]=a;}
        }
       } else V[x]=0;
       I val=V[x];
       for(int a=0;a<A;a++){
          int off=a*2*M;vertical[a*M+j]+=J(W[off+i])*val;row[a]+=J(W[off+M+j])*val;
       }
    }
 }
}
