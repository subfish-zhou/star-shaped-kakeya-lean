#include <cstdint>
#include <vector>
#include <algorithm>
using I=std::int64_t;using Q=std::int32_t;using H=__int128_t;
extern "C" void optimize(int A,int M,const Q*cum,const I*cost,const Q*guard,int B,const I*Dcost,const I*Dweight,const I*Dupper,I*V,Q*choice){
 constexpr I G=1000000000,rate=10000000;
 std::vector<I>cross(A*M),vsum(A*M),hsum(A),scans(A);
 std::vector<H>dv(B*M),dh(B);
 for(int i=M-1;i>=0;i--){
   std::fill(hsum.begin(),hsum.end(),0);std::fill(dh.begin(),dh.end(),0);
   for(int j=M-1;j>=0;j--){
     const int x=i*M+j;I val=V[x];int ch=-1;
     auto fill=[&](int k,int org,int m){I inc=(G*(2*k+1)+2*(M-1LL)*(M-1)-1)/(2*(M-1LL)*(M-1));I t=V[org]+inc;if(t<val){val=t;ch=m;}};
     if(i+1<M)fill(i,x+M,-2);if(j+1<M)fill(j,x+1,-3);
     const Q*c=cum+((I)x)*A;
     for(int s=0;s<A;s++){
       if(i<guard[2*s]||j<guard[2*s+1])continue;
       I den=G-c[s];if(den<=0)continue;
       I term=G*(cost[(2*s)*M+i]+cost[(2*s+1)*M+j])+vsum[j*A+s]+hsum[s]+(j+1<M?cross[(j+1)*A+s]:0);
       if(term<val*den){I w=(term+den-1)/den;if(w<val){val=w;ch=s;}}
     }
     for(int s=0;s<B;s++){
       int x0=2*s*M,x1=x0+M;I den=rate+Dupper[x0+i]+Dupper[x1+j];
       H term=H(rate)*(Dcost[x0+i]+Dcost[x1+j])+dv[j*B+s]+dh[s];
       if(term<H(val)*den){I w=(I)((term+den-1)/den);if(w<val){val=w;ch=A+s;}}
     }
     V[x]=val;choice[x]=ch;
     for(int s=0;s<A;s++){
       I total=c[s];
       vsum[j*A+s]+=(total-(i?c[-M*A+s]:0))*val;
       hsum[s]+=(total-(j?c[-A+s]:0))*val;
     }
     for(int s=0;s<B;s++){dv[j*B+s]+=H(Dweight[(2*s)*M+i])*val;dh[s]+=H(Dweight[(2*s+1)*M+j])*val;}
   }
   std::fill(scans.begin(),scans.end(),0);
   for(int j=M-1;j>=0;j--){
     int x=i*M+j;const auto*c=cum+((I)x)*A;
     for(int s=0;s<A;s++){
       I p=I(c[s])-(i?c[-M*A+s]:0)-(j?c[-A+s]:0)+(i&&j?c[-(M+1)*A+s]:0);
       scans[s]+=p*V[x];cross[j*A+s]+=scans[s];
     }
   }
 }
}
