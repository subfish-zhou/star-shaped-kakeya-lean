"""Independent rational replay of the finite angular-section certificates. Standard library only."""
from fractions import Fraction as F
from functools import cache
from itertools import pairwise,accumulate
from math import comb
from pathlib import Path
import json

PI0=F(314159265358979323,10**17)
PI1=PI0+F(1,10**17)

def upward(x):return F(-(-x*10000//1),10000)
@cache
def atan(x,upper):
    if x>1:return (PI1 if upper else PI0)/2-atan(1/x,not upper)
    if x>F(1,2):return (PI1 if upper else PI0)/4-atan((1-x)/(1+x),not upper)
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(9 if upper else 10))
def at_ratio(h,a):return atan(h/a,True) if a else PI1/2
@cache
def arc_cap(m,h):
    return upward(max(a/(PI0-a-b) for a,b in [(at_ratio(h,m),at_ratio(h,1-m)),(atan(h,True),PI1/2)]))
from commonpivots import coefficient as cost_coeff
class Verify:
 def __init__(self,N,M,K,H):
    self.N=N;self.M=M;self.K=K;self.H=H;self.x=[F(i,M) for i in range(M//2,M+1)]+[1+F(i,K) for i in range(1,K+1)];self.n=len(self.x)-1
 @cache
 def cap(self,k,i):
    m=F(k+1,self.M);r=F(i+1,self.N);g=max(upward(r/(m-r)),arc_cap(m,self.H) if r<=self.H else 0);ex=[]
    for l,u in pairwise(self.x[self.M//2:]):
        z=(u-1+self.H**2/l)**2+(self.H/l)**2
        ex.append(r<l and r<=g*(l-r) and (r*r>(u-1)**2+self.H**2 or g*g>=z))
    return g,ex
 @cache
 def inside(self,k):
    m=F(k+1,self.M);return [int(l>=m)+int(1-u>=m) for l,u in pairwise(self.x[:self.M//2+1])]
 def replay(self,rows,den,arc=None):
    N=self.N;initial=[F(2*i+1,2*N*N) for i in range(N)];L=initial.copy();C=[F(0)]*(self.n+1);bonus=F(0)
    for tag,num in rows:
        w=F(num,den);assert w>=0;ty=tag[0]
        if ty in (2,3):continue
        if ty==2:
            i=tag[1];L[i]-=w;L[i+1]+=w;continue
        if ty==3:
            i=tag[1]+1;C[i]+=w;C[i+1]-=w;continue
        k,i=tag[1:3];g,ext=self.cap(k,i);m=F(k+1,self.M)
        if ty==4:
            J=[];P=[]
            for j,v in tag[3]:
                u,ee=self.cap(k,j);assert u>=g>0;ext=[a and b for a,b in zip(ext,ee)];p=F(v,10**6);assert p>0;J.append(u);P.append(p);L[j]-=w*p
            b=cost_coeff(g,tuple(J),tuple(P))
        else:
            assert ty in [0,6];b=1+2*g
            if ty==6:bonus+=w*2*max(F(0),g*arc[i]-atan(self.H/m,True))/PI1
        L[i]-=w*b
        terms=[0,*self.inside(k),*map(int,ext),0]
        for j,(pr,cur) in enumerate(pairwise(terms)):
            if pr!=cur:C[j]+=w*(pr-cur)
    cum0=list(accumulate(initial));cum1=list(accumulate(L))
    scale=min([F(1)]+[a/(a-b) for a,b in zip(cum0,cum1) if b<0]);assert all(a+(b-a)*scale>=0 for a,b in zip(cum0,cum1))
    return PI0*scale*(C[-1]+bonus+min([F(0),*accumulate(reversed(C[1:-1]))]))
 def arcs(self,a,b,t):
    h=self.H;left=atan(h/a,True);right=PI0-atan(h/(1-b),True) if b<1 else PI0/2 if b==1 else atan(t/(b-1),False);ans=[]
    for i in range(self.N):
        r=F(i+1,self.N)
        if r<=t:length=max(F(0),right-left)
        else:
            x=t/r;cut=sum(F(comb(2*j,j),4**j*(2*j+1))*x**(2*j+1) for j in range(13));length=max(F(0),min(cut,right)-left,right-max(left,PI1-cut))
        ans.append(F(length*10**7//1,10**7))
    return ans

@cache
def asinlo(x):
    assert 0<=x<=1
    return sum(F(comb(2*j,j),4**j*(2*j+1))*x**(2*j+1) for j in range(13))

from math import isqrt
@cache
def asinsharp(x):
    if x>=1:return PI0/2
    scale=10**11;y=1-x*x;z=(scale*scale*y.numerator+y.denominator-1)//y.denominator
    v=isqrt(z);v+=v*v<z
    return atan(x/F(v,scale),False)
def conservative(n,a,b,t,H):
    left=atan(H/a,True)
    right=PI0-atan(H/(1-b),True) if b<1 else PI0/2 if b==1 else atan(t/(b-1),False)
    A=[];B=[]
    for i in range(n):
        r=F(i+1,n)
        if r<=t:la=lb=max(F(0),right-left)
        else:
            cut=asinsharp(t/r)
            la=max(F(0),min(cut,right)-left);lb=max(F(0),right-max(left,PI1-cut))
        A.append(F(la*10**7//1,10**7));B.append(F(lb*10**7//1,10**7))
    return A,B
def tracked(n,a,b,t,H):
    if b>1:return conservative(n,a,b,t,H)
    # The lengths of the two actual branches suffice. With crossing needles each branch
    # length increases up to h=r and decreases thereafter. Minimize at either endpoint.
    def far(h,x):
        return atan(h/x,True) if x>0 else PI1/2
    tleft,tright=far(t,a),far(t,1-b)
    Hleft,Hright=far(H,a),far(H,1-b)
    A=[];B=[]
    for i in range(n):
        r=F(i+1,n)
        if r<=t:la=lb=max(F(0),PI0-Hleft-Hright)
        else:
            kt=asinsharp(t/r);kH=asinsharp(min(1,H/r))
            la=max(F(0),min(kt-tleft,kH-Hleft))
            lb=max(F(0),min(kt-tright,kH-Hright))
        A.append(F(la*10**8//1,10**8));B.append(F(lb*10**8//1,10**8))
    return A,B
class Audit(Verify):
 def replay2(self,rows,den,high):
    a,b,t=high;n=self.N
    A,B=tracked(n,a,b,t,self.H);both=[x if F(i+1,n)<=t else x+y for i,(x,y) in enumerate(zip(A,B))]
    initial=[F(2*i+1,2*n*n) for i in range(n)];rad=initial.copy();cdf=[F(0)]*(self.n+1);bonus=F(0)
    for tag,num in rows:
        assert isinstance(num,int) and num>=0;w=F(num,den);kind=tag[0]
        if kind in (2,3):continue
        if kind==2:i=tag[1];rad[i]-=w;rad[i+1]+=w;continue
        if kind==3:i=tag[1]+1;cdf[i]+=w;cdf[i+1]-=w;continue
        if kind==9:
            i=tag[1];rad[i]-=w;bonus+=w*both[i]/PI1;continue
        k,i=tag[1:3];g,ex=self.cap(k,i);lev=tag[3] if len(tag)>3 else [];P=[];J=[];indices=[]
        for j,v in lev:
            assert v>0 and j>i;h,ext=self.cap(k,j);assert h>=g>0
            ex=[a and b for a,b in zip(ex,ext)];p=F(v,10**6);P.append(p);J.append(h);indices.append(j);rad[j]-=w*p
        price=cost_coeff(g,tuple(J),tuple(P)) if lev else 1+2*g
        if kind==8:
            price=max(1,price);dis=2*atan(self.H/F(k+1,self.M),True)
            pay=lambda root,vec:max(F(0),(price-1)*root[i]+sum(p*vec[j] for p,j in zip(P,indices))-dis)
            gain=pay(both,both) if F(i+1,n)<=t else pay(A,A)+pay(B,B)
            bonus+=w*gain/PI1
        else:assert kind in [0,4]
        rad[i]-=w*price
        vals=(0,*self.inside(k),*map(int,ex),0)
        for j,(p,q) in enumerate(pairwise(vals)):
            if p!=q:cdf[j]+=w*(p-q)
    cum0=list(accumulate(initial));cum1=list(accumulate(rad))
    scale=min([F(1)]+[a/(a-b) for a,b in zip(cum0,cum1) if b<0])
    assert all(a+(b-a)*scale>=0 for a,b in zip(cum0,cum1))
    return PI0*scale*(cdf[-1]+bonus+min([F(0),*accumulate(reversed(cdf[1:-1]))]))

BANDS=['.10','.11','.12','.135','.15','.17','.19','.22','.25','.29']
def verify_box_group(index):
    t,H=map(F,BANDS[index:index+2])
    name='band10_11' if index==0 else f'band_{t.numerator}_{t.denominator}_{H.numerator}_{H.denominator}'
    audit=Audit(1080,1600,96,H);out=[]
    for path in Path(name).glob('*.json'):
        a,b,t0,h0,rows=json.loads(path.read_text())
        a,b,t0,h0=map(F,(a,b,t0,h0))
        assert t0==t and h0==H and a<b
        result=audit.replay2(rows,10**12,(a,b,t))
        assert result>F(29,200),(name,a,b)
        out.append((a,b,result))
    out.sort()
    assert out[0][0]==F(1,2) and out[-1][1]==F(3,2) and all(v[1]==w[0] for v,w in pairwise(out))
    val=min(o[2] for o in out)
    print(f'{t}..{H}: {len(out)} boxes; certified minimum >={val*10**10//1}/10^10',flush=True)
def verify_base():
    for H,target in [(F(1,10),F(29,200)),(F(29,100),F(14225,10**5))]:
        name=f'keep_1080_1600_96_{H.numerator}_{H.denominator}_16.json'
        a=Verify(1080,1600,96,H);d=json.loads(Path(name).read_text())
        val=a.replay(d['rows'],d['den']);assert val>target
        print(f'base H={H}; minimum >={val*10**10//1}/10^10',flush=True)
    # In the exterior-high branch, minimize c(1-tau)+max(b*tau,k) over [0,1].
    c=F(14225,10**5);b=5*PI0/72;k=F(1,120)
    assert k<b and c<b and c*(1-k/b)+k>F(29,200)
    assert 5*PI0/72>F(29,200)
def check_pi():
    def machin(x,n):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    assert PI0<16*machin(F(1,5),20)-4*machin(F(1,239),21)
    assert 16*machin(F(1,5),21)-4*machin(F(1,239),20)<PI1
if __name__=='__main__':
    import sys
    check_pi()
    which=sys.argv[1:] or ['base']+list(map(str,range(9)))
    for item in which:
        if item=='base':verify_base()
        else:verify_box_group(int(item))
