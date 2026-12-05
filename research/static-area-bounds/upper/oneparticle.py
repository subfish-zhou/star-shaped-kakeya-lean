"""One-sheet completions by dilute copies of finite fixed-focus source blocks."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,pairwise
from bisect import bisect_left,bisect_right
from pathlib import Path
import numpy as np,sys,json,time,hashlib,os
UNIT=10**10;RATE=10**8
def up(x):return -(-x.numerator//x.denominator)
def union(v):
 out=[]
 for a,b in sorted(v):
    if out and a<=out[-1][1]:out[-1]=(out[-1][0],max(b,out[-1][1]))
    else:out.append((a,b))
 return out
def length(v):return sum((b-a for a,b in v),F(0))
def intersect(a,b):
 i=j=0;z=F(0)
 while i<len(a) and j<len(b):
    x,y=a[i];c,d=b[j];z+=max(F(0),min(y,d)-max(x,c))
    if y<d:i+=1
    else:j+=1
 return z
def pieces(blocks):
 src=union([(l,r) for l,r,z in blocks]);total=length(src);assert total>0
 seg=[((z,-max(F(0),r-z)),(z,max(F(0),z-l))) for l,r,z in blocks]
 lines=set(t for v in seg for t in v)|{(x,F(0)) for a in src for x in a};knots={F(0)}
 for (a,b),(x,y) in combinations(lines,2):
    if b!=y:
        lam=(x-a)/(b-y)
        if lam>0:knots.add(lam)
 knots=sorted(knots);knots.append(knots[-1]+1)
 def near(lam):
    material=union([(x+y*lam,a+b*lam) for (x,y),(a,b) in seg]);d=length(material);return d/total,(d-intersect(material,src))/total
 vals=[near(lam) for lam in knots];terms=[]
 for j,(l,r) in enumerate(pairwise(knots)):
    eq=[]
    for s in (0,1):
        m=(vals[j+1][s]-vals[j][s])/(r-l);b=vals[j][s]-m*l;eq.append((m,b-m))
    terms.append((F(0) if j==len(knots)-2 else 1/(1+r),1/(1+l),*eq))
 return terms[::-1]
def state(bs,K):
 pp=pieces(bs);right=[b for a,b,u,v in pp];integ=[F(0)]*(len(pp)+1)
 for i in reversed(range(len(pp))):
    a,b,(m,n),v=pp[i];integ[i]=integ[i+1]+m*(b-a)+n*(b*b-a*a)/2
 C=[];U=[F(0)]*(K+2)
 for j in range(K+1):
    s=F(j,K);i=min(len(pp)-1,bisect_left(right,s));a,b,(m,n),(x,y)=pp[i];cost=integ[i+1]+m*(b-s)+n*(b*b-s*s)/2
    if j:U[j]=x/s+y
    C.append(up(cost*UNIT))
 W=[0]+[up((U[i]-U[i+1])*RATE) for i in range(1,K+1)]
 return C,W,[int(x*RATE//1) for x in U[1:]]
def solve(K,patterns):
 A=[state(p,K) for p in patterns];v=[0]*(K+1);past=[0]*len(A);choice=[0]*(K+1)
 for i in reversed(range(K+1)):
    if i==K:v[i]=0
    else:
        val=(K*K-i*i)*UNIT//(2*K*K)+1;who=-1
        fill=v[i+1]+up(F((2*i+1)*UNIT,2*K*K))
        if fill<val:val=fill;who=-2
        for j,(C,W,U) in enumerate(A):
            den=RATE+U[i];q=(RATE*C[i]+past[j]+den-1)//den
            if q<val:val=q;who=j
        v[i]=val;choice[i]=who
    for j,(C,W,U) in enumerate(A):past[j]+=W[i]*v[i]
 return np.array(v,np.int64),choice
def basics():
 out=[((F(-1),F(0),F(0)),)]
 for c in [F(i,20) for i in range(1,171,3)]+[F(15),F(30)]:
    out.append(((F(-1),F(0),F(0)),(c,c+1,c)))
    for z in (F(1,5),F(1,2)):
        out.append(((F(-1),F(0),-z),(c,c+1,c+z)))
 return out
def run(tag,K,extra):
 pat=basics()
 for f in extra:
    for p in json.loads(Path(f).read_text())['patterns']:pat.append(tuple(tuple(map(F,r)) for r in p))
 pat=[tuple(r for r in p if r[0]<r[1]) for p in pat];pat=list(dict.fromkeys(p for p in pat if p));v,ch=solve(K,pat);used=sorted(set(x for x in ch if x>=0))
 for x in [0,.1,.25,.4,.55,.7,.82,.9,.96]:
    i=round(x*K);print('floor',x,'value',v[i]/UNIT,'mean squared',2*v[i]/UNIT,'action',ch[i],flush=True)
 np.savez_compressed(tag+'.npz',v=v,choice=ch,K=K);Path(tag+'.json').write_text(json.dumps({'K':K,'patterns':[[[str(x) for x in r] for r in p] for p in pat],'used':used,'units':int(v[0])},separators=(',',':')))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3:])
