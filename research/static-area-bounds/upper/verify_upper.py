"""Read the complete templates and evaluate their physical bound, with no earlier price tables."""
from fractions import Fraction as F
from functools import lru_cache,cache
from itertools import groupby,pairwise
from heapq import heappush,heappop
from pathlib import Path
from hashlib import sha256
import os,json,ctypes as ct,sys
import numpy as np
from roundout import bound as sweepup,ceildiv
from roundin import bound as sweepdown
G=UNIT=10**9
D=10**8
RATE=10**7
LL=ct.POINTER(ct.c_int64)
II=ct.POINTER(ct.c_int32)
def merge(segments,period):
    pieces=[]
    for a,b in segments:
        if b-a>=period:return [(0,period)]
        x=a%period;y=x+(b-a)
        pieces.append((x,min(period,y)))
        if y>period:pieces.append((0,y-period))
    result=[]
    for a,b in sorted(pieces):
        if result and a<=result[-1][1]:result[-1]=(result[-1][0],max(result[-1][1],b))
        else:result.append((a,b))
    return result

def checks(bs,D):
    assert bs[0][0]==0 and bs[-1][1]*2==D
    for i,b in enumerate(bs):
        assert b[0]<b[1] and (i==0 or bs[i-1][1]==b[0])
        assert 0<b[2]<D and 0<b[3]<D and b[5] in (0,1)

def section(active,N,i,which,inward):
    if i==0:return [(0,G)]
    seg=[]
    op=sweepdown if inward else sweepup
    for b in active:
        z=op(b,D,N,i,1,0,which)
        if any(v-u>=G for u,v in z):return [(0,G)]
        seg.extend(z)
    return merge(seg,G)

def compactkey(bs):
 return sha256(json.dumps(bs,separators=(',',':')).encode()).hexdigest()[:24]

def up(x):return -(-x.numerator//x.denominator)

@lru_cache(4096)
def side(l,v,K):
 # p is restricted to [l,v]; focus separation divided by source width is 1/(v-l).
 d=v-l;qs=[F(j,K) for j in range(K+1)];U=[F(0)]*(K+2);C=[F(0)]*(K+1)
 cut=sorted({F(0),v,max(F(0),2*l-1),max(F(0),2*v-1)})
 def primitive(s,p):
    if p is None:return (s-s*s+s**3/3)/(4*d)
    return (1-p)*(p*s-s*s/2)/d
 pieces=[]
 for a,b in pairwise(cut):
    m=(a+b)/2;p=None if l<=(1+m)/2<=v else l if (1+m)/2<l else v
    pieces.append((a,b,p))
 for j in range(K,-1,-1):
    s=qs[j]
    if s>0 and s<v:
       p=max(l,min(v,(1+s)/2));U[j]=(1-p)*(p/s-1)/d
    if s<v:
       C[j]=sum(primitive(b,p)-primitive(max(s,a),p) for a,b,p in pieces if s<b)
 # For cell value i, the total transition intensity beyond a nonzero rounding threshold is U[i+1].
 W=[0]+[up(RATE*(U[i]-U[i+1])) for i in range(1,K+1)]
 return np.array([up(UNIT*z) for z in C],np.int64),np.array(W,np.int64),np.array([int(RATE*U[j+1]//1) for j in range(K+1)],np.int64)

def actions(B,gap):
 return [(F(i,B),F(j,B)) for i in range(B) for j in range(i+gap,B+1)]

def prepare(A,K):
 C=[];W=[];U=[]
 for l,v in A:
    c0,w0,u0=side(l,v,K);c1,w1,u1=side(1-v,1-l,K)
    C.append((c0,c1));W.append((w0,w1));U.append((u0,u1))
 return [np.ascontiguousarray(z) for z in (C,W,U)]

def close(V,unit=10**9):
    M=len(V);K=M-1;T=V.copy()
    for _ in range(2):
        T=np.minimum.accumulate(T,axis=0)
        # For r>i, V[r]+(r^2-i^2)/(2K^2). Compute the entire lower envelope with one suffix minimum.
        i=np.arange(M,dtype=np.int64)[:,None];scale=2*K*K
        plus=T*scale+i*i*unit
        suffix=np.minimum.accumulate(plus[::-1],axis=0)[::-1]
        T=np.minimum(T,(suffix-i*i*unit+scale-1)//scale).T.copy()
    return T

def opt(C,P,gs,D0,V0):
 M=len(V0);A=len(C);c,w,u=D0
 gd=ct.CDLL(str(Path('libexactpolicy.so').resolve())).optimize
 gd.argtypes=[ct.c_int,ct.c_int,II,LL,II,ct.c_int,LL,LL,LL,LL,II]
 v=np.ascontiguousarray(V0.copy(),dtype=np.int64);ch=np.full(v.shape,-1,np.int32)
 gd(A,M,P.ctypes.data_as(II),C.ctypes.data_as(LL),gs.ctypes.data_as(II),len(c),c.ctypes.data_as(LL),w.ctypes.data_as(LL),u.ctypes.data_as(LL),v.ctypes.data_as(LL),ch.ctypes.data_as(II))
 assert v.min()>=0 and np.all(v<=V0)
 return v,ch

def eventstate(bs,K,R):
 folder=Path(f'eventcache_{K}_{R}');folder.mkdir(exist_ok=True);file=folder/(compactkey(bs)+'.npz')
 if file.exists():
    v=np.load(file);return v['c'],v['p']
 checks(bs,D);active=[b[:6] for b in bs if b[6]];assert R%K==0
 ev=[(0,2,0,0),(G//2,2,0,0)]
 for l,r,p,q,z,s,on in bs:
    if not on:ev.extend([(l*(G//D),2,0,1),(r*(G//D),2,0,-1)])
 cost=[]
 for s in (0,1):
    sh=[0]*(R+1)
    for i in reversed(range(R)):
        w=sum(r-l for l,r in section(active,R,i,s,False));sh[i]=sh[i+1]+w*(2*i+1)
    cost.append([ceildiv(sh[i*(R//K)]*UNIT,2*R*R*G) for i in range(K+1)])
    for i in range(1,K+1):
        for l,r in section(active,K,i,s,True):
            if l>=G//2:break
            ev.extend([(l,s,i,1),(min(G//2,r),s,i,-1)])
 h=np.zeros((K+1,K+1),np.int64);cnt=[[0]*(K+1) for _ in (0,1)];heap=[[],[]];cur=[0,0];prev=0;missing=0
 for x,grp in groupby(sorted(ev),key=lambda u:u[0]):
    if missing:h[cur[0],cur[1]]+=2*(x-prev)
    for _,s,i,w in grp:
        if s==2:missing+=w
        else:
            cnt[s][i]+=w
            if w>0:heappush(heap[s],-i)
    for s in (0,1):
        while heap[s] and cnt[s][-heap[s][0]]==0:heappop(heap[s])
        cur[s]=-heap[s][0] if heap[s] else 0
    prev=x
 assert h.sum()==sum(2*(b[1]-b[0])*(G//D) for b in bs if not b[6])
 c=np.array(cost,np.int64);tmp=file.with_suffix(f'.{os.getpid()}.npz');np.savez_compressed(tmp,c=c,p=h);tmp.replace(file);return c,h

def sectionfree(bs,R,j,side,out):
 if j==0:return [(0,G)]
 rr=[];method=sweepup if out else sweepdown
 for row in bs:
    bands=method(row,D,R,j,1,0,side)
    assert len(bands) in (0,2)
    if bands:
        l,r=bands[0];assert (l,r)==(-bands[1][1],-bands[1][0])
        if r-l>=G:return [(0,G)]
        rr.append((l,r))
 return merge(rr,G)

def statefree(bs,K,R,section=sectionfree,prefix='freecache',validator=None):
 dir=Path(f'{prefix}_{K}_{R}');dir.mkdir(exist_ok=True);f=dir/(compactkey(bs)+'.npz')
 if f.exists():d=np.load(f);return d['c'],d['p']
 if validator is None:assert all(l<r and 0<p<D and 0<q<D and sw in (0,1) for l,r,p,q,*z,sw in bs)
 else:assert all(validator(row) for row in bs)
 src=merge([(l*(G//D),r*(G//D)) for l,r,*_ in bs],G);cov=sum(r-l for l,r in src);assert 0<cov<=G
 ev=[(0,3,0,0),(G,3,0,0)]
 for l,r in src:ev.extend([(l,2,0,1),(r,2,0,-1)])
 cost=[]
 for s in (0,1):
    sh=[0]*(R+1)
    for i in reversed(range(R)):
        w=sum(r-l for l,r in section(bs,R,i,s,True));sh[i]=sh[i+1]+(2*i+1)*w
    cost.append([ceildiv(sh[i*(R//K)]*UNIT,2*R*R*G) for i in range(K+1)])
    for i in range(1,K+1):
        for l,r in section(bs,K,i,s,False):ev.extend([(l,s,i,1),(r,s,i,-1)])
 p=np.zeros((K+1,K+1),np.int64);prev=0;cnt=[[0]*(K+1) for _ in (0,1)];heap=[[],[]];cur=[0,0];sup=0
 for pos,g in groupby(sorted(ev),key=lambda x:x[0]):
    if not sup:p[cur[0],cur[1]]+=pos-prev
    for x,s,i,v in g:
        if s==3:continue
        if s==2:sup+=v
        else:
            cnt[s][i]+=v
            if v>0:heappush(heap[s],-i)
    for s in (0,1):
        while heap[s] and not cnt[s][-heap[s][0]]:heappop(heap[s])
        cur[s]=-heap[s][0] if heap[s] else 0
    prev=pos
 assert p.sum()==G-cov;c=np.array(cost,np.int64);tmp=f.with_suffix(f'.{os.getpid()}.npz');np.savez_compressed(tmp,p=p,c=c);tmp.replace(f);return c,p

def sweep(row,N,i,side,out):
    l,r,p,q,z,w,sw=row
    if z==w:
        bd=(sweepup if out else sweepdown)([l,r,p,q,z,sw],D,N,i,1,0,side)
        return bd[0] if bd else None
    neg=side^sw
    a,b=(D-p,D-q) if neg else (p,q)
    if max(a,b)*N<i*D:return None
    U=10**8;T=D*U
    floor=lambda n,d:n//d
    down,up=(floor,ceildiv) if out else (ceildiv,floor)
    left=0 if a*N>=i*D else down(U*(i*D-a*N),(b-a)*N)
    right=U if b*N>=i*D else up(U*(a*N-i*D),(a-b)*N)
    if left>right:return None
    def values(t):return (l*U+(r-l)*t,p*U+(q-p)*t,z*U+(w-z)*t)
    y0,p0,z0=values(left);y1,p1,z1=values(right)
    sg=-1 if neg else 1
    A=2*(i*T*y0+sg*N*p0*(z0-y0));C=2*(i*T*y1+sg*N*p1*(z1-y1));B=i*T*(y0+y1)+sg*N*(p0*(z1-y1)+p1*(z0-y0))
    den=2*i*T*T;lo=down(min(A,C)*G,den);hi=up(max(A,C)*G,den)
    s=A+C-2*B;k=A-B
    if min(0,s)<k<max(0,s):
        n=G*(A*C-B*B);d=den*s
        if d<0:n,d=-n,-d
        lo=min(lo,down(n,d));hi=max(hi,up(n,d))
    if not neg:
        lo=min(lo,down(min(z0,z1)*G,T));hi=max(hi,up(max(z0,z1)*G,T))
    else:
        def end(y,v,f):return (G*(y*T-v*f),T*(T-v))
        pts=[end(y0,p0,z0),end(y1,p1,z1)]
        mid=(left+right)//2;ym,pm,zm=values(mid);pts.append(end(ym,pm,zm))
        if out:
            # A positive denominator makes the rational Bernstein curve a convex combination of its controls.
            for ya,pa,za,yb,pb,zb in [(y0,p0,z0,ym,pm,zm),(ym,pm,zm,y1,p1,z1)]:
                pts.append((G*((ya+yb)*T-pa*zb-pb*za),T*(2*T-pa-pb)))
        for n,d in pts:lo=min(lo,down(n,d));hi=max(hi,up(n,d))
    return (lo,hi) if lo<=hi else None

def glide_section(bs,R,j,side,out):
    if not j:return [(0,G)]
    z=[]
    for b in bs:
        v=sweep(b,R,j,side,out)
        if v:
            if v[1]-v[0]>=G:return [(0,G)]
            z.append(v)
    return merge(z,G)

def state(bs,K,R):return statefree(bs,K,R,glide_section,'glidecache')

def one(K):
 T=np.zeros((K+1,K+1),np.int64)
 for j in range(K):
    p=K-j
    for i in range(p):
        # extra one-sided exact mean at reachable opposite floor j/K, p=(K-j)/K.
        T[i,j]=ceildiv((p-i)**2*(p+2*i)*UNIT,6*K*K*p)
 return np.minimum(T,T.T)


def check(spec,k,shells):
    assert shells%k==0
    entries=[(n,b,0) for n,b in spec['regular']]+[(n,b,1) for n,b in spec['free']]
    num=2*len(entries);m=k+1
    costs=np.empty((num,2,m),np.int64);cdf=np.empty((m,m,num),np.int32)
    for j,(name,blocks,mode) in enumerate(entries):
        c,h=(state if mode else eventstate)(blocks,k,shells)
        s=h.cumsum(axis=0).cumsum(axis=1)
        assert s[-1,-1]<G
        costs[2*j]=c;costs[2*j+1]=c[::-1];cdf[:,:,2*j]=s;cdf[:,:,2*j+1]=s.T
        if j%8==0:print('priced template',j+1,'of',len(entries),flush=True)
    v=one(k);d=prepare(actions(18,2),k);g=np.zeros((num,2),np.int32)
    for i in range(3):
        w,_=opt(costs,cdf,g,d,v);v=close(w)
    ans=ceildiv(355*int(v[0,0]),113)
    print('physical outward upper in units of 1e-9 =',ans,flush=True)
    if k==spec['K'] and shells==spec['R']:assert ans==spec['units']
if __name__=='__main__':
    o=json.load(open('directions.json'));check(o,int(sys.argv[1]) if len(sys.argv)>1 else o['K'],int(sys.argv[2]) if len(sys.argv)>2 else o['R'])
