"""Integer-only independent enclosure via quadratic Bernstein control polygons."""
import json
import sys
from time import monotonic

def ceildiv(a,b):
    return -((-a)//b)

def bound(record, D, N, i, pieces, relaxed, which=None):
    l,r,pl,pr,z,extra=record
    swap = 0 if relaxed else extra
    U=10**8
    T=D*U
    G=10**9
    out=[]
    for side in range(2):
        if which is not None and (side+swap)%2!=which:continue
        if side: a,b=D-pl,D-pr
        else: a,b=pl,pr
        if max(a,b)*N < i*D: continue
        left,right=0,U
        if a*N<i*D: left=U*(i*D-a*N)//((b-a)*N)
        if b*N<i*D: right=ceildiv(U*(a*N-i*D),(a-b)*N)
        z0=(extra if side and relaxed else z)*U
        sg=-1 if side and not relaxed else 1
        # Exact extremum of the rational quadratic on the outward-clipped interval.
        y0=l*U+(r-l)*left; y1=l*U+(r-l)*right
        p0=pl*U+(pr-pl)*left; p1=pl*U+(pr-pl)*right
        if side and relaxed:p0,p1=T-p0,T-p1
        pA=2*(i*T*y0+sg*N*p0*(z0-y0))
        pC=2*(i*T*y1+sg*N*p1*(z0-y1))
        pB=i*T*(y0+y1)+sg*N*(p0*(z0-y1)+p1*(z0-y0))
        den=2*i*T*T
        low=min(pA,pC)*G//den; high=ceildiv(max(pA,pC)*G,den)
        slope=pA+pC-2*pB; root=pA-pB
        if min(0,slope)<root<max(0,slope):
            top=G*(pA*pC-pB*pB);bottom=den*slope
            if bottom<0:top,bottom=-top,-bottom
            low=min(low,top//bottom); high=max(high,ceildiv(top,bottom))
        if side and not relaxed:
            # A nonconstant linear fractional function has monotone range on [0,1].
            for t in (left,right):
                y=l*U+(r-l)*t
                p=pl*U+(pr-pl)*t
                top=(y*T-p*z0)*G; bottom=T*(T-p); assert bottom>0
                low=min(low,top//bottom);high=max(high,ceildiv(top,bottom))
        else:
            low=min(low,z0*G//T);high=max(high,ceildiv(z0*G,T))
        offset=G*((side+swap)%2) if which is None else 0
        out.extend([(low+offset,high+offset),(-high+offset,-low+offset)])
    return out

def circ(bands,per):
    events=[]
    for a,b in bands:
        if b-a>=per:return per
        m=a%per;t=m+b-a
        if t<=per:events.extend([(m,1),(t,-1)])
        else:events.extend([(m,1),(per,-1),(0,1),(t-per,-1)])
    total=depth=last=0
    for x,d in sorted(events):
        if depth: total+=x-last
        depth+=d;last=x
    assert depth==0
    return total

def run(path,N,m,mode):
    data=json.load(open(path));bs=data['blocks'];D=data['den'];G=10**9;num=2*G
    assert bs[0][0]==0 and bs[-1][1]*2==D
    for j,b in enumerate(bs):
        assert b[1]>b[0] and (j==0 or b[0]==bs[j-1][1])
        assert 0<b[2]<D and 0<b[3]<D
        if not mode:assert b[5] in (0,1)
    for i in range(1,N):
        bb=[]
        for b in bs:
            one=bound(b,D,N,i,m,mode);bb.extend(one)
            if any(h-l>=2*G for l,h in one):break
        num+=(2*i+1)*circ(bb,2*G)
    # pi < 355/113. Output is an upper bound multiplied by 10^9, rounded up.
    return ceildiv(355*num,113*2*N*N)
if __name__=='__main__':
    t=monotonic();v=run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    print('integer vertex upper, units 1e-9',v,'elapsed',round(monotonic()-t,1),flush=True)
