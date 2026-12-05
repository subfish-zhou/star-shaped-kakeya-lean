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
        if a*N<i*D: left=ceildiv(U*(i*D-a*N),(b-a)*N)
        if b*N<i*D: right=U*(a*N-i*D)//((a-b)*N)
        if left>right:continue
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
        low=ceildiv(min(pA,pC)*G,den); high=max(pA,pC)*G//den
        slope=pA+pC-2*pB; root=pA-pB
        if min(0,slope)<root<max(0,slope):
            top=G*(pA*pC-pB*pB);bottom=den*slope
            if bottom<0:top,bottom=-top,-bottom
            low=min(low,ceildiv(top,bottom)); high=max(high,top//bottom)
        if side and not relaxed:
            # A nonconstant linear fractional function has monotone range on [0,1].
            for t in (left,right):
                y=l*U+(r-l)*t
                p=pl*U+(pr-pl)*t
                top=(y*T-p*z0)*G; bottom=T*(T-p); assert bottom>0
                low=min(low,ceildiv(top,bottom));high=max(high,top//bottom)
        else:
            low=min(low,ceildiv(z0*G,T));high=max(high,z0*G//T)
        if high<low:continue
        offset=G*((side+swap)%2) if which is None else 0
        out.extend([(low+offset,high+offset),(-high+offset,-low+offset)])
    return out

