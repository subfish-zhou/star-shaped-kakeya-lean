"""Evaluate a monotone concave whole-needle profile without a radial shell step error."""
from fractions import Fraction as F
from itertools import pairwise
from bisect import bisect_left
from pathlib import Path
import json,sys
PI=F(314159265358979324,10**17)
def check(path,m):
    o=json.load(open(path));a=F(o['a']);n=o['n'];d=(1-2*a)/n
    f=[F(v,o['fd']) for v in o['f']];h=list(map(F,o['h']));x=[a+i*d for i in range(n+1)]
    assert f[0]==1 and f[-1]==0 and all(p>q for p,q in pairwise(f)) and all(f[i]+f[-1-i]==1 for i in range(n+1))
    assert h[0]==h[-1]==0 and h==h[::-1] and all(0<=z<=min(t*s,(1-t)*(1-s)) for t,z,s in zip(f,h,x))
    sl=[(y-z)/(p-q) for (y,z),(p,q) in zip(pairwise(h),pairwise(f))];assert all(u<=v for u,v in pairwise(sl))
    def expand(w):
        return [((m-j)*l+j*r)/m for l,r in pairwise(w) for j in range(m)]+[w[-1]]
    X=expand(x);T=expand(f);H=expand(h);ds=d/m
    # Endpoint phase running maximum, enclosing one rational quadratic on each subcell.
    G=[F(0)]*len(X);G[-1]=T[-1]-H[-1]/X[-1]
    for i in reversed(range(len(X)-1)):
        s,r=X[i:i+2];u,v=T[i:i+2];y,z=H[i:i+2]
        G[i]=max(G[i+1],u-y/s,v-z/r,(s*v+r*u-y-z)/(s+r))
    E=[]
    for s in X:
        i=bisect_left(sl,s);E.append(h[i]-s*f[i])
    U=[max(s*z,y) for s,z,y in zip(X,G,E)]
    # On a subcell, abs(f') times s^2 added to the uncapped transverse width is convex.
    # Trapezoid plus abs(f')*ds^3/6 then bounds the integral. Summing abs(f')*ds gives one.
    price=PI*(a*a+ds*(2*sum(U)-U[0]-U[-1])+ds*ds/3)
    print(path,'parts',m,'upper',float(price),'ceil e-12',-(-price.numerator*10**12//price.denominator),flush=True)
    return price
if __name__=='__main__':
 for path in sys.argv[2:]:check(path,int(sys.argv[1]))
