"""Independent exact test of the continuous-parameter upper in monotone_roof.md."""
import json,sys
from fractions import Fraction as F
from itertools import pairwise
def check(path):
    j=json.load(open(path));n=j['n'];a=F(j['a']);d=(1-2*a)/n
    x=[a+k*d for k in range(n+1)];f=[F(t,j['fd']) for t in j['f']];h=list(map(F,j['h']));v=list(map(F,j['V']))
    assert all(len(w)==n+1 for w in (f,h,v));assert f[0]==1 and f[-1]==0 and h[0]==h[-1]==0
    assert all(p>q for p,q in pairwise(f)) and all(p>=q for p,q in pairwise([v[i]/x[i] for i in range(n+1)]))
    assert all(s+e==1 for s,e in zip(f,f[::-1])) and h==h[::-1]
    sl=[(w-z)/(t-s) for (w,z),(t,s) in zip(pairwise(h),pairwise(f))]
    assert all(u<=w for u,w in pairwise(sl))
    assert all(0<=z<=min(t*xx,(1-t)*(1-xx)) for t,xx,z in zip(f,x,h))
    for k,(xx,vv) in enumerate(zip(x,v)):
        bump=d/4*max(f[i]-f[i+1] for i in range(max(0,k-1),min(n,k+1)))
        assert all(vv-bump>=xx*f[i]-h[i] for i in range(k,n+1))
        assert all(vv>=z-xx*min(t,1-t) for z,t in zip(h,f))
    vtot=F(314159265358979324,10**17)*(a*a+d*(2*sum(v)-v[0]-v[-1]));assert vtot==F(j['ub'])
    print(path,n,'verified',float(vtot),flush=True)
if __name__=='__main__':
 for path in sys.argv[1:]:check(path)
