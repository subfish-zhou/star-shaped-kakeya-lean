"""Uniform upper price of a root angular component for a list of tighter radial levels."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
import numpy as np

def forced(parent,h,p,d):
    v=(p+d)/h
    if p>=1/2:
        return 2*v
    if p+v>=1/2:
        return max(1-2*p,2*(p+v)-1)
    u=min((1+parent)*(p+v),p+(1+h)*v)
    return 2*v+max(0,1-2*u)/(1+2*h)

def lines(g,hs):
    # Variables are p and d. Root: p>=0,d>=0,(1+g)p+d<=g.
    one=1+0*g
    lst=[(1,0,0),(0,1,0),(1+g,1,-g),(2,0,-1)]
    for h in hs:
        # The continuous piecewise-affine cost can change slopes on these lines.
        lst.extend([(2*(h+1),2,-h),(2*h+1,1,-h),
                    (2*(1+g)*(h+1),2*(1+g),-h),
                    (2*(1+2*h),2*(1+h),-h),
                    (g*h+g-h,g-h,0)])
    return sorted(set(tuple(one*x for x in t) for t in lst))

@lru_cache(4096,typed=True)
def matrices(g,hs):
    ls=lines(g,hs);pts=set()
    exact=isinstance(g,F);eps=0 if exact else 1e-9
    for (a,b,c),(aa,bb,cc) in combinations(ls,2):
        det=a*bb-b*aa
        if not det:continue
        p=(b*cc-bb*c)/det;d=(c*aa-cc*a)/det
        if p>=-eps and d>=-eps and (1+g)*p+d<=g+eps:pts.add((p,d))
    out=[(1+2*d,tuple(forced(g,h,p,d) for h in hs)) for p,d in pts]
    if exact:return tuple(out)
    return np.asarray([e for e,v in out]),np.asarray([v for e,v in out])
def coefficient(g,hs,prices):
    if sum(v/(1+2*h) for h,v in zip(hs,prices))>=1:return 0
    if isinstance(g,F):
        return max(0,max(e-sum(v*t for v,t in zip(s,prices)) for e,s in matrices(g,tuple(hs))))
    e,s=matrices(g,tuple(hs));return max(0,float((e - s@prices).max()))
if __name__=='__main__':
 import sys
 sys.path.insert(0,'../global')
 from nocapcert import big_b
 from twolevel import coef
 for g,h in [(F(a,5),F(b,4)) for a in range(1,22,2) for b in range(1,41,3) if F(a,5)<=F(b,4)]:
    for f in [F(1,9),F(1,3),F(1,2),F(3,4),F(9,10)]:
        w=(1+2*h)*f;a=coefficient(g,[h],[w]);b=coef(g,h,w);old=big_b(g,[h],[w])
        assert abs(float(a-b))<1e-12,(g,h,w,a,b,old)
        assert a<=old
 print('two equivalent computations agreed on all test prices')
