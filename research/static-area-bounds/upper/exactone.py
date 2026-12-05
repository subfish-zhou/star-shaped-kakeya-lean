"""Exact area above any baseline of a fixed piecewise, constant-focus one-arm template."""
from fractions import Fraction as F
from itertools import combinations,pairwise
from functools import lru_cache
def hull(intervals,t):
    events=[]
    for (a,b),(c,d) in intervals:
        lo=a+b*t;hi=c+d*t
        if hi-lo>=1:return F(1)
        x=lo%1;y=x+hi-lo;events.append((x,min(1,y)))
        if y>1:events.append((F(0),y-1))
    total=end=F(0)
    for x,y in sorted(events):total+=max(0,y-max(x,end));end=max(end,y)
    return total
@lru_cache(50)
def profile(blocks):
    intervals=[]
    for a,b,z in blocks:
        x=(z,-max(0,b-z));y=(z,max(0,z-a));intervals.extend([(x,y),((-y[0],-y[1]),(-x[0],-x[1]))])
    sat=1/max(c[1]-a[1] for a,c in intervals);points=[p for seg in intervals for p in seg]+[(F(0),F(0))];knots={F(0),sat}
    for (a,b),(c,d) in combinations(points,2):
        if b==d:continue
        u=a-c;v=u+(b-d)*sat
        for i in range(min(u,v)//1,max(u,v)//1+2):
            t=(i-u)/(b-d)
            if 0<t<sat:knots.add(t)
    x=sorted(knots);width=[hull(intervals,t) for t in x];total=F(0);pieces=[]
    for k,(a,b) in enumerate(pairwise(x)):
        m=(width[k+1]-width[k])/(b-a);q=width[k]-m*a
        f0=-2*m/(1+a)-(q-m)/(1+a)**2
        pieces.append((a,b,m,q,total-f0))
        total+=-2*m/(1+b)-(q-m)/(1+b)**2-f0
    return pieces,sat,total
def above(template,r):
    if r>=1:return F(0)
    pieces,sat,total=profile(template)
    if r<=1/(1+sat):return total+1/(1+sat)**2-r*r
    x=1/r-1
    for a,b,m,q,c in pieces:
        if x<=b:return c-2*m/(1+x)-(q-m)/(1+x)**2
    raise AssertionError
def templates():
 f=lambda x:F(x,10000)
 ans=[tuple((f(a),f(b),f(z)) for a,b,z in [(0,227,227),(227,306,285),(306,2036,306),(2036,5000,2036)])]
 for d in map(F,['.12','.23','.34','.45','.56','.67','.78','.88','.96']):
    c=min(F('.36'),d/3+2*d*d/9);ans.append(((F(0),c/2,(1-d)*c/2),(c/2,F(1,2),c/2)))
 return tuple(ans)
@lru_cache(40000)
def completion(a,b):
    p=1-b
    if a>=p:return F(0)
    return p*p*min(above(v,a/p) for v in templates())/2
