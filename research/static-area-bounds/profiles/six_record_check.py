"""Reference verifier for six complete needle records, pure Python 3, no data files."""
from fractions import Fraction as F
import sys
records = [
 (0,121,1662,1786,114,116,0),
 (121,194,1779,1679,135,138,0),
 (194,245,1742,1711,220,222,0),
 (245,727,1726,1349,245,245,0),
 (727,915,1349,1114,245,245,0),
 (915,1000,888,998,1755,1759,1)]
def clip(v):
    return min(F(1),max(F(0),v))
def quad(x,y,z):
    """True interval of the quadratic with three Bernstein controls."""
    vs=[x,z];k=x-2*y+z
    if k and 0<(x-y)/k<1:vs.append((x*z-y*y)/k)
    return min(vs),max(vs)
def span(row,side,s):
    l,r,p0,p1,z0,z1,flip=row
    sg=1 if side==flip else -1
    a,b=(p0,p1) if sg==1 else (1-p0,1-p1)
    if max(a,b)<s:return
    lo=F(0) if a>=s else (s-a)/(b-a)
    hi=F(1) if b>=s else (s-a)/(b-a)
    def point(t):return l+(r-l)*t,p0+(p1-p0)*t,z0+(z1-z0)*t
    u,p,z=point(lo);v,q,w=point(hi)
    left,right=quad(u+sg*p*(z-u)/s,(u+v+sg*(p*(w-v)+q*(z-u))/s)/2,v+sg*q*(w-v)/s)
    if sg==1:ep=[z,w]
    else:
        # Positive Bernstein denominator: the rational curve stays in the hull of these ratios.
        ep=[(u-p*z)/(1-p),(u+v-p*w-q*z)/(2-p-q),(v-q*w)/(1-q)]
    return min(left,*ep),max(right,*ep)
def main(n,parts):
    G=10**9;rows=[]
    for l,r,p,q,z,w,flip in records:
        for t in range(parts):
            def ends(a,b):return [F(a*parts+(b-a)*k,2000*parts) for k in (t,t+1)]
            rows.append((*ends(l,r),*ends(p,q),*ends(z,w),flip))
    value=2*G
    for i in range(1,n):
        arcs=[];s=F(i,n)
        for side in (0,1):
            for row in rows:
                span0=span(row,side,s)
                if span0 is None:continue
                x,y=span0;l=x.numerator*G//x.denominator;r=-(-y.numerator*G//y.denominator)
                for u,v in [(side*G+l,side*G+r),(side*G-r,side*G-l)]:
                    if v-u>=2*G:arcs=[(0,2*G)];break
                    k=u//(2*G);u-=2*k*G;v-=2*k*G
                    arcs.append((u,min(v,2*G)))
                    if v>2*G:arcs.append((0,v-2*G))
                if arcs==[(0,2*G)]:break
            if arcs==[(0,2*G)]:break
        width=end=0
        for l,r in sorted(arcs):
            if r>end:width+=r-max(l,end);end=r
        value+=(2*i+1)*width
    cost=F(355*value,113*2*n*n*G)
    print('shells',n,'row splits',parts,'upper',cost,'decimal',float(cost),
          'below pi/12',cost<F(314159,1200000),flush=True)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 8192,int(sys.argv[2]) if len(sys.argv)>2 else 2)
