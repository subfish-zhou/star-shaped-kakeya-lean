from fractions import Fraction as F
import sys,json
from pathlib import Path
PILO=F(314159265358979323,10**17)
D=10**9
def polys(n,rows):
    de=[0]*n;v=[2*i+1 for i in range(n)];w=[2*n-2*x for x in v];c0=[0]*n;c1=[0]*n;b0=b1=0
    for i,j,ty,z in rows:
        assert 0<=i<n and 0<=j<n and 0<=ty<=1 and z>=0
        de[i]+=z;de[j]+=z
        if not ty:c0[i]+=(v[i]-v[j])*z;c1[i]+=(w[i]-w[j])*z
        else:c0[i]+=(v[i]+v[j])*z;c1[i]+=(w[i]+w[j])*z;b0-=2*v[j]*z;b1-=2*w[j]*z
    b0+=sum(c0)-sum(2*V*max(0,dd-D) for V,dd in zip(v,de));b1+=sum(c1)-sum(2*V*max(0,dd-D) for V,dd in zip(w,de))
    m=2*n*n*D;res=[]
    for ell in range(n//2+1):
        res.append((m-2*b1,b1-2*b0,b0))
        if ell<n//2:b0+=c0[ell]-c0[-1-ell];b1+=c1[ell]-c1[-1-ell]
    return res

def certify(lo,hi,pp,qq,n,target):
    # A convex mixture of two lower bounds on a GIVEN vertex has cubic numerator.
    need=target*(2*n*n*D)/PILO;gap=hi-lo;mini=None
    def controls(poly):
        A,B,C=poly;w=(A*lo+B)*lo+C;b1=gap*(2*A*lo+B);b2=gap*gap*A
        return [w,w+b1/2,w+b1+b2]
    def test(vs,dep=0):
        if min(vs)>=need:return min(vs)
        if vs[0]<need or vs[-1]<need or dep>=10:return min(vs)
        a,b,c,d=vs;e=(a+b)/2;f=(b+c)/2;g=(c+d)/2;h=(e+f)/2;i=(f+g)/2;j=(h+i)/2
        u=test((a,e,h,j),dep+1)
        if u<need:return u
        return min(u,test((j,i,g,d),dep+1))
    for p,q in zip(pp,qq):
        a,b,c=controls(p);d,e,f=controls(q);cc=test((a,(d+2*b)/3,(2*e+c)/3,f))
        mini=cc if mini is None else min(cc,mini)
        if mini<need:break
    return PILO*mini/(2*n*n*D)


def check(root):
    doc=json.load(open(root));sources={}
    t=doc
    while True:
        sources[int(t['n'])]=t['rows']
        if 'base' not in t:break
        t=json.load(open(t['base']))
    goal=F(doc['target']);last=F(0);worst=F(2)
    for row in doc['cover']:
        n,l,h=row if len(row)==3 else [doc['n'],*row]
        l,h=F(l),F(h);assert l==last and l<h
        p=polys(n,sources[n][str(l)]);q=polys(n,sources[n][str(h)])
        v=certify(l,h,p,q,n,goal);assert v>=goal;worst=min(worst,v);last=h
    assert last==F(5,16) and PILO*last**2>=goal
    print('restricted lower verified',goal,float(worst))
if __name__=='__main__':check(sys.argv[1] if len(sys.argv)>1 else 'pair736.json')
