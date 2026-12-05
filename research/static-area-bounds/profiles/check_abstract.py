from fractions import Fraction as F
import sys,json
def check(path):
    d=json.load(open(path));a=F(d['a']);n=d['n'];D=d['D'];den=d['den'];w=d['f'];g=d['U']
    xd=a.denominator*n;step=a.denominator-2*a.numerator;x=[a.numerator*n+step*i for i in range(n+1)]
    assert n>0 and D>0 and 0<a<F(1,2) and den==4*xd*D
    assert len(w)==len(g)==n+1 and w[0]==D and w[-1]==0 and min(g)>=0
    gaps=[step*(w[i]-w[i+1]) for i in range(n)];assert min(gaps)>=0
    for i,(xx,t,v) in enumerate(zip(x,w,g)):
        b=max(gaps[max(0,i-1):min(n,i+1)])
        assert all(v+y-b>=4*(xx-s)*t and v+y-b>=4*((xx+s)*t-s*D) for s,y in zip(x,g))
        assert v-b>=4*((xx+x[-1])*t-x[-1]*D)
        if i<n:assert x[i+1]*g[i]>=x[i]*g[i+1]
        assert w[i]+w[n-i]==D
    norm=a*a+F(step,xd)*F(2*sum(g)-g[0]-g[-1],den)
    result=F(314159265358979324,10**17)*norm;assert result==F(d['bound'])
    print(path,'verified restricted upper',float(result))
if __name__=='__main__':
 for path in (sys.argv[1:] or ['absroof_1536_.146725.json']):check(path)
