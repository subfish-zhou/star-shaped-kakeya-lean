from fractions import Fraction as F
def shell(B,w,a,n=1024):
    # Right endpoint halo factor gives a lower right Riemann enclosure against the exact radial integral.
    v=F(0);x=a
    for i in range(1,n+1):
        y=a+(B-a)*F(i,n)
        if i<n:v+=(y*y-x*x)/(2*(1+2*max(2*B/w-1,y/(B-y))))
        x=y
    return v
def pay(a,w):
    b=a+w
    return min(shell(b,w,a),shell(2*b,w,b))
def bounds():
    # A strip of width H contains the entire chosen triangle, even if its true height is smaller than H.
    for t,H,w in [('.27','.275','.295'),('.275','.293','.29'),('.293','.30','.28')]:
        t,H,w=map(F,(t,H,w));v=t/2+F(3,2)*min(pay(F(0),w),pay(H,F(4,5)-H-w));yield t,H,v
def check(target):
    prior=F('.27')
    for t,H,v in bounds():assert prior==t and v>=target;prior=H
    assert prior/2>=target
if __name__=='__main__':
    for a,b,v in bounds():print(str(a),str(b),float(v),v*10**10//1)
