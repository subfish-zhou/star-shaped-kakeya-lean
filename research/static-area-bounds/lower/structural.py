from fractions import Fraction as F
def tail():
    n=256;v=4*sum(F(2*i-1,2*n*n)/(1+2*max(4,F(i,n-i))) for i in range(n//2+1,n));assert v>F(3,25);return F(3,25)

