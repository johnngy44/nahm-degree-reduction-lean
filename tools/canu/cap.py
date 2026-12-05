from math import comb
p=7
def dsc(F,b,i):
    r=1
    for k in range(i): r=r*(F-k*b)%p
    return r%p
def cprod(F,Fp,b,kap,n):
    return sum(comb(n,i)*dsc(F,b,i)*pow(kap,i,p)*dsc(Fp,b,n-i) for i in range(n+1))%p
def Pg(n,a,b,d,X,Y):
    return (-Y*cprod(1,-a,b,-X,n) - cprod(d,b*b-a*d,b,-X,n))%p
def q(a,b,d,h): return (d*(d-1)*h**3 - b*b*(b+2*d-1)*h*h + b**3*(2*a-1+b)*h - b**3*a*(a-1))%p
for (a,b,d) in [(1,3,5),(1,5,6)]:
    print((a,b,d),[q(a,b,d,h) for h in range(7)])
    h=2; X=(h-a)%p; Y=(b*b*pow(h,p-2,p)-d)%p
    print(' crit h',h,'X',X,'Y',Y,'D',(h*(d+Y)-b*b)%p, [Pg(n,a,b,d,X,Y) for n in range(1,7)])
    # y = Y/(1+Y)
    print(' y', Y*pow(1+Y,p-2,p)%p)
