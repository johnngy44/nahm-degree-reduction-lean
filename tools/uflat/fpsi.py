# flint port of tools/family_one/count.py PsiL (same formulas), for speed.
import sys, time, pickle
from fractions import Fraction as Fr
from math import factorial
import flint
Bn={0:Fr(1),1:Fr(-1,2),2:Fr(1,6),3:Fr(0),4:Fr(-1,30),5:Fr(0),6:Fr(1,42),7:Fr(0),8:Fr(-1,30)}
def Q(c): c=Fr(c); return flint.fmpq(c.numerator,c.denominator)
class Ctx:
    def __init__(s,names):
        s.ctx=flint.fmpq_mpoly_ctx.get(names,'lex') if hasattr(flint.fmpq_mpoly_ctx,'get') else flint.fmpq_mpoly_ctx(len(names),flint.Ordering.lex,names)
        s.n=len(names)
    def const(s,c): return s.ctx.from_dict({(0,)*s.n:Q(c)}) if c!=0 else s.ctx.from_dict({})
    def var(s,i): return s.ctx.gens()[i]
def pnc(k):
    l=[0,1]
    for _ in range(k):
        d=[(i+1)*c for i,c in enumerate(l[1:])]
        a=[0]+d; b=[0,0]+d
        l=[ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    return l
def horner(K,u,l):
    r=K.const(0)
    for c in reversed(l): r=r*u+K.const(c)
    return r
def ucoef(n,j):
    e=n+2-2*j
    if e<0: e=0
    return Bn[j]*(-1)**e/(factorial(j)*factorial(e))
def UQ(K,Bq,Cq,X,Y,n):
    z1,z2=K.var(0),K.var(1)
    s=K.const(0)
    for j in range((n+2)//2+1):
        e=max(n+2-2*j,0)
        s+=Q(ucoef(n,j))*(horner(K,X,pnc(max(n-j,0)))*z1**e+horner(K,Y,pnc(max(n-j,0)))*z2**e)
    t=Bq*z1+Cq*z2 if n==1 else K.const(0)
    return -s-t
def cauchy(N,a,b,K): return [sum((a[k]*b[n-k] for k in range(n+1)),K.const(0)) for n in range(N+1)]
def expL(K,N,f):
    out=[K.const(0)]*(N+1); P=[K.const(1)]+[K.const(0)]*N
    for k in range(N+1):
        for m in range(N+1): out[m]+=Q(Fr(1,factorial(k)))*P[m]
        P=cauchy(N,P,f,K)
    return out
def momentQ(K,s11,s12,s22,i,k):
    r=K.const(0)
    for m in range(min(i,k)+1):
        if (i-m)%2==0 and (k-m)%2==0:
            a,b=(i-m)//2,(k-m)//2
            c=Fr(factorial(i)*factorial(k),factorial(a)*factorial(b)*factorial(m)*2**(a+b))
            r+=Q(c)*s11**a*s22**b*s12**m
    return r
def PsiL(K,a,b,d,Bq,Cq,X,Y,J):
    D=(a+X)*(d+Y)-b*b
    E=expL(K,2*J,[K.const(0)]+[UQ(K,Bq,Cq,X,Y,n) for n in range(1,2*J+1)])
    M=6*J
    s11,s12,s22=d+Y,-b,a+X
    mt={}
    T=[K.const(0)]
    for j in range(1,J+1):
        N=3*j; acc=K.const(0)
        for m,c in E[2*j].to_dict().items():
            m=tuple(int(e) for e in m); i,k=m[0],m[1]
            if (i,k) not in mt: mt[(i,k)]=momentQ(K,s11,s12,s22,i,k)
            mono=K.ctx.from_dict({(0,0)+tuple(m[2:]):c})
            acc+=mono*mt[(i,k)]*D**(N-(i+k)//2)
        T.append(acc)
    # log of 1+sum T_j t^j
    out=[K.const(0)]*(J+1); P=[K.const(1)]+[K.const(0)]*J
    for k in range(1,J+1):
        P=cauchy(J,P,T,K)
        for j in range(J+1): out[j]+=Q(Fr((-1)**(k+1),k))*P[j]
    return out
