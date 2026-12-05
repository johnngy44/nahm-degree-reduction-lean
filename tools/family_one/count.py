# Mirror of Calc.lean's PsiL, counting term products and merge steps (cost model for the kernel).
import sys
from fractions import Fraction as Fr
from math import factorial
sys.setrecursionlimit(10000)
C={'tp':0,'mg':0,'mul':0}
B={0:Fr(1),1:Fr(-1,2),2:Fr(1,6),3:Fr(0),4:Fr(-1,30),5:Fr(0),6:Fr(1,42)}
def add(p,q):
    C['mg']+=len(p)+len(q)
    r=dict(p)
    for m,c in q.items():
        v=r.get(m,0)+c
        if v==0: r.pop(m,None)
        else: r[m]=v
    return r
def mulTerm(m,c,q):
    C['tp']+=len(q)
    return {tuple(a+b for a,b in zip(m,k)):c*v for k,v in q.items()}
def mul(p,q):
    C['mul']+=1
    acc={}
    for m,c in reversed(list(p.items())):
        acc=add(mulTerm(m,c,q),acc)
    return acc
def smul(c,p): return {} if c==0 else {m:c*v for m,v in p.items()}
def neg(p): return smul(-1,p)
def sub(p,q): return add(p,neg(q))
def const(n,c): return {} if c==0 else {(0,)*n:Fr(c)}
def var(n,i): return {tuple(1 if k==i else 0 for k in range(n)):Fr(1)}
def pw(n,p,k):
    r=const(n,1)
    for _ in range(k): r=mul(r,p)
    return r
def pnc(k):
    l=[0,1]
    for _ in range(k):
        d=[(i+1)*c for i,c in enumerate(l[1:])]  # derivative
        a=[0]+d; b=[0,0]+d
        l=[ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    return l
def horner(n,u,l):
    if not l: return {}
    return add(const(n,l[0]),mul(u,horner(n,u,l[1:])))
def sumRange(f,n):
    r={}
    for j in range(n): r=add(r,f(j))
    return r
def ucoef(n,j): 
    e=n+2-2*j
    if e<0: e=0
    return B[j]*(-1)**e/ (factorial(j)*factorial(e))
def UQ(nv,Bq,Cq,X,Y,n):
    s=sumRange(lambda j: smul(ucoef(n,j), add(mul(horner(nv,X,pnc(max(n-j,0))),pw(nv,var(nv,0),max(n+2-2*j,0))),
                                              mul(horner(nv,Y,pnc(max(n-j,0))),pw(nv,var(nv,1),max(n+2-2*j,0))))),(n+2)//2+1)
    t=add(mul(Bq,var(nv,0)),mul(Cq,var(nv,1))) if n==1 else {}
    return sub(neg(s),t)
def get(l,n): return l[n] if n<len(l) else {}
def cauchyL(N,a,b): return [sumRange(lambda k: mul(get(a,k),get(b,n-k)),n+1) for n in range(N+1)]
def unitL(nv,N): return [const(nv,1) if n==0 else {} for n in range(N+1)]
def powsL(nv,N,f):
    out=[];L=unitL(nv,N)
    for r in range(N+1):
        out.append(L)
        if r<N: L=cauchyL(N,L,f)
    return out
def expL(nv,N,f):
    P=powsL(nv,N,f)
    return [sumRange(lambda k: smul(Fr(1,factorial(k)),get(P[k],m)),m+1) for m in range(N+1)]
def momentQ(nv,s11,s12,s22,i,k):
    def term(m):
        if (i-m)%2==0 and (k-m)%2==0:
            a,b=(i-m)//2,(k-m)//2
            c=Fr(factorial(i)*factorial(k),factorial(a)*factorial(b)*factorial(m)*2**(a+b))
            return smul(c,mul(mul(pw(nv,s11,a),pw(nv,s22,b)),pw(nv,s12,m)))
        return {}
    return sumRange(term,min(i,k)+1)
def PsiL(nv,a,b,d,Bq,Cq,X,Y,J,cache_moments=False):
    D=sub(mul(add(a,X),add(d,Y)),mul(b,b))
    E=expL(nv,2*J,[ {} if n==0 else UQ(nv,Bq,Cq,X,Y,n) for n in range(2*J+1)])
    M=6*J
    mt=[[momentQ(nv,add(d,Y),neg(b),add(a,X),i,k) for k in range(M+1)] for i in range(M+1)]
    Dp=[pw(nv,D,e) for e in range(3*J+1)]
    T=[]
    for j in range(J+1):
        if j==0: T.append({}); continue
        N=3*j; acc={}
        cache={}
        for m,c in reversed(list(get(E,2*j).items())):
            i,k=m[0],m[1]
            key=(i,k)
            if cache_moments and key in cache: md=cache[key]
            else:
                md=mul(mt[i][k],Dp[N-(i+k)//2]); cache[key]=md
            acc=add(mulTerm((0,0)+m[2:],c,md),acc)
        T.append(acc)
    P=powsL(nv,J,T)
    return [sumRange(lambda k: {} if k==0 else smul(Fr((-1)**(k+1),k),get(P[k],j)),j+1) for j in range(J+1)],len(get(E,2*J))
def run(kind,J,cm=False):
    for k in C: C[k]=0
    if kind=='point':
        r,ne=PsiL(2,const(2,2),const(2,1),const(2,1),const(2,Fr(1,3)),const(2,Fr(-1,5)),const(2,1),const(2,2),J,cm)
    else:
        r,ne=PsiL(6,const(6,1),neg(var(6,3)),const(6,1),var(6,4),var(6,5),var(6,2),var(6,2),J,cm)
    return dict(C),len(r[J]),ne,r[J]
if __name__=='__main__':
    kind=sys.argv[1]; J=int(sys.argv[2]); cm=len(sys.argv)>3
    c,l,ne,res=run(kind,J,cm)
    if kind=='point': print(kind,J,c,'Psi=',res)
    else: print(kind,J,c,'terms',l,'E_2J terms',ne)
