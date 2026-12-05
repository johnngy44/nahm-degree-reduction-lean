# Prototype (mirror) of the Lean per-pair builder and of Deriv7.run, modulo 7.
import sys, pickle, collections
sys.path.insert(0,'/home/claude/part23')
from flint import nmod_poly
from entry import dirs
p=7; NV=10
red=pickle.load(open('/home/claude/part23/Rred.pkl','rb'))
PhiD=pickle.load(open('/home/claude/part23/Phi.pkl','rb'))
# ---- sparse polynomials mod 7 in 10 variables
def norm(d): return {m:c%p for m,c in d.items() if c%p}
def add(a,b):
    r=dict(a)
    for m,c in b.items(): r[m]=(r.get(m,0)+c)%p
    return norm(r)
def smul(k,a): return norm({m:k*c for m,c in a.items()})
def neg(a): return smul(-1,a)
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    r={}
    for m1,c1 in a.items():
        for m2,c2 in b.items():
            m=tuple(x+y for x,y in zip(m1,m2)); r[m]=(r.get(m,0)+c1*c2)%p
    return norm(r)
def const(c): return norm({(0,)*NV:c})
def var(i): return {tuple(1 if j==i else 0 for j in range(NV)):1}
def ppow(a,k):
    r=const(1)
    for _ in range(k): r=mul(r,a)
    return r
def subst(i,s,a):
    r={}
    for m,c in a.items():
        m0=tuple(0 if j==i else e for j,e in enumerate(m))
        r=add(r,mul({m0:c},ppow(s,m[i])))
    return r
def linVar(i,x0): return sub(var(i),const(x0))
def toFP(i,a):
    out=nmod_poly([0],p); x=nmod_poly([0,1],p)
    for m,c in a.items(): out+=c*x**m[i]
    return out
def ofFP(i,f): 
    r={}
    for k in range(f.degree()+1):
        if int(f[k]): r[tuple(k if j==i else 0 for j in range(NV))]=int(f[k])
    return r
def divLinP(i,cpoly,a):
    # a - a|_{x_i=c} = (x_i - c) * H
    r={}
    for m,c in a.items():
        e=m[i]
        for j in range(e):
            mj=tuple(j if t==i else ee for t,ee in enumerate(m))
            r=add(r,mul({mj:c},ppow(cpoly,e-1-j)))
    return r
# ---- Deriv7 mirror
def comb(gs,S):
    r={}
    for g,s in zip(gs,S): r=add(r,mul(g,s))
    return r
def prodU(U,es):
    r=const(1)
    for u,e in zip(U,es): r=mul(r,ppow(u,e))
    return r
def run(steps,S,U):
    S=list(S); U=list(U)
    for (isU,gs,c,es,q,r,m) in steps:
        if c%p==0: return None
        if isU:
            if sub(comb(gs,S),sub(mul(q,r),smul(c,prodU(U,es)))): return None
            U.append(r)
        else:
            if m<1: return None
            if sub(comb(gs,S),smul(c,mul(prodU(U,es),ppow(r,m)))): return None
            S.append(r)
    return S,U
def sStep(gs,c,es,r,m): return (False,gs,c,es,{},r,m)
# ---- forms
def lit(d,order):
    r={}
    for k,c in d.items():
        m=[0]*NV
        for idx,e in zip(order,k): m[idx]=e
        r[tuple(m)]=int(c)%p
    return norm(r)
Rr={j:lit(red[j][1],(6,0,1,2,3,7)) for j in (2,3,4)}
Phi={j:lit(PhiD[j][1],(3,0,1,2,6,7)) for j in (3,4)}
X=var(6); U_=var(7); S_=var(3); T_=var(4)
aP=add(add(mul(X,X),mul(add(smul(2,U_),const(2)),X)),U_)
lamP=sub(add(var(0),mul(var(2),mul(X,X))),smul(2,mul(var(1),X)))
btP=add(add(smul(3,var(0)),mul(smul(4,add(X,U_)),var(1))),mul(smul(3,mul(U_,X)),var(2)))
dtP=sub(mul(aP,lamP),mul(mul(X,add(X,const(1))),btP))
hG=sub(add(mul(S_,X),lamP),X)
def sp(al,be,ga,u,f):
    return subst(0,smul(al,T_),subst(1,smul(be,T_),subst(2,smul(ga,T_),subst(7,const(u),f))))
x=nmod_poly([0,1],p)
def strip(g,f):
    e=0
    while g.degree()>=1 and f.degree()>=1 and (g%f)==0: g=g//f; e+=1
    return e,g
def xg(a,b):
    g,s,t=a.xgcd(b); return g,s,t
def root_shape(h):
    # h = c (X-x0)^e ?
    for x0 in range(p):
        e,r=strip(h,x-x0)
        if e>0 and r.degree()==0: return x0,e,int(r[0])
    return None
