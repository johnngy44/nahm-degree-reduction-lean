# Faithful mirror of the Lean builder (Ent24PairDefs.lean): list polynomials over F_7 as in FPoly.lean.
import sys, pickle, collections
sys.path.insert(0,'/home/claude/part24')
from proto import (p,NV,add,sub,mul,neg,smul,const,var,ppow,subst,linVar,run,sStep,Rr,Phi,aP,lamP,btP,dtP,hG,sp,X,S_,T_,divLinP)
from entry import dirs
# ---- FPoly.lean
def fadd(a,b):
    n=max(len(a),len(b)); return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(n)]
def fsmul(c,a): return [(c*x)%p for x in a]
def fsub(a,b): return fadd(a,fsmul(-1,b))
def fmul(a,b):
    if not a: return []
    return fadd(fsmul(a[0],b),[0]+fmul(a[1:],b))
def fpow(a,k):
    r=[1]
    for _ in range(k): r=fmul(r,a)
    return r
def fzero(a): return all(x%p==0 for x in a)
def feq(a,b): return fzero(fsub(a,b))
def ftrim(a):
    a=list(a)
    while a and a[-1]%p==0: a.pop()
    return a
def flead(a):
    t=ftrim(a); return t[-1] if t else 0
def finv(a): return pow(a,5,p)
def fshift(k,a): return [0]*k+list(a)
def fdivmod(a,q):
    acc=[]; pp=list(a)
    for _ in range(len(a)+1):
        p1=ftrim(pp); q1=ftrim(q)
        if len(q1)==0 or len(p1)<len(q1): return acc,p1
        k=len(p1)-len(q1); c=(flead(p1)*finv(flead(q1)))%p
        acc=fadd(acc,fshift(k,[c])); pp=fsub(p1,fshift(k,fsmul(c,q1)))
    return acc,pp
def fxgcd(a,b):
    r0,s0,t0,r1,s1,t1=list(a),[1],[],list(b),[],[1]
    for _ in range(len(a)+len(b)+2):
        if fzero(r1): return r0,s0,t0
        q,r=fdivmod(r0,r1)
        r0,s0,t0,r1,s1,t1=r1,s1,t1,r,fsub(s0,fmul(q,s1)),fsub(t0,fmul(q,t1))
    return r0,s0,t0
def stripF(g,u):
    e=0; g=list(g)
    for _ in range(len(g)+1):
        if len(ftrim(u))<2 or len(ftrim(g))<2 or not fzero(fdivmod(g,u)[1]): return e,g
        g=fdivmod(g,u)[0]; e+=1
    return e,g
def fev(l,x):
    acc=0
    for c in reversed(l): acc=(c+x*acc)%p
    return acc
def getD(l,i,d): return l[i] if i<len(l) else d
# ---- Cen22 / new helpers
def maxExp(i,a): return max([m[i] for m in a]+[0])
def toFP(i,a):
    return [sum(c for m,c in a.items() if m[i]==k)%p for k in range(maxExp(i,a)+1)]
def ofA(i,l):
    r={}
    for k in range(len(l)):
        if l[k]%p: r[tuple(k if j==i else 0 for j in range(NV))]=l[k]%p
    return r
def cfA(a,i,k): return a.get(tuple(k if j==i else 0 for j in range(NV)),0)%p
def divP(i,c,a): return divLinP(i,c,a)
cA=const; xA=var
hGP=sub(add(mul(xA(3),xA(6)),lamP),xA(6)); softF=sub(xA(6),xA(7))
one=const(1)
def mainS(al,be,ga,u):
    f=lambda q: sp(al,be,ga,u,q)
    return [f(Phi[3]),f(Phi[4]),f(sub(dtP,mul(aP,xA(6)))),f(hGP),f(add(mul(aP,xA(3)),mul(add(xA(6),cA(1)),btP)))]
def mainU(al,be,ga,u):
    f=lambda q: sp(al,be,ga,u,q)
    return [xA(6),add(xA(6),cA(1)),xA(4),f(aP),f(softF)]
def root7(h): 
    r=[x for x in range(7) if fev(h,x)==0]
    return r[0] if r else 0
def mainPt(M,Au,s1,x0):
    z=x0%p; cx=cA(x0)
    if fev(Au,z)==0:
        return ([s1,sStep([{},{},{},{},{},ofA(6,fdivmod(Au,[-z,1])[0])],1,[0,0,0,1,0],one,1)],0,0,0,0)
    D0=subst(6,cx,M[2]); dl=cfA(D0,4,1); c0=cfA(D0,4,0); g5=neg(divP(6,cx,M[2]))
    if dl==0: return ([s1,sStep([{},{},cA(1),{},{},g5],c0,[],one,1)],0,0,0,0)
    T0=(-c0*finv(dl))%p
    H0=subst(6,cx,M[3]); H1=subst(4,cA(T0),H0); cs=cfA(H1,3,1); c1=cfA(H1,3,0); S0=(-c1*finv(cs))%p
    return ([s1,sStep([{},{},cA(1),{},{},g5],dl,[],linVar(4,T0),1),
             sStep([{},{},{},cA(1),{},neg(divP(6,cx,M[3])),neg(divP(4,cA(T0),H0))],cs,[],linVar(3,S0),1)],2,x0,T0,S0)
def mainB(al,be,ga,u):
    M=mainS(al,be,ga,u); F3=toFP(6,M[0]); F4=toFP(6,M[1]); Au=toFP(6,sp(al,be,ga,u,aP))
    if fzero(F3) and fzero(F4):
        return ([sStep([{},{},{},{},cA(1)],1,[0,0,0,1,0],linVar(3,0),1)],1,0,0,0)
    g,s,t=fxgcd(F3,F4)
    t0=stripF(g,[0,1]); t1=stripF(t0[1],[1,1]); t2=stripF(t1[1],Au); t3=stripF(t2[1],[-u,1])
    h=ftrim(t3[1]); gs=[ofA(6,s),ofA(6,t)]; es=[t0[0],t1[0],1,t2[0],t3[0]]
    if len(h)==1: return ([sStep(gs,getD(h,0,0),es,one,1)],0,0,0,0)
    m=len(h)-1 if h else 0; c=flead(h); x0=root7(h)
    if feq(h,fsmul(c,fpow([-x0,1],m))): return mainPt(M,Au,sStep(gs,c,es,linVar(6,x0),m),x0)
    return ([],3,0,0,0)
def degS(al,be,ga,u):
    f=lambda q: sp(al,be,ga,u,q)
    return [f(aP),f(Rr[2]),f(Rr[3]),f(Rr[4]),f(hGP)]
def degU(al,be,ga,u): return [xA(6),add(xA(6),cA(1)),xA(4),sp(al,be,ga,u,softF)]
def fibreB(N,pre,x0,iX):
    cx=cA(x0); H0=subst(6,cx,N[4]); cs=cfA(H0,3,1); cl=cfA(H0,4,1); c1=cfA(H0,3,0)
    k=(-cl*finv(cs))%p; sig=add(cA((-c1*finv(cs))%p),mul(cA(k),xA(4))); rS=sub(xA(3),sig)
    sSig=sStep([cA(1) if j==4 else (neg(divP(6,cx,N[4])) if j==iX else {}) for j in range(iX+1)],cs,[],rS,1)
    A3=subst(6,cx,N[2]); A4=subst(6,cx,N[3]); P3=subst(3,sig,A3); P4=subst(3,sig,A4)
    s3=sStep([cA(1) if j==2 else (neg(divP(6,cx,N[2])) if j==iX else (neg(divP(3,sig,A3)) if j==iX+1 else {})) for j in range(iX+2)],1,[],P3,1)
    s4=sStep([cA(1) if j==3 else (neg(divP(6,cx,N[3])) if j==iX else (neg(divP(3,sig,A4)) if j==iX+1 else {})) for j in range(iX+3)],1,[],P4,1)
    g,s,t=fxgcd(toFP(4,P3),toFP(4,P4)); t0=stripF(g,[0,1]); h=ftrim(t0[1])
    gs=[ofA(4,s) if j==iX+2 else (ofA(4,t) if j==iX+3 else {}) for j in range(iX+4)]; es=[0,0,t0[0],0]
    if len(h)==1: return (pre+[sSig,s3,s4,sStep(gs,getD(h,0,0),es,one,1)],0,0,0,0)
    m=len(h)-1 if h else 0; c=flead(h); T0=root7(h)
    if feq(h,fsmul(c,fpow([-T0,1],m))):
        S0=((-c1*finv(cs))+k*T0)%p
        return (pre+[sSig,s3,s4,sStep(gs,c,es,linVar(4,T0),m),
            sStep([cA(1) if j==iX+1 else (cA(k) if j==iX+4 else {}) for j in range(iX+5)],1,[],linVar(3,S0),1)],2,x0,T0,S0)
    return ([],3,0,0,0)
def degRoot(N,pre,gs,es,g,iX):
    h=ftrim(g)
    if len(h)==1: return (pre+[sStep(gs,getD(h,0,0),es,one,1)],0,0,0,0)
    m=len(h)-1 if h else 0; c=flead(h); x0=root7(h)
    if feq(h,fsmul(c,fpow([-x0,1],m))): return fibreB(N,pre+[sStep(gs,c,es,linVar(6,x0),m)],x0,iX)
    return ([],3,0,0,0)
FLAT={}
def degB(al,be,ga,u):
    N=degS(al,be,ga,u); Au=toFP(6,N[0]); b=toFP(6,sp(al,be,ga,u,btP)); uu=[-u,1]
    if fzero(b):
        if (al,be,ga,u) in FLAT: return ([FLAT[(al,be,ga,u)]],1,0,0,0)
        t0=stripF(Au,[0,1]); t1=stripF(t0[1],[1,1]); t2=stripF(t1[1],uu)
        return degRoot(N,[],[cA(1)],[t0[0],t1[0],0,t2[0]],t2[1],5)
    sb=sStep([neg(xA(3)),cA(1)],1,[0,1,1,0],ofA(6,b),1)
    g,s,t=fxgcd(Au,b); t0=stripF(g,[0,1]); t1=stripF(t0[1],[1,1]); t2=stripF(t1[1],uu)
    return degRoot(N,[sb],[ofA(6,s),{},{},{},{},ofA(6,t)],[t0[0],t1[0],0,t2[0]],t2[1],6)
def pairOut(al,be,ga,u):
    m=mainB(al,be,ga,u); d=degB(al,be,ga,u)
    return d[1:] if m[1]==0 else m[1:]
def needOf(o):
    if o[0]==1: return [linVar(3,0)]
    if o[0]==2: return [linVar(6,o[1]),linVar(4,o[2]),linVar(3,o[3])]
    return [one]
def chkA(steps,S,U,need):
    r=run(steps,S,U)
    if r is None: return False
    return (one in r[0]) or all(q in r[0] for q in need)
def prOK(al,be,ga,u):
    need=needOf(pairOut(al,be,ga,u))
    return chkA(mainB(al,be,ga,u)[0],mainS(al,be,ga,u),mainU(al,be,ga,u),need) and chkA(degB(al,be,ga,u)[0],degS(al,be,ga,u),degU(al,be,ga,u),need)
def dirs57(): return [(1,b,g) for b in range(7) for g in range(7)]+[(0,1,g) for g in range(7)]+[(0,0,1)]
