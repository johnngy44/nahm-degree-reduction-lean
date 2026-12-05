# Weighted identities of Section 22.2 in the native coordinates (b, h, X, Y0, D, U, V):
#   a = h - X,  d = b^2/h - Y0,  Y = Y0 + D/h,  s11 = (D + b^2)/h,  q = h^3 Y0(1+Y0) - b^3 X(1+X).
# Run from this directory: python3 -I wt3.py 4     (reads ../univ5/univ5all.pkl, written by ../univ5/univ5_all.py)
# For shift degree i and D-power l with k = 2j-i-2l >= 0 the (i,l)-coefficient of
# E_j = h^{3j} Psi_j(U/D, V/D) - C_j(L, T, HD) is divisible by q^{k+1}, with 7-integral quotient.
import pickle,sys,time,os
HERE=os.path.dirname(os.path.abspath(__file__))
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open(os.path.join(HERE,'..','univ5','univ5all.pkl'),'rb')).load()
names=['b','h','hi','X','Y0','D','U','V']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
b,h,hi,X,Y0,D,U,V=ctx.gens()
one=ctx.from_dict({(0,)*8:fmpq(1)})
IH,IHI,ID,IU,IV=1,2,5,6,7
def Pn(k,u):
    co=[0,1]
    for _ in range(k):
        der=[i*co[i] for i in range(1,len(co))]
        new=[0]*(len(der)+2)
        for i,c in enumerate(der):
            new[i+1]+=c; new[i+2]+=c
        co=new
    r=0*one; pw=one
    for c in co:
        r+=c*pw; pw=pw*u
    return r
def reduce_h(p):
    out={}
    for m,c in p.to_dict().items():
        m=list(m); k=min(m[IH],m[IHI]); m[IH]-=k; m[IHI]-=k
        m=tuple(m); out[m]=out.get(m,0)+c
    return ctx.from_dict({m:c for m,c in out.items() if c!=0})
Y=Y0+D*hi
def psi(j,verbose=True):
    t0=time.time()
    pv=[Pn(k,X) for k in range(11)]
    qv=[reduce_h(Pn(k,Y)) for k in range(11)]
    base=[None,None,D,(D+b*b)*hi,-b,h,U,V]+pv+qv
    cache={}
    def pw(i,e):
        if (i,e) not in cache:
            cache[(i,e)]= one if e==0 else reduce_h(pw(i,e-1)*base[i])
        return cache[(i,e)]
    acc=0*one
    for m,(cn,cd) in P5[j].items():
        sd=m[6]+m[7]; e=m[2]-sd; assert e>=0
        t=fmpq(cn,cd)*D**e
        for i in range(3,30):
            if m[i]: t=t*pw(i,m[i])
        acc+=t
    acc=reduce_h(acc*h**(3*j))
    if verbose: print('psi',j,'terms',len(P5[j]),'->',len(acc),'max hi',max([m[IHI] for m in acc.to_dict()]+[0]),'time',round(time.time()-t0,1),flush=True)
    return acc
q=h**3*Y0*(1+Y0)-b**3*X*(1+X)
# q'(h) at fixed a, b, d, in the new coordinates (see header): d = (b^2 - h Y0)/h, a = h - X
dq=3*(b*b-h*Y0)*(b*b-h*Y0-h)-2*b*b*(b*h+2*(b*b-h*Y0)-h)+b**3*(2*(h-X)-1+b)
L=h*(b*U-h*V); T=q/6; H=b*X*(1+X)*dq*h/24; W=H*D
def C(j,L,T,W):
    F=fmpq
    if j==1: return L*L/2+3*L*T+F(15,2)*T*T+3*W
    if j==2: return L**3*T+18*L*L*T*T+135*L*T**3+405*T**4+6*W*L*L+96*W*L*T+450*W*T*T+48*W*W
    if j==3: return (F(9,2)*L**4*T**2+144*L**3*T**3+2025*L**2*T**4+14580*L*T**5+F(89505,2)*T**6
        +W*(L**4+84*L**3*T+1962*L**2*T**2+19980*L*T**3+79785*T**4)+W*W*(192*L*L+4752*L*T+32040*T*T)+1584*W**3)
    if j==4: return (27*L**5*T**3+1296*L**4*T**4+28350*L**3*T**5+349920*L**2*T**6+2416635*L*T**7+7413930*T**8
        +W*(12*L**5*T+1062*L**4*T**2+34344*L**3*T**3+565380*L**2*T**4+4903740*L*T**5+18159390*T**6)
        +W*W*(84*L**4+7152*L**3*T+205416*L**2*T**2+2622240*L*T**3+13026420*T**4)
        +W**3*(9504*L*L+313344*L*T+2738880*T*T)+78336*W**4)
def v7(c):
    n,dd=int(c.p),int(c.q); v=0
    if n==0: return 99
    while n%7==0: n//=7; v+=1
    while dd%7==0: dd//=7; v-=1
    return v
if __name__=='__main__':
    J=int(sys.argv[1]); out={}
    for j in range(1,J+1):
        t0=time.time()
        Pj=psi(j); Cj=C(j,L,T,W); E=Pj-Cj
        parts={}
        for m,c in E.to_dict().items():
            i=int(m[IU])+int(m[IV]); l=int(m[ID]); parts.setdefault((i,l),{})[tuple(int(e) for e in m)]=c
        nid=0; ok=True; tot=0; quos={}
        for (i,l),dct in sorted(parts.items()):
            k=2*j-i-2*l
            if k<0: continue
            p=ctx.from_dict(dct)
            quo,rem=divmod(p,q**(k+1)); nid+=1
            if len(rem)!=0: ok=False; print('  FAIL',j,(i,l))
            tot+=len(quo); quos[(i,l)]=quo
            assert min([v7(c) for c in quo.to_dict().values()]+[0])>=0
        hi_w=sum(len(dct) for (i,l),dct in parts.items() if 2*j-i-2*l<0)
        print('j',j,'C terms',len(Cj),'E terms',len(E),'groups',nid,'ok',ok,'quotient terms',tot,'high-weight terms',hi_w,
              'min v7(E)',min(v7(c) for c in E.to_dict().values()),'time',round(time.time()-t0,1),flush=True)
        out[j]=dict(psi=len(Pj))
