# pair algebra: base exact (A1b,A2b,A3 with D-variable trick off), diff truncated
import sys, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('/home/claude/part20/univ5all.pkl','rb')).load()
# vars: X Xi t u ta Q ea eb ; m = t-degree, e = deg(Q,ea,eb)
ctx=fmpq_mpoly_ctx.get(['X','Xi','t','u','ta','Q','ea','eb'],Ordering.lex)
X,Xi,t,u,ta,Q,ea,eb=ctx.gens(); one=ctx.from_dict({(0,)*8:fmpq(1)}); zero=0*one
PR={'b':0,'d':0}
def canc(p):
    out={}
    for m,c in p.to_dict().items():
        m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k; m=tuple(m); out[m]=out.get(m,0)+c
    return ctx.from_dict({m:c for m,c in out.items() if c!=0})
def mk(j):
    M=2*j
    def keepD(p):  # diff truncation
        out={}
        for m,c in p.to_dict().items():
            m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k
            e=m[5]+m[6]+m[7]; mm=m[2]
            assert e>=1
            if (mm>=M+1) or (e>=2 and mm>=M) or (mm>=M and (m[3]>=1 or m[4]>=1)): continue
            m=tuple(m); out[m]=out.get(m,0)+c
        return ctx.from_dict({m:c for m,c in out.items() if c!=0})
    def filt(p):
        return ctx.from_dict({m:c for m,c in p.to_dict().items() if m[2]<=M-1})
    return keepD,filt
def Pn(k,x):
    co=[0,1]
    for _ in range(k):
        der=[i*co[i] for i in range(1,len(co))]
        new=[0]*(len(der)+2)
        for i,c in enumerate(der): new[i+1]+=c; new[i+2]+=c
        co=new
    r=zero; pw=one
    for c in co: r+=c*pw; pw=canc(pw*x)
    return r
z=int(sys.argv[1]); j=int(sys.argv[2]); keepD,filt=mk(j)
l = u if z==0 else u-1
a=t*(l*l+ea); b=one+t*(l+eb); d=t*one; Y=canc(Xi*(one+t*Q))
ab=t*l*l; bb=one+t*l; Yb=Xi
D=canc((a+X)*(d+Y)-b*b); Db=canc((ab+X)*(d+Yb)-bb*bb)
Bn=(ta+u) if z==0 else (u-1)
F={2:D,3:canc(d+Y),4:-b,5:a+X}; Fb={2:Db,3:canc(d+Yb),4:-bb,5:ab+X}
for k in range(11):
    F[8+k]=Pn(k,X); Fb[8+k]=F[8+k]; F[19+k]=Pn(k,Y); Fb[19+k]=Pn(k,Yb)
dF={i:canc(F[i]-Fb[i]) for i in F}
Ff={i:filt(F[i]) for i in F}; Fbf={i:filt(Fb[i]) for i in F}
FULL=len(sys.argv)>3
t0=time.time(); accB=zero; accD=zero
pwB={}
def powB(i,e):
    if (i,e) not in pwB: pwB[(i,e)]=one if e==0 else canc(powB(i,e-1)*Fb[i])
    return pwB[(i,e)]
for m,(cn,cd) in P5[j].items():
    e1,e2=m[6],m[7]; s=j+1-e1-e2
    B0=canc(fmpq(cn,cd)*ta**s*X**(3*j)*Bn**e1); Dl=zero; Bf=filt(B0)
    for i in [2,3,4,5]+list(range(8,30)):
        for _ in range(m[i]):
            if not dF[i].is_zero() or not Dl.is_zero():
                nd = zero
                if not Dl.is_zero(): PR['d']+=len(Dl)*len(Ff[i]); nd+=Dl*Ff[i]
                if not dF[i].is_zero():
                    PR['d']+=len(Bf)*len(dF[i]); nd+=Bf*dF[i]
                Dl=keepD(canc(nd)) if not nd.is_zero() else zero
            if FULL: PR['b']+=len(B0)*len(Fb[i]); B0=canc(B0*Fb[i])
            PR['d']+=len(Bf)*len(Fbf[i]); Bf=filt(canc(Bf*Fbf[i]))
    accB+=B0; accD+=Dl
accB=canc(accB); accD=keepD(accD) if not accD.is_zero() else zero
print('j',j,'base terms',len(accB),'diff terms',len(accD),PR,round(time.time()-t0,1))
recs={}
for mm,c in accD.to_dict().items():
    r=(mm[5]+mm[6]+mm[7],mm[2],mm[3],mm[4]); recs[r]=recs.get(r,0)+1
print(' diff recs',recs)
