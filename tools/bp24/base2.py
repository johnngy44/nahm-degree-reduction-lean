import sys, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('/home/claude/part20/univ5all.pkl','rb')).load()
ctx=fmpq_mpoly_ctx.get(['X','Xi','t','u','ta','D'],Ordering.lex)
X,Xi,t,u,ta,Dv=ctx.gens(); one=ctx.from_dict({(0,)*6:fmpq(1)}); zero=0*one
PR=[0]
def canc(p):
    out={}
    for m,c in p.to_dict().items():
        m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k; m=tuple(m); out[m]=out.get(m,0)+c
    return ctx.from_dict({m:c for m,c in out.items() if c!=0})
def tm(f,g): PR[0]+=len(f)*len(g); return canc(f*g)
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
z=int(sys.argv[1]); j=int(sys.argv[2])
l = u if z==0 else u-1
a=t*l*l; b=one+t*l; d=t*one; Y=Xi
Bn=(ta+u) if z==0 else (u-1)
base={2:Dv,3:d+Y,4:-b,5:a+X}
for k in range(11): base[8+k]=Pn(k,X); base[19+k]=Pn(k,Y)
pw={}
def power(i,e):
    if (i,e) not in pw: pw[(i,e)]=one if e==0 else tm(power(i,e-1),base[i])
    return pw[(i,e)]
t0=time.time(); acc=zero
for m,(cn,cd) in P5[j].items():
    e1,e2=m[6],m[7]; s=j+1-e1-e2
    f=fmpq(cn,cd)*ta**s*X**(3*j)
    f=tm(f,canc(Bn**e1))
    for i in [2,3,4,5]+list(range(8,30)):
        if m[i]: f=tm(f,power(i,m[i]))
    acc+=f
acc=canc(acc); s1=PR[0]; print('stage1 terms',len(acc),'pairs',s1,round(time.time()-t0,1))
Dval=canc(t*Xi*(X-l)**2)
# Horner in D
dd={}
for mm,c in acc.to_dict().items():
    e=mm[5]; m2=list(mm); m2[5]=0; dd.setdefault(e,{})[tuple(m2)]=c
E=max(dd); r=ctx.from_dict(dd[E])
for e in range(E-1,-1,-1): r=tm(r,Dval)+ctx.from_dict(dd.get(e,{})); r=canc(r)
dm=r.to_dict()
print('final terms',len(dm),'stage2 pairs',PR[0]-s1,'mint',min(m[2] for m in dm),'div',all(m[3]>=1 and m[4]>=1 for m in dm),round(time.time()-t0,1))
