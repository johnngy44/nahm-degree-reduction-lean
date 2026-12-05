import sys, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('/home/claude/part20/univ5all.pkl','rb')).load()
ctx=fmpq_mpoly_ctx.get(['X','Xi','A1','A2','A3','A4','Bp','ta'],Ordering.lex)
X,Xi,A1,A2,A3,A4,Bp,ta=ctx.gens(); one=ctx.from_dict({(0,)*8:fmpq(1)}); zero=0*one
j=int(sys.argv[1]); M=2*j; PR=[0]
def tr(p):
    out={}
    for m,c in p.to_dict().items():
        m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k
        if m[2]+m[3]+m[4]+m[5]>M: continue
        m=tuple(m); out[m]=out.get(m,0)+c
    return ctx.from_dict({m:c for m,c in out.items() if c!=0})
def tm(f,g): PR[0]+=len(f)*len(g); return tr(f*g)
def Pn(k,x):
    co=[0,1]
    for _ in range(k):
        der=[i*co[i] for i in range(1,len(co))]
        new=[0]*(len(der)+2)
        for i,c in enumerate(der): new[i+1]+=c; new[i+2]+=c
        co=new
    r=zero; pw=one
    for c in co: r+=c*pw; pw=tr(pw*x)
    return r
a=A1; b=one+A2; d=A3; Y=tr(Xi*(one+A4))
D=tr((a+X)*(d+Y)-b*b)
base={2:D,3:tr(d+Y),4:-b,5:a+X}
for k in range(11): base[8+k]=Pn(k,X); base[19+k]=Pn(k,Y)
pw={}
def power(i,e):
    if (i,e) not in pw: pw[(i,e)]=one if e==0 else tm(power(i,e-1),base[i])
    return pw[(i,e)]
t0=time.time(); acc=zero
for m,(cn,cd) in P5[j].items():
    e1,e2=m[6],m[7]; s=j+1-e1-e2
    f=fmpq(cn,cd)*ta**s*X**(3*j)*Bp**e1
    for i in [2,3,4,5]+list(range(8,30)):
        if m[i]: f=tm(f,power(i,m[i]))
        if f.is_zero(): break
    acc+=f
acc=tr(acc); dm=acc.to_dict()
degs={}
for mm in dm: dg=mm[2]+mm[3]+mm[4]+mm[5]; degs[dg]=degs.get(dg,0)+1
print('j',j,'terms',len(dm),'A-degrees',degs,'pairs',PR[0],round(time.time()-t0,1))
