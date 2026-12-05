import sys, json, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('/home/claude/part20/univ5all.pkl','rb')).load()
names=['X','Xi','t','u','ta','Q','ea','eb','eR']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
X,Xi,t,u,ta,Q,ea,eb,eR=ctx.gens()
one=ctx.from_dict({(0,)*9:fmpq(1)}); zero=0*one
G=[(2,0,0,0),(1,1,0,0),(1,0,1,0),(1,0,0,1),(0,1,1,1),(0,0,2,1),(0,0,1,2)]
STAT={'max':0,'pairs':0}
def rec(m): return (m[5]+m[6]+m[7]+m[8], m[2], m[3], m[4])
def mk(off):
    Gs=[(g[0],g[1]+off,g[2],g[3]) for g in G]
    cache={}
    def drop(r):
        if r not in cache: cache[r]=any(all(x>=y for x,y in zip(r,g)) for g in Gs)
        return cache[r]
    def tr(p):
        out={}
        for m,c in p.to_dict().items():
            m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k
            if drop(rec(m)): continue
            m=tuple(m); out[m]=out.get(m,0)+c
        r=ctx.from_dict({m:c for m,c in out.items() if c!=0}); STAT['max']=max(STAT['max'],len(r)); return r
    return tr
def Pn(k,x,tr):
    co=[0,1]
    for _ in range(k):
        der=[i*co[i] for i in range(1,len(co))]
        new=[0]*(len(der)+2)
        for i,c in enumerate(der): new[i+1]+=c; new[i+2]+=c
        co=new
    r=zero; pw=one
    for c in co: r+=c*pw; pw=tr(pw*x)
    return tr(r)
def tm(tr,f,g): STAT['pairs']+=len(f)*len(g); return tr(f*g)
def build(z,j):
    off=2*j; tr=mk(off)
    l = u if z==0 else u-1
    a=t*(l*l+ea); b=one+t*(l+eb); d=t*one
    Y=Xi*(one+t*Q)
    D=(a+X)*(d+Y)-b*b
    Bn=(ta+u) if z==0 else (u-1)
    base={2:tr(D),3:tr(d+Y),4:tr(-b),5:tr(a+X)}
    for k in range(11): base[8+k]=Pn(k,X,tr); base[19+k]=Pn(k,Y,tr)
    pw={}
    def power(i,e):
        if (i,e) not in pw: pw[(i,e)]=one if e==0 else tm(tr,power(i,e-1),base[i])
        return pw[(i,e)]
    acc=zero
    for m,(cn,cd) in P5[j].items():
        e1,e2=m[6],m[7]; s=j+1-e1-e2
        f=fmpq(cn,cd)*ta**s*X**(3*j)
        f=tm(tr,f,tr(Bn**e1))
        for i in [2,3,4,5]+list(range(8,30)):
            if m[i]: f=tm(tr,f,power(i,m[i]))
            if f.is_zero(): break
        acc+=f
    acc=tr(acc)
    return acc,D
def divt(p,k):
    out={}
    for m,c in p.to_dict().items():
        assert m[2]>=k,('low t',m); m=list(m); m[2]-=k; out[tuple(m)]=c
    return ctx.from_dict(out)
if __name__=='__main__':
    z=int(sys.argv[1]); res={}
    for j in (1,2,3,4):
        t0=time.time(); STAT['max']=0; STAT['pairs']=0
        acc,D=build(z,j); E=divt(acc,2*j)
        if j==1:
            tr=mk(0); dl=divt(tr(D),1)
            R=fmpq(1,2)+t*ta*ta*fmpq(1,24)+eR
            E=tr(E - tr(R*X**3*tr(dl**3)))
        recs={}
        for m,c in E.to_dict().items(): recs[rec(m)]=recs.get(rec(m),0)+1
        print('j',j,'terms',len(E),'recs',recs,'max',STAT['max'],'pairs',STAT['pairs'],round(time.time()-t0,1),flush=True)
        res[j]=E
    pickle.dump({j:{m:(str(c.p),str(c.q)) for m,c in E.to_dict().items()} for j,E in res.items()},open('bpx%d.pkl'%(z%7),'wb'))
