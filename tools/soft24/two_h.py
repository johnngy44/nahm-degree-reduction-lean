import sys, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
from jgen import gens
import trunc
P5=trunc.P5
names=['a','bp','d','h','hi','D','Z','V','p','x','y']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
a,bp,d,h,hi,D,Z,V,p,x,y=ctx.gens()
one=ctx.from_dict({(0,)*11:fmpq(1)})
W={'pairs':0}
def mk(j):
    G,B=gens(j)
    cache={}
    def inJ(r):
        if r not in cache: cache[r]=any(all(u>=v for u,v in zip(r,g)) for g in G)
        return cache[r]
    def tr(q):
        out={}
        for m,c in q.to_dict().items():
            m=list(m); k=min(m[3],m[4]); m[3]-=k; m[4]-=k
            r=(m[0]+m[1]+m[2],m[5],m[6],m[8])
            if inJ(r): continue
            m=tuple(m); out[m]=out.get(m,0)+c
        return ctx.from_dict({m:c for m,c in out.items() if c!=0})
    return tr,B
def tm(tr,f,g):
    W['pairs']+=len(f)*len(g); return tr(f*g)
def Pn(k,u):
    co=[0,1]
    for _ in range(k):
        der=[i*co[i] for i in range(1,len(co))]
        new=[0]*(len(der)+2)
        for i,c in enumerate(der): new[i+1]+=c; new[i+2]+=c
        co=new
    r=0*one; pw=one
    for c in co: r+=c*pw; pw=pw*u
    return r
def soft(j):
    tr,B=mk(j); W['pairs']=0; t0=time.time()
    b=one+bp
    base={2:D,3:y+d,4:-b,5:h}
    for k in range(11): base[8+k]=Pn(k,x); base[19+k]=Pn(k,y)
    pw={}
    def power(i,e):
        if (i,e) not in pw: pw[(i,e)]=one if e==0 else tm(tr,power(i,e-1),base[i])
        return pw[(i,e)]
    acc=0*one
    order=[2,3,4,5]+list(range(8,30))
    for m,(cn,cd) in P5[j].items():
        e1,e2=m[6],m[7]; t=j+1-e1-e2
        f=fmpq(cn,cd)*p**t*h**(3*j)*V**e2
        f=tm(tr,f,tr(b**(j+1-e1))); f=tm(tr,f,tr((Z+h*V)**e1))
        for i in order:
            if m[i]: f=tm(tr,f,power(i,m[i]))
            if f.is_zero(): break
        acc+=f
    acc=tr(acc)
    s1=W['pairs']; print('stage1 terms',len(acc),'pairs',s1,'time',round(time.time()-t0,1),flush=True)
    # stage 2: substitute x = h - a, y = (b^2+D) hi - d
    X=h-a; Y=tr((b*b+D)*hi-d)
    X=h-a; Y=tr((b*b+D)*hi-d)
    def horner(q,var,idx,val):
        dd={}
        for m,c in q.to_dict().items():
            mm=list(m); e=mm[idx]; mm[idx]=0
            dd.setdefault(e,{})[tuple(mm)]=c
        E=max(dd); accq=ctx.from_dict(dd[E])
        for e in range(E-1,-1,-1):
            accq=tm(tr,accq,val)+ctx.from_dict(dd.get(e,{}))
            accq=tr(accq)
        return accq
    r1=horner(acc,y,10,Y)
    print(' after y',len(r1),'pairs',W['pairs']-s1)
    res=horner(r1,x,9,X)
    print(' stage2 pairs',W['pairs']-s1,'result terms',len(res),'time',round(time.time()-t0,1),flush=True)
    return res
if __name__=='__main__':
    for j in map(int,sys.argv[1:]):
        r=soft(j)
        # compare with original trunc output
        acc,_=trunc.soft(j)
        old={tuple(list(m)+[0,0]):c for m,c in acc.to_dict().items()}
        print(' equal to trunc:', r.to_dict()==old)
