import sys, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
from jgen import gens
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('univ5all.pkl','rb')).load()
names=['a','bp','d','h','hi','D','Z','V','p']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
a,bp,d,h,hi,D,Z,V,p=ctx.gens()
one=ctx.from_dict({(0,)*9:fmpq(1)})
STATS={'maxterms':0}
def mk(j):
    G,B=gens(j)
    def inJ(r): return any(all(x>=y for x,y in zip(r,g)) for g in G)
    cache={}
    def tr(q):
        out={}
        for m,c in q.to_dict().items():
            m=list(m); k=min(m[3],m[4]); m[3]-=k; m[4]-=k
            r=(m[0]+m[1]+m[2],m[5],m[6],m[8])
            key=(r)
            if key not in cache: cache[key]=inJ(r)
            if cache[key]: continue
            m=tuple(m); out[m]=out.get(m,0)+c
        res=ctx.from_dict({m:c for m,c in out.items() if c!=0})
        STATS['maxterms']=max(STATS['maxterms'],len(res))
        return res
    return tr,B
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
    tr,B=mk(j)
    b=one+bp
    X=h-a; Y=(b*b+D)*hi-d
    pv=[tr(Pn(k,X)) for k in range(11)]
    qv=[tr(Pn(k,Y)) for k in range(11)]
    s11=tr((b*b+D)*hi); s12=-b; s22=h
    base={2:D,3:s11,4:s12,5:s22}
    for k in range(11): base[8+k]=pv[k]; base[19+k]=qv[k]
    pw={}
    def power(i,e):
        if (i,e) not in pw: pw[(i,e)]=one if e==0 else tr(power(i,e-1)*base[i])
        return pw[(i,e)]
    acc=0*one; t0=time.time()
    for m,(cn,cd) in P5[j].items():
        e1,e2=m[6],m[7]; t=j+1-e1-e2
        # pi^t b^(j+1-e1) (Z+hV)^e1 V^e2 h^(3j)
        f=fmpq(cn,cd)*p**t*h**(3*j)*V**e2
        f=tr(f*tr(b**(j+1-e1))); f=tr(f*tr((Z+h*V)**e1))
        for i in sorted(base, key=lambda i:-{2:9,3:5}.get(i,1)):
            if m[i]: f=tr(f*power(i,m[i]))
            if f.is_zero(): break
        acc+=f
    acc=tr(acc)
    print('j',j,'terms',len(acc),'time',round(time.time()-t0,1),'max intermediate',STATS['maxterms'],flush=True)
    return acc,B
if __name__=='__main__':
    from load import load
    full=load('/home/claude/audit/P24_4.pkl')
    N2=('a','bp','d','h','D','Z','V','p')
    for j in [int(x) for x in sys.argv[1:]]:
        acc,B=soft(j)
        # compare with full P_j restricted to non-J records (h,hi Laurent: full uses h only)
        mons,cs=full[j]; Bs=set(B)
        sub={m:fmpq(cn,cq) for m,(cn,cq) in zip(mons,cs) if (m[0]+m[1]+m[2],m[4],m[5],m[7]) in Bs}
        mine={}
        for m,c in acc.to_dict().items():
            assert m[4]==0, ('hi left',m)
            mine[(m[0],m[1],m[2],m[3],m[5],m[6],m[7],m[8])]=c
        recs=set((m[0]+m[1]+m[2],m[5],m[6],m[8]) for m in acc.to_dict())
        print('  records',sorted(recs)==sorted(set((m[0]+m[1]+m[2],m[4],m[5],m[7]) for m in sub)), 'all boundary', recs<=Bs, 'equal', mine==sub, len(mine), len(sub))
