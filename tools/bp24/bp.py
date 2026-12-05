import sys, pickle, itertools, time
from flint import fmpq_mpoly_ctx, fmpq, Ordering, nmod_poly
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('/home/claude/part20/univ5all.pkl','rb')).load()
names=['h','hi','t','u','ta','q','ea','eb','eR']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
h,hi,t,u,ta,q,ea,eb,eR=ctx.gens()
one=ctx.from_dict({(0,)*9:fmpq(1)}); zero=0*one
def mk(tmax):
    def tr(p):
        out={}
        for m,c in p.to_dict().items():
            m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k
            if m[2]>tmax or m[3]>1 or m[4]>1 or m[5]+m[6]+m[7]+m[8]>1: continue
            m=tuple(m); out[m]=out.get(m,0)+c
        return ctx.from_dict({m:c for m,c in out.items() if c!=0})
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
def build(z, j):
    tmax=2*j; tr=mk(tmax)
    l = u if z==0 else u-1
    a=tr(t*(l*l+ea)); bp=tr(t*(l+eb)); b=one+bp; d=t
    # 1/(h - t l^2) = hi * sum (t l^2 hi)^k
    inv=zero; pw=one
    for k in range(tmax+1): inv+=pw; pw=tr(pw*t*l*l*hi)
    inv=tr(hi*inv)
    g=tr(tr((h-t*l*l-l)**2)*inv)
    delta=g+q; D=tr(t*delta)
    X=tr(h-a); Y=tr(tr((b*b+D)*hi)-d)
    Bn = (ta+u) if z==0 else (u-1)    # tau*B
    base={2:D,3:tr(d+Y),4:-b,5:h}
    for k in range(11): base[8+k]=Pn(k,X,tr); base[19+k]=Pn(k,Y,tr)
    pw={}
    def power(i,e):
        if (i,e) not in pw: pw[(i,e)]=one if e==0 else tr(power(i,e-1)*base[i])
        return pw[(i,e)]
    acc=zero
    for m,(cn,cd) in P5[j].items():
        e1,e2=m[6],m[7]; s=j+1-e1-e2
        f=fmpq(cn,cd)*ta**s*h**(3*j)
        f=tr(f*tr(Bn**e1))
        for i in [2,3,4,5]+list(range(8,30)):
            if m[i]: f=tr(f*power(i,m[i]))
            if f.is_zero(): break
        acc+=f
    acc=tr(acc)
    # extract t^{2j}
    low={}; top={}
    for mm,c in acc.to_dict().items():
        if mm[2]<2*j: low[mm]=c
        elif mm[2]==2*j:
            m2=list(mm); m2[2]=0; top[tuple(m2)]=c
    return ctx.from_dict(low), ctx.from_dict(top), delta
def coeffs(E):
    # returns dict: key in {'base00','base10','base01','K','n','La','Lb','LR'} -> Laurent poly in h as dict exp->fmpq
    out={}
    for mm,c in E.to_dict().items():
        hh=mm[0]-mm[1]; uu,tt=mm[3],mm[4]; e=mm[5:9]
        if mm[2]!=0: continue
        if sum(e)==0:
            key={(0,0):'b00',(1,0):'bu',(0,1):'bt',(1,1):'K'}[(uu,tt)]
        else:
            if uu or tt: continue
            key=['n','La','Lb','LR'][e.index(1)]
        out.setdefault(key,{}); out[key][hh]=out[key].get(hh,0)+c
    return out
if __name__=='__main__':
    z=int(sys.argv[1]); res={}
    for j in (1,2,3,4):
        t0=time.time(); low,top,delta=build(z,j)
        E=top
        if j==1:
            # E0 = J1 - R h^3 delta^3, R=1/2+eR (t tau^2/24 truncated)
            tr=mk(0); E=tr(top - tr((fmpq(1,2)+eR)*h**3*tr(delta**3)))
        print('j',j,'low terms',len(low),'top terms',len(top),round(time.time()-t0,1),flush=True)
        res[j]=coeffs(E)
        print('  keys',{k:len(v) for k,v in res[j].items()})
    import json; json.dump({str(j):{k:{str(int(e)):[str(c.p),str(c.q)] for e,c in v.items()} for k,v in d.items()} for j,d in res.items()},open('bp%d.json'%(z%7),'w'))
