import sys, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('univ5all.pkl','rb')).load()
names=['a','bp','d','h','hi','D','Z','V','p','x','y']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
a,bp,d,h,hi,D,Z,V,p,x,y=ctx.gens()
one=ctx.from_dict({(0,)*11:fmpq(1)})
def mk(j, mode):
    # mode 'exact': only cancel h*hi.  mode 'deep': drop the order ideal above the segment.
    def tr(q):
        out={}
        for m,c in q.to_dict().items():
            m=list(m); k=min(m[3],m[4]); m[3]-=k; m[4]-=k
            if mode=='deep':
                n=m[0]+m[1]+m[2]; l=m[5]; t=m[8]
                N=n+l; s=l+t
                if (N>=2*j and s>=j+2) or (N>=2*j+1 and s>=j+1): continue
            m=tuple(m); out[m]=out.get(m,0)+c
        return ctx.from_dict({m:c for m,c in out.items() if c!=0})
    return tr
W={'pairs':0}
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
def run(j, mode):
    tr=mk(j,mode); W['pairs']=0; t0=time.time()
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
    X=h-a; Y=tr((b*b+D)*hi-d)
    def horner(q,idx,val):
        dd={}
        for m,c in q.to_dict().items():
            mm=list(m); e=mm[idx]; mm[idx]=0
            dd.setdefault(e,{})[tuple(mm)]=c
        E=max(dd); accq=ctx.from_dict(dd[E])
        for e in range(E-1,-1,-1):
            accq=tm(tr,accq,val)+ctx.from_dict(dd.get(e,{}))
            accq=tr(accq)
        return accq
    r1=horner(acc,10,Y)
    res=horner(r1,9,X)
    print(' result terms',len(res),'pairs',W['pairs'],'time',round(time.time()-t0,1),flush=True)
    return res
if __name__=='__main__':
    j=int(sys.argv[1]); mode=sys.argv[2]
    res=run(j,mode)
    recs={}
    for m,c in res.to_dict().items():
        n=m[0]+m[1]+m[2]; l=m[5]; t=m[8]
        recs[(n+l,l+t)]=recs.get((n+l,l+t),0)+1
    lowN=min(k[0] for k in recs); lows=min(k[1] for k in recs)
    print('min N',lowN,'min l+t',lows,' (expect',2*j,j+1,')')
    print('terms with N<2j:',sum(v for k,v in recs.items() if k[0]<2*j),' with l+t<j+1:',sum(v for k,v in recs.items() if k[1]<j+1))
    seg={m:c for m,c in res.to_dict().items() if (m[0]+m[1]+m[2]+m[5]==2*j and m[5]+m[8]==j+1)}
    print('segment terms',len(seg))
    pickle.dump({'j':j,'seg':{tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in seg.items()}},open('seg%d_%s.pkl'%(j,mode),'wb'))
