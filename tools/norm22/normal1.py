# Prototype of the normal census (Section 22.4-22.5): generic first-order data on the three families.
# Run: python3 -I normal1.py path/to/univ5all.pkl   (needs python-flint; univ5all.pkl is written by
# tools/univ5/univ5_all.py).  Writes normal1.pkl.
import pickle,sys,time
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P=R_(open(sys.argv[1] if len(sys.argv)>1 else 'univ5all.pkl','rb')).load()
NU=30
unames=['z1','z2','Dv','s11','s12','s22','B','C']+['p%d'%k for k in range(11)]+['q%d'%k for k in range(11)]
UC=fmpq_mpoly_ctx.get(unames,Ordering.lex)
def upoly(d): return UC.from_dict({m:fmpq(p,q) for m,(p,q) in d.items()})
tops={j:upoly({m:c for m,c in P[j].items() if m[6]+m[7]==j+1}) for j in range(1,6)}
subs={j:upoly({m:c for m,c in P[j].items() if m[6]+m[7]==j}) for j in range(1,6)}
print('terms',[(len(tops[j]),len(subs[j])) for j in range(1,6)])
# chart ring
cn=['T','W','a','f','n1','n2','n3','n4']
CC=fmpq_mpoly_ctx.get(cn,Ordering.lex)
T,W,a,f,n1,n2,n3,n4=CC.gens()
one=CC.from_dict({(0,)*8:fmpq(1)})
zero=one-one
def red(p):
    out={}
    for m,c in p.to_dict().items():
        m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k; m=tuple(int(e) for e in m)
        out[m]=out.get(m,fmpq(0))+c
    return CC.from_dict({m:c for m,c in out.items() if c!=0})
def pnc(k):
    l=[0,1]
    for _ in range(k):
        dl=[i*l[i] for i in range(1,len(l))]
        x=[0]+dl; xx=[0,0]+dl
        l=[(x[i] if i<len(x) else 0)+(xx[i] if i<len(xx) else 0) for i in range(max(len(x),len(xx)))]
    return l
def horner(l,u):
    s=zero
    for c in reversed(l): s=red(s*u)+c*one
    return s
def dl(l): return [i*l[i] for i in range(1,len(l))]
def family(name):
    if name=='sum':
        X=T; Yc=-one-T; bf=f; nb=zero; df=one+2*f-a; nd=n1; vf=one; nv=n2; c1=one; r0=zero
    elif name=='prod':
        X=T; Yc=W; bf=one+a*f; nb=n1; df=a*f*f; nd=n2; vf=f; nv=zero; c1=2*a; r0=one
    else:
        X=T-one; Yc=W-one; bf=f*(a-one)-one; nb=n1; df=one+f*f*(a-one); nd=n2; vf=f; nv=zero; c1=2*(a-one); r0=one
    cj=[zero]*NU; dj=[zero]*NU; ej=[zero]*NU
    cj[5]=a+X
    cj[3]=df+Yc; dj[3]=one; ej[3]=nd
    cj[4]=-bf; ej[4]=-nb
    cj[2]=red(cj[5]*cj[3]-cj[4]*cj[4]); dj[2]=cj[5]; ej[2]=red(cj[5]*nd-2*cj[4]*ej[4])
    cj[6]=one; cj[7]=vf; ej[7]=nv
    for k in range(11):
        l=pnc(k)
        cj[8+k]=horner(l,X)
        cj[19+k]=horner(l,Yc); dj[19+k]=horner(dl(l),Yc)
    return dict(X=X,Yc=Yc,c=cj,d=dj,e=ej,c1=c1,r0=r0,D=cj[2])
def jet(Pu,F):
    c=red(Pu.compose(*F['c'],ctx=CC))
    dO=zero; dp=zero
    for k in range(NU):
        if F['d'][k]==zero and F['e'][k]==zero: continue
        dk=Pu.derivative(k)
        if len(dk)==0: continue
        v=red(dk.compose(*F['c'],ctx=CC))
        if F['d'][k]!=zero: dO=red(dO+v*F['d'][k])
        if F['e'][k]!=zero: dp=red(dp+v*F['e'][k])
    return c,dO,dp
def eqs(name):
    F=family(name); out={}
    D=F['D']
    for j in range(1,6):
        t0=time.time()
        c,dO,dp=jet(tops[j],F)
        sc=red(subs[j].compose(*F['c'],ctx=CC))
        if j==1:
            D2=red(D*D); D3=red(D2*D)
            c=red(F['c1']*c-F['r0']*D3)
            dO=red(F['c1']*dO-3*F['r0']*red(D2*F['d'][2]))
            dp=red(F['c1']*dp+F['c1']*n4*sc-n3*D3-3*F['r0']*red(D2*F['e'][2]))
        else:
            dp=red(dp+n4*sc)
        out[j]=(c,dO,dp)
        print(name,j,'const terms',len(c),'dOmega',len(dO),'dpi',len(dp),'time %.1f'%(time.time()-t0),flush=True)
    return F,out
if __name__=='__main__':
    res={}
    for name in ['sum','prod','dual']:
        F,out=eqs(name)
        res[name]={j:tuple({tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in q.to_dict().items()} for q in out[j]) for j in out}
        res[name]['D']={tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in F['D'].to_dict().items()}
    pickle.dump(res,open('normal1.pkl','wb'))
