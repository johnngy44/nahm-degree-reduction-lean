# Normal census with derivations in the format of Deriv7.lean (mirror of the planned Lean builder).
# Run: python3 -I normal3.py   (after normal1.py; reads normal1.pkl; uses ../cen22/deriv.py)
# For every curve fibre and every direction it builds a derivation and checks it with the mirror
# `run` of the checker; it also checks that the coefficient of omega in the first equation is a
# product of units (phase A).
import pickle,itertools,collections,sys,time,os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','cen22','deriv.py')).read())
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
N1=R_(open('normal1.pkl','rb')).load()
curves=[[0,2,5,1,1,0],[0,2,6,1,4,3],[0,3,0,1,1,0],[0,4,2,1,1,0],[0,4,4,1,2,3],[0,5,0,1,1,3],[2,3,5,1,1,0],[2,4,0,1,1,0],
 [2,4,5,1,5,4],[2,6,4,1,1,0],[3,1,3,1,1,2],[3,2,5,1,5,6],[3,3,6,1,3,6],[3,4,6,1,1,0],[3,5,5,1,3,2],[3,6,3,1,1,0],
 [4,2,4,1,1,6],[4,4,0,1,4,6],[4,5,4,1,1,1],[4,6,2,1,1,0],[5,1,5,1,1,0],[5,2,0,1,1,0],[5,2,3,1,3,5],[5,3,2,1,1,0],
 [5,4,2,1,3,1],[5,4,6,1,2,5],[5,5,3,1,5,1],[5,6,5,1,1,5],[6,2,0,1,2,5],[6,3,3,1,5,3],[6,4,3,1,1,0],[6,4,5,1,4,3]]
def fam(c):
    a,b,d,u,v,r=c; out=[]
    if (d-(1+2*b-a))%p==0 and v==1 and r==0: out.append(('sum',b))
    if a%p and (b-(1+a*v))%p==0 and (d-a*v*v)%p==0 and (2*a*r-1)%p==0: out.append(('prod',v))
    if (a-1)%p and (b-(v*(a-1)-1))%p==0 and (d-(1+v*v*(a-1)))%p==0 and (2*(a-1)*r-1)%p==0: out.append(('dual',v))
    return out
def spec(poly,a,f):
    out=collections.defaultdict(lambda: collections.defaultdict(int))
    for m,(n,dn) in poly.items():
        c=(n%p)*inv(dn)*pow(a,m[2],p)*pow(f,m[3],p)%p
        nu=m[4:8]; i=0 if sum(nu)==0 else 1+nu.index(1); e=m[0]-m[1]
        out[i][e]=(out[i][e]+c)%p
    return out
def tolist(dct,shift,deg):
    l=[0]*(deg+1)
    for e,c in dct.items(): l[e+shift]=c%p
    return trim(l)
dirs=[]
for i0 in range(4):
    for rest in itertools.product(range(p),repeat=3-i0): dirs.append(tuple([0]*i0+[1]+list(rest)))
def monic(g): return psm(inv(g[-1]),g)
def at(k,x): return [{}]*k+[x]
one=const(1)
def strip_steps(g,gi,nS,nU,bad,steps):
    """strip from g (small, index gi) all factors of bad = product of the three first units; returns (g, gi, nS, nU)."""
    while True:
        h,_,_=xgcd(g,bad)
        if len(h)<=1: return g,gi,nS,nU
        h=monic(h); q,r=pdivmod(bad,h); assert not r
        steps.append(('u',[],1,[1,1,1],ux(q),ux(h)))
        e=0; g2=g
        while True:
            q2,r=pdivmod(g2,h)
            if r: break
            g2=q2; e+=1
        steps.append(('s',at(gi,one),1,[0]*nU+[e],ux(g2),1))
        g,gi,nS,nU=g2,nS,nS+1,nU+1
def build(g0,hs,U0l):
    """g0[j], hs[j] (j=1..5) coefficient lists in T; G_j = g0[j]*omega + hs[j]. Returns (steps, result)."""
    steps=[]; nS=5; nU=3
    bad=pmul(pmul(U0l[0],U0l[1]),U0l[2])
    cur=None; ci=None
    for j in range(2,6):
        Pj=padd(pmul(g0[1],hs[j]),psm(-1,pmul(g0[j],hs[1])))
        gs=[ux(psm(-1,g0[j]))]+[{}]*(j-2)+[ux(g0[1])]
        steps.append(('s',gs,1,[],ux(Pj),1)); pi=nS; nS+=1
        if not Pj: continue
        if cur is None: cur,ci=Pj,pi; continue
        g,s,t=xgcd(cur,Pj)
        gs=[{}]*nS; gs[ci]=ux(s); gs[pi]=ux(t)
        steps.append(('s',gs,1,[],ux(g),1)); cur,ci=g,nS; nS+=1
    if cur is None: return steps,'zero'
    g,gi,nS,nU=strip_steps(cur,ci,nS,nU,bad,steps)
    if len(g)==1:
        steps.append(('s',at(gi,one),g[0],[],one,1)); return steps,None
    m=len(g)-1; c=g[-1]
    roots=[x for x in range(p) if pev(g,x)==0]
    if roots:
        x0=roots[0]; lin=[(-x0)%p,1]; t=[1]
        for _ in range(m): t=pmul(t,lin)
        if psm(c,t)==g:
            steps.append(('s',at(gi,one),c,[],ux(lin),m)); return steps,x0
    return steps,'fail'
def phaseA(A,U0l):
    steps=[]; bad=pmul(pmul(U0l[0],U0l[1]),U0l[2])
    g,gi,nS,nU=strip_steps(A,0,1,3,bad,steps)
    if len(g)!=1: return steps,False
    steps.append(('s',at(gi,one),g[0],[],one,1)); return steps,True
if __name__=='__main__':
    t0=time.time(); hist=collections.Counter(); nst=collections.Counter(); pts=[]; maxdeg=0
    for c in curves:
        (name,f),=fam(c); a=c[0]
        S={j:[spec(N1[name][j][1],a,f),spec(N1[name][j][2],a,f)] for j in range(1,6)}
        Dl=spec(N1[name]['D'],a,f)[0]
        es=[e for j in S for q in S[j] for i in q for e in q[i]]+list(Dl)
        sh=-min(es); dg=max(es)+sh; maxdeg=max(maxdeg,dg)
        g0={j:tolist(S[j][0][0],sh,dg) for j in S}
        gi={j:[tolist(S[j][1][i],sh,dg) for i in range(1,5)] for j in S}
        Dt=tolist(Dl,sh,dg)
        U0l=[[0,1],([6,1] if name=='dual' else [1,1]),Dt]
        U0=[ux(u) for u in U0l]
        # phase A
        stA,okA=phaseA(g0[1],U0l); assert okA,c
        r=run(stA,[ux(g0[1])],U0); assert r[0]=='ok' and one in r[1],(c,r[:2])
        for nu in dirs:
            hs={j:[] for j in S}
            for j in S:
                for i in range(4): hs[j]=padd(hs[j],psm(nu[i],gi[j][i]))
            steps,res=build(g0,hs,U0l)
            S0=[add(mul(ux(g0[j]),Yv),ux(hs[j])) for j in range(1,6)]
            r=run(steps,S0,U0)
            assert r[0]=='ok',(c,nu,r[:2])
            if res is None: assert one in r[1]; hist['none']+=1
            elif isinstance(res,int): assert sub(Xv,const(res)) in r[1]; hist['point']+=1; pts.append((c,name,nu,res))
            else: hist[res]+=1
            nst[len(steps)]+=1
    print('time %.1f'%(time.time()-t0),dict(hist),'steps',dict(sorted(nst.items())),'max degree in T',maxdeg)
    for x in pts: print(x)
