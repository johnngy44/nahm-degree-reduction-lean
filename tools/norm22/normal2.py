# Normal census on the 32 curve fibres: 400 directions each.
# Run: python3 -I normal2.py   (after normal1.py; reads normal1.pkl; needs python-flint)
import pickle,itertools,collections,sys
from flint import nmod_poly
p=7
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
N1=R_(open('normal1.pkl','rb')).load()
curves=[[0,2,5,1,1,0],[0,2,6,1,4,3],[0,3,0,1,1,0],[0,4,2,1,1,0],[0,4,4,1,2,3],[0,5,0,1,1,3],[2,3,5,1,1,0],[2,4,0,1,1,0],
 [2,4,5,1,5,4],[2,6,4,1,1,0],[3,1,3,1,1,2],[3,2,5,1,5,6],[3,3,6,1,3,6],[3,4,6,1,1,0],[3,5,5,1,3,2],[3,6,3,1,1,0],
 [4,2,4,1,1,6],[4,4,0,1,4,6],[4,5,4,1,1,1],[4,6,2,1,1,0],[5,1,5,1,1,0],[5,2,0,1,1,0],[5,2,3,1,3,5],[5,3,2,1,1,0],
 [5,4,2,1,3,1],[5,4,6,1,2,5],[5,5,3,1,5,1],[5,6,5,1,1,5],[6,2,0,1,2,5],[6,3,3,1,5,3],[6,4,3,1,1,0],[6,4,5,1,4,3]]
inv=lambda x: pow(x%p,p-2,p)
def fam(c):
    a,b,d,u,v,r=c; out=[]
    if (d-(1+2*b-a))%p==0 and v==1 and r==0: out.append(('sum',b))
    if a%p and (b-(1+a*v))%p==0 and (d-a*v*v)%p==0 and (2*a*r-1)%p==0: out.append(('prod',v))
    if (a-1)%p and (b-(v*(a-1)-1))%p==0 and (d-(1+v*v*(a-1)))%p==0 and (2*(a-1)*r-1)%p==0: out.append(('dual',v))
    return out
def spec(poly,a,f):
    """dict over (T,W,a,f,n1..n4) -> {nu-index (0 = none, 1..4): {laurent exp: coeff}}"""
    out=collections.defaultdict(lambda: collections.defaultdict(int))
    for m,(n,dn) in poly.items():
        c=(n%p)*inv(dn)*pow(a,m[2],p)*pow(f,m[3],p)%p
        nu=m[4:8]
        assert sum(nu)<=1
        i=0 if sum(nu)==0 else 1+nu.index(1)
        e=m[0]-m[1]
        out[i][e]=(out[i][e]+c)%p
    return out
def tolist(dct,shift,deg):
    l=[0]*(deg+1)
    for e,c in dct.items(): l[e+shift]=c%p
    return l
def P(l): return nmod_poly(l,p)
dirs=[]
for i0 in range(4):
    for rest in itertools.product(range(p),repeat=3-i0):
        dirs.append(tuple([0]*i0+[1]+list(rest)))
assert len(dirs)==400
def strip(g,bad):
    while True:
        h=g.gcd(bad)
        if h.degree()<=0: return g
        g=g//h
hist4=collections.Counter(); hist5=collections.Counter(); famcount=collections.Counter()
details=[]
for c in curves:
    fs=fam(c); assert len(fs)==1,(c,fs)
    name,f=fs[0]; a=c[0]; famcount[name]+=1
    S={j:[spec(N1[name][j][1],a,f),spec(N1[name][j][2],a,f)] for j in range(1,6)}
    Dl=spec(N1[name]['D'],a,f)[0]
    es=[e for j in S for q in S[j] for i in q for e in q[i]]+list(Dl)
    sh=-min(es); dg=max(es)+sh
    g0={j:P(tolist(S[j][0][0],sh,dg)) for j in S}                # coefficient of omega (times T^sh)
    gi={j:[P(tolist(S[j][1][i],sh,dg)) for i in range(1,5)] for j in S}
    assert all(len(S[j][1][0])==0 for j in S)
    Tm=P([0,1])
    Dt=P(tolist(Dl,sh,dg))
    if name=='dual': bad=Tm*(Tm-1)*Dt
    else: bad=Tm*(Tm+1)*Dt
    # unit derivative on the punctured curve
    assert strip(g0[1],bad).degree()==0,(c,g0[1])
    for nu in dirs:
        Gs={j:sum((gi[j][i]*nu[i] for i in range(4)),P([0])) for j in S}
        Pj={j:g0[1]*Gs[j]-g0[j]*Gs[1] for j in range(2,6)}
        def supp(js):
            g=P([0])
            for j in js: g=g.gcd(Pj[j])
            if g.is_zero(): return 'identically zero'
            g=strip(g,bad)
            return g
        s4=supp([2,3,4]); s5=supp([2,3,4,5])
        def cls(s):
            if isinstance(s,str): return s
            if s.degree()==0: return 'none'
            sf=s//s.gcd(s.derivative()) if s.degree()>0 else s
            return 'full deg %d, squarefree deg %d'%(s.degree(),sf.degree())
        hist4[cls(s4)]+=1; hist5[cls(s5)]+=1
        if not isinstance(s5,str) and s5.degree()>0: details.append((c,name,nu,str(s5)))
print('families',dict(famcount))
print('Psi2..4 :',dict(hist4))
print('Psi2..5 :',dict(hist5))
for d in details: print(d)
