# Prototype of the derivation language for the leading census (Lemma 22.3), over F_7[X,Y].
# State: smalls (polys vanishing at the residue point), units (polys nonzero there).
#  plain step (gs,c,es,r,m): sum g_i*s_i == c*prod(u_i^e_i)*r^m   =>  r joins smalls
#  unit  step (gs,c,es,q,r): sum g_i*s_i == q*r - c*prod(u_i^e_i) =>  r joins units
import pickle,sys,itertools,time,collections
p=7
inv=lambda x: pow(x%p,p-2,p)
class BP(dict):
    pass
def norm(d): return {k:c%p for k,c in d.items() if c%p}
def add(f,g):
    r=dict(f)
    for k,c in g.items(): r[k]=(r.get(k,0)+c)%p
    return norm(r)
def smul(c,f): return norm({k:c*v for k,v in f.items()})
def sub(f,g): return add(f,smul(-1,g))
def mul(f,g):
    r=collections.defaultdict(int)
    for (i,k),c in f.items():
        for (i2,k2),c2 in g.items(): r[(i+i2,k+k2)]=(r[(i+i2,k+k2)]+c*c2)%p
    return norm(r)
def const(c): return norm({(0,0):c})
def pw(f,n):
    r=const(1)
    for _ in range(n): r=mul(r,f)
    return r
Xv={(1,0):1}; Yv={(0,1):1}
def ux(l): return norm({(i,0):c for i,c in enumerate(l)})      # univariate in X from coefficient list
def uy(l): return norm({(0,i):c for i,c in enumerate(l)})
def comb(gs,S):
    r={}
    for g,s in zip(gs,S): r=add(r,mul(g,s))
    return r
def prodU(U,es):
    r=const(1)
    for u,e in zip(U,es): r=mul(r,pw(u,e))
    return r
def run(steps,S,U):
    S=list(S); U=list(U)
    for n,st in enumerate(steps):
        if st[0]=='s':
            _,gs,c,es,r,m=st
            assert c%p and m>=1
            if sub(comb(gs,S),smul(c,mul(prodU(U,es),pw(r,m)))): return ('fail',n,st)
            S.append(r)
        else:
            _,gs,c,es,q,r=st
            assert c%p
            if sub(comb(gs,S),sub(mul(q,r),smul(c,prodU(U,es)))): return ('fail',n,st)
            U.append(r)
    return ('ok',S,U)
# ---------- univariate helpers (coefficient lists mod 7, low degree first) ----------
def trim(l):
    l=[c%p for c in l]
    while l and l[-1]==0: l.pop()
    return l
def padd(a,b): return trim([x+y for x,y in itertools.zip_longest(a,b,fillvalue=0)])
def psm(c,a): return trim([c*x for x in a])
def pmul(a,b):
    if not a or not b: return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return trim(r)
def pdivmod(a,b):
    a=trim(a); b=trim(b); q=[]
    assert b
    while len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*inv(b[-1])%p
        q=padd(q,[0]*k+[c]); a=padd(a,psm(-c,[0]*k+b))
    return q,a
def xgcd(a,b):
    r0,s0,t0,r1,s1,t1=trim(a),[1],[],trim(b),[],[1]
    while r1:
        q,r=pdivmod(r0,r1)
        r0,s0,t0,r1,s1,t1=r1,s1,t1,r,padd(s0,psm(-1,pmul(q,s1))),padd(t0,psm(-1,pmul(q,t1)))
    return r0,s0,t0
def strip(g,u):
    e=0
    if len(trim(u))<2: return 0,g
    while True:
        q,r=pdivmod(g,u)
        if r: return e,g
        g=q; e+=1
        if len(g)<=1: return e,g
def pev(a,x): return sum(c*pow(x,i,p) for i,c in enumerate(a))%p
def coefX(f):  # bivariate with no Y -> list
    assert all(k==0 for (i,k) in f), f
    l=[0]*(max((i for (i,k) in f),default=-1)+1)
    for (i,k),c in f.items(): l[i]=c
    return l
def coefY(f):
    assert all(i==0 for (i,k) in f)
    l=[0]*(max((k for (i,k) in f),default=-1)+1)
    for (i,k),c in f.items(): l[k]=c
    return l
def elim(F,A,B):
    """R = A^n F(X,-B/A) and G with A^n F = G*(A Y + B) + R   (A,B bivariate dicts in X only)."""
    n=max((k for (i,k) in F),default=0)
    R={}; G={}
    AY=mul(A,Yv); mB=smul(-1,B)
    for (i,k),c in F.items():
        t=smul(c,pw(Xv,i))
        R=add(R,mul(t,mul(pw(mB,k),pw(A,n-k))))
        inner={}
        for j in range(k): inner=add(inner,mul(pw(AY,j),pw(mB,k-1-j)))
        G=add(G,mul(t,mul(pw(A,n-k),inner)))
    return n,R,G
def linedata(F2,F3,x1,axis,unitsline):
    """On the line (axis 'X': X=x1; axis 'Y': Y=x1): P*F2| + Q*F3| = c*prod(units|)^e ; returns (P,Q,es,c) or None."""
    if axis=='X':
        f2=coefY({(0,k):0 for k in range(0)} or norm(_subX(F2,x1))); f3=coefY(norm(_subX(F3,x1)))
        ul=[coefY(norm(_subX(u,x1))) for u in unitsline]
    else:
        f2=coefX(norm(_subY(F2,x1))); f3=coefX(norm(_subY(F3,x1)))
        ul=[coefX(norm(_subY(u,x1))) for u in unitsline]
    g,P,Q=xgcd(f2,f3)
    if not g: return None
    es=[]
    for u in ul:
        e,g=strip(g,u); es.append(e)
    if len(g)!=1: return None
    return P,Q,es,g[0]
def _subX(F,x0):
    r=collections.defaultdict(int)
    for (i,k),c in F.items(): r[(0,k)]+=c*pow(x0,i,p)
    return r
def _subY(F,y0):
    r=collections.defaultdict(int)
    for (i,k),c in F.items(): r[(i,0)]+=c*pow(y0,k,p)
    return r
def divlin(F,axis,x1):
    """H with F - F|_{axis=x1} = (axis - x1)*H."""
    H=collections.defaultdict(int)
    for (i,k),c in F.items():
        e=i if axis=='X' else k
        # t^e - x1^e = (t-x1) * sum_{j<e} t^j x1^(e-1-j)
        for j in range(e):
            key=(j,k) if axis=='X' else (i,j)
            H[key]+=c*pow(x1,e-1-j,p)
    return norm(H)
