p=7
# polynomials as lists low->high over F7
def trim(f):
    f=[c%p for c in f]
    while f and f[-1]==0: f.pop()
    return f
def pmul(f,g):
    if not f or not g: return []
    r=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g): r[i+j]+=a*b
    return trim(r)
def psub(f,g):
    n=max(len(f),len(g)); return trim([(f[i] if i<len(f) else 0)-(g[i] if i<len(g) else 0) for i in range(n)])
def pdivmod(f,g):
    f=trim(f); g=trim(g); q=[0]*max(1,len(f)-len(g)+1)
    inv=pow(g[-1],p-2,p)
    while len(f)>=len(g) and f:
        c=f[-1]*inv%p; k=len(f)-len(g); q[k]=c
        f=psub(f,[0]*k+[c*x for x in g])
    return trim(q),f
def pgcd(f,g):
    f=trim(f); g=trim(g)
    while g:
        _,r=pdivmod(f,g); f,g=g,r
    if f:
        inv=pow(f[-1],p-2,p); f=[c*inv%p for c in f]
    return f
def deriv(f): return trim([i*f[i] for i in range(1,len(f))])
def q_of(a,b,d):
    # q(H) = d(d-1)H^3 - b^2(b+2d-1)H^2 + b^3(2a-1+b)H - b^3 a(a-1)
    return trim([-b**3*a*(a-1), b**3*(2*a-1+b), -b*b*(b+2*d-1), d*(d-1)])
for b in range(1,7):
  for d in range(7):
    if (b,d)==(6,1): continue
    a=1
    q=q_of(a,b,d)
    # inadmissible factors
    facs=[[0,1],[-1,1],[b*b,-d],[b*b,1-d]]
    g=q
    for f in facs:
        f=trim(f)
        if not f or len(f)==1: continue
        while True:
            qq,r=pdivmod(g,f)
            if r or not g: break
            g=qq
    gd=pgcd(g,deriv(g)) if len(g)>1 else [1]
    rep = len(gd)>1
    print((1,b,d),'q=',q,'g=',g,'deg',len(g)-1,'gcd(g,g\')=',gd, 'REPEATED' if rep else '')
