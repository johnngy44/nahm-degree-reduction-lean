import json
lit=json.load(open('lit.json'))
def fnorm(p):
    p=list(p)
    while p and p[-1]==0: p.pop()
    return p
def fadd(p,q):
    n=max(len(p),len(q)); return fnorm([((p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0))%7 for i in range(n)])
def fscale(c,p): return fnorm([(c*a)%7 for a in p])
def fneg(p): return [(7-a%7)%7 for a in p]
def fsub(p,q): return fadd(p,fneg(q))
def fmul(p,q):
    if not p: return []
    return fadd(fscale(p[0],q), fnorm([0]+fmul(p[1:],q)))
def finv(a): return a**5%7
def fdivAux(n,qu,p,q):
    for _ in range(n):
        p=fnorm(p); q=fnorm(q)
        if q==[] or len(p)<len(q): return qu,p
        c=(p[-1]*finv(q[-1]))%7; m=[0]*(len(p)-len(q))+[c]
        qu=fadd(qu,m); p=fsub(p,fmul(m,q))
    return qu,p
def fdiv(p,q): return fdivAux(len(p)+1,[],p,q)
def egcd(n,a,b):
    for _ in range(n):
        if fnorm(b[0])==[]: return a
        qq,rr=fdiv(a[0],b[0]); a,b=b,(rr,[fsub(x,fmul(qq,y)) for x,y in zip(a[1],b[1])])
    return a
def unitV(n,k): return [[1] if i==k else [] for i in range(n)]
def gcdAll(W):
    n=len(W); acc=([],[[] for _ in range(n)])
    for k in range(n): acc=egcd(2*(len(acc[0])+len(W[k]))+2,acc,(W[k],unitV(n,k)))
    return acc
def combo(c,W):
    r=[]
    for x,y in zip(c,W): r=fadd(r,fmul(x,y))
    return r
def feval(p,x):
    a=0
    for c in reversed(p): a=(c+x*a)%7
    return a
def stripX(p):
    p=fnorm(p); k=0
    while k<len(p) and p[k]==0: k+=1
    return k,p[k:]
def stripX1(n,p):
    b=0
    for _ in range(n):
        if p and feval(p,6)==0: p=fdiv(p,[1,1])[0]; b+=1
        else: break
    return b,p
def L(nm,z,i): return lit.get('%s_%d_%d'%(nm,z,i),[])
for z in (0,1):
    s=min([k for i in range(4) for nm in ['litN','litLa','litLb','litLR','litK'] for k,_ in L(nm,z,i)]+[100])
    def toF(l): 
        d=dict(l); return fnorm([d.get(k+s,0) for k in range(100-s)])
    def rowL(i,e): return fadd(fadd(fscale(e[0],toF(L('litLa',z,i))),fscale(e[1],toF(L('litLb',z,i)))),fadd(fscale(e[2],toF(L('litLR',z,i))),fscale(e[3],toF(L('litK',z,i)))))
    N=[toF(L('litN',z,i)) for i in range(4)]
    cnt=[0,0,0,0]; bad=0
    dirs=[[n//343,n//49%7,n//7%7,n%7] for n in range(2401)]
    dirs=[v for v in dirs if any(v) and [c for c in v if c][0]==1]
    for e in dirs:
        W=[fsub(fmul(N[i],rowL(j,e)),fmul(N[j],rowL(i,e))) for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]]
        g=gcdAll(W); a,r=stripX(g[0]); b,S=stripX1(len(r)+1,r)
        ok = fnorm(combo(g[1],W))==fnorm(g[0]) and g[0]!=[]
        ok = ok and fnorm(fmul([0]*a+[1],fmul(fmul_pow:=[1],S)))!=None
        cnt[min(len(S),3)]+=1
        sok = len(S) in (1,2) or (len(S)==3 and all(feval(S,x) for x in range(7)))
        if not (ok and sok): bad+=1
    print(z,'shift',s,len(dirs),'counts by len',cnt,'bad',bad)
