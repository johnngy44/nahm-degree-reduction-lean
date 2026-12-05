import sys, json, itertools
from flint import nmod_poly
from collections import Counter
c0=int(sys.argv[1]); p=7
lin=json.load(open('lin%d.json'%c0)); kb=json.load(open('kbar%d.json'%c0))
SH=40
def P(d):
    co=[0]*(SH+40)
    for e,(a,b) in d.items():
        assert b%p
        co[int(e)+SH]=(co[int(e)+SH]+a*pow(b,-1,p))%p
    return nmod_poly(co,p)
Z=nmod_poly([0],p)
R=[]
for i in range(4):
    r={k:(P(lin[i][k]) if k in lin[i] else Z) for k in ['n','La','Lb','LR']}
    r['K']=P(kb[i]); R.append(r)
x=nmod_poly([0,1],p); x1=nmod_poly([1,1],p); xc=nmod_poly([(-c0)%p,1],p)
def strip(g, endpoint=True):
    for f in ([x,x1,xc] if endpoint else [x,x1]):
        while not g.is_zero() and g.degree()>0 and g%f==0: g=g//f
    return g
gn=Z
for r in R: gn=r['n'] if gn.is_zero() else gn.gcd(r['n'])
print('c =',c0,' gcd of normals, stripped of x, x+1:',strip(gn,False),' | also x-c:',strip(gn))
dirs=[v for v in itertools.product(range(p),repeat=4) if any(v) and [c for c in v if c][0]==1]
C=Counter(); sup=[]
for eta in dirs:
    L=[r['La']*eta[0]+r['Lb']*eta[1]+r['LR']*eta[2]+r['K']*eta[3] for r in R]
    g=Z
    for i in range(4):
        for j in range(i+1,4):
            w=R[i]['n']*L[j]-R[j]['n']*L[i]; g=w if g.is_zero() else g.gcd(w)
    if g.is_zero(): C['flat']+=1; continue
    g=strip(g); C[g.degree()]+=1
    if g.degree()>0:
        fac=g.factor()
        sup.append((eta,[(str(f),m) for f,m in fac[1]]))
print(len(dirs),dict(C)); 
for s in sup: print('  ',s)
json.dump(sup,open('sup%d.json'%c0,'w'))
