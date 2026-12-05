import sys, json, itertools
from flint import nmod_poly
from collections import Counter
z=int(sys.argv[1]); p=7
lin=json.load(open('lin%d.json'%(z%7))); kb=json.load(open('kbar%d.json'%(z%7)))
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
x=nmod_poly([0,1],p); x1=nmod_poly([1,1],p)
def strip(g):
    while not g.is_zero() and g%x==0: g=g//x
    while not g.is_zero() and g%x1==0: g=g//x1
    return g
gn=Z
for r in R: gn=r['n'] if gn.is_zero() else gn.gcd(r['n'])
print('gcd n stripped',strip(gn))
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
    if g.degree()>0: sup.append((eta,str(g)))
print(len(dirs),C); print(sup)
