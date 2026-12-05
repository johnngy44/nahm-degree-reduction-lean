import sys, pickle, itertools
from flint import nmod_poly
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
z=int(sys.argv[1]); import json; raw=json.load(open('bp%d.json'%(z%7))); res={int(j):{k:{int(e):(int(a),int(b)) for e,(a,b) in v.items()} for k,v in d.items()} for j,d in raw.items()}
p=7
def lp(d):
    # Laurent dict exp->(num,den) -> nmod_poly after shift
    if not d: return None
    return d
rows=[res[1],res[2],res[3],res[4]]   # E0,E1,E2,E3
keys=['n','La','Lb','LR','K']
allexp=[e for r in rows for k in keys for e in r.get(k,{})]
sh=-min(allexp) if allexp else 0
def P(d):
    co=[0]*(max([e+sh for e in d]+[0])+1)
    for e,(a,b) in d.items():
        assert b%p, ('den',a,b)
        co[e+sh]=(co[e+sh]+a*pow(b,-1,p))%p
    return nmod_poly(co,p)
Z=nmod_poly([0],p)
R=[{k:(P(r[k]) if k in r else Z) for k in keys} for r in rows]
for i,r in enumerate(R): print(i,{k:str(v) for k,v in r.items()})
hpoly=nmod_poly([0,1],p); h1=nmod_poly([1,1],p)
def strip(g):
    while not g.is_zero() and g%hpoly==0: g=g//hpoly
    while not g.is_zero() and g%h1==0: g=g//h1
    return g
# normal derivatives common zero
gn=Z
for r in R: gn=gn.gcd(r['n']) if not gn.is_zero() else r['n']
print('gcd n', strip(gn))
dirs=[]
for v in itertools.product(range(p),repeat=4):
    if any(v):
        f=[x for x in v if x][0]
        if f==1: dirs.append(v)
print(len(dirs))
from collections import Counter
C=Counter(); sup=[]
for eta in dirs:
    L=[r['La']*eta[0]+r['Lb']*eta[1]+r['LR']*eta[2]+r['K']*eta[3] for r in R]
    g=Z
    for i in range(4):
        for j in range(i+1,4):
            w=R[i]['n']*L[j]-R[j]['n']*L[i]
            g=w if g.is_zero() else g.gcd(w)
    if g.is_zero(): C['flat']+=1; sup.append((eta,'flat')); continue
    g=strip(g); dg=g.degree()
    fac=g.factor()[1]
    rep=any(e>1 for _,e in fac)
    C[(dg,rep)]+=1
    if dg>0: sup.append((eta,str(g),[ (str(f),e) for f,e in fac]))
print(C)
for s in sup:
    if len(s)==2 or ' 2' in s[1] or '^2' in s[1]: print(s)
print([s for s in sup if len(s)>2 and s[1].count('x^2')])
