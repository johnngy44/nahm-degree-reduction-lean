# Linear elimination per pair (prototype of the Lean builder).
import sys, pickle, collections, json
sys.path.insert(0,'/home/claude/part23')
from entry import dirs
from flint import nmod_poly
p=7
red=pickle.load(open('/home/claude/part23/Rred.pkl','rb'))
x=nmod_poly([0,1],p); one=nmod_poly([1],p)
def spec(j,al,be,ga,u):
    d={}
    for (eX,a1,a2,a3,a4,eU),c in red[j][1].items():
        c=c*pow(al,a1,p)*pow(be,a2,p)*pow(ga,a3,p)*pow(u,eU,p)%p
        if c:
            k=(a4,a1+a2+a3); d[k]=d.get(k,nmod_poly([0],p))+c*x**eX
    return {k:v for k,v in d.items() if v!=0}
def strip(g,f):
    e=0
    while g!=0 and g.degree()>=1 and (g%f)==0: g=g//f; e+=1
    return e,g
rows={}; shapes=collections.Counter()
for (al,be,ga) in dirs():
    for u in range(p):
        R2,R3,R4=[spec(j,al,be,ga,u) for j in (2,3,4)]
        A=R2.get((1,0),nmod_poly([0],p)); B=R2.get((0,1),nmod_poly([0],p))
        L=nmod_poly([al,(-2*be)%p,ga],p)
        De=A*L-B*x
        rho3=sum((e*(-B)**i*A**k for (i,k),e in R3.items()),nmod_poly([0],p))
        rho4=sum((e*(-B)**i*A**k for (i,k),e in R4.items()),nmod_poly([0],p))
        if rho3==0 and rho4==0:
            shapes['both zero']+=1; rows[(al,be,ga,u)]=('zero',str(A),str(B)); continue
        g=rho3.gcd(rho4)
        e0,h=strip(g,x); e1,h=strip(h,x+1)
        fac=h.factor()[1] if h.degree()>=1 else []
        desc=tuple(sorted((f.degree(),m) for f,m in fac))
        roots=[(-f[0]/f[1]) for f,m in fac if f.degree()==1]
        info=[]
        for r in roots:
            r=int(r)
            info.append((r,int(De(r)),int(A(r)),int(B(r))))
        key=('const' if h.degree()<=0 else 'h:'+str(desc))
        shapes[key]+=1
        rows[(al,be,ga,u)]=(key,info)
print(shapes)
# among pairs with nonconstant h: classify roots by Delta != 0 (genuine) vs Delta = 0
cl=collections.Counter()
for k,v in rows.items():
    if v[0].startswith('h:'):
        cl[tuple(sorted(('gen' if d else ('deg' if (a==0 and b==0) else 'bad')) for r,d,a,b in v[1]))]+=1
print('root classes per pair:',cl)
print('zero pairs:',[k for k,v in rows.items() if v[0]=='zero'])
pickle.dump(rows,open('lin_rows.pkl','wb'))
