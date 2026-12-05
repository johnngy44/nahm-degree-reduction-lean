# Check the universal Psi_5 (univ5.pkl, 30 variables) against the Python mirror of Coefficients.lean
# at a random rational point, and the 7-denominator profile by shift degree.
import sys,pickle,random
from fractions import Fraction as F
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import lean_mirror as LM
class R(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R(open('univ5.pkl','rb')).load()
names=['z1','z2','Dv','s11','s12','s22','B','C']+['p%d'%k for k in range(11)]+['q%d'%k for k in range(11)]
idx={n:i for i,n in enumerate(names)}
def v7(n):
    k=0
    while n%7==0: n//=7; k+=1
    return k
prof={}
for m,(p,q) in P5.items():
    sd=m[idx['B']]+m[idx['C']]
    prof[sd]=max(prof.get(sd,0),v7(q))
print('terms',len(P5),'max 7-denominator exponent by shift degree',sorted(prof.items()))
random.seed(5)
for trial in range(2):
    a,b,d,B,C,X,Y=[F(random.randint(-5,5),random.randint(1,4)) for _ in range(7)]
    D=(a+X)*(d+Y)-b*b
    if D==0: continue
    val={'z1':0,'z2':0,'Dv':D,'s11':d+Y,'s12':-b,'s22':a+X,'B':B,'C':C}
    for k in range(11): val['p%d'%k]=LM.evalP(k,X); val['q%d'%k]=LM.evalP(k,Y)
    vv=[val[n] for n in names]
    tot=F(0)
    for m,(p,q) in P5.items():
        t=F(p,q)
        for e,x in zip(m,vv):
            if e: t*=x**e
        tot+=t
    ref=LM.Psi(a,b,d,B,C,X,Y,5)
    print('point',(a,b,d,B,C,X,Y),'equal',tot==ref)
