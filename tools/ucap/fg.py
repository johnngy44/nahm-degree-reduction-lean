import pickle, sympy as sp
from fractions import Fraction as Fr
X,Y,t,B,C=sp.symbols('X Y t B C')
top=pickle.load(open('top0.pkl','rb'))
D=(1+X)*(t+Y)
res={}
for j,tp in enumerate(top,1):
    F=sum(sp.Rational(p,q)*X**m[2]*Y**m[3]*t**m[4] for m,(p,q) in tp.items() if m[5]>0)
    G=sum(sp.Rational(p,q)*X**m[2]*Y**m[3]*t**m[4] for m,(p,q) in tp.items() if m[6]>0)
    f=sp.factor(sp.cancel(F/D**(3*j))); g=sp.factor(sp.cancel(G/D**(3*j)))
    print(j,'f =',f); print(j,'g =',g)
    res[j]=(str(f),str(g))
pickle.dump(res,open('fg.pkl','wb'))
