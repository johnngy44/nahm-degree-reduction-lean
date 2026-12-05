import sys
sys.path.insert(0,'/home/claude/part22')
from lits import spec, ctx, X, Xi, T, S, one
def lit(z,j):
    if z==0:
        G=S+X*T; l=X+2*one; e=S*(3*X+3*one)+T*(2*X**2+X)
        if j==1: return 4*(X**4*G**2)
        if j==2: return (X**7*(S*l))*G**3
        if j==3: return (X**10*(S*(3*G+l*e)))*G**4
    else:
        G=S*X+T*(X+one)**2; l=X+6*one; e=S*(3*X**2)+T*(2*X**3+5*X**2+4*X+one)
        if j==1: return 4*((X+one)**2*G**2)
        if j==2: return ((X*(X+one)**3)*(S*l))*G**3
        if j==3: return ((X*(X+one)**4)*(S*(3*G+l*e)))*G**4
ok=True
for z,(ab,bb,Bp) in [(0,(0,0,0)),(1,(1,-1,-1))]:
    for j in [1,2,3]:
        d=spec(j,ab,bb,Bp)-lit(z,j)
        bad=[(m,c) for m,c in d.to_dict().items() if int(c.q)%7==0 or int(c.p)%7!=0]
        print(z,j,len(d),len(bad)); ok&=not bad
print('ALL OK' if ok else 'MISMATCH')
