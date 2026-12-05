# A line-by-line python mirror of QPoly add/mul/sub and of UFlat.redChk; prints True True True.
from fractions import Fraction as F
import sys
sys.setrecursionlimit(100000)
NV=31
def cmp(a,b):
    for x,y in zip(a,b):
        if x<y: return -1
        if y<x: return 1
    return 0
def mulMon(a,b):
    n=max(len(a),len(b)); a=a+[0]*(n-len(a)) if len(a)<n else a
    # exact Lean semantics: zip with tails
    out=[];i=0
    A,B=a,b
    while A and B:
        out.append(A[0]+B[0]);A=A[1:];B=B[1:]
    return out+(A or B)
def add(p,q):
    acc=[];i=j=0
    while i<len(p) and j<len(q):
        (m,c),(m2,c2)=p[i],q[j]
        r=cmp(m,m2)
        if r>0: acc.append((m,c));i+=1
        elif r<0: acc.append((m2,c2));j+=1
        else:
            if m==m2:
                if c+c2!=0: acc.append((m,c+c2))
            else: acc.append((m,c));acc.append((m2,c2))
            i+=1;j+=1
    return acc+p[i:]+q[j:]
def mulTerm(m,c,q): return [(mulMon(m,t[0]),c*t[1]) for t in q]
def mul(p,q):
    acc=[]
    for t in reversed(p): acc=add(mulTerm(t[0],t[1],q),acc)
    return acc
def smul(c,p): return [] if c==0 else mulTerm([],F(c),p)
def neg(p): return smul(-1,p)
def sub(p,q): return add(p,neg(q))
def const(c): c=F(c); return [] if c==0 else [([0]*NV,c)]
def var(i): return [([0]*i+[1]+[0]*(NV-i-1),F(1))]
def pw(p,k):
    r=const(1)
    for _ in range(k): r=mul(r,p)
    return r
vX=var(26);vh=var(27);vd=var(28);ve=var(29);vs=var(30)
vX1=add(const(1),vX);vXm=sub(vX,const(1))
q41=add(sub(pw(vX,2),smul(4,vX)),const(1))
h=F(1,2)
Lflat={
2: add(add(mul(vd,smul(F(1,2),mul(vX,pw(vX1,9)))), mul(mul(ve,vh),smul(F(-1,2),mul(vX,mul(vXm,pw(vX1,9)))))), mul(vs,smul(F(1,2),mul(vX,pw(vX1,10))))),
3: add(add(mul(vd,smul(F(1,24),mul(vX,mul(pw(vX1,14),sub(smul(7,vX),const(4)))))), mul(mul(ve,vh),smul(F(-1,6),mul(vX,mul(pw(vX1,14),q41))))), mul(vs,smul(F(1,6),mul(vX,mul(vXm,pw(vX1,15)))))),
4: add(add(mul(vd,smul(F(1,24),mul(vX,mul(pw(vX1,19),add(sub(smul(3,pw(vX,2)),smul(6,vX)),const(1)))))), mul(mul(ve,vh),smul(F(-1,24),mul(vX,mul(vXm,mul(pw(vX1,19),add(sub(pw(vX,2),smul(10,vX)),const(1)))))))), mul(vs,smul(F(1,24),mul(vX,mul(pw(vX1,20),q41)))))}
Lred={
2: add(add(smul(F(1,2),vd),mul(mul(ve,vh),smul(F(-1,2),vXm))),mul(vs,smul(F(1,2),vX1))),
3: add(add(mul(vd,smul(F(1,24),sub(smul(7,vX),const(4)))),mul(mul(ve,vh),smul(F(-1,6),q41))),mul(vs,smul(F(1,6),mul(vXm,vX1)))),
4: add(add(mul(vd,smul(F(1,24),add(sub(smul(3,pw(vX,2)),smul(6,vX)),const(1)))),mul(mul(ve,vh),smul(F(-1,24),mul(vXm,add(sub(pw(vX,2),smul(10,vX)),const(1)))))),mul(vs,smul(F(1,24),mul(vX1,q41))))}
def facQ(j): return mul(vX,pw(vX1,5*j-1))
adj={(0,0):smul(F(-1,36),mul(vX,mul(vX1,add(sub(pw(vX,2),vX),const(1))))),
(0,1):smul(F(1,8),mul(vX,mul(vXm,vX1))),(0,2):smul(F(-1,6),mul(vX,vX1)),
(1,0):smul(F(1,576),mul(vX,mul(vX1,add(sub(smul(5,pw(vX,2)),smul(4,vX)),const(5))))),
(1,1):smul(F(-1,24),mul(vX,mul(vXm,vX1))),(1,2):smul(F(1,16),mul(vX,vX1)),
(2,0):smul(F(1,576),mul(vX,add(sub(add(smul(5,pw(vX,3)),smul(9,pw(vX,2))),smul(9,vX)),const(11)))),
(2,1):smul(F(-1,24),mul(vX,mul(vXm,add(vX,const(2))))),(2,2):smul(F(1,48),mul(vX,add(smul(3,vX),const(5))))}
detQ=smul(F(1,576),mul(pw(vX,2),mul(vXm,vX1)))
varQ={0:vd,1:mul(ve,vh),2:vs}
def adjRow(i): return add(add(mul(adj[(i,0)],Lred[2]),mul(adj[(i,1)],Lred[3])),mul(adj[(i,2)],Lred[4]))
c1=all(sub(Lflat[j],mul(facQ(j),Lred[j]))==[] for j in (2,3,4))
c2=all(sub(mul(detQ,varQ[i]),adjRow(i))==[] for i in (0,1,2))
c3=all(t[1].denominator%7!=0 for i in range(3) for k in range(3) for t in adj[(i,k)])
print(c1,c2,c3)
