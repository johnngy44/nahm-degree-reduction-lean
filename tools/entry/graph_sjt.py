# residue graph over F7 with moves S, J, T (no I): which vertices reach a regular vertex?
import itertools, re
p=7
def inv(x): return pow(x,5,p)
def det(v): a,b,d=v; return (a*d-b*b)%p
def S(v): a,b,d=v; return (d,b,a)
def J(v): a,b,d=v; return ((1-a)%p,(-b)%p,(1-d)%p)
def I(v):
    a,b,d=v; D=inv(det(v)); return (d*D%p,(-b)*D%p,a*D%p)
def T(v):
    a,b,d=v; ia=inv(a); return ((1-ia)%p,(-b*ia)%p,(det(v)*ia)%p)
def c3(v): a,b,d=v; return d*(d-1)%p
def c2(v): a,b,d=v; return b*(b+2*d-1)%p
def c1(v): a,b,d=v; return b*(2*a-1+b)%p
def c0(v): a,b,d=v; return a*(a-1)%p
def disc(v):
    C3,C2,C1,C0=c3(v),c2(v),c1(v),c0(v)
    return (C2*C2*C1*C1+18*C3*C2*C1*C0-4*C3*C1**3-4*C2**3*C0-27*C3*C3*C0*C0)%p
def regular(v):
    a,b,d=v; D=det(v)
    return (b*(a-1)*(d-1)*(D-a)*(D-d)*(D-a-d+1)*disc(v))%p!=0
allV=list(itertools.product(range(7),repeat=3))
reg=[v for v in allV if regular(v)]
print(len(reg))
def closure(moves):
    seen=set(reg); order=list(reg); step={}
    changed=True
    while changed:
        changed=False
        for v in allV:
            if v in seen: continue
            for name,f,ok in moves:
                if ok(v) and f(v) in seen:
                    seen.add(v); order.append(v); step[v]=name; changed=True; break
    return seen,order,step
full=[('S',S,lambda v:True),('J',J,lambda v:True),('I',I,lambda v:det(v)!=0),('T',T,lambda v:v[0]!=0)]
sjt=[('S',S,lambda v:True),('J',J,lambda v:True),('T',T,lambda v:v[0]!=0)]
s1,_,_=closure(full); s2,order,step=closure(sjt)
print(len(s1),len(s2), s1==s2)
from collections import Counter
print(Counter(step.values()))
