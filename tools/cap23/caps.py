# Section 23.9 local lengths at the critical points: python mirror of NahmDR/Cap23Defs.lean.
# Run from this directory: python3 -I caps.py     (reads ../../NahmDR/Cen23Defs.lean for the list M23)
import re, os
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__))
src=open(os.path.join(HERE,'..','..','NahmDR','Cen23Defs.lean')).read()
txt=src[src.index('def M23'):src.index('def inM')]
M=[tuple(map(int,t)) for t in re.findall(r'\((\d), (\d), (\d)\)',txt)]
p=7
def inv(x): return pow(x%p,p-2,p) if x%p else 0   # ZMod 7 inverse of 0 is 0
def k3(d): return d*(d-1)%p
def k2(b,d): return (-(b*b*(b+2*d-1)))%p
def k1(a,b): return (b**3*(2*a-1+b))%p
def k0(a,b): return (-(b**3*(a*(a-1))))%p
def qcub(a,b,d,h): return (k3(d)*h**3+k2(b,d)*h*h+k1(a,b)*h+k0(a,b))%p
def dqcub(a,b,d,h): return (3*k3(d)*h*h+2*k2(b,d)*h+k1(a,b))%p
def multZ(a,b,d,r):
    if qcub(a,b,d,r)!=0: return 0
    if dqcub(a,b,d,r)!=0: return 1
    if (3*k3(d)*r+k2(b,d))%p!=0: return 2
    return 3
def rootsZ(a,b,d): return [i for i in range(7) for _ in range(multZ(a,b,d,i))]
def qr(a,b,d,i):
    L=rootsZ(a,b,d); dflt=L[0] if L else 0
    return L[i] if i<len(L) else dflt
def splitZ(a,b,d):
    r1,r2,r3=qr(a,b,d,0),qr(a,b,d,1),qr(a,b,d,2)
    if k3(d)!=0:
        c=k3(d)
        return k2(b,d)==(-c*(r1+r2+r3))%p and k1(a,b)==(c*(r1*r2+r1*r3+r2*r3))%p and k0(a,b)==(-c*r1*r2*r3)%p
    if k2(b,d)!=0:
        c=k2(b,d); return k1(a,b)==(-c*(r1+r2))%p and k0(a,b)==(c*r1*r2)%p
    if k1(a,b)!=0:
        return k0(a,b)==(-k1(a,b)*r1)%p
    return k0(a,b)!=0
def exclZ(a,b,d,h): return h==0 or h==a%p or h==(a-1)%p or (b*b-d*h)%p==0 or (b*b+(1-d)*h)%p==0
def critL(a,b,d): return [r for r in rootsZ(a,b,d) if not exclZ(a,b,d,r)]
def critZ(a,b,d):
    L=critL(a,b,d); return L[0] if L else 0
def rootsOK(a,b,d): return all(exclZ(a,b,d,qr(a,b,d,i)) or qr(a,b,d,i)==critZ(a,b,d) for i in range(3))
def dsc(F,b,i):
    r=1
    for k in range(i): r*=(F-k*b)
    return r
def cprod(F,F2,b,kap,n): return sum(comb(n,i)*dsc(F,b,i)*kap**i*dsc(F2,b,n-i) for i in range(n+1))
def Pg(n,a,b,d,X,Y): return (-Y*cprod(1,-a,b,-X,n)-cprod(d,b*b-a*d,b,-X,n))%p
def critX(a,b,d): return (critZ(a,b,d)-a)%p
def critY(a,b,d): return (b*b*inv(critZ(a,b,d))-d)%p
def capZ(a,b,d):
    for n in range(1,7):
        if Pg(n,a,b,d,critX(a,b,d),critY(a,b,d))!=0: return n
    return 7
def capChk(a,b,d):
    ok=splitZ(a,b,d) and rootsOK(a,b,d)
    if critL(a,b,d):
        ok=ok and critZ(a,b,d)!=0 and capZ(a,b,d)<=5 and Pg(capZ(a,b,d),a,b,d,critX(a,b,d),critY(a,b,d))!=0
    return ok
six=[(2,2,6),(2,5,6),(4,1,4),(4,6,4),(6,2,2),(6,5,2)]
bad=[t for t in M if t[1]!=0 and not capChk(*t)]
print('capAll bad:',bad)
bad6=[t for t in M if t[1]!=0 and ((bool(critL(*t)) and capZ(*t)==5)!=(t in six))]
print('sixChk bad:',bad6)
from collections import Counter
print(Counter(capZ(*t) for t in M if t[1]!=0 and critL(*t)))
