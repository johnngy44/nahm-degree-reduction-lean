"""Row U1.repeated.int: the 22 uncovered residues of the repeated-root stratum (Graph7, Section 9)
and a python mirror of the centre checks of Cap23Defs (splitZ, rootsOK, critZ, critX, critY, capZ,
capChk). Prints, for each residue, the critical root, the centre letters and the cap.
Expected: 22 residues, capChk true for all, cap 4 at the 16 residues of multiplicity two and 5 at
the 6 of multiplicity three."""
import re, sys, itertools
from collections import deque
P = 7
import os
NAHM = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'NahmDR')
g = open(os.path.join(NAHM, 'Graph7.lean'), encoding='utf-8').read()
blk = g[g.index('def coveredList'):g.index('def certOK')]
cov = {tuple(int(x) for x in t) for t in re.findall(r'\((\d+), (\d+), (\d+)\)', blk)}
assert len(cov) == 194, len(cov)
def c3(a,b,d): return d*(d-1) % 7
def c2(a,b,d): return b*(b+2*d-1) % 7
def c1(a,b,d): return b*(2*a-1+b) % 7
def c0(a,b,d): return a*(a-1) % 7
def qE(v,z): return (c3(*v)*z**3 + c2(*v)*z**2 + c1(*v)*z + c0(*v)) % 7
def qD(v,z): return (3*c3(*v)*z**2 + 2*c2(*v)*z + c1(*v)) % 7
def coordF(v,z):
    a,b,d = v
    return z*(b*z+a)*(b*z+a+6)*(d*z+b)*((d+6)*z+b) % 7
def qZero(v): return c3(*v)==0 and c2(*v)==0 and c1(*v)==0 and c0(*v)==0
def repAdm(v): return any(coordF(v,z)!=0 and qE(v,z)==0 and qD(v,z)==0 for z in range(7))
rep22 = [v for v in itertools.product(range(7), repeat=3) if v not in cov and v[1]!=0 and not qZero(v) and repAdm(v)]
if __name__ == '__main__':
    print(len(rep22), rep22)
# Cap23Defs mirror (h-coordinate cubic qcub a b d h); find its def
from math import comb
def inv(x): return pow(x % 7, 5, 7)
def k3(a,b,d): return d*(d-1) % 7
def k2(a,b,d): return (-(b*b*(b+2*d-1))) % 7
def k1(a,b,d): return (b**3*(2*a-1+b)) % 7
def k0(a,b,d): return (-(b**3*(a*(a-1)))) % 7
def qc(a,b,d,h): return (k3(a,b,d)*h**3 + k2(a,b,d)*h*h + k1(a,b,d)*h + k0(a,b,d)) % 7
def dqc(a,b,d,h): return (3*k3(a,b,d)*h*h + 2*k2(a,b,d)*h + k1(a,b,d)) % 7
def multZ(a,b,d,r):
    if qc(a,b,d,r) != 0: return 0
    if dqc(a,b,d,r) != 0: return 1
    if (3*k3(a,b,d)*r + k2(a,b,d)) % 7 != 0: return 2
    return 3
def rootsZ(a,b,d): return [i for i in range(7) for _ in range(multZ(a,b,d,i))]
def qr(a,b,d,i):
    R = rootsZ(a,b,d); dflt = R[0] if R else 0
    return R[i] if i < len(R) else dflt
def splitZ(a,b,d):
    K3,K2,K1,K0 = k3(a,b,d),k2(a,b,d),k1(a,b,d),k0(a,b,d)
    r = [qr(a,b,d,i) for i in range(3)]
    if K3: return K2 == (-K3*(r[0]+r[1]+r[2])) % 7 and K1 == (K3*(r[0]*r[1]+r[0]*r[2]+r[1]*r[2])) % 7 and K0 == (-K3*r[0]*r[1]*r[2]) % 7
    if K2: return K1 == (-K2*(r[0]+r[1])) % 7 and K0 == (K2*r[0]*r[1]) % 7
    if K1: return K0 == (-K1*r[0]) % 7
    return K0 != 0
def exclZ(a,b,d,h): return h == 0 or h == a or h == (a-1) % 7 or (b*b) % 7 == (d*h) % 7 or (b*b + (1-d)*h) % 7 == 0
def critL(a,b,d): return [r for r in rootsZ(a,b,d) if not exclZ(a,b,d,r)]
def critZ(a,b,d):
    L = critL(a,b,d); return L[0] if L else 0
def rootsOK(a,b,d): return all(exclZ(a,b,d,qr(a,b,d,i)) or qr(a,b,d,i) == critZ(a,b,d) for i in range(3))
def critX(a,b,d): return (critZ(a,b,d) - a) % 7
def critY(a,b,d): return (b*b*inv(critZ(a,b,d)) - d) % 7
def dsc(F,b,i):
    p = 1
    for k in range(i): p = p*(F - k*b) % 7
    return p
def cprod(F,Fp,b,kap,n): return sum(comb(n,i)*dsc(F,b,i)*pow(kap,i,7)*dsc(Fp,b,n-i) for i in range(n+1)) % 7
def Pg(n,a,b,d,X,Y): return (-Y*cprod(1,-a,b,-X,n) - cprod(d,b*b-a*d,b,-X,n)) % 7
def capZ(a,b,d):
    for n in range(1,7):
        if Pg(n,a,b,d,critX(a,b,d),critY(a,b,d)) != 0: return n
    return 7
def capChk(a,b,d):
    return splitZ(a,b,d) and rootsOK(a,b,d) and (not critL(a,b,d) or (critZ(a,b,d) != 0 and capZ(a,b,d) <= 5 and Pg(capZ(a,b,d),a,b,d,critX(a,b,d),critY(a,b,d)) != 0))
if __name__ == '__main__':
  for v in rep22:
    print(v, 'capChk', capChk(*v), 'crit', critL(v[0],v[1],v[2]), 'critZ', critZ(*v), 'X0', critX(*v), 'Y0', critY(*v), 'cap', capZ(*v))
