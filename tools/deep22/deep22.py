# Lemma 22.2 (deep nonsoft places): the checks of NahmDR/Deep22Defs.lean, in sympy.
#
#   python3 deep22.py
#
# Prints the Boolean checks tabChk, chkT, chkW, chkI, chkL, chkZ, chkR3, chkR4 (all must be True).
import sys
from fractions import Fraction as Fr
import sympy as sp

cTab = {
 1: [(Fr(1, 2), 2, 0, 0), (3, 1, 1, 0), (Fr(15, 2), 0, 2, 0), (3, 0, 0, 1)],
 2: [(1, 3, 1, 0), (18, 2, 2, 0), (135, 1, 3, 0), (405, 0, 4, 0), (6, 2, 0, 1), (96, 1, 1, 1),
     (450, 0, 2, 1), (48, 0, 0, 2)],
 3: [(Fr(9, 2), 4, 2, 0), (144, 3, 3, 0), (2025, 2, 4, 0), (14580, 1, 5, 0), (Fr(89505, 2), 0, 6, 0),
     (1, 4, 0, 1), (84, 3, 1, 1), (1962, 2, 2, 1), (19980, 1, 3, 1), (79785, 0, 4, 1), (192, 2, 0, 2),
     (4752, 1, 1, 2), (32040, 0, 2, 2), (1584, 0, 0, 3)],
 4: [(27, 5, 3, 0), (1296, 4, 4, 0), (28350, 3, 5, 0), (349920, 2, 6, 0), (2416635, 1, 7, 0),
     (7413930, 0, 8, 0), (12, 5, 1, 1), (1062, 4, 2, 1), (34344, 3, 3, 1), (565380, 2, 4, 1),
     (4903740, 1, 5, 1), (18159390, 0, 6, 1), (84, 4, 0, 2), (7152, 3, 1, 2), (205416, 2, 2, 2),
     (2622240, 1, 3, 2), (13026420, 0, 4, 2), (9504, 2, 0, 3), (313344, 1, 1, 3), (2738880, 0, 2, 3),
     (78336, 0, 0, 4)]}
x0, x1, x2 = sp.symbols('x0 x1 x2')
VS = (x0, x1, x2)

def C(j, L, T, W):
    return sp.expand(sum(sp.Rational(Fr(c).numerator, Fr(c).denominator) * L**i * T**m * W**k
                         for c, i, m, k in cTab[j]))

def terms(e):
    e = sp.expand(e)
    return [] if e == 0 else sp.Poly(e, *VS).terms()

def v7(q):
    q = sp.Rational(q); n, d, v = q.p, q.q, 0
    if n == 0: return 99
    while n % 7 == 0: n //= 7; v += 1
    while d % 7 == 0: d //= 7; v -= 1
    return v

def intOK(e): return all(sp.Rational(c).q % 7 != 0 for m, c in terms(e))
def sdeg(L, m): return sum(m[i] for i in L)
def clsOK(L, cls, e):
    return all(any(sp.Rational(c).p % 7**v == 0 and d <= sdeg(L, m) for v, d in cls) for m, c in terms(e))
def smallOK(e): return all(sp.Rational(c).q % 7 != 0 and sp.Rational(c).p % 7 == 0 for m, c in terms(e))
def resAt(r, c, e): return smallOK(e.subs(x1, r) - c)
def groupAt(i, k, e): return sum(c * sp.Mul(*[v**(mm if n != i else 0) for n, (v, mm) in enumerate(zip(VS, m))])
                                 for m, c in terms(e) if m[i] == k)
def maxExp(i, e): return max([m[i] for m, c in terms(e)] + [0])
def withV(i, e): return sum(c * sp.Mul(*[v**mm for v, mm in zip(VS, m)]) for m, c in terms(e) if m[i] != 0)
def noV(i, e): return sp.expand(e - withV(i, e))
def hasV(i, e): return all(m[i] != 0 for m, c in terms(e))
def lowerV(i, e): return sp.expand(e / VS[i])

F0 = C(2, x0, 1, x1)
Gw = 48 + 6*x0 + 96*x1 + 450*x2 + x0*x1 + 18*x1**2 + 135*x1*x2 + 405*x2**2
Pj = {j: C(j, 1, x0, x1) for j in (2, 3, 4)}
PA = {j: lowerV(0, noV(1, Pj[j])) for j in (2, 3)}
PB = {j: lowerV(1, withV(1, Pj[j])) for j in (2, 3)}
Fz = {j: C(j, x0, 1, 1 + x1) for j in (2, 3, 4)}
Frr = {j: C(j, x0, 1, 1 + x1 * x0) for j in (3, 4)}
Gr = lambda j, k: sp.expand(groupAt(0, k, Frr[j]))
c3 = sp.Rational(316323, 2); gam = sp.Rational(45189, 2)
g41 = sp.expand(Gr(4, 1) / 7)
Theta = sp.expand(gam * Gr(4, 4) - Gr(3, 3) * g41)

def polyOf(l): return sum(c * x0**i * x1**k for c, i, k in l)
certT = [polyOf([(1, 0, 0), (3, 0, 1), (6, 0, 2), (2, 0, 3), (2, 1, 0), (5, 1, 1), (6, 1, 2), (1, 2, 0),
                 (6, 2, 1), (1, 2, 2), (3, 3, 0), (2, 3, 1), (2, 4, 0), (6, 4, 1), (6, 5, 0), (5, 6, 0)]),
         polyOf([(1, 0, 0), (1, 0, 1), (4, 1, 0), (2, 1, 1), (4, 2, 0), (5, 3, 0)]),
         polyOf([(5, 0, 0), (5, 0, 1), (2, 1, 0), (2, 2, 0)])]
certZ = [polyOf([(2, 0, 1), (1, 0, 2), (2, 0, 3), (6, 1, 0), (4, 1, 1), (2, 1, 2), (1, 2, 0), (3, 2, 1),
                 (3, 2, 2), (4, 3, 0), (5, 3, 1), (2, 4, 0), (4, 4, 1), (1, 5, 0), (1, 6, 0)]),
         polyOf([(1, 0, 0), (6, 0, 1), (1, 0, 2), (6, 0, 3), (1, 1, 0), (3, 1, 1), (6, 1, 2), (3, 2, 0),
                 (1, 2, 2), (4, 3, 0)]),
         polyOf([(2, 0, 0), (1, 0, 1), (5, 0, 2), (3, 1, 0), (6, 2, 0)])]

def stepOK(gs, r):
    return all(intOK(g) for g in gs) and smallOK(sum(g * Pj[j] for g, j in zip(gs, (2, 3, 4))) - r)

tabChk = all(i + m + 2 * k == 2 * j for j in cTab for c, i, m, k in cTab[j])
chkT = intOK(F0 - 405) and clsOK([0, 1], [(0, 1)], F0 - 405)
chkW = intOK(Gw - 48) and clsOK([0, 1, 2], [(0, 1)], Gw - 48)
chkI = stepOK(certT, x0) and stepOK(certZ, x1)
chkL = (hasV(0, noV(1, Pj[2])) and hasV(1, withV(1, Pj[2])) and hasV(0, noV(1, Pj[3]))
        and hasV(1, withV(1, Pj[3])) and intOK(PA[2] - 1) and clsOK([0, 1], [(0, 1)], PA[2] - 1)
        and intOK(PB[2]) and intOK(PA[3]) and clsOK([0, 1], [(0, 1)], PA[3]) and intOK(PB[3] - 1)
        and clsOK([0, 1], [(0, 1)], PB[3] - 1))
r0 = Fz[2] - 48 * x1**2; r1 = Fz[3] - c3; r2 = Fz[2] - (24 * x0**2 + 96 * x0 * x1 + 48 * x1**2)
chkZ = (intOK(r0) and clsOK([0], [(1, 0), (0, 1)], r0) and intOK(r1) and clsOK([0, 1], [(1, 1), (0, 3)], r1)
        and intOK(r2) and clsOK([0, 1], [(1, 0), (0, 3)], r2))
chkR3 = (maxExp(0, Frr[3]) < 6 and sp.expand(Gr(3, 0) - c3) == 0 and intOK(Gr(3, 1))
         and clsOK([], [(1, 0)], Gr(3, 1)) and intOK(Gr(3, 2)) and clsOK([], [(1, 0)], Gr(3, 2))
         and intOK(Gr(3, 3)) and intOK(Gr(3, 4)) and intOK(Gr(3, 5)) and resAt(1, 6, Gr(3, 3))
         and resAt(4, 1, Gr(3, 3)))
chkR4 = (maxExp(0, Frr[4]) < 7 and intOK(Gr(4, 0)) and clsOK([], [(2, 0)], Gr(4, 0)) and intOK(g41)
         and sp.expand(Gr(4, 1) - 7 * g41) == 0 and intOK(Gr(4, 2)) and clsOK([], [(1, 0)], Gr(4, 2))
         and intOK(Gr(4, 3)) and clsOK([], [(1, 0)], Gr(4, 3)) and intOK(Gr(4, 4)) and intOK(Gr(4, 5))
         and intOK(Gr(4, 6)) and intOK(Theta) and resAt(1, 2, Theta) and resAt(4, 1, Theta))
for name in ('tabChk', 'chkT', 'chkW', 'chkI', 'chkL', 'chkZ', 'chkR3', 'chkR4'):
    print(name, globals()[name])
