"""Literal Python port of NahmDR/FPoly.lean, Residue7.redQ and FamilyTInt.famTPs: predicts which
residue classes famT_table accepts (reads the literals from NahmDR/FamilyTQ.lean). About a minute.
"""
import sys, re, itertools
from fractions import Fraction
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'NahmDR', 'FamilyTQ.lean')).read()
def parse(J):
    m = re.search(r'def Q%dlit : QPoly := ofString 6\n  "(.*?)"\n' % J, src, re.S)
    s = re.sub(r'\\\n\s*', '', m.group(1))
    out = []
    for t in s.split(';'):
        ws = [w for w in t.split(' ') if w]
        assert len(ws) == 8
        out.append(([int(w) for w in ws[:6]], Fraction(int(ws[6]), int(ws[7]))))
    return out
Q = {J: parse(J) for J in (2, 3, 4)}
M7 = 7
def fadd(p, q):
    if not p: return list(q)
    if not q: return list(p)
    return [(p[0] + q[0]) % 7] + fadd(p[1:], q[1:])
def fsmul(c, p): return [(c * a) % 7 for a in p]
def fsub(p, q): return fadd(p, fsmul(6, q))
def fmul(p, q):
    if not p: return []
    return fadd(fsmul(p[0], q), [0] + fmul(p[1:], q))
def fpow(p, k):
    r = [1]
    for _ in range(k): r = fmul(r, p)
    return r
def fzero(l): return all(a % 7 == 0 for a in l)
def feq(p, q): return fzero(fsub(p, q))
def ftrim(p):
    r = list(reversed(p))
    while r and r[0] == 0: r = r[1:]
    return list(reversed(r))
def flead(p): t = ftrim(p); return t[-1] if t else 0
def finv(a): return pow(a, 5, 7)
def fshift(k, p): return [0] * k + p
def fdivAux(q, n, acc, p):
    while True:
        if n == 0: return acc, p
        n -= 1
        p2 = ftrim(p); q2 = ftrim(q)
        if len(q2) == 0 or len(p2) < len(q2): return acc, p2
        k = len(p2) - len(q2); c = flead(p2) * finv(flead(q2)) % 7
        acc = fadd(acc, fshift(k, [c])); p = fsub(p2, fshift(k, fsmul(c, q2)))
def fdivmod(p, q): return fdivAux(q, len(p) + 1, [], p)
def fxgcd(a, b):
    n = len(a) + len(b) + 2; r0, s0, t0, r1, s1, t1 = a, [1], [], b, [], [1]
    while True:
        if n == 0: return r0, s0, t0
        n -= 1
        if fzero(r1): return r0, s0, t0
        qq, rr = fdivmod(r0, r1)
        r0, s0, t0, r1, s1, t1 = r1, s1, t1, rr, fsub(s0, fmul(qq, s1)), fsub(t0, fmul(qq, t1))
def fstripX(n, p):
    if n == 0: return 0, ftrim(p)
    t = ftrim(p)
    if t:
        if t[0] == 0:
            a, g = fstripX(n - 1, t[1:]); return a + 1, g
        return 0, t
    return 0, []
def fevalm1(l):
    return 0 if not l else (l[0] - fevalm1(l[1:])) % 7
def fstripX1(n, p):
    if n == 0: return 0, ftrim(p)
    t = ftrim(p)
    if t != [] and fevalm1(t) == 0:
        b, g = fstripX1(n - 1, fdivmod(t, [1, 1])[0]); return b + 1, g
    return 0, t
def mkCert(P1, P2, P3):
    r1 = fxgcd(P1, P2); r2 = fxgcd(r1[0], P3)
    As = [fmul(r2[1], r1[1]), fmul(r2[1], r1[2]), r2[2]]
    sa = fstripX(len(r2[0]) + 1, r2[0]); sb = fstripX1(len(sa[1]) + 1, sa[1])
    return As, r2[0], sa[0], sb[0], sb[1]
def combo(As, Ps):
    if As and Ps: return fadd(fmul(As[0], Ps[0]), combo(As[1:], Ps[1:]))
    return []
def certOK(Ps, As, g, gp, a, b, n):
    return feq(combo(As, Ps), g) and feq(fmul(fpow([0, 1], a), fmul(fpow([1, 1], b), gp)), g) and (not fzero(gp)) and len(gp) <= n + 1
def checkPs(Ps, n):
    c = mkCert(Ps[0], Ps[1], Ps[2])
    return certOK(Ps, c[0], c[1], c[4], c[2], c[3], n)
def red(q): return (q.numerator % 7) * pow(q.denominator % 7, 5, 7) % 7
def ptFP(p3, p4, p5, i):
    return [0, 1] if i == 2 else [p3] if i == 3 else [p4] if i == 4 else [p5] if i == 5 else []
def monFP(v, i, m):
    r = [1]
    for k, e in enumerate(m): pass
    if not m: return [1]
    return fmul(fpow(v(i), m[0]), monFP(v, i + 1, m[1:]))
def redQ(p3, p4, p5, Q):
    out = []
    for (m, c) in reversed(Q):   # foldr order irrelevant for the value, kept literal
        out = fadd(fsmul(red(c), monFP(lambda i: ptFP(p3, p4, p5, i), 0, m)), out)
    return out
sys.setrecursionlimit(10000)
bad = []
for a, b, c in itertools.product(range(7), repeat=3):
    Ps = [redQ(a, b, c, Q[J]) for J in (2, 3, 4)]
    if not checkPs(Ps, 4): bad.append((a, b, c))
print('rejected', len(bad), bad)
