"""Mirror of `Cen14N.nChk` on the twelve non-Eisenstein rational centres of `Cen14N.nonEnts`.

Run: python3 nchk.py   (needs j5.py from this folder)
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from j5 import M, Q, QI, jc, je, Z, ONE, jadd, jsub, jneg, jmul, jsc, jpow
def jinvL(x):
    # Lean: ci := const (x.c⁻¹); t := ci*x - 1; ci*(1 - t + t*t)
    c = x[0] % M
    try:
        ci = pow(c, -1, M)
    except ValueError:
        return None
    cij = jc(ci)
    t = jsub(jmul(cij, x), ONE)
    return jmul(cij, jadd(jsub(ONE, t), jmul(t, t)))
def invOK(x):
    r = jinvL(x)
    return r is not None and jmul(x, r) == ONE
def dv(k, z): return (z % M) % (7 ** k) == 0
def jdv(k, x):
    c, ls, qs = x[0], x[1:6], x[6:]
    return dv(k, c) and all(dv(max(k - 1, 0), l) for l in ls) and all(dv(max(k - 2, 0), q) for q in qs)
def qcub(a, b, d, h):
    two = jc(2); one = ONE
    t1 = jmul(jmul(d, jsub(d, one)), jpow(h, 3))
    t2 = jmul(jmul(jpow(b, 2), jsub(jadd(b, jmul(two, d)), one)), jpow(h, 2))
    t3 = jmul(jmul(jpow(b, 3), jadd(jsub(jmul(two, a), one), b)), h)
    t4 = jmul(jpow(b, 3), jmul(a, jsub(a, one)))
    return jsub(jadd(jsub(t1, t2), t3), t4)
def dqcub(a, b, d, h):
    two = jc(2); three = jc(3); one = ONE
    t1 = jmul(jmul(three, jmul(d, jsub(d, one))), jpow(h, 2))
    t2 = jmul(jmul(two, jmul(jpow(b, 2), jsub(jadd(b, jmul(two, d)), one))), h)
    t3 = jmul(jpow(b, 3), jadd(jsub(jmul(two, a), one), b))
    return jadd(jsub(t1, t2), t3)
def nchk(a, b, d, H):
    pa = jadd(jc(a), je(0)); pb = jadd(jc(b), je(1)); pd = jadd(jc(d), je(2))
    cH = (H % 7) != 0
    if not cH: return ('cH fails',)
    Hi = pow(H, -1, M)
    X0 = jsub(jc(H), pa)
    Y0 = jsub(jmul(jmul(pb, pb), jc(Hi)), pd)
    iX = invOK(jadd(ONE, X0)); iY = invOK(jadd(ONE, Y0))
    if not (iX and iY): return ('inv fails', iX, iY)
    x0 = jmul(X0, jinvL(jadd(ONE, X0))); y0 = jmul(Y0, jinvL(jadd(ONE, Y0)))
    xix = jsub(jpow(x0, 6), ONE); xiy = jsub(jpow(y0, 6), ONE)
    xi1x = jsub(jpow(jsub(ONE, x0), 6), ONE); xi1y = jsub(jpow(jsub(ONE, y0), 6), ONE)
    js = [jdv(1, v) for v in (xix, xiy, xi1x, xi1y)]
    ej = jsub(jmul(pb, jsub(jadd(jmul(pa, xix), jmul(pb, xiy)), xi1x)),
              jmul(jc(H), jsub(jadd(jmul(pb, xix), jmul(pd, xiy)), xi1y)))
    ne = jdv(2, ej)
    qC = qcub(pa, pb, pd, jc(H)); dqC = dqcub(pa, pb, pd, jc(H))
    cc = jdv(1, qC) and invOK(dqC)
    return (all(js), ne, cc, ej[0] % 49, [l % 7 for l in ej[1:6]])
cases = [(0,2,5,5), (0,2,6,3), (0,4,2,3), (0,4,4,5), (2,4,0,3), (2,6,4,1), (4,4,0,6), (4,6,2,1),
         (5,2,0,5), (5,4,6,5), (6,2,0,6), (6,4,5,6)]
allok = True
for a, b, d, m0 in cases:
    H = (7 - m0) % 7
    r = nchk(a, b, d, H)
    ok = len(r) == 5 and r[0] and r[1] and r[2]
    allok = allok and ok
    print((a, b, d), 'm0', m0, 'H', H, r, 'OK' if ok else 'FAIL')
print('ALL OK' if allok else 'SOME FAIL')
