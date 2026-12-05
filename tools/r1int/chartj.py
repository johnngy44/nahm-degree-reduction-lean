"""chartN 2 and its K-representation: h^6 Psi_2 = sum_m D^m q^{max(4-2m,0)} K~_{2,m} + (terms of D-degree >= 5).
Orders of K~_{2,m} in (a, be, d); integrality; K~_{2,0}."""
import sys, time
sys.path.insert(0, '/home/claude/nahm_degree_reduction_lean/tools')
from flint import fmpq_mpoly_ctx, fmpq, Ordering
import reference_psi_flint as RP
t0 = time.time()
Psi = RP.psi(4)
names = ['b', 'h', 'hi', 'X', 'Y0', 'Q', 'D', 'Di', 'U', 'V']
ctx = fmpq_mpoly_ctx.get(names, Ordering.lex)
b, h, hi, X, Y0, Q, D, Di, U, V = ctx.gens()
one = ctx.from_dict({(0,) * 10: fmpq(1)})
def red(p):
    out = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        m = list(m)
        k = min(m[1], m[2]); m[1] -= k; m[2] -= k
        k = min(m[6], m[7]); m[6] -= k; m[7] -= k
        m = tuple(m); out[m] = out.get(m, 0) + c
    return ctx.from_dict({m: c for m, c in out.items() if c != 0})
cY = (Q + b ** 3 * X * (1 + X)) * hi ** 3
def normal(p):
    groups = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        n = int(m[4]); mm = list(m); mm[4] = 0
        groups.setdefault(n, {})[tuple(mm)] = c
    r0 = 0 * one; r1 = 0 * one
    for n in range(max(groups), -1, -1):
        r0, r1 = red(r1 * cY), r0 - r1
        if n in groups:
            r0 = r0 + ctx.from_dict(groups[n])
    return red(r0), red(r1)
import sys
j = int(sys.argv[1])
P = Psi[j - 1]
a_ = h - X; d_ = b * b * hi - Y0; Y_ = Y0 + D * hi
res = red(P.compose(a_, b, d_, U * Di, V * Di, X, Y_, ctx=ctx) * h ** (3 * j))
assert all(m[7] == 0 for m in res.monoms())
n0, n1 = normal(res)
tot = n0 + Y0 * n1
print('chartN 2 terms', len(tot), f'{time.time()-t0:.0f}s')
CN = {tuple(int(x) for x in (m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[8], m[9])): c for m, c in zip(tot.monoms(), tot.coeffs())}
# K-representation
ctx2 = fmpq_mpoly_ctx.get(['b', 'X', 'Y0', 'Q', 'h', 'hi', 'a', 'be', 'd', 'B', 'C'], Ordering.lex)
b2, X2, Y02, Q2, h2, hi2, a2, be2, d2, B2, C2 = ctx2.gens()
one2 = ctx2.from_dict({(0,) * 11: fmpq(1)})
def red2(p):
    out = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        m = list(m); k = min(m[4], m[5]); m[4] -= k; m[5] -= k
        m = tuple(m); out[m] = out.get(m, 0) + c
    return ctx2.from_dict({m: c for m, c in out.items() if c != 0})
bb = one2 + be2
qq = d2 * (d2 - 1) * h2 ** 3 - bb ** 2 * (bb + 2 * d2 - 1) * h2 ** 2 + bb ** 3 * (2 * a2 - 1 + bb) * h2 - bb ** 3 * a2 * (a2 - 1)
parts = {}; cnt = {}; KS = {}
for m, c in CN.items():
    mD = m[6] + m[7] + m[8]
    cnt[mD] = cnt.get(mD, 0) + 1
    if c.q % 7 == 0: print('non-integral', m, c)
    e = max(2 * j - 2 * mD, 0)
    assert m[5] >= e, (m,)
    parts.setdefault(mD, {})[(m[0], m[3], m[4], m[5] - e, m[1], m[2], 0, 0, 0, m[7], m[8])] = c
print('terms by D-degree', sorted(cnt.items()))
for mD in sorted(parts):
    p = ctx2.from_dict(parts[mD])
    r = red2(p.compose(bb, h2 - a2, bb * bb * hi2 - d2, qq, h2, hi2, a2, be2, d2, B2, C2, ctx=ctx2))
    assert all(mm[5] == 0 for mm in r.monoms()), 'hi remains'
    mino = min(int(mm[6] + mm[7] + mm[8]) for mm in r.monoms())
    integral = all(int(c.q) % 7 for c in r.coeffs())
    KS.setdefault(mD, {mm:(int(c.p),int(c.q)) for mm,c in zip(r.monoms(),r.coeffs())})
    print('m', mD, 'part terms', len(p), 'K terms', len(r), 'min order', mino, 'integral', integral, (r if len(r) < 3 else ''), f'{time.time()-t0:.0f}s', flush=True)

import pickle
pickle.dump(KS, open(f'/home/claude/part47/ktil{j}.pkl','wb'))
