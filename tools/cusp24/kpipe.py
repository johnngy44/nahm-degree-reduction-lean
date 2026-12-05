"""K-representation from chartN j: for total D-degree m, divide by Q^{max(2j-2m,0)}, substitute Q -> q, X -> h - a,
Y0 -> b^2 hi - d, b -> 1 + be; compare with ktilde.pkl; sizes; orders."""
import sys, time, pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
CN = pickle.load(open('chartn.pkl', 'rb')); KT = pickle.load(open('ktilde.pkl', 'rb'))
t0 = time.time()
ctx = fmpq_mpoly_ctx.get(['b', 'X', 'Y0', 'Q', 'h', 'hi', 'a', 'be', 'd', 'B', 'C'], Ordering.lex)
b, X, Y0, Q, h, hi, a, be, d, B, C = ctx.gens()
one = ctx.from_dict({(0,) * 11: fmpq(1)})
def red(p):
    out = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        m = list(m); k = min(m[4], m[5]); m[4] -= k; m[5] -= k
        m = tuple(m); out[m] = out.get(m, 0) + c
    return ctx.from_dict({m: c for m, c in out.items() if c != 0})
bb = one + be
qq = d * (d - 1) * h ** 3 - bb ** 2 * (bb + 2 * d - 1) * h ** 2 + bb ** 3 * (2 * a - 1 + bb) * h - bb ** 3 * a * (a - 1)
ctx0 = fmpq_mpoly_ctx.get(['h', 'a', 'b', 'd', 'D', 'B', 'C', 'Yv'], Ordering.degrevlex)
res = {}
for j in (1, 3):
    parts = {}
    hiD = 0
    for m, (p_, q_) in CN[j].items():
        # exps (b,h,hi,X,Y0,Q,D,U,V)
        mD = m[6] + m[7] + m[8]
        if mD > (4 if j == 3 else 3):
            hiD += 1; continue
        e = max(2 * j - 2 * mD, 0)
        assert m[5] >= e, (j, m)
        parts.setdefault(mD, {})[(m[0], m[3], m[4], m[5] - e, m[1], m[2], 0, 0, 0, m[7], m[8])] = fmpq(p_, q_)
    for mD in sorted(parts):
        p = ctx.from_dict(parts[mD])
        r = red(p.compose(bb, h - a, bb * bb * hi - d, qq, h, hi, a, be, d, B, C, ctx=ctx))
        assert all(mm[5] == 0 for mm in r.monoms()), 'hi remains'
        mino = min(int(mm[6] + mm[7] + mm[8]) for mm in r.monoms())
        # compare with ktilde (variables h,a,b,d): substitute b = 1 + be there
        k0 = ctx0.from_dict({k: fmpq(x, y) for k, (x, y) in KT[(j, mD)].items()})
        ref = k0.compose(h, a, bb, d, 0 * one, B, C, 0 * one, ctx=ctx)
        print('j', j, 'm', mD, 'chart part terms', len(p), '-> K terms', len(r), 'min order', mino, 'equals exact K~:', r == ref, f'{time.time()-t0:.0f}s', flush=True)
        res[(j, mD)] = {tuple(int(x) for x in (mm[4], mm[6], mm[7], mm[8], mm[9], mm[10])): (int(c.p), int(c.q)) for mm, c in zip(r.monoms(), r.coeffs())}
    print('j', j, 'high-D terms', hiD)
pickle.dump(res, open('kbeta.pkl', 'wb'))
