"""chartN j (j = 1, 3): normal form of h^{3j} Psi_j(U/D, V/D) in (h, hi, b, X, Y0, Q, D, U, V), as in Wt22Defs.lean.
Writes chartn.pkl {j: {exps (b,h,hi,X,Y0,Q,D,U,V): (num, den)}} (my own data)."""
import sys, time, pickle
sys.path.insert(0, '/home/claude/nahm_degree_reduction_lean/tools')
from flint import fmpq_mpoly_ctx, fmpq, Ordering
import reference_psi_flint as RP
t0 = time.time()
Psi = RP.psi(3)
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
out = {}
for j in (1, 3):
    # compose in pieces: group Psi_j by (B, C, Y) exponents to control the size
    P = Psi[j - 1]          # variables a, b, d, B, C, X, Y
    a_ = h - X; d_ = b * b * hi - Y0; Y_ = Y0 + D * hi
    res = P.compose(a_, b, d_, U * Di, V * Di, X, Y_, ctx=ctx)
    res = red(res * h ** (3 * j))
    assert all(m[7] == 0 for m in res.monoms()), 'Di remains'
    n0, n1 = normal(res)
    assert all(m[2] == 0 for e in (n0, n1) for m in e.monoms()), 'hi remains'
    tot = n0 + Y0 * n1
    out[j] = {tuple(int(x) for x in (m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[8], m[9])): (int(c.p), int(c.q))
              for m, c in zip(tot.monoms(), tot.coeffs())}
    print('j', j, 'terms', len(n0), len(n1), 'total', len(tot), f'{time.time()-t0:.0f}s', flush=True)
pickle.dump(out, open('chartn.pkl', 'wb'))
