"""Taylor pieces of h^{3j} Psi_j at the zero-cubic residue A0 = (0 1; 1 0), integral shifts.
Chart: a = al, b = 1 + be, d = ga, X = h - al, Y = ((1 + be)^2 + Dv)/h - ga  (so D = Dv exactly).
T[j][n] = part of total degree n in (al, be, ga, Dv) of h^{3j} Psi_j; all parts with n < 2j vanish.
Writes taylor.pkl: {j: {n: {exps(h,al,be,ga,Dv,B,C): (num, den)}}} for n = 2j, 2j+1."""
import sys, time, pickle
sys.path.insert(0, '/home/claude/nahm_degree_reduction_lean/tools')
import flint
from flint import fmpq_mpoly_ctx, fmpq, Ordering
import reference_psi_flint as RP
t0 = time.time()
Psi = RP.psi(4)
print('psi(4)', [len(p) for p in Psi], f'{time.time()-t0:.1f}s', flush=True)
ctx = fmpq_mpoly_ctx.get(['h', 'al', 'be', 'ga', 'Dv', 'B', 'C', 'Yv'], Ordering.degrevlex)
h, al, be, ga, Dv, B, C, Yv = ctx.gens()
one = ctx.from_dict({(0,) * 8: fmpq(1)})
Yn = (one + be) ** 2 + Dv - ga * h
out = {}
for j in range(1, 5):
    t1 = time.time()
    p = Psi[j - 1].compose(al, one + be, ga, B, C, h - al, Yv, ctx=ctx)
    # group by the exponent of Yv
    byY = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        i = m[7]
        byY.setdefault(i, {})[tuple(m[:7]) + (0,)] = c
    assert max(byY) <= 3 * j, (j, max(byY))
    tot = 0 * one
    Ypow = one
    for i in range(0, 3 * j + 1):
        if i in byY:
            tot += ctx.from_dict(byY[i]) * h ** (3 * j - i) * Ypow
        Ypow = Ypow * Yn
    parts = {}
    low = 0
    for m, c in zip(tot.monoms(), tot.coeffs()):
        n = m[1] + m[2] + m[3] + m[4]
        if n < 2 * j:
            low += 1
        if n in (2 * j, 2 * j + 1):
            parts.setdefault(n, {})[tuple(m[:7])] = (int(c.p), int(c.q))
    assert low == 0, (j, low)
    out[j] = parts
    print('j', j, 'terms', len(tot), {n: len(parts[n]) for n in parts},
          'bad dens', sum(1 for n in parts for v in parts[n].values() if v[1] % 7 == 0), f'{time.time()-t1:.1f}s', flush=True)
pickle.dump(out, open('taylor.pkl', 'wb'))
print('done', f'{time.time()-t0:.1f}s')
