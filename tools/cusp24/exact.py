"""Exact divisibility structure: h^{3j} Psi_j = sum_m D^m psi_{j,m}, psi_{j,m} = q^{2j-2m} Kt_{j,m} (m <= j)."""
import sys, time, pickle
sys.path.insert(0, '/home/claude/nahm_degree_reduction_lean/tools')
from flint import fmpq_mpoly_ctx, fmpq, Ordering
import reference_psi_flint as RP
t0 = time.time()
Psi = RP.psi(4)
ctx = fmpq_mpoly_ctx.get(['h', 'a', 'b', 'd', 'D', 'B', 'C', 'Yv'], Ordering.degrevlex)
h, a, b, d, D, B, C, Yv = ctx.gens()
one = ctx.from_dict({(0,) * 8: fmpq(1)})
Yn = b ** 2 + D - d * h
q = d * (d - 1) * h ** 3 - b ** 2 * (b + 2 * d - 1) * h ** 2 + b ** 3 * (2 * a - 1 + b) * h - b ** 3 * a * (a - 1)
out = {}
for j in (1, 2, 3, 4):
    p = Psi[j - 1].compose(a, b, d, B, C, h - a, Yv, ctx=ctx)
    byY = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        byY.setdefault(m[7], {})[tuple(m[:7]) + (0,)] = c
    tot = 0 * one; Ypow = one
    for i in range(0, 3 * j + 1):
        if i in byY:
            tot += ctx.from_dict(byY[i]) * h ** (3 * j - i) * Ypow
        Ypow = Ypow * Yn
    byD = {}
    for m, c in zip(tot.monoms(), tot.coeffs()):
        mm = list(m); e = mm[4]; mm[4] = 0
        byD.setdefault(e, {})[tuple(mm)] = c
    for m in sorted(byD):
        psi = ctx.from_dict(byD[m])
        if m <= j:
            Kt, r = divmod(psi, q ** (2 * j - 2 * m))
            assert r == 0, (j, m)
        else:
            Kt = psi
        dens = set()
        for c in Kt.coeffs():
            dens.add(int(c.q))
        bad = [x for x in dens if x % 7 == 0]
        out[(j, m)] = {mm: (int(c.p), int(c.q)) for mm, c in zip(Kt.monoms(), Kt.coeffs())}
        fac = Kt.factor() if len(Kt) < 60 else None
        print(j, m, 'psi terms', len(psi), 'Kt terms', len(Kt), 'bad dens', bad,
              ('factor ' + str(fac[0]) + ' ' + str([(str(g), e) for g, e in fac[1]])) if fac else '', f'{time.time()-t0:.0f}s', flush=True)
pickle.dump(out, open('ktilde.pkl', 'wb'))
