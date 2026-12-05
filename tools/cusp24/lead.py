import pickle, sys
from flint import fmpq_mpoly_ctx, fmpq, Ordering
T = pickle.load(open('taylor.pkl','rb'))
ctx = fmpq_mpoly_ctx.get(['h','al','be','ga','Dv','B','C'], Ordering.lex)
h, al, be, ga, Dv, B, C = ctx.gens()
def poly(d):
    return ctx.from_dict({m: fmpq(p, q) for m, (p, q) in d.items()})
Q = -ga*h**3 - (be + 2*ga)*h**2 + (2*al + be)*h + al
def bydeg(p):
    out = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        mm = list(m); e = mm[4]; mm[4] = 0
        out.setdefault(e, {})[tuple(mm)] = c
    return {e: ctx.from_dict(v) for e, v in out.items()}
K = {}
for j in range(1, 5):
    P = poly(T[j][2*j]); parts = bydeg(P)
    for m in sorted(parts):
        p = parts[m]
        if m <= j:
            q, r = divmod(p, Q**(2*j - 2*m))
            assert r == 0, (j, m)
            K[(j, m)] = q
        else:
            K[(j, m)] = p
        f = K[(j, m)].factor()
        print(j, m, 'terms', len(K[(j, m)]), 'factor:', f[0], [(str(g) if len(g) < 12 else f'<{len(g)} terms>', e) for g, e in f[1]])
pickle.dump({k: {m: (int(c.p), int(c.q)) for m, c in zip(v.monoms(), v.coeffs())} for k, v in K.items()}, open('kappa.pkl','wb'))
