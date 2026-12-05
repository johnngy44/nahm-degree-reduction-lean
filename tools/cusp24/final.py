"""Final pipeline prototype (as planned for Lean): kbeta.pkl (K~_{j,m} in (h, a, be, d, B, C)) -> scaled (h, al, z, t, B, C),
t-degree <= 1 -> per class truncated values -> Gamma_1, Gamma_3."""
import pickle, time, collections
from fractions import Fraction
from flint import fmpq_mpoly_ctx, fmpq, Ordering
KB = pickle.load(open('kbeta.pkl', 'rb'))
t0 = time.time()
names = ['h', 'al', 'z', 'S', 'u', 'B', 'C', 'eta', 't', 'pa', 'pz', 'pB', 'pC', 'u2']
ctx = fmpq_mpoly_ctx.get(names, Ordering.lex)
h, al, z, S, u, B, C, eta, t, pa, pz, pB, pC, u2 = ctx.gens()
one = ctx.from_dict({(0,) * 14: fmpq(1)})
ORD = {(1, 1): 1, (1, 2): 0, (1, 3): 0, (3, 1): 1, (3, 2): 2, (3, 3): 3, (3, 4): 2}
def scaled(j, m):
    o = ORD[(j, m)]; out = {}; hi_t = 0
    for (eh, ea, eb, ed, eB, eC), (p, q) in KB[(j, m)].items():
        k = ea + eb + ed - o
        assert k >= 0
        if k > 1:
            hi_t += 1; continue
        out[(eh, ea, eb, 0, 0, eB, eC, 0, k, 0, 0, 0, 0, 0)] = fmpq(p, q)
    return ctx.from_dict(out), hi_t
KS = {}
for key in ORD:
    KS[key], dropped = scaled(*key)
    print('kS1', key, 'terms', len(KS[key]), 'dropped (t^2)', dropped)
WT = [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2]
def trunc(p, M=2):
    return ctx.from_dict({m: c for m, c in zip(p.monoms(), p.coeffs()) if sum(int(e) * w for e, w in zip(m, WT)) <= M})
def subst(p, i, s, M=2):
    groups = {}
    for m, c in zip(p.monoms(), p.coeffs()):
        mm = list(m); n = int(mm[i]); mm[i] = 0
        groups.setdefault(n, {})[tuple(mm)] = c
    r = 0 * one
    for n in range(max(groups) if groups else 0, -1, -1):
        r = trunc(r * s, M)
        if n in groups:
            r = r + ctx.from_dict(groups[n])
    return trunc(r, M)
bq = one + t * z
sQ = (t - 1) * h ** 3 - bq ** 2 * (z + 2) * h ** 2 + bq ** 3 * (2 * al + z) * h - bq ** 3 * al * (t * al - 1)
def v7(c):
    c = Fraction(int(c.p), int(c.q))
    if c == 0: return 99
    n = 0; a_, d_ = c.numerator, c.denominator
    while a_ % 7 == 0: a_ //= 7; n += 1
    while d_ % 7 == 0: d_ //= 7; n -= 1
    return n
def atH(p, H):
    return subst(subst(subst(p, 0, H + eta), 1, H * H + pa), 2, H + pz)
Z = (0,) * 14
def mon(i): return tuple(1 if k == i else 0 for k in range(14))
res = collections.Counter(); table = {}
for H in range(1, 6):
    kH = {key: atH(KS[key], H) for key in ORD}
    sH = atH(sQ, H)
    print('H', H, 'sizes', {key: len(v) for key, v in kH.items()}, 'S:', sH, f'{time.time()-t0:.1f}s', flush=True)
    for Bb in range(7):
        for Cb in range(7):
            kc = {key: subst(subst(v, 5, Bb + pB), 6, Cb + pC) for key, v in kH.items()}
            g1 = fmpq(5, 24) * one + u * kc[(1, 1)]
            g3 = (fmpq(1105, 1152) * one + u * kc[(3, 1)] + trunc(u ** 2 * kc[(3, 2)]) + trunc(u ** 3 * kc[(3, 3)])
                  + trunc(trunc(u ** 4 * kc[(3, 4)]) * trunc(sH * sH)))
            g3 = trunc(g3)
            found = []
            for ub in range(7):
                for u1 in range(7):
                    c1 = subst(g1, 4, ub + u1 * eta + u2)
                    d = dict(zip([tuple(int(x) for x in m) for m in c1.monoms()], c1.coeffs()))
                    if v7(d.get(Z, fmpq(0))) >= 1 and v7(d.get(mon(7), fmpq(0))) >= 1 and v7(d.get(mon(13), fmpq(0))) == 0:
                        found.append((ub, u1))
            assert len(found) == 1, (H, Bb, Cb, found)
            ub, u1 = found[0]
            c3 = subst(g3, 4, ub + u1 * eta + u2)
            d = dict(zip([tuple(int(x) for x in m) for m in c3.monoms()], c3.coeffs()))
            ok = (v7(d[Z] - fmpq(385, 864)) >= 2 and all(v7(c) >= 1 for m, c in d.items() if m != Z)
                  and all(v7(c) >= 0 for c in d.values()) and set(d) <= {Z, mon(7), tuple(2 if k == 7 else 0 for k in range(14))} | {mon(i) for i in range(8, 14)})
            res[ok] += 1; table[(H, Bb, Cb)] = (ub, u1)
print('classes', dict(res), f'{time.time()-t0:.1f}s')
print('ubar by H:', {H: sorted(set(v[0] for k, v in table.items() if k[0] == H)) for H in range(1, 6)})
print('ups1 table H=2:', [[table[(2, Bb, Cb)][1] for Cb in range(7)] for Bb in range(7)])
pickle.dump(table, open('utable.pkl', 'wb'))
