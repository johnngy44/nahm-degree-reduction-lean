import pickle
exec(open('final.py').read().split("res = collections.Counter()")[0])
tab = pickle.load(open('utable.pkl','rb'))
for (H, Bb, Cb) in [(2,0,0), (1,3,5), (5,6,6)]:
    kH = {key: atH(KS[key], H) for key in ORD}; sH = atH(sQ, H)
    kc = {key: subst(subst(v, 5, Bb + pB), 6, Cb + pC) for key, v in kH.items()}
    k11 = kc[(1,1)]
    d = dict(zip([tuple(int(x) for x in m) for m in k11.monoms()], k11.coeffs()))
    k0 = d.get(Z, fmpq(0)); k1 = d.get(mon(7), fmpq(0))
    ub, u1 = tab[(H,Bb,Cb)]
    g3 = (fmpq(1105, 1152) * one + u * kc[(3, 1)] + trunc(u ** 2 * kc[(3, 2)]) + trunc(u ** 3 * kc[(3, 3)])
          + trunc(trunc(u ** 4 * kc[(3, 4)]) * trunc(sH * sH)))
    c3 = subst(trunc(g3), 4, ub + u1 * eta + u2) - fmpq(385, 864)
    print((H,Bb,Cb), 'k0', k0, 'k1', k1, 'U', (ub,u1))
    print('   g - 385/864:', c3)
