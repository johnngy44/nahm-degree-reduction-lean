"""Affine forms of g_{j,i}/7 mod 7 in the six second digits, for all 12005 records.  Output table.pkl:
 list of (k, gam, H, B0, C0, rho0, {j: (i_j, [forms for i < i_j])}), form = (c0, c1..c6) mod 7,
 g_{j,i} = 7 (c0 + c.s) mod 49;  digits s = (al1, be1, ga1, B1, C1, rho1)."""
import sys, time, pickle, numpy as np
sys.path.insert(0, '/home/claude/part39')
import curve
def record(k, gam, H, B0, C0, r0):
    base = [gam * H * H % 7, gam * H % 7, gam, B0, C0, r0]
    Fs = []
    for e in range(7):
        v = list(base)
        if e:
            v[e - 1] += 7
        F, hst, dl = curve.run(v[0], v[1], v[2], v[3], v[4], v[5], k, H)
        Fs.append(F)
    out = {}
    for j in (2, 3, 4):
        f0 = Fs[0][j]
        assert not f0[:2 * j].any()
        g0 = f0[2 * j:]
        nz = np.nonzero(g0 % 7)[0]
        ij = int(nz[0])
        forms = []
        for i in range(ij):
            c0 = int(g0[i]) // 7
            cs = []
            for e in range(1, 7):
                ge = Fs[e][j]
                assert not ge[:2 * j].any()
                d = (int(ge[2 * j + i]) - int(g0[i])) % 49
                assert d % 7 == 0
                cs.append(d // 7)
            forms.append((c0,) + tuple(cs))
        # unit index independent of digits
        for e in range(1, 7):
            assert (Fs[e][j][2 * j + ij] - g0[ij]) % 7 == 0
        out[j] = (ij, forms)
    return out
if __name__ == '__main__':
    t0 = time.time()
    recs = []
    for k, gams in ((1, range(1, 7)), (2, (1,))):
        for gam in gams:
            for H in range(1, 6):
                for B0 in range(7):
                    for C0 in range(7):
                        for r0 in range(7):
                            recs.append((k, gam, H, B0, C0, r0, record(k, gam, H, B0, C0, r0)))
                print(k, gam, H, len(recs), f'{time.time()-t0:.0f}s', flush=True)
    pickle.dump(recs, open('/home/claude/part39/table.pkl', 'wb'))
    print('done', len(recs))
