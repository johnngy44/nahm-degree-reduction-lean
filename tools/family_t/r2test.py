# Depth-1 nodes of the h=1 classes: exclude residue factors psi using the mod-49 Nahm condition
# (h = 1 mod 7  =>  1 + X = (1 + T)^q in (Z/49)[T]/(psi~)), as derived in the notes.
exec(open('depth1.py').read().split("EXC8 = ")[0])
import itertools
M49 = 49
def pmul(a, b, mod_poly, m):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] = (r[i+j] + x*y) % m
    # reduce by monic mod_poly
    d = len(mod_poly) - 1
    for i in range(len(r) - 1, d - 1, -1):
        c = r[i]
        if c:
            for k in range(d + 1): r[i - d + k] = (r[i - d + k] - c * mod_poly[k]) % m
    return (r[:d] + [0]*d)[:d]
def ppow(a, e, mp, m):
    res = [1] + [0]*(len(mp)-2); base = a
    while e:
        if e & 1: res = pmul(res, base, mp, m)
        base = pmul(base, base, mp, m); e >>= 1
    return res
def evalQ(co, x, mp, m):
    # co: dict deg->coef mod m ; Horner
    deg = max(co) if co else 0
    r = [0]*(len(mp)-1)
    for a in range(deg, -1, -1):
        r = pmul(r, x, mp, m); r[0] = (r[0] + co.get(a, 0)) % m
    return r
for cls in [(1,1,6),(1,3,4),(1,4,3),(1,4,4),(1,6,1)]:
    for u in itertools.product(range(7), repeat=3):
        h, B, C = (cls[i] + 7*u[i] for i in range(3))
        rs = [reduce_content(Q[J], h, B, C, 0) for J in (2, 3, 4)]
        polys = [p for k, p in rs if k is not None and k <= 1]
        b = bound(polys)
        if b <= 4: continue
        nz = [p for p in polys if not p.is_zero]
        g = nz[0]
        for p in nz[1:]: g = sp.gcd(g, p)
        res = []
        for f, e in g.factor_list()[1]:
            if f.eval(0) % 7 == 0 or f.eval(-1) % 7 == 0: continue
            mp = [int(c) % 7 for c in reversed(f.all_coeffs())]   # monic lift, low degree first
            s = f.degree(); q = 7 ** s
            T = [0, 1] + [0]*(s-2) if s >= 2 else None
            if s == 1:
                # (Z/49)[T]/(T - r): T -> r
                T1 = [(-mp[0]) % 49]
                onept = [(1 + T1[0]) % 49]
                y = [pow(onept[0], q, 49)]
            else:
                y = ppow([1, 1] + [0]*(s-2), q, mp, 49)
            x = y[:]; x[0] = (x[0] - 1) % 49
            vals = [evalQ(evalmod(Q[J], h, B, C, 49), x, mp if s > 1 else mp, 49) for J in (2, 3, 4)]
            survives = all(all(v == 0 for v in val) for val in vals)
            res.append((str(f.as_expr()), s, 'survives' if survives else 'excluded'))
        tot = sum(s for _, s, st in res if st == 'survives')
        print(cls, u, res, 'remaining degree', tot)
