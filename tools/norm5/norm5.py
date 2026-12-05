# The norm test for the degree-5 configurations of Section 22.6 (regular shift poles).
# Residues a, b, d in F_7 with b E(A) != 0; soft residue s = b u / v in F_7.
# Degree 5: the residues of h at the five places are the three roots of q (c3 != 0) and s, s.
# G(l, m) = prod (l h + m) = (l s + m)^2 * (-Qs(l, m) / c3),
# Qs(l, m) = -c3 m^3 + c2 m^2 l - c1 m l^2 + c0 l^3.
# Norm conditions: G(1,-a) = +-1, G(1,1-a) = +-1, G(-d,b^2) = +-G(1,0), G(1-d,b^2) = +-G(1,0).
p = 7
def disc3(c3, c2, c1, c0):
    return (c2*c2*c1*c1 - 4*c3*c1**3 - 4*c2**3*c0 - 27*c3*c3*c0*c0 + 18*c3*c2*c1*c0) % p
def regular(a, b, d):
    D = a*d - b*b
    return (b*(a-1)*(d-1)*(D-a)*(D-d)*(D-a-d+1) *
            disc3(d*(d-1), b*(b+2*d-1), b*(2*a-1+b), a*(a-1))) % p != 0
def ks(a, b, d):
    return (d*(d-1) % p, -(b*b*(b+2*d-1)) % p, b**3*(2*a-1+b) % p, -(b**3*a*(a-1)) % p)
def Qs(c, l, m):
    c3, c2, c1, c0 = c
    return (-c3*m**3 + c2*m*m*l - c1*m*l*l + c0*l**3) % p
def Gc(c, s, l, m):          # c3 * G(l, m)
    return (-(l*s + m)**2 * Qs(c, l, m)) % p
nreg = 0; bad = []; cnt_c3 = 0
for a in range(p):
    for b in range(p):
        for d in range(p):
            if not regular(a, b, d): continue
            nreg += 1
            c = ks(a, b, d); c3 = c[0]
            for s in range(p):
                if c3 == 0: continue
                cnt_c3 += 1
                g0 = Gc(c, s, 1, 0)
                t1 = Gc(c, s, 1, -a) in (c3 % p, (-c3) % p)
                t2 = Gc(c, s, 1, 1 - a) in (c3 % p, (-c3) % p)
                t3 = Gc(c, s, -d, b*b) in (g0, (-g0) % p)
                t4 = Gc(c, s, 1 - d, b*b) in (g0, (-g0) % p)
                if t1 and t2 and t3 and t4: bad.append((a, b, d, s, g0))
print('regular residues', nreg, 'tested (c3 != 0)', cnt_c3, 'pass all four', len(bad))
print(bad[:40])
