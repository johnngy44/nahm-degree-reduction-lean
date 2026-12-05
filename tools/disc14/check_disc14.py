"""Sympy check of the linear_combination certificates in NahmDR/Disc14.lean.

Each check verifies  lhs - rhs - sum(coeff_i * (lhs_i - rhs_i)) == 0  exactly as
`linear_combination` does (via `ring1`)."""
from sympy import symbols, expand

m, a, b, d, X, Y, c1, U, V, E0, F0, E5, e1, e2, be, de = symbols(
    'm a b d X Y c1 U V E0 F0 E5 eta1 eta2 beta delta')
A1, B1, C1, D1, c2, P, Q, q, qp, K, P2, Q2 = symbols('A1 B1 Cc1 D1 c2 P Q q qp K P2 Q2')
x0, y0, p1, p2, s, t = symbols('x0 y0 p1 p2 s t')
fails = 0


def chk(name, lhs, rhs, combo):
    global fails
    r = expand(lhs - rhs - combo)
    ok = r == 0
    fails += 0 if ok else 1
    print(f'{name:10s}', 'OK' if ok else ('FAIL', r))


h = a + X
hD = h * (d + Y) - b**2
# G0_split
hb = b * m - be
R0 = be * E0 + 1
R6 = m * E5 - de * E0
hd = d * m - de
R5 = m * F0 - 1
chk('G0_split', m * h * (1 - Y * (c1 * 1 - 1) - U * V * 1),
    (b * e1 - h * e2) + m * h * (-Y * (c1 - 1 - E0 * e1) - (U - 1 - F0 * e2) - (V - 1 - E5 * e1)
                                 - (U - 1) * (V - 1)),
    (-(m * E0 * e1)) * hD + (-(b * e1 * E0)) * hb + (-(b * e1)) * R0 + (-(h * e1)) * R6
    + (h * e1 * E0) * hd + (-(h * e2)) * R5)
# G1_le
P1 = B1 + A1 * (-X)
Q1 = D1 + C1 * (-X)
sA1, sB1, sC1, sD1 = b * A1 - 1, b * B1 + a, b * C1 - d, b * D1 - (b**2 - a * d)
chk('G1_j1', b * (-Y * P1 - Q1), 0, (-Y) * sB1 + (Y * X) * sA1 - sD1 + X * sC1 + hD)
chk('G1_e', b * (0 - Y * (c1 * P - 0) - c2 * Q), -(b * (Y * (c1 - 1) * P)) - b * ((c2 - 1) * Q),
    b * (-Y * P - Q))
# G2_le, G3_eq (after `rw [hD] at k`)
chk('G2_e', 2 * b**2 * h * (0 - Y * (c1 * P - 0) - c2 * Q),
    -q + 2 * b**2 * h * (-(Y * (c1 - 1) * P) - (c2 - 1) * Q),
    2 * b**2 * h * (0 - Y * (P - 0) - Q) - (-q - 2 * b**2 * 0 * P))
chk('G3_e', 6 * b**3 * h * (0 - Y * (c1 * P - 0) - c2 * Q),
    -(b * X * (1 + X) * qp) + (K * q + 6 * b**3 * h * (-(Y * (c1 - 1) * P) - (c2 - 1) * Q)),
    6 * b**3 * h * (0 - Y * (P - 0) - Q) - (-(b * X * (1 + X) * qp) + (K * q - 6 * b**3 * 0 * P)))
# disc_core key2 / key3 from Soft22.J2 / J3 (J2: 2b^2(-(b^2-dh)P2 - hQ2) = -q, etc.)
chk('key2', 2 * b**2 * h * (0 - Y * (P2 - 0) - Q2), -q - 2 * b**2 * hD * P2,
    2 * b**2 * (-(b**2 - d * h) * P2 + -h * Q2) - (-q))
chk('key3', 6 * b**3 * h * (0 - Y * (P2 - 0) - Q2), -(b * X * (1 + X) * qp) + (K * q - 6 * b**3 * hD * P2),
    6 * b**3 * (-(b**2 - d * h) * P2 + -h * Q2) - (K * q - b * X * (1 + X) * qp))
# disc_core key: the residue-disc coordinates
hsx = s * x0 - (p1 - x0)
hty = t * y0 - (p2 - y0)
hXx = X * (1 - x0) - x0
hYy = Y * (1 - y0) - y0
chk('e1x', 1 - p1, (1 - x0) * (1 + -(X * s)), hsx + s * hXx)
chk('e1y', 1 - p2, (1 - y0) * (1 + -(Y * t)), hty + t * hYy)
chk('ex', p1, x0 * (1 + s), -hsx)
chk('ey', p2, y0 * (1 + t), -hty)
print('all certificates verified' if fails == 0 else f'{fails} FAILED')
