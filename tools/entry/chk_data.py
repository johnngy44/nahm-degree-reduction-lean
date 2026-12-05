from sympy import symbols, expand, simplify, Rational
aR,bR,dR,ai,Di,lx,ly,P,Q,m,al,be,de = symbols('aR bR dR ai Di lx ly P Q m al be de')
L1 = P - (aR*lx + bR*ly)      # lhs - rhs
L2 = Q - (bR*lx + dR*ly)
hai = aR*ai - 1
Dl = aR*dR - bR**2
hDi = Dl*Di - 1
def chk(name, goal, comb):
    r = expand(goal - comb)
    print(name, 'OK' if r==0 else ('FAIL', r))
# nahm e1
haR = aR*m - al; hbR = bR*m - be; hdR = dR*m - de
chk('nahm e1', m*P - (al*lx + be*ly), m*L1 + lx*haR + ly*hbR)
chk('nahm e2', m*Q - (be*lx + de*ly), m*L2 + lx*hbR + ly*hdR)
# refl L1: (a lx + b ly) - lx = (1-a)*(-lx) + (-b)*(-ly)
chk('refl L1', expand((aR*lx+bR*ly) - lx - ((1-aR)*(-lx) + (-bR)*(-ly))), 0)
chk('refl L2', expand((bR*lx+dR*ly) - ly - ((-bR)*(-lx) + (1-dR)*(-ly))), 0)
# t1 L1: lx - P = ((aR-1)*ai)*(-P) + (-bR*ai)*ly
chk('t1 L1', (lx - P) - (((aR-1)*ai)*(-P) + (-bR*ai)*ly), (-ai)*L1 + (P - lx)*hai)
# t1 L2: Q = (-bR*ai)*(-P) + ((aR*dR - bR^2)*ai)*ly
chk('t1 L2', Q - ((-bR*ai)*(-P) + ((aR*dR-bR**2)*ai)*ly), L2 + (-bR*ai)*L1 - (dR*ly + bR*lx)*hai)
# inv L1: lx = (dR*Di)*P + (-bR*Di)*Q
chk('inv L1', lx - ((dR*Di)*P + (-bR*Di)*Q), (-dR*Di)*L1 + (bR*Di)*L2 - lx*hDi)
chk('inv L2', ly - ((-bR*Di)*P + (aR*Di)*Q), (bR*Di)*L1 + (-aR*Di)*L2 - ly*hDi)
# U4.inv eX: 1 + Xi = (1+X)*Xi ; h: X*Xi - 1
X,Xi=symbols('X Xi')
chk('U4 inv', (1+Xi) - (1+X)*Xi, -1*(X*Xi-1))
# t1 point identities (copied) skip
