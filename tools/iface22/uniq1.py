# Identities for the interface uniqueness (abstract lemma), in the Lean forms.
from sympy import *
L,Lp,T,Tp,W,Wp,h,hp,w,wp,l,lp,lt,tau,rho,E1,E1p,E2,E2p = symbols("L Lp T Tp W Wp h hp w wp l lp lt tau rho E1 E1p E2 E2p")
half = Rational(1,2)
def c1(L,T,W): return half*L**2 + 3*L*T + Rational(15,2)*T**2 + 3*W
def c2(L,T,W): return L**3*T + 18*L**2*T**2 + 135*L*T**3 + 405*T**4 + 6*L**2*W + 96*L*T*W + 450*T**2*W + 48*W**2
AL = T*(L**2 + L*Lp + Lp**2) + 18*T**2*(L + Lp) + 135*T**3 + 6*W*(L + Lp) + 96*T*W
ATr = 18*Lp**2*(T + Tp) + 135*Lp*(T**2 + T*Tp + Tp**2) + 405*(T**3 + T**2*Tp + T*Tp**2 + Tp**3) + 96*Lp*W + 450*W*(T + Tp)
AT = Lp**3 + ATr
AW = 6*Lp**2 + 96*Lp*Tp + 450*Tp**2 + 48*(W + Wp)
print('D2', expand(c2(L,T,W) - c2(Lp,Tp,Wp) - (AL*(L-Lp) + AT*(T-Tp) + AW*(W-Wp))))
ML = half*(L + Lp) + 3*T
MT = 3*Lp + Rational(15,2)*(T + Tp)
print('D1', expand(c1(L,T,W) - c1(Lp,Tp,Wp) - (ML*(L-Lp) + MT*(T-Tp) + 3*(W-Wp))))
# residue relation: from e1: c1 + E1 = rho h^3 w^3
print('res', expand(L**2 - 2*rho*h**3*w**3 - (-2*(3*L*T + Rational(15,2)*T**2 + 3*W + E1)) - 2*(c1(L,T,W) + E1 - rho*h**3*w**3)))
# l-form
print('lform', expand((w*l)**2 - 2*rho*h**3*w**3 - w**2*(l**2 - 2*rho*h**3*w)))
# key for dw
print('keyw', expand(2*rho*h**3*(w - wp) - ((l - lp)*(l + lp) - 2*rho*(h**3 - hp**3)*wp - ((l**2 - 2*rho*h**3*w) - (lp**2 - 2*rho*hp**3*wp)))))
# L - L' with L = w l, L' = w' l', l - l' = lt (h - h')
print('dL', expand((w*l - wp*lp) - (l*(w - wp) + wp*(l - lp))))
# K identity: K := ML*l - rho h^3 (w^2 + w w' + w'^2), with L = w l
K = ML*l - rho*h**3*(w**2 + w*wp + wp**2)
ident = w*K + rho*h**3*w**3 - ((L**2 - 2*rho*h**3*w**3) - half*L*(L - Lp) + 3*T*L + rho*h**3*w*(w - wp)*(wp + 2*w))
print('K', expand(ident.subs(L, w*l)))   # uses L = w*l only (L' free)
# e2 difference: AT*tau*dh = -(AL*(L-L') + AW*(W-W') + (E2-E2'))  given e2, e2', T - T' = tau*(h-h')
e2 = c2(L,T,W) + E2; e2p = c2(Lp,Tp,Wp) + E2p
expr = AT*tau*(h-hp) + (AL*(L-Lp) + AW*(W-Wp) + (E2-E2p))
# = (e2 - e2p) + AT*(tau*(h-hp) - (T-Tp))
print('e2diff', expand(expr - ((e2 - e2p) + AT*(tau*(h-hp) - (T-Tp)))))
# e1 difference: K*dw = N*dh - MT*tau*dh - 3 dW - dE1, with dL = l dw + w' lt dh, T-T' = tau dh
N = rho*(h**2 + h*hp + hp**2)*wp**3 - ML*wp*lt
e1 = c1(L,T,W) + E1 - rho*h**3*w**3; e1p = c1(Lp,Tp,Wp) + E1p - rho*hp**3*wp**3
lhs = K*(w - wp) - (N*(h-hp) - MT*tau*(h-hp) - 3*(W-Wp) - (E1-E1p))
# should equal (e1 - e1p) + ML*((l*(w-wp) + wp*lt*(h-hp)) - (L-Lp)) + MT*(tau*(h-hp) - (T-Tp))
print('e1diff', expand(lhs - ((e1 - e1p) + ML*((l*(w-wp) + wp*lt*(h-hp)) - (L-Lp)) + MT*(tau*(h-hp) - (T-Tp)))))
