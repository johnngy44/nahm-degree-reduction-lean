from sympy import symbols, expand
a,b,d,ai,di,V,ci,c = symbols('a b d ai di V ci c')
def chk(name, goal_lhs, goal_rhs, combo):
    e = goal_lhs - goal_rhs - sum(cf*(l-rr) for cf,l,rr in combo)
    print(name, 'OK' if expand(e)==0 else ('FAIL', expand(e)))
# hDelta1: ai = a^-1, hai: a*ai = 1, hk: (a-1)(d-1) = b^2
chk('hD1', (a-1)*ai*((a*d-b**2)*ai) - (-b*ai)**2, (a-1)*ai, [((a-1)*ai, a*ai, 1), (ai**2*a, (a-1)*(d-1), b**2)])
# g2: -(-b/a) = -(-b/(a-1)) * ((a-1)/a) ; V = (a-1)^-1, hV: (a-1)*V = 1
chk('g2', -(-b*ai), -(-b*V)*((a-1)*ai), [(-(b*ai), (a-1)*V, 1)])
chk('g3', (a*d-b**2)*ai, (a*d-b**2)*V*((a-1)*ai), [(-((a*d-b**2)*ai), (a-1)*V, 1)])
# neg_div_pos: -b/c = (-(b*c)) * ci^2 ; hci : c*ci = 1
chk('negdiv', -b*ci, (-(b*c))*ci**2, [(b*ci, c*ci, 1)])
# htauh: e : (a d - b^2) V = (-b V)^2 ; want (a d - b^2)(a-1) = b^2
chk('e2', (a*d-b**2)*(a-1), b**2, [((a-1)**2, (a*d-b**2)*V, (-b*V)**2), (-((a*d-b**2)*(a-1) - b**2*((a-1)*V+1)), (a-1)*V, 1)])
# a(a-1) = 0 from e2 and hk
chk('aa1', a*(a-1), 0, [(1, (a*d-b**2)*(a-1), b**2), (-a, (a-1)*(d-1), b**2)])
# E4: d/a - (-b/a)^2 = ai ; hDa : a d - b^2 = a ; hai
chk('E4', d*ai - (-b*ai)**2, ai, [(ai**2, a*d-b**2, a), (-(d*ai-ai), a*ai, 1)])
chk('E5', a*di - (-b*di)**2, di, [(di**2, a*d-b**2, d), (-(a*di-di), d*di, 1)])
# hk' expand
chk('hk2', a*d-a-d+1, b**2, [(1,(a-1)*(d-1), b**2)])
