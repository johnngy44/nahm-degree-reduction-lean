from sympy import symbols, expand
a,b,d,Di,m,ad_,bd_,dd_,an,bn,dn = symbols('a b d Di m ad bd dd an bn dn')
def chk(name, goal_lhs, goal_rhs, combo):
    e = goal_lhs - goal_rhs - sum(cf*(l-rr) for cf,l,rr in combo)
    print(name, 'OK' if expand(e)==0 else ('FAIL', expand(e)))
# edet: Di = (a d - b^2)^-1
chk('edet', d*Di*(a*Di) - (-b*Di)**2, Di, [(Di, (a*d-b**2)*Di, 1)])
# int_eqs
chk('h1', a*(ad_*bd_*dd_), an*(bd_*dd_), [(bd_*dd_, a*ad_, an)])
chk('h2', b*(ad_*bd_*dd_), bn*(ad_*dd_), [(ad_*dd_, b*bd_, bn)])
chk('h3', d*(ad_*bd_*dd_), dn*(ad_*bd_), [(ad_*bd_, d*dd_, dn)])
chk('k1', a*(2*(ad_*bd_*dd_)), 2*(an*(bd_*dd_)), [(2*bd_*dd_, a*ad_, an)])
chk('k2', b*(2*(ad_*bd_*dd_)), 2*(bn*(ad_*dd_)), [(2*ad_*dd_, b*bd_, bn)])
chk('k3', d*(2*(ad_*bd_*dd_)), 2*(dn*(ad_*bd_)), [(2*ad_*bd_, d*dd_, dn)])
# EntryMain n4,n5,n1
chk('n4', (a*d-b**2-a)*m**2, 0, [(1, a*m*(d*m)-(b*m)**2, m*(a*m))])
chk('n5', (a*d-b**2-d)*m**2, 0, [(1, a*m*(d*m)-(b*m)**2, m*(d*m))])
chk('n1', ((a-1)*(d-1)-b**2)*m**2, 0, [(1, (a*m-m)*(d*m-m), (b*m)**2)])
x,y=symbols('x y')
chk('e3', x*y, 1, [(1,(1-(1-x))*(1-(1-y)),1)])
