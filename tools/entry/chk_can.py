from sympy import symbols, expand, simplify
h,tau,B,C,r,a,u,M,N,d,d0,n,ns,P,Q,ds = symbols('h tau B C r a u M N d d0 n ns P Q ds')
def chk(name, goal_lhs, goal_rhs, combo):
    # combo: list of (coeff, lhs, rhs)
    e = goal_lhs - goal_rhs - sum(c*(l-rr) for c,l,rr in combo)
    print(name, 'OK' if expand(e)==0 else ('FAIL', expand(e)))
# can_facts third
chk('facts3', (tau-h**2)*(d*N**2), 0, [(N**2, tau*d, n), (1, n*N**2, M**2*d), (-(d*(h*N+M)), h*N, M)])
# inv_shift: a = (tau-h^2)^-1 ; hi: (tau-h^2)*a = 1
J=(tau*B+h*C)*a; K=(h*B+C)*a
chk('invB', B, J-h*K, [(-B,(tau-h**2)*a,1)])
chk('invC', C, -(h*J)+tau*K, [(-C,(tau-h**2)*a,1)])
R=(J**2-2*h*J*K+tau*K**2)/2+ (1/ symbols('twelve')) - r
# tauS_ne: u = h^-1, hi: h*u = 1
tauS = 1+(1-tau)*u**2
chk('tauSne', (tauS-u**2)*h**2, h**2-tau, [(-tau*(h*u+1), h*u, 1)])
# eT int branch
chk('eT', tauS*(M**2*d0)*P, ns*P, [((1-tau)*(u*M+N)*(P*d0), u*M, N), (-(N**2), tau*d, n), (-(M**2+(1-tau)*N**2), d, P*d0), (-1, ns*P, N**2*d+M**2*d-n*N**2)])
# eT' pole branch
chk('eTp', tauS*ds*Q, ns*Q, [((1+(1-tau)*u**2), ds*Q, M**2*d), ((1-tau)*(u*M+N)*d, u*M, N), (-(N**2), tau*d, n), (-1, ns*Q, N**2*d+M**2*d-n*N**2)])
