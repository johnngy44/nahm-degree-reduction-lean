from sympy import symbols, expand
N,M,d,n,h,tau,P,Q,lx,ly = symbols('N M d n h tau P Q lx ly')
L1 = P - (lx + -h*ly)
L2 = Q - (-h*lx + tau*ly)
hhR = h*N - M
htR = tau*d - n
def chk(name, goal, comb):
    r = expand(goal - comb); print(name, 'OK' if r==0 else ('FAIL', r))
chk('e1', N*P - (N*lx + (-M)*ly), N*L1 - ly*hhR)
chk('e2', N*d*Q - (-(M*d)*lx + (n*N)*ly), (N*d)*L2 - (d*lx)*hhR + (N*ly)*htR)
# can_casts
chk('hb', (-h)*(2*N*d) - (-(2*M*d)), (-2*d)*hhR)
chk('hd', tau*(2*N*d) - (2*n*N), (2*N)*htR)
# can_units
chk('hdelta', (2*N)*(n-d), (2*n*N) - (2*N*d))
chk('hdet', (4*d)*(n*N**2 - M**2*d), (2*N*d)*(2*n*N) - (-(2*M*d))**2)
