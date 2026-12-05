import sympy as sp
c,t,U,hq,tq,Bq,Cq,rq = sp.symbols('c t U h tau B C r')
E00,E10,QC = sp.symbols('E00 E10 QC')  # atoms
v = c*t
L = 1 + (tq-1)*v; D = U*L - hq
P0 = Bq**2/2 - sp.Rational(1,24); P1 = -(rq*hq*c); P2 = hq*Cq**2*c**2/2
lhs = (P0 + P1*t + P2*t**2) + (Bq**2/2*(L*D**2-1) + Bq*Cq*hq*c*(t*D**2) + P2*(t*(t*(U*D**2-1)))
      + Bq/2*E10 + Cq*hq*c/2*(t*QC) + sp.Rational(1,24)*(E00+1) + P1*(t*(D**3-1)))
Pfree = Bq**2*(L*D**2/2) + Bq*Cq*(hq*v*D**2) + Cq**2*(hq*v**2*U*D**2/2) + Bq*E10/2 + Cq*(hq*v*QC)/2 + E00/24
rhs = Pfree - rq*hq*v*D**3
print('ev identity:', sp.expand(lhs - rhs) == 0)
