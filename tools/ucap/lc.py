import sympy as sp, collections
q=sp.symbols('q')
res=collections.Counter(); pts=[]; curves=[]
for tau in range(7):
  for t in range(1,7):
    for rho in range(7):
      p=2*rho-t**2*q
      L=sp.Poly(2*p-1+t*(3*q**2*tau**2-3*q**2*tau-4*q*tau+2*q+1),q,modulus=7)
      C=sp.Poly(p*(p-1)-t**3*q*(q*tau-1)*(q*tau-q-1),q,modulus=7)
      if L.is_zero and C.is_zero: curves.append((tau,t,rho)); res['curve']+=1; continue
      G=sp.gcd(L,C) if not L.is_zero else C
      if L.is_zero: G=C
      if C.is_zero: G=L
      # remove excluded roots: q=0, 1-tau q=0, 1-(tau-1)q=0, p=0, p=1
      bad=[sp.Poly(q,q,modulus=7),sp.Poly(1-tau*q,q,modulus=7),sp.Poly(1-(tau-1)*q,q,modulus=7),sp.Poly(p,q,modulus=7),sp.Poly(1-p,q,modulus=7)]
      changed=True
      while changed and G.degree()>0:
        changed=False
        for b in bad:
          if b.degree()>0:
            gg=sp.gcd(G,b)
            if gg.degree()>0: G=sp.Poly(sp.quo(G,gg),q,modulus=7); changed=True
      sq=sp.Poly(sp.sqf_part(G.as_expr(),modulus=7),q,modulus=7) if G.degree()>0 else G
      res[('deg',sq.degree())]+=1
      if sq.degree()>0: pts.append((tau,t,rho,sq.as_expr()))
print(res); print(curves); print(pts)
