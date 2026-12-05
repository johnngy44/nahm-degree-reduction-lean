import sympy as sp, json
q=sp.symbols('q')
F=sp.GF(7)
def P(e): return sp.Poly(e,q,modulus=7)
def forms(tau,t,rho):
    p=2*rho-t**2*q
    L=2*p-1+t*(3*q**2*tau**2-3*q**2*tau-4*q*tau+2*q+1)
    C=p*(p-1)-t**3*q*(q*tau-1)*(q*tau-q-1)
    units=[q, q*tau-1, q*tau-q-1, p, p-1]
    return sp.expand(L),sp.expand(C),[sp.expand(u) for u in units]
certs={}; curves=[]
for tau in range(7):
  for t in range(1,7):
    for rho in range(7):
      L,C,U=forms(tau,t,rho)
      Lp,Cp=P(L),P(C)
      if Lp.is_zero and Cp.is_zero: curves.append((tau,t,rho)); continue
      if Lp.is_zero: A,B,G=P(0),P(1),Cp
      elif Cp.is_zero: A,B,G=P(1),P(0),Lp
      else:
        A,B,G=sp.gcdex(Lp,Cp)
      # G = A L + B C (monic). factor out unit factors
      ks=[0]*5; R=G
      for i,u in enumerate(U):
        up=P(u)
        if up.degree()<=0: continue
        while R.degree()>0:
          Qt,Rm=sp.div(R,up)
          if Rm.is_zero: R=Qt; ks[i]+=1
          else: break
      # R = c * (q-q0)^m or constant
      if R.degree()==0:
        q0=None; m=0
      else:
        rts=sp.roots(R,multiple=True) if False else None
        # find q0 in F7 with R = c (q-q0)^m
        m=R.degree(); found=None
        for q0c in range(7):
          if sp.div(R,P((q-q0c)**m))[1].is_zero: found=q0c
        assert found is not None,(tau,t,rho,R)
        q0=found
      c=int(R.LC()) % 7
      # integer-coefficient check over Z: A*L+B*C - c*prod U^k*(q-q0)^m divisible by 7
      Ai=sp.Poly(A.as_expr(),q).set_domain(sp.ZZ); Bi=sp.Poly(B.as_expr(),q).set_domain(sp.ZZ)
      tgt=c*sp.prod([U[i]**ks[i] for i in range(5)])*((q-q0)**m if q0 is not None else 1)
      diff=sp.Poly(sp.expand(Ai.as_expr()*L+Bi.as_expr()*C-tgt),q)
      assert all(int(co)%7==0 for co in diff.all_coeffs()),(tau,t,rho)
      certs[(tau,t,rho)]=dict(A=[int(x) for x in Ai.all_coeffs()[::-1]],B=[int(x) for x in Bi.all_coeffs()[::-1]],c=c,k=ks,q0=q0,m=m)
print(len(certs),curves)
import collections
print(collections.Counter((v['q0'] is not None, v['m'], tuple(v['k'])) for v in certs.values()).most_common(12))
print(max(len(v['A']) for v in certs.values()), max(len(v['B']) for v in certs.values()))
json.dump({f"{k[0]},{k[1]},{k[2]}":v for k,v in certs.items()},open('certs.json','w'))
