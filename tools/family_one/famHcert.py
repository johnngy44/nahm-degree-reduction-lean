import sympy as sp, pickle, sys
exec(open('famH1.py').read().split("print('H degree'")[0])
cs=[sp.expand(c) for c in reversed(FH.all_coeffs())]
G=sp.groebner(cs, r, B, C, t, order='lex')
print('GB:'); [print('  ',sp.factor(g)) for g in G.exprs]
pickle.dump([str(c) for c in cs], open('FH_coeffs.pkl','wb'))
