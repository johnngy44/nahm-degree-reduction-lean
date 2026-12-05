"""Family T: Q_j = Psi_j / ((1 + X + h)^j X (1 + X)), j = 2, 3, 4.

Psi_j comes from the Python mirror of the Lean calculator (../family_one/count.py, the same
arguments as `psiT4` in NahmDR/FamilyTQ.lean). Writes famT_Q.json (sympy strings in X, h, B, C).
Takes about five minutes (J = 4 dominates).
"""
import os, sys, json, time
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'family_one'))
import count as M

X, h, B, C = sp.symbols('X h B C')
out = {}
for J in (2, 3, 4):
    t0 = time.time()
    _, _, _, res = M.run('famT', J, True)
    P = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * X**m[2] * h**m[3] * B**m[4] * C**m[5]
                    for m, c in res.items()), X, h, B, C)
    Q, R = sp.div(P, sp.Poly((1 + X + h)**J * X * (1 + X), X, h, B, C))
    assert R.is_zero, J
    assert all(sp.Rational(c).q % 7 != 0 for c in Q.coeffs())
    out[str(J)] = str(Q.as_expr())
    print('J', J, 'terms', len(Q.terms()), 'deg X', Q.degree(X), '%.0fs' % (time.time() - t0))
json.dump(out, open(os.path.join(HERE, 'famT_Q.json'), 'w'), indent=0)
