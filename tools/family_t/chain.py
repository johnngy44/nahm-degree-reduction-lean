# The two chain classes: (i) Q_j vanish identically on E = {h=0, B=-C, 240C^4-120C^2+7=0};
# (ii) first-order forms grad Q_j(X; p0) . v mod 7 for all 342 nonzero v: count bound (squarefree cap).
import json, itertools, sympy as sp
X, h, B, C = sp.symbols('X h B C')
d = json.load(open('/home/claude/nahm_degree_reduction_lean/tools/family_t/famT_Q.json'))
Qs = {J: sp.Poly(sp.sympify(d[str(J)]), X, h, B, C) for J in (2, 3, 4)}
E = sp.Poly(240*C**4 - 120*C**2 + 7, C)
for J in (2, 3, 4):
    e = sp.Poly(Qs[J].as_expr().subs({h: 0, B: -C}), C, X)
    r = sp.rem(sp.Poly(e.as_expr(), C), E.as_expr(), C) if False else None
    rr = sp.Poly(sp.expand(e.as_expr()), C)
    q, rem = sp.div(sp.Poly(rr.as_expr(), C, X), sp.Poly(E.as_expr(), C, X))
    print('Q', J, 'vanishes on E:', rem.is_zero)
def red7(expr):
    P = sp.Poly(sp.expand(expr), X)
    cs = []
    for (a,), c in P.terms():
        c = sp.Rational(c); assert c.q % 7
        cs.append((a, c.p * pow(c.q, -1, 7) % 7))
    return sp.Poly(sum(v * X**a for a, v in cs), X, modulus=7)
for p0 in [(0, 2, 5), (0, 5, 2)]:
    grads = {}
    for J in (2, 3, 4):
        ex = Qs[J].as_expr()
        grads[J] = [red7(sp.diff(ex, var).subs({h: p0[0], B: p0[1], C: p0[2]})) for var in (h, B, C)]
    worst = 0; dropped = 0
    for v in itertools.product(range(7), repeat=3):
        if v == (0, 0, 0): continue
        forms = []
        for J in (2, 3, 4):
            L = sp.Poly(sum(v[i] * grads[J][i].as_expr() for i in range(3)), X, modulus=7)
            if not L.is_zero: forms.append(L)
            else: dropped += 1
        g = forms[0]
        for L in forms[1:]: g = sp.gcd(g, L)
        b = sum(f.degree() for f, e in g.factor_list()[1] if f.eval(0) % 7 and f.eval(-1) % 7)
        worst = max(worst, b)
    print(p0, 'worst bound over 342 v:', worst, 'zero forms dropped:', dropped)
