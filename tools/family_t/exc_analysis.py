# For the 11 exceptional classes: factor g' over F7 and test the squarefree cap.
import sys, re, itertools
sys.path.insert(0, '/home/claude/nahm_degree_reduction_lean/tools/family_t')
import importlib.util
spec = importlib.util.spec_from_file_location('tp', '/home/claude/nahm_degree_reduction_lean/tools/family_t/table_port.py')
src = open('/home/claude/nahm_degree_reduction_lean/tools/family_t/table_port.py').read()
src = src[:src.index("sys.setrecursionlimit")]
ns = {'__file__': '/home/claude/nahm_degree_reduction_lean/tools/family_t/table_port.py'}
exec(src, ns)
import sympy as sp
X = sp.symbols('X')
sys.setrecursionlimit(10000)
EXC = [(0,0,0),(0,2,5),(0,5,2),(1,0,0),(1,1,6),(1,2,5),(1,3,4),(1,4,3),(1,4,4),(1,5,2),(1,6,1)]
def topoly(l): return sp.Poly(sum(c*X**i for i,c in enumerate(l)), X, modulus=7)
for cls in EXC:
    Ps = [ns['redQ'](*cls, ns['Q'][J]) for J in (2,3,4)]
    polys = [topoly(p) for p in Ps]
    nz = [p for p in polys if not p.is_zero]
    if not nz:
        print(cls, 'all three vanish identically'); continue
    g = nz[0]
    for p in nz[1:]: g = sp.gcd(g, p)
    # remove X and X+1
    while g.degree() > 0 and g.eval(0) == 0: g = sp.Poly(sp.quo(g, sp.Poly(X, X, modulus=7)), X, modulus=7)
    while g.degree() > 0 and g.eval(-1) % 7 == 0: g = sp.Poly(sp.quo(g, sp.Poly(X+1, X, modulus=7)), X, modulus=7)
    fl = g.factor_list()[1]
    rad = sum(f.degree() for f, e in fl)
    print(cls, 'zero eqs', 3-len(nz), "deg g'", g.degree(), 'factors', [(str(f.as_expr()), e) for f, e in fl], 'deg rad', rad,
          'crit root h-1 =', (cls[0]-1) % 7)
