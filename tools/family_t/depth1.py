# Depth-1 refinement for the 8 classes: subclasses p mod 49, content-divided reductions, squarefree cap.
import re, itertools, sys
import sympy as sp
src = open('/home/claude/nahm_degree_reduction_lean/NahmDR/FamilyTQ.lean').read()
def parse(J):
    m = re.search(r'def Q%dlit : QPoly := ofString 6\n  "(.*?)"\n' % J, src, re.S)
    s = re.sub(r'\\\n\s*', '', m.group(1))
    out = []
    for t in s.split(';'):
        ws = [int(w) for w in t.split()]
        out.append((ws[2], ws[3], ws[4], ws[5], ws[6], ws[7]))
    return out
Q = {J: parse(J) for J in (2, 3, 4)}
def evalmod(QJ, h, B, C, m):
    # coefficients in X of Q_J(X; h, B, C) modulo m (m a power of 7), as dict deg->coef
    co = {}
    for a, b, c, e, num, den in QJ:
        v = num * pow(den, -1, m) * pow(h, b, m) * pow(B, c, m) * pow(C, e, m) % m
        co[a] = (co.get(a, 0) + v) % m
    return co
X = sp.symbols('X')
def reduce_content(QJ, h, B, C, depth):
    m = 7 ** (depth + 2)
    co = evalmod(QJ, h, B, C, m)
    for k in range(depth + 2):
        if any(v % 7**(k+1) for v in co.values()):
            return k, sp.Poly(sum(((v // 7**k) % 7) * X**a for a, v in co.items()), X, modulus=7)
    return None, None   # vanishes to the precision available
def bound(polys):
    nz = [p for p in polys if p is not None and not p.is_zero]
    if not nz: return None
    g = nz[0]
    for p in nz[1:]: g = sp.gcd(g, p)
    fl = g.factor_list()[1]
    return sum(f.degree() for f, e in fl if f.eval(0) % 7 != 0 and f.eval(-1) % 7 != 0)
EXC8 = [(0,0,0),(0,2,5),(0,5,2),(1,1,6),(1,3,4),(1,4,3),(1,4,4),(1,6,1)]
for cls in EXC8:
    worst = 0; bad = []; undetermined = 0
    for u in itertools.product(range(7), repeat=3):
        h, B, C = (cls[i] + 7*u[i] for i in range(3))
        rs = [reduce_content(Q[J], h, B, C, 0) for J in (2, 3, 4)]
        # only contents determined by the class mod 49 are allowed: content 0 (already known) or 1
        polys = [p for k, p in rs if k is not None and k <= 1]
        b = bound(polys)
        if b is None: undetermined += 1; continue
        worst = max(worst, b)
        if b > 4: bad.append(u)
    print(cls, 'worst', worst, 'bad', len(bad), 'undetermined (content >= 2)', undetermined)
