# Parse the Lean definitions Lam, N4c (M24.lean) and N4of (M24Defs.lean) and check them with sympy.
import re, sys
from sympy import symbols, Rational, cancel, together, expand, sympify
src = open('/home/claude/nahm_degree_reduction_lean/NahmDR/M24.lean', encoding='utf-8').read()
def body(name):
    i = src.index('def ' + name + ' ')
    j = src.index(':=', i) + 2
    k = src.index('\n\n', j)
    return src[j:k]
def to_py(s):
    s = s.replace('^', '**')
    s = re.sub(r'(?<![\w.])(\d+)(?![\w.])', r'Rational(\1)', s)
    return ' '.join(s.split())
X, YN, h, A, Dp, b, B, C, U, V, q = symbols('X YN h A Dp b B C U V q')
env = dict(X=X, YN=YN, h=h, A=A, Dp=Dp, b=b, B=B, C=C, U=U, V=V, q=q, Rational=Rational)
Lam = eval(to_py(body('Lam')), env)
N4c = eval(to_py(body('N4c')), env)
def lamOne(s11, s12, s22, B, C, X, Y):
    p = X*(1+X)/6; qq = Y*(1+Y)/6; g1 = B + X/2; g2 = C + Y/2
    return (-(X*(1+X)*(1+2*X))/8*s11**2 + X*(1+X)/4*s11 - X/12
        - Y*(1+Y)*(1+2*Y)/8*s22**2 + Y*(1+Y)/4*s22 - Y/12
        + (15*p**2*s11**3 + 15*qq**2*s22**3 + 2*p*qq*(9*s11*s12*s22 + 6*s12**3)
           + g1**2*s11 + g2**2*s22 + 2*g1*g2*s12
           - 6*p*g1*s11**2 - 6*p*g2*s11*s12 - 6*qq*g1*s12*s22 - 6*qq*g2*s22**2)/2)
print('lamOne_Lam:', cancel(together(X*Dp**3*lamOne(h/Dp, -(b*X)/Dp, A*X/Dp, B, C, X, YN/X) - Lam)))
print('Lam_N4c  :', cancel(together(24*q**2*Lam.subs({B: U/q, C: V/q}, simultaneous=True) - N4c)))
# N4of from M24Defs.lean
d = open('/home/claude/nahm_degree_reduction_lean/NahmDR/M24Defs.lean', encoding='utf-8').read()
i = d.index('def N4of'); j = d.index('/-! ## Terms that contain', i)
txt = d[i:j]
# symbolic interpretation of the QPoly combinators
class P:  # wrapper
    pass
def add(a, b_): return a + b_
def sub(a, b_): return a - b_
def mul(a, b_): return a * b_
def smul(c, p): return c * p
def c8(c): return sympify(c)
def prodL(L):
    r = sympify(1)
    for x in L: r = r * x
    return r
def sumL(L):
    r = sympify(0)
    for x in L: r = r + x
    return r
XP, YP, hP, AP, DP, bP, qP = X, YN, h, A, Dp, b, q
lets = re.findall(r'let (\w+) := (.*)', txt)
env2 = dict(add=add, sub=sub, mul=mul, smul=smul, c8=c8, prodL=prodL, sumL=sumL, XP=XP, YP=YP, hP=hP, AP=AP, DP=DP,
            bP=bP, qP=qP, Up=U, Vp=V, Rational=Rational)
def lean_to_py(s):
    # lean application syntax -> python calls
    s = s.strip()
    toks = re.findall(r'\[|\]|\(|\)|,|-?\d+ / \d+|-?\d+|\w+|-', s)
    pos = 0
    def parse_atom():
        nonlocal pos
        t = toks[pos]
        if t == '(':
            pos += 1
            e = parse_expr()
            assert toks[pos] == ')', toks[pos]
            pos += 1
            return '(' + e + ')'
        if t == '[':
            pos += 1
            items = []
            while toks[pos] != ']':
                items.append(parse_expr())
                if toks[pos] == ',': pos += 1
            pos += 1
            return '[' + ', '.join(items) + ']'
        if t == '-':
            pos += 1
            return '-' + parse_atom()
        pos += 1
        if re.fullmatch(r'-?\d+ / \d+', t):
            a_, b_ = t.split(' / ')
            return 'Rational(%s, %s)' % (a_, b_)
        if re.fullmatch(r'-?\d+', t): return 'Rational(%s)' % t
        return t
    def parse_expr():
        nonlocal pos
        head = parse_atom()
        args = []
        while pos < len(toks) and toks[pos] not in (')', ']', ','):
            args.append(parse_atom())
        if args: return head + '(' + ', '.join(args) + ')'
        return head
    e = parse_expr()
    assert pos == len(toks), (pos, len(toks), toks[pos:pos+5])
    return e
for name, rhs in lets:
    env2[name] = eval(lean_to_py(rhs), env2)
k = txt.index('smul 24 (sumL [')
final = txt[k:].strip()
final = ' '.join(final.split())
N4of_sym = eval(lean_to_py(final), env2)
print('N4of == N4c:', expand(N4of_sym - N4c))
