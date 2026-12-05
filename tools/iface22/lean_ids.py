# Re-verify the algebraic identities of Iface22.lean directly from the Lean source text.
# Run from the repository root:  python3 tools/iface22/lean_ids.py
import re, sys
from sympy import symbols, expand, Rational, sympify
src = open(sys.argv[1] if len(sys.argv) > 1 else 'NahmDR/Iface22.lean', encoding='utf-8').read()

def conv(s):
    s = s.replace('\n', ' ')
    s = s.replace("ℓt", "lt_").replace("ℓ'", "lp").replace("ℓ", "l_")
    s = s.replace("ρ", "rho").replace("τ", "tau")
    s = re.sub(r"\b([A-Za-z_][A-Za-z_0-9]*)'", r"\1p", s)
    s = s.replace('^', '**')
    s = re.sub(r'(?<![\w.])(\d+) / (\d+)', r'Rational(\1,\2)', s)
    return s

names = "h hp w wp l_ lp lt_ tau rho L Lp T Tp W Wp E1 E1p E2 E2p K N AL AR AW c1 c1p c2 c2p".split()
S = {n: symbols(n) for n in names}
S['Rational'] = Rational
def ev(s, extra=None):
    d = dict(S)
    if extra: d.update(extra)
    return eval(conv(s), {"__builtins__": {}}, d)

def grab(name):
    # text of `have name : LHS = RHS := by`
    m = re.search(r"have " + re.escape(name) + r" : (.*?) := by", src, re.S)
    assert m, name
    return m.group(1)

def eq(s, extra=None):
    lhs, rhs = s.split(' =', 1)
    return ev(lhs, extra) - ev(rhs, extra)

# cVal 1, cVal 2 as functions
def cV1(L, T, W): return Rational(1,2)*L**2 + 3*L*T + Rational(15,2)*T**2 + 3*W
def cV2(L, T, W): return (L**3*T + 18*L**2*T**2 + 135*L*T**3 + 405*T**4 + 6*L**2*W + 96*L*T*W
                          + 450*T**2*W + 48*W**2)
h,hp,w,wp,l_,lp,lt_,tau,rho,L,Lp,T,Tp,W,Wp,E1,E1p,E2,E2p = [S[n] for n in
    "h hp w wp l_ lp lt_ tau rho L Lp T Tp W Wp E1 E1p E2 E2p".split()]

# definitions
Kdef = ev(re.search(r"K = (.*?) := ⟨_, rfl⟩", src, re.S).group(1))
ALdef = ev(re.search(r"AL = (.*?) := ⟨_, rfl⟩", src, re.S).group(1))
ARdef = ev(re.search(r"AR = (.*?) :=\s*⟨_, rfl⟩", src, re.S).group(1))
AWdef = ev(re.search(r"AW = (.*?) :=\s*⟨_, rfl⟩", src, re.S).group(1))
Ndef = ev(re.search(r"N = (.*?) := ⟨_, rfl⟩", src, re.S).group(1))
defs = {'K': Kdef, 'AL': ALdef, 'AR': ARdef, 'AW': AWdef, 'N': Ndef}

# key (ring)
print('key', expand(eq(grab('key'))))
# dL: after rw [eL, eL'] ; linear_combination w' * eℓ
dL = eq(grab('dL'))
eL = L - w*l_; eLp = Lp - wp*lp; el = (l_ - lp) - lt_*(h - hp)
print('dL', expand((dL - wp*el).subs({L: w*l_, Lp: wp*lp})))
# eK: rw [hK]; linear_combination (-(1/2*(L+L') + 3*T)) * eL
eK = eq(grab('eK'), {'K': Kdef})
print('eK', expand(eK - (-(Rational(1,2)*(L+Lp) + 3*T))*eL))
# e (w*K)
# D2 (ring after cVal_two)
D2txt = grab('D2')
lhs, rhs = D2txt.split(' =', 1)
D2 = (cV2(L,T,W) - cV2(Lp,Tp,Wp)) - ev(rhs, defs)
print('D2', expand(D2))
# D1
D1txt = grab('D1'); lhs, rhs = D1txt.split(' =', 1)
D1 = (cV1(L,T,W) - cV1(Lp,Tp,Wp)) - ev(rhs)
print('D1', expand(D1))
# k2: linear_combination e2 - e2' - D2 - (L'^3 + AR) * eT   (cVal atoms c2, c2p)
c1,c1p,c2,c2p = [S[n] for n in "c1 c1p c2 c2p".split()]
AL,AR,AW,K,N = [S[n] for n in "AL AR AW K N".split()]
k2 = eq(grab('k2'))
e2 = c2 + E2; e2p = c2p + E2p
D2a = (c2 - c2p) - (AL*(L-Lp) + (Lp**3 + AR)*(T-Tp) + AW*(W-Wp))
eT = (T - Tp) - tau*(h - hp)
print('k2', expand(k2 - (e2 - e2p - D2a - (Lp**3 + AR)*eT)))
# k1: rw [hK, hN]; linear_combination e1 - e1' - D1 - M*dL - MT*eT
k1 = eq(grab('k1'), {'K': Kdef, 'N': Ndef})
e1 = c1 + E1 - rho*h**3*w**3; e1p = c1p + E1p - rho*hp**3*wp**3
M = Rational(1,2)*(L+Lp) + 3*T; MT = 3*Lp + Rational(15,2)*(T+Tp)
D1a = (c1 - c1p) - (M*(L-Lp) + MT*(T-Tp) + 3*(W-Wp))
dLa = (L - Lp) - (l_*(w-wp) + wp*(lt_*(h-hp)))
print('k1', expand(k1 - (e1 - e1p - D1a - M*dLa - MT*eT)))
# res_rel: e, e'
m = re.search(r"have e : (L \^ 2 - 2 \* ρ \* h \^ 3 \* w \^ 3 =\s*-\(2 \* \(3 \* L \* T.*?\)\)) := by", src, re.S)
e = eq(m.group(1))
print('res e', expand(e - 2*(cV1(L,T,W) + E1 - rho*h**3*w**3)))
m = re.search(r"have e' : (.*?) := by", src, re.S)
print("res e'", expand(eq(m.group(1)).subs(L, w*l_)))
# iface_one e
m = re.search(r"have e : (cVal 1 L T W \+ E1 = .*?) := by", src, re.S)
t = m.group(1).replace('cVal 1 L T W', 'c1')
print('one e', expand(eq(t).subs(c1, cV1(L,T,W))))
# e : w*K
m = re.search(r"have e : (w \* K = .*?) := by ring", src, re.S)
print('wK e', expand(eq(m.group(1))))
