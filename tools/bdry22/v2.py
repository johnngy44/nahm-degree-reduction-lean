# Python version of the check of NahmDR/Bdry22Defs.lean (the ramified boundary for k = 1).
# Run: python3 -I v2.py nf.pkl   where nf.pkl is written by ../wt22/wt5.py (normal forms N(h^{3j} Psi_j),
# plain integers, variables b,h,hi,X,Y0,Q,D,U,V).
import pickle, sys, time
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self, m, n): raise pickle.UnpicklingError((m, n))
NF = R_(open(sys.argv[1], 'rb')).load()
names2 = ['b','h','hi','X','Y0','Q','D','U','V']
ctx2 = fmpq_mpoly_ctx.get(names2, Ordering.lex)
b,h,hi,X,Y0,Q,D,U,V = ctx2.gens()
one = ctx2.from_dict({(0,)*9: fmpq(1)})
def red_h(p):
    out = {}
    for m, c in p.to_dict().items():
        m = list(m); k = min(m[1], m[2]); m[1] -= k; m[2] -= k; m = tuple(m); out[m] = out.get(m, 0) + c
    return ctx2.from_dict({m: c for m, c in out.items() if c != 0})
cY = (Q + b**3*X*(1+X))*hi**3
def normal(p):
    groups = {}
    for m, c in p.to_dict().items():
        n = m[4]; mm = list(m); mm[4] = 0; groups.setdefault(int(n), {})[tuple(mm)] = c
    r0 = 0*one; r1 = 0*one
    for n in range(max(groups) if groups else 0, -1, -1):
        r0, r1 = red_h(r1*cY), r0 - r1
        if n in groups: r0 = r0 + ctx2.from_dict(groups[n])
    return red_h(r0), red_h(r1)
def nf(p):
    n0, n1 = normal(p); return n0 + n1*Y0
def wt(m): return int(m[5]) + int(m[7]) + int(m[8]) + 2*int(m[6])
def v7(c):
    n, dd = int(c.p), int(c.q); v = 0
    if n == 0: return 99
    while n % 7 == 0: n //= 7; v += 1
    while dd % 7 == 0: dd //= 7; v -= 1
    return v
dq = 3*(b*b-h*Y0)*(b*b-h*Y0-h) - 2*b*b*(b*h+2*(b*b-h*Y0)-h) + b**3*(2*(h-X)-1+b)
L = h*(b*U-h*V); T = Q/6; H = b*X*(1+X)*dq*h/24; W = H*D
def C4(L, T, W):
    return (27*L**5*T**3+1296*L**4*T**4+28350*L**3*T**5+349920*L**2*T**6+2416635*L*T**7+7413930*T**8
        +W*(12*L**5*T+1062*L**4*T**2+34344*L**3*T**3+565380*L**2*T**4+4903740*L*T**5+18159390*T**6)
        +W*W*(84*L**4+7152*L**3*T+205416*L**2*T**2+2622240*L*T**3+13026420*T**4)
        +W**3*(9504*L*L+313344*L*T+2738880*T*T)+78336*W**4)
t0 = time.time()
N4 = ctx2.from_dict({m: fmpq(p, q) for m, (p, q) in NF[4].items()})
E4 = N4 - nf(C4(L, T, W))
print('E4 terms', len(E4), 'time', round(time.time()-t0, 1))
E = E4.to_dict()
uv = {m: c for m, c in E.items() if m[7] + m[8] > 0}
sf = {m: c for m, c in E.items() if m[7] + m[8] == 0}
sf9 = {m: c for m, c in sf.items() if wt(m) == 9}
sf10 = {m: c for m, c in sf.items() if wt(m) != 9}
print('uv', len(uv), 'sf', len(sf), 'sf9', len(sf9), 'sf10', len(sf10), 'min wt sf10', min(wt(m) for m in sf10))
print('all contain D:', all(m[6] > 0 for m in E), ' min wt', min(wt(m) for m in E), ' max uv deg', max(m[7]+m[8] for m in E))
# groups by D-exponent
Bl = {}
for m, c in sf9.items(): Bl.setdefault(int(m[6]), {})[m] = c
print('D-exponents in sf9:', sorted((l, len(d)) for l, d in Bl.items()))
A = {}
for l, dct in Bl.items():
    out = {}
    for m, c in dct.items():
        assert m[6] == l and m[5] == 9 - 2*l, (m, l)
        mm = list(m); mm[5] = 0; mm[6] = 0; out[tuple(mm)] = c
    A[l] = ctx2.from_dict(out)
    print(' l', l, 'terms', len(out), 'int', all(v7(c) >= 0 for c in out.values()))
R = 0*one
for l in A: R += fmpq(6)**(9-2*l) * H**(4-l) * A[l]
r = nf(R)
rd = r.to_dict()
print('R terms', len(R), 'nf terms', len(rd), 'int', all(v7(c) >= 0 for c in rd.values()),
      'class ok (7 | c or Q):', all(v7(c) >= 1 or m[5] >= 1 for m, c in rd.items()),
      'Q-free terms', sum(1 for m in rd if m[5] == 0), 'time', round(time.time()-t0, 1))
print('max hi exponent in A:', max(max(m[2] for m in A[l].to_dict()) for l in A), 'vars used in nf(R):',
      [names2[i] for i in range(9) if any(m[i] for m in rd)])
