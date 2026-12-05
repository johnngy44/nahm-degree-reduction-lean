# Flattened checks (mirror of the Lean Boolean checks).
from n4 import *
specs1 = [(1,5,0,0), (2,1,0,0), (3,1,0,0), (4,1,0,0), (7,1,0,0)]
specs2 = [(3,1,0,0), (4,2,0,0), (4,1,2,1), (4,1,5,1), (4,1,7,1), (4,1,1,5), (5,2,0,0), (5,1,2,1), (5,1,7,1),
          (5,1,1,6), (7,2,0,0), (7,1,2,1), (7,1,1,5)]
def okS(specs, m): return any(m[i] >= a and m[j] >= b for (i, a, j, b) in specs)
N4 = N4of(U, V)
assert all(int(m[2]) >= 2 for m in N4.to_dict())
M4, r = divmod(N4, t*t); assert len(r) == 0
Rem1 = M4 - z*12*(U - z*V)**2*w**4
print('case 1:', len(Rem1), all(okS(specs1, [int(x) for x in m]) for m in Rem1.to_dict()), all(int(c.q) % 7 != 0 for c in Rem1.to_dict().values()))
N4b = N4of(z + U, one)
assert all(int(m[2]) >= 2 for m in N4b.to_dict())
M4b, r = divmod(N4b, t*t); assert len(r) == 0
X = w + z
Q = w*w + (one + t*X)*e + (X + t*(z*z + e))*S
lead3 = -12*z*S*w**4 - 24*U*w**5 + 24*q*z*(z + 1)*w**4
Rem2 = M4b - 12*X*Q**3 - z*lead3
print('case 2:', len(Rem2), all(okS(specs2, [int(x) for x in m]) for m in Rem2.to_dict()), all(int(c.q) % 7 != 0 for c in Rem2.to_dict().values()))
# usage counts of specs
from collections import Counter
cnt = Counter()
for m in Rem2.to_dict():
    m = [int(x) for x in m]
    for k, (i, a, j, b) in enumerate(specs2):
        if m[i] >= a and m[j] >= b: cnt[k] += 1; break
print(sorted(cnt.items()))
# identity X*D = t*Q
a_ = t*(z*z + e); b_ = one + t*z
YN = one + t*S
Dp = (a_ + X)*(t*X + YN) - b_*b_*X
print('Dp == t*Q:', Dp == t*Q)
