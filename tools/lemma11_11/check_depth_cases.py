# Check the 4a case analysis with exact rationals.
# Iteration: t_{k+1} = 7 t (t < 1/6), t + 1 (t > 1/6); a tie (t = 1/6) is reported.
from fractions import Fraction as Fr
import random
def iterate(w, s):
    t = w
    for k in range(s):
        if t < Fr(1,6): t = 7*t
        elif t > Fr(1,6): t = t + 1
        else: return ('tie', k)
    return ('ok', t)
random.seed(1)
bad = 0; nt = 0; nties = 0
for trial in range(200000):
    s = random.randint(1, 5)
    q = random.randint(1, 7**(s+3))
    w = Fr(random.randint(1, q), 6*q)            # 0 < w <= 1/6
    res = iterate(w, s)
    if res[0] == 'tie':
        nties += 1
        j = res[1]
        assert w == Fr(1, 6*7**j) and j < s
        continue
    u = res[1]; nt += 1
    # closed forms
    if all(7**i*w < Fr(1,6) for i in range(s)):
        assert u == 7**s*w
        continue
    j = min(k for k in range(s+1) if 7**k*w >= Fr(1,6))
    assert 1 <= j < s and 7**j*w > Fr(1,6) and u == 7**j*w + (s-j)
    a = u - w
    assert 0 < a < 2*s and Fr(1,6) < 7**j*w < Fr(7,6) and (7**j+1)*w < Fr(4,3)
    if u.denominator == 1: assert 7**j*w == 1
    if (u+w).denominator == 1: assert (7**j+1)*w == 1
print('random no-tie points', nt, 'ties', nties, 'ok')
# Tie case: u + c w = (N + c 7^s M0)/(6 7^(s+j) M0) is never an integer when 7 does not divide N.
for s in range(1,4):
  for j in range(0,s):
    for M0 in [1,2,3,4,5,6,8,9,10,11,12,13]:
      for N in [n for n in range(1,60) if n % 7]:
        w = Fr(1,6*7**j); u = N*w/(7**s*M0)
        for c in (-2,-1,0,1):
          assert (u + c*w).denominator != 1, (s,j,M0,N,c)
print('tie nonintegrality ok')
