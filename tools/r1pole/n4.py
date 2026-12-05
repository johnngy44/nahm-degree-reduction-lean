# N4 = 24 q^2 X^4 D^3 lambda_1 in the deep chart, by the 16-term formula (to be mirrored in Lean).
# Variables z w t e S U V q.  Checks: formula vs lamOneFormula (sympy), t^2 | N4, M4 = X*M, domination.
import pickle, sys, time
from flint import fmpq_mpoly_ctx, fmpq, Ordering
names = ['z', 'w', 't', 'e', 'S', 'U', 'V', 'q']
ctx = fmpq_mpoly_ctx.get(names, Ordering.lex)
z, w, t, e, S, U, V, q = ctx.gens()
one = ctx.from_dict({(0,)*8: fmpq(1)})
def N4of(Up, Vp):
    X = w + z
    YN = one + t*S
    a = t*(z*z + e); b = one + t*z; d = t
    h1 = d*X + YN
    A1 = a + X
    Dp = A1*h1 - b*b*X
    G1 = Up + fmpq(1, 2)*q*X
    G2 = 2*X*Vp + q*YN
    p = fmpq(1, 6)*X*(one + X)
    q2 = q*q
    T = []
    T.append(q2*(-fmpq(1, 8))*X*X*(one + X)*(one + 2*X)*h1*h1*Dp)          # t1
    T.append(q2*fmpq(1, 4)*X*X*(one + X)*h1*Dp*Dp)                         # t2
    T.append(q2*(-fmpq(1, 12))*X*X*Dp*Dp*Dp)                               # t3
    T.append(q2*(-fmpq(1, 8))*YN*(X + YN)*(X + 2*YN)*A1*A1*Dp)             # t4
    T.append(q2*fmpq(1, 4)*YN*(X + YN)*A1*Dp*Dp)                           # t5
    T.append(q2*(-fmpq(1, 12))*YN*Dp*Dp*Dp)                                # t6
    T.append(q2*fmpq(15, 2)*X*p*p*h1*h1*h1)                                # t7
    T.append(q2*fmpq(15, 72)*YN*YN*(X + YN)*(X + YN)*A1*A1*A1)             # t8
    T.append(q2*fmpq(1, 6)*X*p*YN*(X + YN)*(-9*b*h1*A1 - 6*b*b*b*X))       # t9
    T.append(fmpq(1, 2)*X*G1*G1*h1*Dp*Dp)                                  # t10
    T.append(fmpq(1, 8)*G2*G2*A1*Dp*Dp)                                    # t11
    T.append(-fmpq(1, 2)*G1*G2*b*X*Dp*Dp)                                  # t12
    T.append(-3*q*X*p*G1*h1*h1*Dp)                                         # t13
    T.append(fmpq(3, 2)*q*p*G2*h1*b*X*Dp)                                  # t14
    T.append(fmpq(1, 2)*q*YN*(X + YN)*G1*b*A1*X*Dp)                        # t15
    T.append(-fmpq(1, 4)*q*YN*(X + YN)*G2*A1*A1*Dp)                        # t16
    acc = 0*one
    for x in T: acc += x
    return 24*acc
if __name__ == '__main__':
    t0 = time.time()
    N4 = N4of(U, V)
    print('N4 terms', len(N4), round(time.time() - t0, 1))
    d4 = N4.to_dict()
    print('min t-exp', min(int(m[2]) for m in d4))
    quo, rem = divmod(N4, t*t)
    assert len(rem) == 0
    M4 = quo
    # compare with X*M from M249.pkl
    class R_(pickle.Unpickler):
        def find_class(self, m, n): raise pickle.UnpicklingError((m, n))
    M = R_(open('M249.pkl', 'rb')).load()
    Mp = ctx.from_dict({m: fmpq(c[0], c[1]) for m, c in M.items()})
    print('M4 == X*M :', M4 == (w + z)*Mp, ' M4 terms', len(M4))
    # case 1
    Lead1 = z*12*(U - z*V)**2*w**4
    Rem1 = M4 - Lead1
    bad = 0; dens = set()
    for m, c in Rem1.to_dict().items():
        m = [int(x) for x in m]
        dens.add(int(c.q))
        ok = m[1] >= 5 or m[2] != 0 or m[3] != 0 or m[4] != 0 or m[7] != 0
        if not ok: bad += 1
    print('case 1: Rem1 terms', len(Rem1), 'bad', bad, 'denominators', sorted(dens))
    # case 2: U = z + eta (eta := variable U), V = 1
    N4b = N4of(z + U, one)
    quo, rem = divmod(N4b, t*t)
    assert len(rem) == 0
    M4b = quo
    X = w + z
    Q = w*w + (one + t*X)*e + (X + t*(z*z + e))*S
    lead3 = -12*z*S*w**4 - 24*U*w**5 + 24*q*z*(z + 1)*w**4
    Rem2 = M4b - 12*X*Q**3 - z*lead3
    bad = 0; dens = set(); cnt = [0, 0, 0]
    for m, c in Rem2.to_dict().items():
        m = [int(x) for x in m]
        dens.add(int(c.q))
        a_, b_, c_, d_, f_, g_ = m[1], m[2], m[3], m[4], m[5], m[7]
        assert m[6] == 0
        dom1 = c_ >= 1 or d_ >= 2 or (d_ >= 1 and (b_ + f_ + g_ >= 1 or a_ >= 5))
        dom2 = f_ >= 1 and (f_ >= 2 or b_ + c_ + g_ >= 1 or d_ >= 1 or a_ >= 6)
        dom3 = g_ >= 1 and (g_ >= 2 or b_ + c_ + f_ >= 1 or d_ >= 1 or a_ >= 5)
        if dom1: cnt[0] += 1
        elif dom2: cnt[1] += 1
        elif dom3: cnt[2] += 1
        else:
            bad += 1
            if bad < 10: print('   bad', m, c)
    print('case 2: M4b terms', len(M4b), 'Rem2 terms', len(Rem2), 'groups', cnt, 'bad', bad, 'denominators', sorted(dens))
    print('time', round(time.time() - t0, 1))
