"""Compare the Lean-mirror definition of lambda_j with the reference implementation, exactly."""
import random, sys
from fractions import Fraction as F
import flint
import lean_mirror as M
import reference_psi_flint as R
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)
J = int(sys.argv[2]) if len(sys.argv) > 2 else 5
one = lambda v: R.CTX.from_dict({(0,) * 7: flint.fmpq(v.numerator, v.denominator)})
rnd = lambda: F(random.randint(-9, 9), random.randint(1, 5))
ok = True
for trial in range(4):
    while True:
        a, b, d, B, C, X, Y = (rnd() for _ in range(7))
        if M.hessDet(a, b, d, X, Y) != 0: break
    ref = R.psi(J, a_=one(a), b_=one(b), d_=one(d), B_=one(B), C_=one(C), X_=one(X), Y_=one(Y))
    for j in range(1, J + 1):
        rv = ref[j - 1]
        rv = F(0) if rv.is_zero() else F(int(rv.coeffs()[0].p), int(rv.coeffs()[0].q))
        mv = M.Psi(a, b, d, B, C, X, Y, j)
        same = (rv == mv); ok &= same
        print(f"point {trial}: (a,b,d,B,C,X,Y)=({a},{b},{d},{B},{C},{X},{Y})  Psi_{j}: {'agree' if same else 'DIFFER'}")
print("ALL AGREE" if ok else "MISMATCH")
assert ok
