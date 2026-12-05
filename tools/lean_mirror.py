"""Line-by-line Python mirror of the Lean definitions in NahmDR/Coefficients.lean.

Every function here has the same name, arguments and formula as its Lean counterpart, over exact
rationals (Fraction), with polynomials in z = (z1, z2) represented as {(e1, e2): coefficient}.
test_mirror.py compares lam/Psi computed this way with the independent reference implementation
(reference_psi_flint.py, the code used for the paper's companion note). Agreement at random rational
points for j = 1..5 is evidence that the Lean definition transcribes Section 3 correctly; it is not a
proof, and the Lean file must still be compiled and reviewed."""
from fractions import Fraction as F
from math import factorial

def bernoulli(n):                       # Mathlib's `bernoulli`: B_1 = -1/2
    Bn = [F(1)]
    for m in range(1, n + 1):
        Bn.append(-sum(F(factorial(m + 1), factorial(k) * factorial(m + 1 - k)) * Bn[k] for k in range(m)) / (m + 1))
    return Bn[n]

# Pn : N -> Polynomial Z,  P0 = u,  P_{n+1} = u (1 + u) P_n'   (coefficient lists, index = power of u)
def Pn(n):
    p = [0, 1]
    for _ in range(n):
        dp = [k * p[k] for k in range(1, len(p))]
        q = [0] * (len(dp) + 2)
        for k, c in enumerate(dp): q[k + 1] += c; q[k + 2] += c
        p = q
    return p

def evalP(k, u):
    return sum(c * u**i for i, c in enumerate(Pn(k)))

def padd(p, q, c=1):
    out = dict(p)
    for k, v in q.items(): out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v != 0}

def pmul(p, q):
    out = {}
    for (i1, k1), u in p.items():
        for (i2, k2), v in q.items():
            out[(i1 + i2, k1 + k2)] = out.get((i1 + i2, k1 + k2), 0) + u * v
    return {k: v for k, v in out.items() if v != 0}

# def U (B C X Y : F) (n : ℕ)
def U(B, C, X, Y, n):
    acc = {}
    for j in range((n + 2) // 2 + 1):           # range ((n + 2) / 2 + 1)
        e = n + 2 - 2 * j                        # n + 2 - 2 * j  (natural subtraction, never truncates here)
        c = bernoulli(j) * (-1)**e / (factorial(j) * factorial(e))
        term = padd({(e, 0): evalP(n - j, X)}, {(0, e): evalP(n - j, Y)})
        acc = padd(acc, {k: c * v for k, v in term.items()})
    acc = {k: -v for k, v in acc.items()}
    if n == 1:
        acc = padd(acc, {(1, 0): B, (0, 1): C}, -1)
    return acc

# Cauchy product, unit sequence, powers: sequences are Python functions N -> R, memoised per n
def cauchy(f, g, mul, add, zero):
    memo = {}                                    # memoisation only; the formula is unchanged
    def h(n):
        if n not in memo: memo[n] = _sum([mul(f(k), g(n - k)) for k in range(n + 1)], add, zero)
        return memo[n]
    return h

def _sum(xs, add, zero):
    out = zero
    for x in xs: out = add(out, x)
    return out

def cpow(f, k, mul, add, zero, one):
    if k == 0:
        return lambda n: one if n == 0 else zero
    prev = cpow(f, k - 1, mul, add, zero, one)
    return cauchy(prev, f, mul, add, zero)

# def expSeq (f) : ℕ → MvPolynomial = fun n => ∑ k ∈ range (n+1), C (k!)⁻¹ * cpow f k n
def expSeq(f, n):
    fm = {}
    def g(m):                                    # memoised copy of f
        if m not in fm: fm[m] = f(m)
        return fm[m]
    return _sum([{kk: F(1, factorial(k)) * v for kk, v in cpow(g, k, pmul, padd, {}, {(0, 0): F(1)})(n).items()}
                 for k in range(n + 1)], padd, {})

# def moment (s11 s12 s22 : F) (i k : ℕ)
def moment(s11, s12, s22, i, k):
    tot = F(0)
    for m in range(min(i, k) + 1):
        if (i - m) % 2 == 0 and (k - m) % 2 == 0:
            p, q = (i - m) // 2, (k - m) // 2
            tot += F(factorial(i) * factorial(k), factorial(p) * factorial(q) * factorial(m) * 2**(p + q)) \
                   * s11**p * s22**q * s12**m
    return tot

def wick(s11, s12, s22, p):
    return sum((c * moment(s11, s12, s22, e1, e2) for (e1, e2), c in p.items()), F(0))

def hessDet(a, b, d, X, Y):
    return (a + X) * (d + Y) - b**2

def Tcoeff(a, b, d, B, C, X, Y, j):
    D = hessDet(a, b, d, X, Y)
    f = lambda n: {} if n == 0 else U(B, C, X, Y, n)
    return wick((d + Y) / D, -b / D, (a + X) / D, expSeq(f, 2 * j))

# def logSeq (u : ℕ → F) : ℕ → F := fun n => ∑ k ∈ range (n+1), if k = 0 then 0 else (-1)^(k+1)/k * cpow u k n
def logSeq(u, n):
    tot = F(0)
    for k in range(n + 1):
        if k == 0: continue
        tot += F((-1)**(k + 1), k) * cpow(u, k, lambda x, y: x * y, lambda x, y: x + y, F(0), F(1))(n)
    return tot

def lam(a, b, d, B, C, X, Y, j):
    T = {}
    def u(k):
        if k == 0: return F(0)
        if k not in T: T[k] = Tcoeff(a, b, d, B, C, X, Y, k)
        return T[k]
    return logSeq(u, j)

def Psi(a, b, d, B, C, X, Y, j):
    return hessDet(a, b, d, X, Y)**(3 * j) * lam(a, b, d, B, C, X, Y, j)
