"""Prototype of the census computation in J5 (second-order jets in 5 symbols) over Z/343 (my own code).
Mirrors the planned Lean computation (Img14 lists, Const14 constants mod 49, divided form, Weierstrass rounds)."""
import itertools
M = 343
Q = [(i, j) for i in range(5) for j in range(i, 5)]
QI = {ij: 6 + k for k, ij in enumerate(Q)}
def jc(c): v = [0] * 21; v[0] = c % M; return tuple(v)
def je(i): v = [0] * 21; v[1 + i] = 1; return tuple(v)
Z, ONE = jc(0), jc(1)
def jadd(x, y): return tuple((a + b) % M for a, b in zip(x, y))
def jsub(x, y): return tuple((a - b) % M for a, b in zip(x, y))
def jneg(x): return tuple((-a) % M for a in x)
def jsc(k, x): return tuple((k * a) % M for a in x)
def jmul(x, y):
    c, cp = x[0], y[0]
    out = [c * cp]
    for i in range(5): out.append(c * y[1 + i] + cp * x[1 + i])
    for (i, j) in Q:
        k = QI[(i, j)]
        t = c * y[k] + cp * x[k] + (x[1 + i] * y[1 + j] if i == j else x[1 + i] * y[1 + j] + x[1 + j] * y[1 + i])
        out.append(t)
    return tuple(a % M for a in out)
def jinv(x):
    c = x[0]; ci = pow(c, -1, M)
    # (c(1+t))^{-1} = ci (1 - t + t^2), t = x/c - 1 (no constant part)
    t = jsub(jsc(ci, x), ONE)
    r = jsc(ci, jadd(jsub(ONE, t), jmul(t, t)))
    assert jmul(x, r) == ONE
    return r
def jpow(x, n):
    r = ONE
    for _ in range(n): r = jmul(r, x)
    return r
def ev(x, u):
    lin = sum(x[1 + i] * u[i] for i in range(5)); quad = sum(x[QI[(i, j)]] * u[i] * u[j] for (i, j) in Q)
    return (x[0] + 7 * lin + 49 * quad) % M
# lists of length N (truncated power series)
def lC(N, c): return [c] + [Z] * (N - 1)
def ladd(a, b): return [jadd(x, y) for x, y in zip(a, b)]
def lsub(a, b): return [jsub(x, y) for x, y in zip(a, b)]
def lmul(N, a, b):
    return [ (lambda n: __import__('functools').reduce(jadd, [jmul(a[i], b[n - i]) for i in range(n + 1) if i < len(a) and n - i < len(b)], Z))(n) for n in range(N)]
def lscale(c, a): return [jmul(c, x) for x in a]
def linv(N, a, ui):
    # psi_0 = ui, psi_{n+1} = -ui * sum_{i<n+1} a_{i+1} psi_{n-i}
    ps = [ui]
    for n in range(N - 1):
        s = Z
        for i in range(n + 1): s = jadd(s, jmul(a[i + 1], ps[n - i]))
        ps.append(jneg(jmul(ui, s)))
    return ps
def lpow(N, a, e):
    r = lC(N, ONE)
    for _ in range(e): r = lmul(N, r, a)
    return r
def chooseR(c, n, inv):
    if n == 0: return ONE
    return jmul(inv[n], jmul(c, chooseR(jsub(c, ONE), n - 1, inv)))
def lBs(N, e, kap, inv):
    return [jmul(chooseR(e, n, inv), jpow(kap, n)) for n in range(N)]
INV = [None] + [jc(pow(j, -1, M)) for j in range(1, 7)]
