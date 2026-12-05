# Bezout certificates A q + B q' = F^N over F7 for the 39 simple canonical residues (1,b,d)
p = 7
def trim(f):
    f = [c % p for c in f]
    while f and f[-1] == 0: f.pop()
    return f
def add(f, g):
    n = max(len(f), len(g))
    return trim([(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)])
def mul(f, g):
    if not f or not g: return []
    r = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g): r[i + j] += a * b
    return trim(r)
def scal(c, f): return trim([c * x for x in f])
def sub(f, g): return add(f, scal(p - 1, g))
def inv(a): return pow(a, p - 2, p)
def divmod_(f, g):
    f = trim(f); g = trim(g); q = []
    if not g: raise ZeroDivisionError
    q = [0] * max(1, len(f) - len(g) + 1)
    ig = inv(g[-1])
    while len(f) >= len(g) and f:
        c = f[-1] * ig % p; k = len(f) - len(g); q[k] = (q[k] + c) % p
        f = sub(f, [0] * k + scal(c, g))
    return trim(q), f
def egcd(f, g):
    # returns (gcd monic, u, v) with u f + v g = gcd
    r0, r1 = trim(f), trim(g)
    s0, s1 = [1], []
    t0, t1 = [], [1]
    while r1:
        q, r = divmod_(r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, sub(s0, mul(q, s1))
        t0, t1 = t1, sub(t0, mul(q, t1))
    if not r0: return [], s0, t0
    c = inv(r0[-1])
    return scal(c, r0), scal(c, s0), scal(c, t0)
def qL(b, d): return [0, b**3 * (1 + b) % 7, 6 * b * b * (b + 2 * d + 6) % 7, d * (d + 6) % 7]
def dqL(b, d):
    q = qL(b, d); return [q[1], 2 * q[2] % 7, 3 * q[3] % 7]
def FL(b, d): return mul(mul(mul([0, 1], [6, 1]), [b * b % 7, 6 * d % 7]), [b * b % 7, (1 + 6 * d) % 7])
def fpow(f, n):
    r = [1]
    for _ in range(n): r = mul(f, r)
    return r
simple = []
cert = {}
for b in range(1, 7):
    for d in range(7):
        if (b, d) in [(6, 1), (3, 5), (5, 6)]: continue
        q = trim(qL(b, d)); dq = trim(dqL(b, d)); F = FL(b, d)
        g, u, v = egcd(q, dq)
        # find N
        for N in range(0, 6):
            FN = fpow(F, N)
            qq, r = divmod_(FN, g)
            if not r:
                break
        else:
            raise Exception((b, d))
        A = mul(qq, u); B = mul(qq, v)
        # reduce: A q + B dq = FN; check
        assert add(mul(A, q), mul(B, dq)) == fpow(F, N), (b, d)
        cert[(b, d)] = (N, A, B)
        simple.append((b, d))
print(len(simple))
for k, v in cert.items(): print(k, v)
