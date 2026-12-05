"""Pure-Python mirror of NahmDR.QPoly (add/mul/substVar/hornerL/substAll), with operation counts.
Polynomials: lists of (mon tuple, Fraction), sorted strictly decreasing (lex), no zero coefficients."""
from fractions import Fraction
OPS = {'merge': 0, 'mulmon': 0}
def add(p, q):
    OPS['merge'] += len(p) + len(q)
    i = j = 0; out = []
    lp, lq = len(p), len(q)
    while i < lp and j < lq:
        m, c = p[i]; m2, c2 = q[j]
        if m > m2: out.append(p[i]); i += 1
        elif m < m2: out.append(q[j]); j += 1
        else:
            s = c + c2
            if s: out.append((m, s))
            i += 1; j += 1
    if i < lp: out.extend(p[i:])
    if j < lq: out.extend(q[j:])
    return out
def mulMon(a, b):
    return tuple(x + y for x, y in zip(a, b)) if len(a) == len(b) else (
        tuple(x + y for x, y in zip(a, b)) + (a[len(b):] if len(a) > len(b) else b[len(a):]))
def mulTerm(m, c, q):
    OPS['mulmon'] += len(q)
    return [(mulMon(m, t), c * tc) for t, tc in q]
def mul(p, q):
    acc = []
    for m, c in reversed(p):
        acc = add(mulTerm(m, c, q), acc)
    return acc
def const(n, c):
    return [] if c == 0 else [((0,) * n, Fraction(c))]
def var(n, i):
    return [((0,) * i + (1,) + (0,) * (n - i - 1), Fraction(1))]
def smul(c, p):
    return [] if c == 0 else mulTerm((), Fraction(c), p)
def neg(p): return smul(-1, p)
def sub(p, q): return add(p, neg(q))
def pow_(n, p, k):
    acc = const(n, 1)
    for _ in range(k): acc = mul(acc, p)
    return acc
def groupAt(i, k, p):
    return [(m[:i] + (0,) + m[i + 1:], c) for m, c in p if m[i] == k]
def maxExp(i, p):
    return max((m[i] for m, c in p), default=0)
def hornerL(u, gs):
    acc = []
    for g in reversed(gs):
        acc = add(g, mul(u, acc))
    return acc
def substVar(i, s, p):
    return hornerL(s, [groupAt(i, k, p) for k in range(maxExp(i, p) + 1)])
def substAll(L, p):
    for i, s in L: p = substVar(i, s, p)
    return p
def pnc(k):
    c = [0, 1]
    for _ in range(k):
        dc = [i * c[i] for i in range(1, len(c))]
        n = [0] * (len(dc) + 2)
        for i, v in enumerate(dc): n[i + 1] += v; n[i + 2] += v
        c = n
    return c
def hornerQ(nv, u, cs):
    acc = []
    for c in reversed(cs):
        acc = add(const(nv, c), mul(u, acc))
    return acc
def evalPQ(nv, k, u): return hornerQ(nv, u, pnc(k))
def normalize(p):
    d = {}
    for m, c in p: d[m] = d.get(m, 0) + c
    return sorted(((m, c) for m, c in d.items() if c), reverse=True)
def fromdict(P):
    return sorted(((m, Fraction(n, d)) for m, (n, d) in P.items()), reverse=True)
