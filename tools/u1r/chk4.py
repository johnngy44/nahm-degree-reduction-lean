"""Row U1.repeated.int: python version of the verdict `Rep14Defs.leavesOK` and of `repOK` at the
two representatives (1, 3, 5) and (4, 6, 4).

Usage: python3 -I chk4.py [leaves_rep.json]

`leaves_rep.json` holds, for each of the 686 fibres (a, b, d, B, C, r) of the representatives,
the leaves of `Elim14.solve` and of `DU14.refine4` (as [m, G], m a list of coefficients of a
polynomial in X, G a list of such polynomials, the coefficients of a polynomial in Y), computed by
a separate python mirror of `Elim14`/`DU14` that is not part of this repository. This script
mirrors the verdict only: the four norm tests (`cenChk`, `ratChk`, `quadM`), the shape checks and
`Elim14.leafOK`. Lean evaluates `repOK` itself (`Rep14C1.rep_ok1`, `Rep14C2.rep_ok2`, compiled
with `native_decide`); nothing here is assumed by the proof.
Expected: 621 fibres pass on the leaves of `solve` with no leaf linear in Y, 46 with a rational
point, 3 (the mixed fibres of `Mix14.mixEnts`) with the quadratic point, and 16 pass only on the
leaves of `refine4` (with no leaf linear in Y)."""
import collections, json, os, sys, importlib.util as u
HERE = os.path.dirname(os.path.abspath(__file__))
sp = u.spec_from_file_location('rep22', os.path.join(HERE, 'rep22.py'))
r22 = u.module_from_spec(sp); sp.loader.exec_module(r22)
P = 7
inv = lambda x: pow(x % P, 5, P)
# ---- FPoly / BPoly (as NahmDR/FPoly.lean, NahmDR/BPoly.lean) ----
def fadd(p, q):
    if len(p) < len(q): p, q = q, p
    r = list(p)
    for i, b in enumerate(q): r[i] = (r[i] + b) % P
    return r
def fsmul(c, p): return [(c * a) % P for a in p]
def fsub(p, q): return fadd(p, fsmul(P - 1, q))
def fmul(p, q):
    if not p: return []
    if not q: return [0] * len(p)
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i + j] = (r[i + j] + a * b) % P
    return r
def fzero(p): return all(a % P == 0 for a in p)
def ftr(p):
    p = [a % P for a in p]
    while p and p[-1] == 0: p.pop()
    return p
def flc(p): t = ftr(p); return t[-1] if t else 0
def fshift(k, p): return [0] * k + list(p)
def fdivmod(p, q):
    n, acc = len(p) + 1, []
    while n > 0:
        n -= 1
        p2, q2 = ftr(p), ftr(q)
        if not q2 or len(p2) < len(q2): return acc, p2
        k = len(p2) - len(q2); c = flc(p2) * inv(flc(q2)) % P
        acc = fadd(acc, fshift(k, [c])); p = fsub(p2, fshift(k, fsmul(c, q2)))
    return acc, p
def fxgcd(a, b):
    n = len(a) + len(b) + 2
    r0, s0, t0, r1, s1, t1 = a, [1], [], b, [], [1]
    while n > 0:
        n -= 1
        if fzero(r1): return r0, s0, t0
        qq, rr = fdivmod(r0, r1)
        r0, s0, t0, r1, s1, t1 = r1, s1, t1, rr, fsub(s0, fmul(qq, s1)), fsub(t0, fmul(qq, t1))
    return r0, s0, t0
def finvMod(c, m):
    r = fxgcd(c, m); return fsmul(inv(flc(r[0])), r[1])
def fmd(p, q):
    n = len(p) + 1
    while True:
        if n == 0: return ftr(p)
        n -= 1
        p2, q2 = ftr(p), ftr(q)
        if not q2 or len(p2) < len(q2): return p2
        p = fsub(p2, fshift(len(p2) - len(q2), fsmul(flc(p2) * inv(flc(q2)) % P, q2)))
def btr(A):
    A = [list(g) for g in A]
    while A and fzero(A[-1]): A.pop()
    return A
def leafOK(p):                                   # Elim14.leafOK
    G = btr(p[1]); c = G[-1] if G else []
    return (not fzero(p[0])) and fzero(fmd(fsub(fmul(c, finvMod(c, p[0])), [1]), p[0]))
def fev(p, c): return sum(x * pow(c, i, P) for i, x in enumerate(p)) % P
def fcompL(p, U):
    if not p: return []
    return fadd([p[0]], fmul(U, fcompL(p[1:], U)))
def bcompL(G, U, V):
    if not G: return []
    return fadd(fcompL(G[0], U), fmul(V, bcompL(G[1:], U, V)))
# ---- Rep14Defs ----
def pm1(z): return z % P in (1, P - 1)
def cenChk(cap, X0, Y0):
    return all(nc <= 4 or not (pm1(pow(X0, nc, P)) and pm1(pow(1 + X0, nc, P)) and pm1(pow(Y0, nc, P))
                               and pm1(pow(1 + Y0, nc, P))) for nc in range(cap + 1))
def ratChk(cap, X0, Y0, c, e):
    return all(nc + nd <= 4 or not (pm1(pow(X0, nc, P) * pow(c, nd, P)) and pm1(pow(1 + X0, nc, P) * pow(1 + c, nd, P))
                                    and pm1(pow(Y0, nc, P) * pow(e, nd, P)) and pm1(pow(1 + Y0, nc, P) * pow(1 + e, nd, P)))
               for nc in range(cap + 1) for nd in range(2))
# Mix14Defs.mixEnts: a b d B C H h0 h1 Xr Xi Yr Yi
mixEnts = [(4, 6, 4, 1, 1, 6, 340, 0, 0, 281, 0, 62), (4, 6, 4, 2, 2, 6, 340, 0, 46, 304, 46, 39),
           (4, 6, 4, 6, 6, 6, 340, 0, 244, 44, 244, 299)]
def quadM(cap, X0, Y0, M, p):
    a, b, d, B, C, H, h0, h1, Xr, Xi, Yr, Yi = M
    xr, xi, yr, yi, hh = Xr % P, Xi % P, Yr % P, Yi % P, h0 % P
    m = ftr(p[0])
    if h0 != 340 or h1 != 0 or len(m) != 3: return False
    m0, m1, m2 = m
    if m2 == 0 or m0 != m2 * (xr * xr + hh * xi * xi) % P or m1 != (-2 * m2 * xr) % P: return False
    if not fzero(fmd(bcompL(btr(p[1]), [xr, xi], [yr, yi]), [hh, 0, 1])): return False
    Pn = (xr * xr + hh * xi * xi) % P
    return cenChk(cap, X0, Y0) and all(not pm1(pow(X0, nc, P) * Pn) or nc + 2 <= 4 or 4 <= nc for nc in range(cap + 1))
def mixAt(abd, B0, C0, M):
    return tuple(x % P for x in M[:5]) == tuple(abd) + (B0, C0) and M[5] % P == r22.critZ(*abd)
def leavesOK(abd, B0, C0, L):
    cap, X0, Y0 = r22.capZ(*abd), r22.critX(*abd), r22.critY(*abd)
    if not all(leafOK(p) and len(btr(p[1])) <= 2 for p in L): return None
    live = [p for p in L if len(btr(p[1])) == 2]
    if not live: return 'centre' if cenChk(cap, X0, Y0) else None
    if len(live) > 1: return None
    p = live[0]; m = ftr(p[0]); G = btr(p[1])
    if len(m) == 2:
        c = (-m[0]) * inv(m[1]) % P
        if m[1] == 0 or fev(G[1], c) == 0: return None
        e = (-fev(G[0], c)) * inv(fev(G[1], c)) % P
        return 'rational' if ratChk(cap, X0, Y0, c, e) else None
    return 'quadratic' if any(mixAt(abd, B0, C0, M) and quadM(cap, X0, Y0, M, p) for M in mixEnts) else None
if __name__ == '__main__':
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'leaves_rep.json')
    data = json.load(open(path))
    st = collections.Counter()
    for key, v in sorted(data.items()):
        a, b, d, B, C, r = map(int, key.split(','))
        s = leavesOK((a, b, d), B, C, v['solve'])
        if s: st[('solve', s)] += 1; continue
        s4 = leavesOK((a, b, d), B, C, v['refine4'])
        st[('refine4', s4)] += 1
    for k, n in sorted(st.items(), key=str): print(n, k)
    print('fibres', sum(st.values()), 'failed', sum(n for k, n in st.items() if k[1] is None))
