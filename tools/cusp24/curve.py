"""Series of F_j along the cusp curve modulo 49 (my own implementation; taylor.pkl is my own file)."""
import pickle, numpy as np
M = 49
NT = 30
TAY = pickle.load(open('/home/claude/part39/taylor.pkl', 'rb'))
INV = {x: pow(x, -1, M) for x in range(M) if x % 7}
# group monomials: for (j, n): arrays of exponents (al, be, ga, B, C), (eh, eD) group index, coeff mod 49
GRP = {}
for j in TAY:
    for n in TAY[j]:
        ex = []; co = []; key = []
        for m, (p, q) in TAY[j][n].items():
            c = (p % M) * INV[q % M] % M
            if c == 0:
                continue
            ex.append((m[1], m[2], m[3], m[5], m[6])); co.append(c); key.append((m[0], m[4]))
        keys = sorted(set(key))
        kid = {kk: i for i, kk in enumerate(keys)}
        GRP[(j, n)] = (np.array(ex, dtype=np.int64), np.array(co, dtype=np.int64),
                       np.array([kid[kk] for kk in key], dtype=np.int64), keys)
POW = np.zeros((M, 16), dtype=np.int64)
for x in range(M):
    for e in range(16):
        POW[x, e] = pow(x, e, M)

def smul(a, b):
    return np.convolve(a, b)[:NT] % M

def scal(j, n, al, be, ga, B, C):
    ex, co, kidx, keys = GRP[(j, n)]
    v = co * POW[al, ex[:, 0]] % M * POW[be, ex[:, 1]] % M * POW[ga, ex[:, 2]] % M * POW[B, ex[:, 3]] % M * POW[C, ex[:, 4]] % M
    out = np.zeros(len(keys), dtype=np.int64)
    np.add.at(out, kidx, v)
    return out % M, keys

def qpoly(al, be, ga, k):
    """Q = q / 7^k modulo 49 as integer coefficient list [c0..c3] (al, be, ga integers)."""
    p = 7 ** k
    a, b, d = p * al, 1 + p * be, p * ga
    c3 = d * (d - 1); c2 = -b * b * (b + 2 * d - 1); c1 = b ** 3 * (2 * a - 1 + b); c0 = -b ** 3 * a * (a - 1)
    cs = [c0, c1, c2, c3]
    assert all(c % p == 0 for c in cs)
    return [(c // p) % M for c in cs]

def run(al, be, ga, B, C, rho, k, H):
    """al, be, ga, B, C, rho: integers mod 49; returns dict j -> series of F_j on the curve (j = 1..4), h*, delta."""
    Q = qpoly(al, be, ga, k)
    hs = [h for h in range(M) if h % 7 == H and sum(Q[i] * h ** i for i in range(4)) % M == 0]
    assert len(hs) == 1, hs
    hst = hs[0]
    hser = np.zeros(NT, dtype=np.int64); hser[0] = hst; hser[1] = 1
    hp = [np.zeros(NT, dtype=np.int64)]; hp[0][0] = 1
    for e in range(1, 26):
        hp.append(smul(hp[-1], hser))
    sc = {}
    for j in range(1, 5):
        tot = {}
        for n in ((2 * j, 2 * j + 1) if k == 1 else (2 * j,)):
            v, keys = scal(j, n, al, be, ga, B, C)
            f = 1 if n == 2 * j else 7
            for val, kk in zip(v, keys):
                tot[kk] = (tot.get(kk, 0) + f * int(val)) % M
        sc[j] = tot
    sc[1][(3, 3)] = (sc[1].get((3, 3), 0) - rho) % M
    # P_m(t): coefficient of delta^m in F_1
    def coef(j):
        P = {}
        for (eh, eD), val in sc[j].items():
            if val:
                P[eD] = (P.get(eD, np.zeros(NT, dtype=np.int64)) + val * hp[eh]) % M
        return P
    P1 = coef(1)
    assert P1[1][0] % 7 != 0, 'dF1/ddelta not a unit'
    # inverse series of P1[1]
    one = np.zeros(NT, dtype=np.int64); one[0] = 1
    inv = np.zeros(NT, dtype=np.int64); inv[0] = INV[int(P1[1][0])]
    for _ in range(6):
        inv = smul(inv, (2 * one - smul(P1[1], inv)) % M)
    assert np.array_equal(smul(P1[1], inv), one)
    dl = np.zeros(NT, dtype=np.int64)
    for _ in range(NT):
        acc = P1.get(0, np.zeros(NT, dtype=np.int64)).copy()
        dp = smul(dl, dl)
        for m in range(2, max(P1) + 1):
            if m in P1:
                acc = (acc + smul(P1[m], dp)) % M
            dp = smul(dp, dl)
        new = (-smul(acc, inv)) % M
        if np.array_equal(new, dl):
            break
        dl = new
    else:
        raise RuntimeError('no convergence')
    dpw = [one]
    for e in range(1, 12):
        dpw.append(smul(dpw[-1], dl))
    F = {}
    for j in range(1, 5):
        acc = np.zeros(NT, dtype=np.int64)
        P = coef(j)
        for m, ser in P.items():
            acc = (acc + smul(ser, dpw[m])) % M
        F[j] = acc
    return F, hst, dl

if __name__ == '__main__':
    import sys
    H, g = 2, 1
    F, hst, dl = run(g * H * H % 7, g * H % 7, g, 3, 5, 2, 1, H)
    print('h*', hst, 'delta', dl[:8])
    for j in range(1, 5):
        print(j, F[j][:2 * j].tolist(), '|', F[j][2 * j:2 * j + 14].tolist())
