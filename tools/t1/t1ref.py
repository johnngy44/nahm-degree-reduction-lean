"""Reference mirror of NahmDR/T1Defs.lean (my own code). Usage: python3 -I t1ref.py J [K]
J in 1..4: whole polynomial; J = 5: per q-chunk op counts, partition into K parts (written to parts5.json)."""
import os, sys, time, collections, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import safe_load as safe
import qmirror as Q
from qmirror import *
D = safe.load(os.environ.get('UNIV5ALL', 'univ5all.pkl'))
NV = 30
tv = lambda i: var(NV, i)
dSub = sub(mul(tv(5), tv(3)), mul(tv(4), tv(4)))
origT = [(8 + k, evalPQ(NV, k, tv(1))) for k in range(11)] + [(5, add(tv(0), tv(1)))]
starT = ([(4, neg(mul(tv(4), tv(0)))), (6, sub(const(NV, Fraction(1, 2)), mul(tv(6), tv(0)))),
          (7, add(tv(7), mul(mul(tv(4), tv(6)), tv(0))))] +
         [(8 + k, evalPQ(NV, k, sub(const(NV, -1), tv(1)))) for k in range(11)] +
         [(5, neg(add(tv(0), tv(1)))), (3, sub(tv(3), mul(mul(tv(4), tv(4)), tv(0))))])
dStar = sub(mul(mul(tv(4), tv(4)), mul(tv(0), tv(1))), mul(add(tv(0), tv(1)), tv(3)))
corr1 = mul(pow_(NV, dStar, 3), sub(const(NV, Fraction(1, 24)), smul(Fraction(1, 2), mul(mul(tv(6), tv(6)), tv(0)))))
def revMon(N, m): return (N - m[0], N - m[1]) + m[2:]
def revOKm(N, m): return len(m) >= 2 and m[0] <= N and m[1] <= N
def revT(N, p): return normalize([(revMon(N, m), c) for m, c in p])
def seqOK(L):
    for idx, (i, s) in enumerate(L):
        for (k, _) in L[idx + 1:]:
            if k == i: return False
            if any(m[k] != 0 for m, c in s): return False
    return True
def t1Chk(j, P):
    R = substVar(2, dSub, normalize(P))
    o = substAll(origT, R); s = substAll(starT, R)
    return all(revOKm(3 * j, m) for m, c in o) and not sub(s, smul((-1) ** j, revT(3 * j, o))), len(o), len(s)
def t1Chk1(P):
    R = substVar(2, dSub, normalize(P))
    o = substAll(origT, R); s = substAll(starT, R)
    return all(revOKm(3, m) for m, c in o) and not sub(s, add(neg(revT(3, o)), corr1)), len(o), len(s)
if __name__ == '__main__':
    print('seqOK origT', seqOK(origT), 'starT', seqOK(starT))
    J = int(sys.argv[1]); t0 = time.time()
    P = fromdict(D[J])
    if J <= 4:
        r = t1Chk1(P) if J == 1 else t1Chk(J, P)
        print('j', J, 'check', r, 'ops %.3g' % (Q.OPS['merge'] + Q.OPS['mulmon']), '%.1fs' % (time.time() - t0))
    else:
        K = int(sys.argv[2])
        chunks = collections.defaultdict(list)
        for m, cc in P: chunks[m[19:30]].append((m, cc))
        cost = {}; allok = True
        for key, part in chunks.items():
            b = Q.OPS['merge'] + Q.OPS['mulmon']
            ok, lo, ls = t1Chk(5, part)
            allok &= ok
            cost[key] = Q.OPS['merge'] + Q.OPS['mulmon'] - b
        print('j 5 all chunks ok', allok, 'total ops %.3g' % sum(cost.values()), '%.1fs' % (time.time() - t0))
        bins = [[] for _ in range(K)]; load = [0] * K
        for key in sorted(cost, key=lambda k: -cost[k]):
            i = min(range(K), key=lambda i: load[i]); bins[i].append(list(key)); load[i] += cost[key]
        print('loads %s' % ['%.3g' % x for x in load])
        json.dump({'K': K, 'bins': bins, 'load': load}, open('parts5.json', 'w'))
