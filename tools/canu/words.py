# canonical residues (1,b,d), b != 0, (b,d) != (6,1): coverage, words to regular residues in S,J,T1
p = 7
def inv(x): return pow(x, p-2, p)
def det(v): a,b,d = v; return (a*d - b*b) % p
def disc3(c3,c2,c1,c0):
    return (c2*c2*c1*c1 + 18*c3*c2*c1*c0 - 4*c3*c1**3 - 4*c2**3*c0 - 27*c3*c3*c0*c0) % p
def regular(v):
    a,b,d = v
    D = det(v)
    prod = b*(a-1)*(d-1)*(D-a)*(D-d)*(D-a-d+1)
    c3 = d*(d-1); c2 = b*(b+2*d-1); c1 = b*(2*a-1+b); c0 = a*(a-1)
    return (prod * disc3(c3,c2,c1,c0)) % p != 0
def S(v): a,b,d=v; return (d,b,a)
def J(v): a,b,d=v; return ((1-a)%p, (-b)%p, (1-d)%p)
def T(v):
    a,b,d=v
    if a % p == 0: return None
    ai = inv(a)
    return ((1-ai)%p, (-b*ai)%p, (det(v)*ai)%p)
moves = {'S':S,'J':J,'T':T}
from collections import deque
def bfs(v):
    seen={v:''}
    q=deque([v])
    while q:
        u=q.popleft()
        if regular(u): return seen[u], u
        for c,f in moves.items():
            w=f(u)
            if w is None or w in seen: continue
            seen[w]=seen[u]+c
            q.append(w)
    return None
canon=[(1,b,d) for b in range(1,7) for d in range(7) if (b,d)!=(6,1)]
print(len(canon))
res={}
for v in canon:
    r=bfs(v)
    res[v]=r
    print(v, r)
