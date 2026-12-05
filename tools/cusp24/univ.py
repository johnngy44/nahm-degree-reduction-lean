import pickle, random
from fractions import Fraction
K = pickle.load(open('kappa.pkl','rb'))
p = (1 << 61) - 1
def ev(d, vals):
    s = 0
    for m, (a, b) in d.items():
        t = int(a) % p * pow(int(b), -1, p) % p
        for e, v in zip(m, vals):
            if e: t = t * pow(v, e, p) % p
        s = (s + t) % p
    return s
def ratrec(x):
    # rational reconstruction mod p
    r0, r1, s0, s1 = p, x, 0, 1
    while r1 * r1 * 2 > p:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    return Fraction(int(r1), int(s1))
random.seed(1)
res = {}
for trial in range(3):
    while True:
        al, be, ga, B, C = [random.randrange(1, p) for _ in range(5)]
        # root of Q = -ga h^3 - (be+2ga) h^2 + (2al+be) h + al : choose h, al random and solve for be (linear)
        hh = random.randrange(2, p)
        # Q linear in be: be*(-h^2 + h) + (-ga h^3 - 2 ga h^2 + 2 al h + al) = 0
        den = (-hh*hh + hh) % p
        be = (-(-ga*hh**3 - 2*ga*hh*hh + 2*al*hh + al)) * pow(den, -1, p) % p
        break
    vals = (hh, al, be, ga, 0, B, C)
    hE = ev(K[(1,1)], vals) * 24 % p
    for (j, m), d in sorted(K.items()):
        if m <= j:
            v = ev(d, vals) * pow(hE, -m, p) % p
            res.setdefault((j, m), []).append(v)
for k_, v in sorted(res.items()):
    same = len(set(v)) == 1
    print(k_, 'universal' if same else 'NOT universal', ratrec(v[0]) if same else '')
