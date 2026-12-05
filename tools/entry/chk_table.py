"""Check of the linear_combination identities of EntryVal.lean (table_generic, table_canon)."""
from sympy import symbols, expand
m, a, b, d, U, W, P, Q = symbols('m alpha beta delta U W P Q')
e1 = m*P - (a*U + b*W)          # e1 : m P = aU + bW
e2 = m*Q - (b*U + d*W)          # e2 : m Q = bU + dW
ok = True
def chk(name, goal, comb):
    global ok
    r = expand(goal - comb)
    if r != 0:
        ok = False
        print('FAIL', name, r)
# ---- generic
hP0 = P; hQ0 = Q; hPU = P - U; hQW = Q - W; hU = U; hW = W
chk('g1', (a*d - b**2)*U, (-d)*e1 + b*e2 + m*d*hP0 - m*b*hQ0)
chk('g2', a*U, (-1)*e1 + m*hP0 - b*hW)
chk('g3a', b*W + a*U, (-1)*e1 + m*hP0)
chk('g3b', (a*d - b**2 - m*a)*W, b*e1 - a*e2 - m*b*hP0 + m*a*hQW)
chk('g4', d*W, (-1)*e2 + m*hQ0 - b*hU)
chk('g6a', (d - m)*W, (-1)*e2 + m*hQW - b*hU)
chk('g6b', b*W - m*P, (-1)*e1 - a*hU)
chk('g7a', b*U + d*W, (-1)*e2 + m*hQ0)
chk('g7b', (a*d - b**2 - m*d)*U, (-d)*e1 + b*e2 + m*d*hPU - m*b*hQ0)
chk('g8a', (a - m)*U, (-1)*e1 + m*hPU - b*hW)
chk('g8b', b*U - m*Q, (-1)*e2 - d*hW)
hA = (a - m)*U + b*W
hB = b*U + (d - m)*W
chk('g9A', hA, (-1)*e1 + m*hPU)
chk('g9B', hB, (-1)*e2 + m*hQW)
chk('g9det', ((a - m)*(d - m) - b**2)*U, (d - m)*hA - b*hB)
chk('g9k', b*(a - m)*U + b*b*W, b*hA)
chk('g9a0', (a - m)*U, hA - b*W) # with beta = 0: uses hb0 : b = 0  -> (a-m)U = hA - W*(b - 0)
# ---- canonical (alpha = m)
e1c = m*P - (m*U + b*W)
chk('c1', (m*d - b**2)*U, (-d)*e1c + b*e2 + m*d*hP0 - m*b*hQ0)
chk('c2', m*U, (-1)*e1c + m*hP0 - b*hW)
chk('c3', m*U + b*W, (-1)*e1c + m*hP0)
chk('c4', m*P - b*W, e1c + m*hU)
chk('c5', m*P, e1c + m*hU + b*hW)
chk('c6', (d - m)*W, (-1)*e2 + m*hQW - b*hU)
chk('c7', b*W, (-1)*e1c + m*hPU)
print('all identities OK' if ok else 'SOME FAILED')
