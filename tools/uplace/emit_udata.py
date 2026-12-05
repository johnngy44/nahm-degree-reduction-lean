import pickle, textwrap
data = pickle.load(open('split_strings.pkl','rb'))
def lit(name, s, doc):
    # split long strings into lines with backslash continuation
    terms = s.split(';')
    lines = []; cur = ''
    for t in terms:
        piece = t + ';'
        if len(cur) + len(piece) > 90:
            lines.append(cur); cur = piece
        else:
            cur += piece
    lines.append(cur)
    lines[-1] = lines[-1].rstrip(';')
    body = '\\\n    '.join(lines)
    return f'/-- {doc} -/\ndef {name} : QPoly := ofString 6\n  "{body}"\n'
out = []
p1 = sorted([k for k in data if k[0]=='P1'], key=lambda k:(k[1],k[2]))
p2 = sorted([k for k in data if k[0]=='P2'], key=lambda k:(k[1],k[2]))
for k in p1:
    n = len(data[k].split(';'))
    out.append(lit(f'P1_{k[1]}{k[2]}', data[k], f'The coefficient of `B^{k[1]} C^{k[2]}` in `Ψ₁` ({n} terms).'))
for k in p2:
    n = len(data[k].split(';'))
    out.append(lit(f'P2_{k[1]}{k[2]}', data[k], f'The coefficient of `B^{k[1]} C^{k[2]}` in `Ψ₂` ({n} terms).'))
for nm in ['R30','R03']:
    n = len(data[(nm,)].split(';'))
    out.append(lit(nm, data[(nm,)], f'`({"[B³]" if nm=="R30" else "[C³]"}Ψ₂ - main)/h` ({n} terms).'))
L1 = ', '.join(f'({k[1]}, {k[2]}, P1_{k[1]}{k[2]})' for k in p1)
L2 = [(k[1],k[2]) for k in p2]
def lst(pairs): return ', '.join(f'({a}, {c}, P2_{a}{c})' for a,c in pairs)
L2s = lst([(3,0)] + [p for p in L2 if p!=(3,0)])
L2B = lst([p for p in L2 if p!=(3,0)])
L2C = lst([p for p in L2 if p!=(0,3)])
open('udata_body.lean','w').write('\n'.join(out))
open('udata_lists.txt','w').write(f'L1|{L1}\nL2|{L2s}\nL2B|{L2B}\nL2C|{L2C}\n')
print(L1); print(L2s); print(L2B); print(L2C)
print(sum(len(x) for x in out))
