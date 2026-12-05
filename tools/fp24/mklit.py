import json, sys
def lst(d):
    out=[]
    for e,(a,b) in d.items():
        c=(a*pow(b,-1,7))%7
        if c: out.append((int(e)+50,c))
    return sorted(out)
def fmt(L): return "["+", ".join("(%d, %d)"%x for x in L)+"]"
def gen(cases, lindir, names):
    res={n:{} for n in names}
    for c in cases:
        lin=json.load(open('%s/lin%d.json'%(lindir,c))); kb=json.load(open('%s/kbar%d.json'%(lindir,c)))
        for i in range(4):
            for n,k in zip(names[:4],['n','La','Lb','LR']):
                res[n][(c,i)]=lst(lin[i].get(k,{}))
            res[names[4]][(c,i)]=lst(kb[i])
    return res
if __name__=="__main__":
    # sanity check against the boundary-pair literals (z = -1, stored as 6)
    import re
    d=sys.argv[1]
    r=gen([6],d,['litN','litLa','litLb','litLR','litK'])
    src=open('/home/claude/nahm_degree_reduction_lean/NahmDR/BP24Lit.lean').read()
    ok=True
    for n in r:
        blk=src.split("def %s "%n)[1].split("| _, _")[0]
        for i in range(4):
            line=[l for l in blk.split("\n") if l.strip().startswith("| 1, %d =>"%i)][0].split("=>")[1].strip()
            ok&=(line==fmt(r[n][(6,i)]))
    print("matches BP24Lit (z = -1):",ok)
