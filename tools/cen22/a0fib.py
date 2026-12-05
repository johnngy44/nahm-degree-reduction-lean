import pickle,sys,itertools,time,collections
src=open('census.py').read().split("if __name__=='__main__':")[0]
exec(src)
res={}
for (u,v) in [(0,1),(1,6)]:
    for rho in range(p):
        try:
            S0,U0,steps,out=build(0,1,0,u,v,rho)
        except Exception as e:
            print((u,v,rho),'EXC',repr(e)); continue
        if steps is None:
            print((u,v,rho),'no steps:',out); continue
        r=run(steps,S0,U0)
        ok = r[0]=='ok'
        S=r[1] if ok else None
        print((u,v,rho),'check',r[0], 'out',out, 'one in S', (one in S) if ok else None, 'nsteps',len(steps), 'maxterms',max(len(g) for st in steps for g in st[1]) if steps else 0)
