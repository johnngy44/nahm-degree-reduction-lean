import pickle,sys,itertools,time,collections
src=open('/home/claude/nahm_degree_reduction_lean/tools/cen22/census.py').read().split("if __name__=='__main__':")[0]
exec(src)
bad=[]; n=0; t0=time.time()
for (u,v) in [(1,vv) for vv in range(p)]+[(0,1)]:
    for rho in range(p):
        n+=1
        try:
            S0,U0,steps,out=build(0,1,0,u,v,rho)
        except Exception as e:
            bad.append((u,v,rho,'EXC',repr(e)[:60])); continue
        if steps is None: bad.append((u,v,rho,'nosteps',str(out)[:60])); continue
        r=run(steps,S0,U0)
        if r[0]!='ok' or out is not None: bad.append((u,v,rho,r[0],str(out)[:80]))
print('fibres',n,'not-empty-or-failed',len(bad),'time',round(time.time()-t0,1))
for b in bad[:20]: print(b)
