import sys, time, pickle
sys.path.insert(0, '/home/claude/nahm_degree_reduction_lean/tools')
import reference_psi_flint as RP
t0=time.time()
P = RP.psi(4)
print([len(p) for p in P], f'{time.time()-t0:.0f}s')
pickle.dump([{tuple(int(e) for e in m): (int(c.p), int(c.q)) for m,c in zip(p.monoms(), p.coeffs())} for p in P], open('psi4.pkl','wb'))
