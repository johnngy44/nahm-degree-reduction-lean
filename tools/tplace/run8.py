import sys,time,pickle
sys.path.insert(0,'.')
from fpsi import *
K=Ctx(['z1','z2','X','Y','h','t','B','C'])
z1,z2,X,Y,h,t,B,C=K.ctx.gens()
J=int(sys.argv[1])
t0=time.time()
P=PsiL(K,K.const(1),-h,t,B,C,X,Y,J)
print('time',time.time()-t0,[len(p) for p in P])
pickle.dump([{k:(int(v.p),int(v.q)) for k,v in p.to_dict().items()} for p in P],open(f'psi8_{J}.pkl','wb'))
