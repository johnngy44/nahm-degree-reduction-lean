"""Row U1.repeated.int: python mirror of Rep14Defs.poleOK22 (capChk, a critical root, and the
norm test cenChk at the centre letters).  Expected: True."""
import importlib.util as u, io, contextlib
import os
sp = u.spec_from_file_location('r22', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rep22.py'))
with contextlib.redirect_stdout(io.StringIO()):
    r = u.module_from_spec(sp); sp.loader.exec_module(r)
pm1 = lambda z: z % 7 in (1, 6)
def cenChk(cap, X0, Y0):
    return all(nc <= 4 or not (pm1(pow(X0, nc, 7)) and pm1(pow(1 + X0, nc, 7)) and pm1(pow(Y0, nc, 7)) and pm1(pow(1 + Y0, nc, 7))) for nc in range(cap + 1))
print(all(r.capChk(*t) and bool(r.critL(*t)) and cenChk(r.capZ(*t), r.critX(*t), r.critY(*t)) for t in r.rep22))
