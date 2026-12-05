import pickle, flint
class R(pickle.Unpickler):
    def find_class(self, m, n):
        if m.startswith('flint') and n in ('fmpz', 'fmpq', '__newobj__'):
            import importlib; return getattr(importlib.import_module(m), n)
        raise pickle.UnpicklingError((m, n))
def load(p): return R(open(p, 'rb')).load()
