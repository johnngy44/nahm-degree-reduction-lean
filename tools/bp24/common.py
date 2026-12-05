import pickle
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
def load(path):
    with open(path,'rb') as f: return R_(f).load()
