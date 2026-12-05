"""Load a pickle written by the scripts of this repository (dicts of tuples of ints) with every
class lookup refused, so that a tampered file cannot run code."""
import pickle
class _NoClasses(pickle.Unpickler):
    def find_class(self, module, name):
        raise pickle.UnpicklingError('blocked %s.%s' % (module, name))
def load(path):
    with open(path, 'rb') as f:
        return _NoClasses(f).load()
