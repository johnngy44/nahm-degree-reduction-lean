import NahmDR.Cen22Defs

/-!
# The leading census: a look at some fibres

Not part of the proof. `statsOf` prints, for the first 112 fibres with `ā = 0` (the matrix
residues `(0, 2; 2, 0)` and `(0, 2; 2, 5)`, all directions and all `ρ`), the numbers of fibres
with no residue point, with one point, and of curve fibres, followed by the numbers of fibres
whose derivation was not found, was rejected, or ended wrongly, and the list of those fibres.
The Python prototype `tools/cen22/census.py` gives `([104, 7, 1, 0, 0, 0, 0], [])`.
-/

open NahmDR NahmDR.Cen22

#eval statsOf cp0 ((fibsOf 0).take 112)
