import NahmDR.Ent24PairDefs

/-!
# The entry table for a shift pole: inspection of the pairs

Not used by the proofs. The expected output is `[]`, then `(284, 7, 108, 0)`, then `true`.
-/

open NahmDR.Ent24

#eval prBad

#eval (prCount 0, prCount 1, prCount 2, prCount 3)

#eval shChk && freeChk
