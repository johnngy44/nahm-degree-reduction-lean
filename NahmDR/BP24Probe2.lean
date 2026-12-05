import NahmDR.BP24Lit

/-!
# A quick look at the first-order part (`j = 1, 2`)

Not part of the proof. Prints the reductions modulo `7` of the first-order part and of the base
for `E₀, E₁`, next to the literal data, before the long check of `BP24Data`.
-/

open NahmDR NahmDR.Calc NahmDR.Deriv7 NahmDR.BP

def look2 (z i : Nat) : IO Unit := do
  let K := KA (i + 1)
  let L := linE z i K
  let B := baseE z i
  IO.println s!"z = {z}, E{i}: flag {L.2}, terms {L.1.length}"
  IO.println s!"  Q  {colL 5 L.1} vs {litN z i}"
  IO.println s!"  εa {colL 6 L.1} vs {litLa z i}"
  IO.println s!"  εb {colL 7 L.1} vs {litLb z i}"
  IO.println s!"  εR {colL 8 L.1} vs {litLR z i}"
  IO.println s!"  K  {colK (i + 1) B} vs {litK z i}"

#eval look2 0 0
#eval look2 1 0
#eval look2 0 1
#eval look2 1 1
