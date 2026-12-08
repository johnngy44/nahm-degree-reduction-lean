import NahmDR.Ent24PairDefs

/-!
# The entry table for a shift pole: the pairs of directions, the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3.
The three checks of `Ent24PairDefs.lean`, by `native_decide`:

* `prChk_ok`: for each of the `399` pairs `(α, β, γ; u)`, the derivations of the two branches
  (`A` a unit, `A` small) are accepted and end with the constant `1` or with the outcome of the
  pair;
* `shChk_ok`: the shallow identity `shG₂ c₂ + shG₃ c₃ + shG₄ c₄ ≡ X³ (X + 1)²`;
* `freeChk_ok`: the forms `R′ⱼ` do not contain the variable `x₄`.

`prCount_ok` records the outcomes: `284` pairs without residue point, the `7` flat pairs, and
`108` pairs with one rational residue point.
-/

namespace NahmDR

namespace Ent24

theorem prChk_ok : prChk = true := by native_decide

theorem shChk_ok : shChk = true := by native_decide

theorem freeChk_ok : freeChk = true := by native_decide

theorem prCount_ok : (prCount 0, prCount 1, prCount 2) = (284, 7, 108) := by native_decide

end Ent24

end NahmDR
