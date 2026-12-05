"""The body of Deep24.deep_core up to `hcard` is the proof of Soft22.soft_core (lines 484-721)
with four patches; this script reproduces it (writes body.txt).
Run from the repository root: python3 tools/r1pole/deep24_gen.py"""
import re
import sys
src = open(sys.argv[1] if len(sys.argv) > 1 else 'NahmDR/Soft22.lean').read().split('\n')
# lines 484..721 (1-based) : body of soft_core from the base point to hcard
body = src[483:721]
assert body[0].lstrip().startswith('obtain ⟨nx0, n1x0, ny0, n1y0, E10, E20, -, -⟩')
assert body[-1].strip() == 'exact Finset.card_image_of_injOn hinj'
body = '\n'.join(body)

def rep(s, old, new, count=1):
    assert s.count(old) == count, (old, s.count(old))
    return s.replace(old, new)

# 1. the determinant is small
body = rep(body, """      have hlt : ‖hessDet a b d X Y‖ < ‖b ^ 2‖ := by
        rw [norm_pow, nb, one_pow]
        exact hD""", """      have hlt : ‖hessDet a b d X Y‖ < ‖b ^ 2‖ := by
        rw [norm_pow, nb, one_pow]
        exact hD1""")
# 2. the zeros lie in the disc
body = rep(body, """  have small_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ < 1 := by
    intro p hp
    rw [norm_div, nx0, div_one]
    exact (hS p hp).2.2.2.2.2.2.1""", """  have sq_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ ^ 2 ≤ 7⁻¹ := by
    intro p hp
    rw [norm_div, nx0, div_one]
    exact (hS p hp).2.2.2.2.2.2.1
  have small_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ < 1 := fun p hp =>
    sq_lt _ (norm_nonneg _) (sq_of p hp)""")
body = rep(body, """  have hT : ∀ u ∈ T, ‖u‖ < 1 ∧ StrassmannC.ev (fun n => ((coeff n G : O7) : C7)) u = 0 := by""",
 """  have hT : ∀ u ∈ T, ‖u‖ ^ 2 ≤ 7⁻¹ ∧
      StrassmannC.ev (fun n => ((coeff n G : O7) : C7)) u = 0 := by""")
body = rep(body, """    refine ⟨hlt, ?_⟩
    rw [← hsO, ← coe_evO_eq_ev G hs]
    exact h0""", """    have hsq : ‖u‖ ^ 2 ≤ 7⁻¹ := by
      rw [← hpu]
      exact sq_of p hp
    refine ⟨hsq, ?_⟩
    rw [← hsO, ← coe_evO_eq_ev G hs]
    exact h0""")
open('body.txt','w').write(body)
print(len(body.split('\n')))
