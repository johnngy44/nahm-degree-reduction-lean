import NahmDR.BP24Lin
import NahmDR.FP24Defs

/-!
# The five flat pairs: the first-order computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.13–24.14. As in `BP24Lin.lean`: the truncated substitutions of `linKF` and the truncated
product `e0xF = R X³ δ³` are exact up to one remainder in `dropL` (terms with `u`, `τ` or `t`,
or of degree at least two in `Q, εa, εb, εR`), the same at all points of a family. The
homogeneity and the change of variables (`eval_scale`, `eval_transKA`) are those of
`BP24Lin.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.BP

namespace NahmDR.FP

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}

/-- **The truncated substitution `A = (ℓ² + εa, ℓ + εb, 1, Q)`, `τB = ℓ`.** -/
theorem val_linKF (z : ℕ) (K : QPoly × Bool) (w : ι → ℕ → R)
    (h9 : ∀ n, w n 9 = eval (w n) (add (mul (ellLF z) (ellLF z)) (xL 6)))
    (h10 : ∀ n, w n 10 = eval (w n) (add (ellLF z) (xL 7)))
    (h11 : ∀ n, w n 11 = eval (w n) (cL 1)) (h12 : ∀ n, w n 12 = eval (w n) (xL 5))
    (h13 : ∀ n, w n 13 = eval (w n) (ellLF z)) :
    RepF dropL w (fun n => eval (w n) (transKA K.1)) (linKF z K) := by
  have h0 : RepF dropL w (fun n => eval (w n) (transKA K.1))
      (transKA K.1, K.2 && intOK (transKA K.1)) := fun hf =>
    ⟨repI_exact _ w _, by simp only [Bool.and_eq_true] at hf; exact hf.2⟩
  exact repF_substL (repF_substL (repF_substL (repF_substL (repF_substL h0 9 _ h9) 10 _ h10)
    11 _ h11) 12 _ h12) 13 _ h13

theorem e0xF_eq (z : ℕ) : e0xF z = mulCL (mulCL (sRF, intOK sRF) (pow nvL (xL 0) 3, true))
    (mulCL (mulCL (sDelF z, intOK (sDelF z)) (sDelF z, intOK (sDelF z)))
      (sDelF z, intOK (sDelF z))) :=
  rfl

/-- **`e0xF` is `R X³ δ³` up to a remainder in `dropL`.** -/
theorem val_e0xF (z : ℕ) (w : ι → ℕ → R) (hc : ∀ n, w n 0 * w n 1 = 1) :
    RepF dropL w (fun n => eval (w n) sRF * w n 0 ^ 3 *
      (eval (w n) (sDelF z) * eval (w n) (sDelF z) * eval (w n) (sDelF z))) (e0xF z) := by
  rw [e0xF_eq]
  have hx : RepF dropL w (fun n => w n 0 ^ 3) (pow nvL (xL 0) 3, true) := fun _ =>
    ⟨repI_eq (repI_exact _ w _) fun n => by
      show eval (w n) (pow nvL (xL 0) 3) = w n 0 ^ 3
      rw [eval_pow, eval_xL], intOK_x3⟩
  have hd := repF_exact dropL w (sDelF z)
  exact repF_mulCL hc (repF_mulCL hc (repF_exact dropL w sRF) hx)
    (repF_mulCL hc (repF_mulCL hc hd hd) hd)

end Alg

end NahmDR.FP
