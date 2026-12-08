import NahmDR.D24End
import NahmDR.D24EndBData
import NahmDR.D24BilEnd

/-!
# The endpoint family of the component of degree `(1, 1)`: the two resultants

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. With `Fⱼ = bʲ + K` and `T = b² + K` put

`P₁ = 12 T² L² - 12 T F₃ L - 3 T F₄ + 5 F₃²`,

`P₂ = -8 F₃ T³ L³ + (24 F₃² T² - 12 F₄ T³) L² + (-30 F₃³ T + 32 F₃ F₄ T² - 6 F₅ T³) L + 15 F₃⁴ -
25 F₃² F₄ T + 7 F₃ F₅ T² + 4 F₄² T² - F₆ T³`.

* `endR_zero`: a common zero `L` of `P₁`, `P₂` gives `R(b, K) = 0` (`res1_ok`, `T ≠ 0`);
* `endF40_zero`: `R(b, K) = R(-b, K) = 0` gives `F₄₀(b²) = 0` (`res2_ok`, `b ≠ 0`);
* `endpoint_resultant`: there are no rational `b ≠ 0`, `K`, `L₊`, `L₋` with `b² + K ≠ 0` and
  `P₁ = P₂ = 0` at `(b, K, L₊)` and at `(-b, K, L₋)` (`F40_ne_zero`).
-/

noncomputable section

namespace NahmDR.D24

/-! ## The model polynomials -/

/-- `P₁ = 12 T² L² - 12 T F₃ L - 3 T F₄ + 5 F₃²`. -/
def mP1 (f3 f4 t l : ℚ) : ℚ := 12 * t ^ 2 * l ^ 2 - 12 * t * f3 * l - 3 * t * f4 + 5 * f3 ^ 2

/-- `P₂ = -8 F₃ T³ L³ + (24 F₃² T² - 12 F₄ T³) L² + (-30 F₃³ T + 32 F₃ F₄ T² - 6 F₅ T³) L +
15 F₃⁴ - 25 F₃² F₄ T + 7 F₃ F₅ T² + 4 F₄² T² - F₆ T³`. -/
def mP2 (f3 f4 f5 f6 t l : ℚ) : ℚ :=
  -8 * f3 * t ^ 3 * l ^ 3 + (24 * f3 ^ 2 * t ^ 2 - 12 * f4 * t ^ 3) * l ^ 2 +
    (-30 * f3 ^ 3 * t + 32 * f3 * f4 * t ^ 2 - 6 * f5 * t ^ 3) * l + 15 * f3 ^ 4 -
    25 * f3 ^ 2 * f4 * t + 7 * f3 * f5 * t ^ 2 + 4 * f4 ^ 2 * t ^ 2 - f6 * t ^ 3

/-- `P₁(b, K, L)`. -/
def endP1 (b K L : ℚ) : ℚ := mP1 (b ^ 3 + K) (b ^ 4 + K) (b ^ 2 + K) L

/-- `P₂(b, K, L)`. -/
def endP2 (b K L : ℚ) : ℚ :=
  mP2 (b ^ 3 + K) (b ^ 4 + K) (b ^ 5 + K) (b ^ 6 + K) (b ^ 2 + K) L

theorem eval_mP1K (v : ℕ → ℚ) (f3 f4 t l : QPoly) :
    QPoly.eval v (mP1K f3 f4 t l) =
      mP1 (QPoly.eval v f3) (QPoly.eval v f4) (QPoly.eval v t) (QPoly.eval v l) := by
  simp only [mP1K, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_smul,
    QPoly.eval_pow, Algebra.algebraMap_self_apply]
  unfold mP1
  ring

theorem eval_mP2K (v : ℕ → ℚ) (f3 f4 f5 f6 t l : QPoly) :
    QPoly.eval v (mP2K f3 f4 f5 f6 t l) =
      mP2 (QPoly.eval v f3) (QPoly.eval v f4) (QPoly.eval v f5) (QPoly.eval v f6)
        (QPoly.eval v t) (QPoly.eval v l) := by
  simp only [mP2K, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_mul,
    QPoly.eval_smul, QPoly.eval_pow, Algebra.algebraMap_self_apply]
  unfold mP2
  ring

/-! ## The point `(b, K, L)` -/

/-- The point `(b, K, L)` in the slots `31`, `32`, `33`. -/
def aPt (b K L : ℚ) (i : ℕ) : ℚ := if i = 31 then b else if i = 32 then K else L

theorem aPt_31 (b K L : ℚ) : aPt b K L 31 = b := by simp [aPt]

theorem aPt_32 (b K L : ℚ) : aPt b K L 32 = K := by simp [aPt]

theorem aPt_33 (b K L : ℚ) : aPt b K L 33 = L := by simp [aPt]

theorem aPt_update (b K L c : ℚ) : Function.update (aPt b K L) 31 c = aPt c K L := by
  funext i
  by_cases h : i = 31
  · subst h
    simp [aPt]
  · rw [Function.update_of_ne h]
    simp only [aPt, if_neg h]

theorem eval_resTK (b K L : ℚ) : QPoly.eval (aPt b K L) resTK = b ^ 2 + K := by
  simp only [resTK, QPoly.eval_add, QPoly.eval_pow, QPoly.eval_var, aPt_31, aPt_32]

theorem eval_resP1K (b K L : ℚ) : QPoly.eval (aPt b K L) resP1K = endP1 b K L := by
  unfold resP1K
  rw [eval_mP1K]
  simp only [eval_resTK, QPoly.eval_add, QPoly.eval_pow, QPoly.eval_var, aPt_31, aPt_32, aPt_33]
  rfl

theorem eval_resP2K (b K L : ℚ) : QPoly.eval (aPt b K L) resP2K = endP2 b K L := by
  unfold resP2K
  rw [eval_mP2K]
  simp only [eval_resTK, QPoly.eval_add, QPoly.eval_pow, QPoly.eval_var, aPt_31, aPt_32, aPt_33]
  rfl

/-! ## The first resultant -/

/-- `R(b, K)`. -/
def endR (b K : ℚ) : ℚ := QPoly.eval (aPt b K 0) resRK

theorem eval_resRK (b K L : ℚ) : QPoly.eval (aPt b K L) resRK = endR b K := by
  unfold endR
  refine eval_congr_usesOnly resR_uses fun k hk => ?_
  simp at hk
  rcases hk with rfl | rfl
  · rw [aPt_31, aPt_31]
  · rw [aPt_32, aPt_32]

theorem eval_resRmK (b K L : ℚ) : QPoly.eval (aPt b K L) resRmK = endR (-b) K := by
  unfold resRmK
  rw [Univ.eval_normalize, Univ.eval_substVar, QPoly.eval_neg, QPoly.eval_var, aPt_31,
    aPt_update, eval_resRK]

/-- **The first resultant**: a common zero of `P₁` and `P₂` gives `R(b, K) = 0`. -/
theorem endR_zero {b K L : ℚ} (hT : b ^ 2 + K ≠ 0) (h1 : endP1 b K L = 0)
    (h2 : endP2 b K L = 0) : endR b K = 0 := by
  have key := eval_eq_of_eqOK res1_ok (aPt b K L)
  simp only [QPoly.eval_add, QPoly.eval_mul, QPoly.eval_smul, QPoly.eval_pow, eval_resP1K,
    eval_resP2K, eval_resTK, eval_resRK, Algebra.algebraMap_self_apply] at key
  have h64 : (-64 : ℚ) * (b ^ 2 + K) ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hT)
  have h0 : (-64 : ℚ) * (b ^ 2 + K) ^ 6 * endR b K = 0 := by
    linear_combination (-1 : ℚ) * key + QPoly.eval (aPt b K L) resUK * h1 +
      QPoly.eval (aPt b K L) resVK * h2
  exact (mul_eq_zero.mp h0).resolve_left h64

/-! ## The second resultant -/

theorem eval_resF40K (b K L : ℚ) : QPoly.eval (aPt b K L) resF40K = F40 (b ^ 2) := by
  simp only [resF40K, QPoly.eval_add, QPoly.eval_smul, QPoly.eval_pow, QPoly.eval_var,
    QPoly.eval_const, aPt_31, Algebra.algebraMap_self_apply]
  unfold F40
  ring

/-- **The second resultant**: `R(b, K) = R(-b, K) = 0` gives `F₄₀(b²) = 0`. -/
theorem endF40_zero {b K : ℚ} (hb : b ≠ 0) (h1 : endR b K = 0) (h2 : endR (-b) K = 0) :
    F40 (b ^ 2) = 0 := by
  have key := eval_eq_of_eqOK res2_ok (aPt b K 0)
  simp only [QPoly.eval_add, QPoly.eval_mul, QPoly.eval_smul, QPoly.eval_pow, QPoly.eval_var,
    aPt_31, eval_resRK, eval_resRmK, eval_resF40K, Algebra.algebraMap_self_apply] at key
  have hc : (-123699200 : ℚ) * b ^ 43 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 43 hb)
  have h0 : (-123699200 : ℚ) * b ^ 43 * F40 (b ^ 2) = 0 := by
    linear_combination (-1 : ℚ) * key + QPoly.eval (aPt b K 0) resCpK * h1 +
      QPoly.eval (aPt b K 0) resCmK * h2
  exact (mul_eq_zero.mp h0).resolve_left hc

/-- **The arithmetic of the endpoint family**: the two model polynomials have no common zero at
`(b, K, L₊)` and at `(-b, K, L₋)` simultaneously. -/
theorem endpoint_resultant {b K Lp Lm : ℚ} (hb : b ≠ 0) (hT : b ^ 2 + K ≠ 0)
    (h1 : endP1 b K Lp = 0) (h2 : endP2 b K Lp = 0) (h3 : endP1 (-b) K Lm = 0)
    (h4 : endP2 (-b) K Lm = 0) : False := by
  have hT' : (-b) ^ 2 + K ≠ 0 := by
    rw [neg_sq]
    exact hT
  exact F40_ne_zero (b ^ 2) (endF40_zero hb (endR_zero hT h1 h2) (endR_zero hT' h3 h4))

end NahmDR.D24
