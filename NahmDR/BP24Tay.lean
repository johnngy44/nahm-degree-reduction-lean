import NahmDR.BP24Res
import NahmDR.BP24Der

/-!
# The boundary pairs: the Taylor expansion of the reduced rows

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18, the
uniqueness of the lift (Lemma 24.7): "Hensel lifting gives at most one point over the unramified
extension of the residue degree". This file prepares the analytic half of that step.

* `dval x l`: the derivative of the Horner value of a list of integers, with the Taylor estimate
  `‖H(y) − H(x) − H'(x)(y − x)‖ ≤ ‖y − x‖²` on the unit disc (`norm_taylor`), and its residue
  `fdev` (`dval_ofNat_fdev`, `horner_O7'`).
* `norm_eval_small_sub`: a polynomial divisible by `7` contracts differences by `7⁻¹`.
* `mainE_split`: at a place, with `p ≈ c · η`, the main part of the equation `Eᵢ` is
  `c · Tred + Bsm + Csm`, where `Tred = X^{e₀}(η_ρ P_K + (Q/c) P_N + η_a P_a + η_b P_b + η_R P_R)`
  is the reduced row and `Bsm`, `Csm` collect the terms divisible by `7` and the errors of the
  direction.
* `tred_taylor`: the first-order expansion of `Tred` in `(X, Q/c)`.
* `jac_sh`: the Jacobian relations for the rows multiplied by `X^{e₀}` are contradictory
  (`jac_zero` after removing the unit `X^{e₀}`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22

namespace NahmDR.BP

/-! ## The derivative of a Horner value -/

section Alg

variable {S : Type*} [CommRing S]

/-- The derivative at `x` of the polynomial with coefficient list `l`. -/
def dval (x : S) : List ℤ → S
  | [] => 0
  | _ :: cs => hornerVal x cs + x * dval x cs

theorem dval_nil (x : S) : dval x [] = 0 := rfl

theorem dval_cons (x : S) (c : ℤ) (cs : List ℤ) :
    dval x (c :: cs) = hornerVal x cs + x * dval x cs := rfl

theorem hval_nil (x : S) : hornerVal x [] = 0 := rfl

theorem hval_cons (x : S) (c : ℤ) (cs : List ℤ) :
    hornerVal x (c :: cs) = (c : S) + x * hornerVal x cs := rfl

theorem map_dval {T : Type*} [CommRing T] (φ : S →+* T) (x : S) :
    ∀ l : List ℤ, φ (dval x l) = dval (φ x) l
  | [] => by
    rw [dval_nil, dval_nil]
    exact RingHom.map_zero φ
  | c :: cs => by
    rw [dval_cons, dval_cons, RingHom.map_add, RingHom.map_mul, map_hornerVal, map_dval φ x cs]

/-- Multiplication by `xᵉ`. -/
theorem hornerVal_sh_nat (x : S) (P : List ℕ) : ∀ e : ℕ,
    hornerVal x ((List.replicate e 0 ++ P).map Int.ofNat) = x ^ e * hornerVal x (P.map Int.ofNat)
  | 0 => by
    show hornerVal x (P.map Int.ofNat) = x ^ 0 * hornerVal x (P.map Int.ofNat)
    rw [pow_zero, one_mul]
  | e + 1 => by
    have h0 : ((Int.ofNat 0 : ℤ) : S) = 0 := Int.cast_zero
    rw [List.replicate_succ, List.cons_append, List.map_cons, hval_cons, hornerVal_sh_nat x P e,
      pow_succ, h0]
    ring

theorem taylor_step (x y : S) (c : ℤ) (cs : List ℤ) :
    hornerVal y (c :: cs) - hornerVal x (c :: cs) - dval x (c :: cs) * (y - x) =
      y * (hornerVal y cs - hornerVal x cs - dval x cs * (y - x)) +
        (y - x) * (y - x) * dval x cs := by
  rw [hval_cons, hval_cons, dval_cons]
  ring

end Alg

section Char7

variable {R : Type*} [CommRing R] [CharP R 7]

theorem dval_ofNat_fdev (x : R) : ∀ P : List ℕ, dval x (P.map Int.ofNat) = fdev P x
  | [] => rfl
  | a :: P => by
    show hornerVal x (P.map Int.ofNat) + x * dval x (P.map Int.ofNat) = fev P x + x * fdev P x
    rw [hornerVal_ofNat_fev, dval_ofNat_fdev x P]

end Char7

/-! ## The Jacobian of the shifted rows -/

section JacSh

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

theorem fev_shN0_ne {z : ℕ} (hz : z = 0 ∨ z = 1) {x : R} (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0)
    (e : ℕ) : fev (List.replicate e 0 ++ toF (shiftZ z) (litN z 0)) x ≠ 0 := by
  rw [fev_sh]
  exact mul_ne_zero (pow_ne_zero _ hx0) (colN0_ne hz hx0 hx1)

/-- **The Jacobian of the rows multiplied by `xᵉ`.** With the reduced rows, the relations
`N̄₀ J̄ₖ = N̄ₖ J̄₀` for the shifted lists are those of `jac_zero` multiplied by `x^{2e}`. -/
theorem jac_sh {z : ℕ} (hz : z = 0 ∨ z = 1) {η0 η1 η2 η3 : ℕ} (hη : [η0, η1, η2, η3] ∈ dirsB)
    {x w : R} (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0)
    (hrow : ∀ i, i < 4 → fev (colN z i) x * w + fev (rowL z i [η0, η1, η2, η3]) x = 0) (e : ℕ)
    (hj : ∀ k, k < 4 →
      fev (List.replicate e 0 ++ toF (shiftZ z) (litN z 0)) x *
          (w * fdev (List.replicate e 0 ++ toF (shiftZ z) (litN z k)) x +
            (η3 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litK z k)) x +
            (η0 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litLa z k)) x +
            (η1 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litLb z k)) x +
            (η2 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litLR z k)) x) =
        fev (List.replicate e 0 ++ toF (shiftZ z) (litN z k)) x *
          (w * fdev (List.replicate e 0 ++ toF (shiftZ z) (litN z 0)) x +
            (η3 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litK z 0)) x +
            (η0 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litLa z 0)) x +
            (η1 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litLb z 0)) x +
            (η2 : R) * fdev (List.replicate e 0 ++ toF (shiftZ z) (litLR z 0)) x)) : False := by
  refine jac_zero hz hη hx0 hx1 hrow fun k hk => ?_
  have h := hj k hk
  have r0 : fev (toF (shiftZ z) (litN z 0)) x * w + fev (rowL z 0 [η0, η1, η2, η3]) x = 0 :=
    hrow 0 (by norm_num)
  have rk : fev (toF (shiftZ z) (litN z k)) x * w + fev (rowL z k [η0, η1, η2, η3]) x = 0 :=
    hrow k hk
  rw [fev_rowL] at r0 rk
  simp only [fev_sh, fdev_sh] at h
  show fev (toF (shiftZ z) (litN z 0)) x * (w * fdev (toF (shiftZ z) (litN z k)) x +
      fdev (rowL z k [η0, η1, η2, η3]) x) =
    fev (toF (shiftZ z) (litN z k)) x * (w * fdev (toF (shiftZ z) (litN z 0)) x +
      fdev (rowL z 0 [η0, η1, η2, η3]) x)
  rw [fdev_rowL, fdev_rowL]
  have hxe : x ^ e * x ^ e ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)
  refine mul_left_cancel₀ hxe ?_
  linear_combination h - (x ^ e * fev (toF (shiftZ z) (litN z 0)) x * cE x e) * rk +
    (x ^ e * fev (toF (shiftZ z) (litN z k)) x * cE x e) * r0

end JacSh

/-! ## Estimates on the unit disc -/

theorem norm_dval_le {x : C7} (hx : ‖x‖ ≤ 1) : ∀ l : List ℤ, ‖dval x l‖ ≤ 1
  | [] => by
    rw [dval_nil, norm_zero]
    exact zero_le_one
  | c :: cs => by
    rw [dval_cons]
    exact nle_add' (UFlat.hornerVal_le hx cs) (nle_mul1 hx (norm_dval_le hx cs))

/-- **The Taylor estimate** for a polynomial with integer coefficients on the unit disc. -/
theorem norm_taylor {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ∀ l : List ℤ,
    ‖hornerVal y l - hornerVal x l - dval x l * (y - x)‖ ≤ ‖y - x‖ * ‖y - x‖
  | [] => by
    rw [hval_nil, hval_nil, dval_nil, zero_mul, sub_zero, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  | c :: cs => by
    rw [taylor_step]
    refine nle_add' (nle_mul1 hy (norm_taylor hx hy cs)) ?_
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_dval_le hx cs)

theorem norm_pow_sub_le {a b : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  have h := norm_pow_sub_pow_size (σ := 1) (r := ‖a - b‖) zero_le_one (norm_nonneg _) ha hb
    (le_of_eq (one_mul _).symm) n
  rwa [one_pow, one_mul] at h

theorem slt_mul_lt {x y : C7} {a b : ℝ} (hb : 0 < b) (hx : ‖x‖ < a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ < a * b := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ ‖x‖ * b := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ < a * b := mul_lt_mul_of_pos_right hx hb

theorem slt_mul_le {x y : C7} {a b : ℝ} (ha : 0 < a) (hx : ‖x‖ ≤ a) (hy : ‖y‖ < b) :
    ‖x * y‖ < a * b := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ a * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ < a * b := mul_lt_mul_of_pos_left hy ha

/-- A polynomial divisible by `7` contracts differences by `7⁻¹`. -/
theorem norm_eval_small_sub {w w' : ℕ → C7} {ρ : ℝ} (hρ : 0 ≤ ρ) (hw : ∀ k, ‖w k‖ ≤ 1)
    (hw' : ∀ k, ‖w' k‖ ≤ 1) (hd : ∀ k, ‖w k - w' k‖ ≤ ρ) :
    ∀ p : QPoly, smallOK p = true → ‖eval w p - eval w' p‖ ≤ 7⁻¹ * ρ
  | [], _ => by
    rw [eval_nil, eval_nil, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) hρ
  | (m, c) :: p, h => by
    have hall : (small7 (m, c) && smallOK p) = true := h
    rw [Bool.and_eq_true] at hall
    rw [eval_cons, eval_cons]
    have k : algebraMap ℚ C7 c * evalMon w m + eval w p -
        (algebraMap ℚ C7 c * evalMon w' m + eval w' p) =
        algebraMap ℚ C7 c * (evalMon w m - evalMon w' m) + (eval w p - eval w' p) := by ring
    rw [k]
    refine Excl7.ultra_add_le ?_ (norm_eval_small_sub hρ hw hw' hd p hall.2)
    have h1 : (decide (¬ 7 ∣ c.den) && decide ((7 : ℤ) ∣ c.num)) = true := hall.1
    rw [Bool.and_eq_true] at h1
    have hc := norm_coeff_le_seventh (of_decide_eq_true h1.1) (of_decide_eq_true h1.2)
    have hm : ‖evalMon w m - evalMon w' m‖ ≤ ρ := Univ.norm_evalMonAux_sub_le hw hw' hρ hd m 0
    rw [norm_mul]
    exact mul_le_mul hc hm (norm_nonneg _) (by norm_num)

/-! ## Abstract two-point bounds -/

/-- The terms divisible by `7`, at two points. -/
theorem bsm_bound {ρ A A' K K' Q Q' e5 e5' ea e6 e6' eb e7 e7' eR e8 e8' : C7} {s rh : ℝ}
    (hs : 0 < s) (hrh : 0 < rh) (hρ : ‖ρ‖ ≤ s) (hA' : ‖A'‖ ≤ 1) (hA : ‖A' - A‖ ≤ rh)
    (hK : ‖K‖ < 1) (hK' : ‖K' - K‖ < rh) (hQ' : ‖Q'‖ ≤ s) (hQ : ‖Q' - Q‖ ≤ s * rh)
    (h5 : ‖e5‖ < 1) (h5' : ‖e5' - e5‖ < rh) (hea : ‖ea‖ ≤ s) (h6 : ‖e6' - e6‖ < rh)
    (heb : ‖eb‖ ≤ s) (h7 : ‖e7' - e7‖ < rh) (heR : ‖eR‖ ≤ s) (h8 : ‖e8' - e8‖ < rh) :
    ‖(ρ * A' * K' + Q' * e5' + ea * e6' + eb * e7' + eR * e8') -
      (ρ * A * K + Q * e5 + ea * e6 + eb * e7 + eR * e8)‖ < s * rh := by
  have e : (ρ * A' * K' + Q' * e5' + ea * e6' + eb * e7' + eR * e8') -
      (ρ * A * K + Q * e5 + ea * e6 + eb * e7 + eR * e8) =
      ρ * (A' * (K' - K) + (A' - A) * K) + (Q' * (e5' - e5) + (Q' - Q) * e5) +
        ea * (e6' - e6) + eb * (e7' - e7) + eR * (e8' - e8) := by ring
  rw [e]
  have hsr : 0 < s * rh := mul_pos hs hrh
  refine slt_add (slt_add (slt_add (slt_add ?_ (slt_add ?_ ?_)) ?_) ?_) ?_
  · refine slt_mul_le hs hρ (slt_add ?_ ?_)
    · exact lt_of_le_of_lt (nle_mul1 hA' le_rfl) hK'
    · exact slt_mul_left hrh hA hK
  · exact slt_mul_le hs hQ' h5'
  · exact slt_mul_left hsr hQ h5
  · exact slt_mul_le hs hea h6
  · exact slt_mul_le hs heb h7
  · exact slt_mul_le hs heR h8

/-- The errors of the direction, at two points. -/
theorem csm_bound {c1 c2 c3 c4 h1 h1' h2 h2' h3 h3' h4 h4' : C7} {s rh : ℝ} (hrh : 0 < rh)
    (k1 : ‖c1‖ < s) (k2 : ‖c2‖ < s) (k3 : ‖c3‖ < s) (k4 : ‖c4‖ < s) (d1 : ‖h1' - h1‖ ≤ rh)
    (d2 : ‖h2' - h2‖ ≤ rh) (d3 : ‖h3' - h3‖ ≤ rh) (d4 : ‖h4' - h4‖ ≤ rh) :
    ‖(c1 * h1' + c2 * h2' + c3 * h3' + c4 * h4') - (c1 * h1 + c2 * h2 + c3 * h3 + c4 * h4)‖ <
      s * rh := by
  have e : (c1 * h1' + c2 * h2' + c3 * h3' + c4 * h4') -
      (c1 * h1 + c2 * h2 + c3 * h3 + c4 * h4) =
      c1 * (h1' - h1) + c2 * (h2' - h2) + c3 * (h3' - h3) + c4 * (h4' - h4) := by ring
  rw [e]
  exact slt_add (slt_add (slt_add (slt_mul_lt hrh k1 d1) (slt_mul_lt hrh k2 d2))
    (slt_mul_lt hrh k3 d3)) (slt_mul_lt hrh k4 d4)

/-- From the three differences to the reduced rows. -/
theorem tred_bound {c T T' m m' B B' C C' : C7} {s rh : ℝ} (hs : 0 < s) (hc : ‖c‖ = s)
    (e : m = c * T + B + C) (e' : m' = c * T' + B' + C') (hm : ‖m' - m‖ < s * rh)
    (hB : ‖B' - B‖ < s * rh) (hC : ‖C' - C‖ < s * rh) : ‖T' - T‖ < rh := by
  have k : c * (T' - T) = (m' - m) - (B' - B) - (C' - C) := by
    rw [e, e']
    ring
  have h := slt_sub (slt_sub hm hB) hC
  rw [← k, norm_mul, hc] at h
  exact lt_of_mul_lt_mul_left h hs.le

/-- The normal variable does not move more than `X`. -/
theorem elim_dq {dq dX N0 J0 : C7} (hN0 : ‖N0‖ = 1) (hJ0 : ‖J0‖ ≤ 1)
    (h0 : ‖dq * N0 + dX * J0‖ < max ‖dX‖ ‖dq‖) : ‖dq‖ ≤ ‖dX‖ := by
  by_contra hcon
  have hlt : ‖dX‖ < ‖dq‖ := not_le.mp hcon
  rw [max_eq_right hlt.le] at h0
  have h1 : ‖dX * J0‖ < ‖dq‖ := slt_mul_right hlt hJ0
  have e : dq * N0 = (dq * N0 + dX * J0) - dX * J0 := by ring
  have h2 : ‖dq * N0‖ < ‖dq‖ := by
    rw [e]
    exact slt_sub h0 h1
  rw [norm_mul, hN0, mul_one] at h2
  exact lt_irrefl _ h2

/-- Two linearized equations whose values are smaller than `‖dX‖` have a small Jacobian. -/
theorem elim_jac {dq dX N0 J0 Nk Jk : C7} (hdX : 0 < ‖dX‖) (hN0 : ‖N0‖ ≤ 1) (hNk : ‖Nk‖ ≤ 1)
    (h0 : ‖dq * N0 + dX * J0‖ < ‖dX‖) (hk : ‖dq * Nk + dX * Jk‖ < ‖dX‖) :
    ‖N0 * Jk - Nk * J0‖ < 1 := by
  have e : dX * (N0 * Jk - Nk * J0) =
      (dq * Nk + dX * Jk) * N0 - (dq * N0 + dX * J0) * Nk := by ring
  have h := slt_sub (slt_mul_right hk hN0) (slt_mul_right h0 hNk)
  rw [← e, norm_mul] at h
  have h' : ‖dX‖ * ‖N0 * Jk - Nk * J0‖ < ‖dX‖ * 1 := by
    rw [mul_one]
    exact h
  exact lt_of_mul_lt_mul_left h' hdX.le

/-- The first-order expansion of a combination of Horner values in `(X, q)`. -/
theorem norm_taylor_comb {X X' q q' : C7} {rh : ℝ} (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1)
    (hq : ‖q‖ ≤ 1) (hd : ‖X' - X‖ ≤ rh) (hdq : ‖q' - q‖ ≤ rh) (lN lK lA lB lR : List ℤ)
    (η0 η1 η2 η3 : ℕ) :
    ‖((η3 : C7) * hornerVal X' lK + q' * hornerVal X' lN + (η0 : C7) * hornerVal X' lA +
          (η1 : C7) * hornerVal X' lB + (η2 : C7) * hornerVal X' lR) -
        ((η3 : C7) * hornerVal X lK + q * hornerVal X lN + (η0 : C7) * hornerVal X lA +
          (η1 : C7) * hornerVal X lB + (η2 : C7) * hornerVal X lR) -
        ((q' - q) * hornerVal X lN + (X' - X) * (q * dval X lN + (η3 : C7) * dval X lK +
          (η0 : C7) * dval X lA + (η1 : C7) * dval X lB + (η2 : C7) * dval X lR))‖ ≤
      rh * ‖X' - X‖ := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have T : ∀ l : List ℤ, ‖hornerVal X' l - hornerVal X l - dval X l * (X' - X)‖ ≤
      rh * ‖X' - X‖ := fun l =>
    (norm_taylor hX hX' l).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have e : ((η3 : C7) * hornerVal X' lK + q' * hornerVal X' lN + (η0 : C7) * hornerVal X' lA +
          (η1 : C7) * hornerVal X' lB + (η2 : C7) * hornerVal X' lR) -
        ((η3 : C7) * hornerVal X lK + q * hornerVal X lN + (η0 : C7) * hornerVal X lA +
          (η1 : C7) * hornerVal X lB + (η2 : C7) * hornerVal X lR) -
        ((q' - q) * hornerVal X lN + (X' - X) * (q * dval X lN + (η3 : C7) * dval X lK +
          (η0 : C7) * dval X lA + (η1 : C7) * dval X lB + (η2 : C7) * dval X lR)) =
      q * (hornerVal X' lN - hornerVal X lN - dval X lN * (X' - X)) +
        (q' - q) * (hornerVal X' lN - hornerVal X lN) +
        (η3 : C7) * (hornerVal X' lK - hornerVal X lK - dval X lK * (X' - X)) +
        (η0 : C7) * (hornerVal X' lA - hornerVal X lA - dval X lA * (X' - X)) +
        (η1 : C7) * (hornerVal X' lB - hornerVal X lB - dval X lB * (X' - X)) +
        (η2 : C7) * (hornerVal X' lR - hornerVal X lR - dval X lR * (X' - X)) := by ring
  rw [e]
  refine nle_add' (nle_add' (nle_add' (nle_add' (nle_add' ?_ ?_) ?_) ?_) ?_) ?_
  · exact nle_mul1 hq (T lN)
  · rw [norm_mul]
    exact mul_le_mul hdq (UFlat.hornerVal_sub_le hX' hX lN) (norm_nonneg _) hrh
  · exact nle_mul1 (UCensus.nnat_le_one η3) (T lK)
  · exact nle_mul1 (UCensus.nnat_le_one η0) (T lA)
  · exact nle_mul1 (UCensus.nnat_le_one η1) (T lB)
  · exact nle_mul1 (UCensus.nnat_le_one η2) (T lR)

/-! ## The unit disc and the residue ring -/

/-- The Horner value and its derivative, in the unit disc and in the residue ring. -/
theorem horner_O7' {X : C7} {XO : O7} (hXO : (XO : C7) = X) (P : List ℕ) :
    ∃ H D : O7, (H : C7) = hornerVal X (P.map Int.ofNat) ∧ res H = fev P (res XO) ∧
      (D : C7) = dval X (P.map Int.ofNat) ∧ res D = fdev P (res XO) := by
  refine ⟨hornerVal XO (P.map Int.ofNat), dval XO (P.map Int.ofNat), ?_, ?_, ?_, ?_⟩
  · rw [← sub_apply, map_hornerVal, sub_apply, hXO]
  · rw [map_hornerVal, hornerVal_ofNat_fev]
  · rw [← sub_apply, map_dval, sub_apply, hXO]
  · rw [map_dval, dval_ofNat_fdev]

/-! ## The reduced rows over `C7` -/

/-- The coefficient list of `X^{e₀} P(X)`, `e₀ = s − 50`. -/
def shI (z : ℕ) (lit : List (ℕ × ℕ)) : List ℤ :=
  (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) lit).map Int.ofNat

/-- `X^{e₀} P(X)`. -/
def hv (z : ℕ) (lit : List (ℕ × ℕ)) (X : C7) : C7 := hornerVal X (shI z lit)

/-- The derivative of `X^{e₀} P(X)`. -/
def dv (z : ℕ) (lit : List (ℕ × ℕ)) (X : C7) : C7 := dval X (shI z lit)

theorem hv_eq (z : ℕ) (lit : List (ℕ × ℕ)) (X : C7) :
    hv z lit X = X ^ (shiftZ z - 50) * hornerVal X ((toF (shiftZ z) lit).map Int.ofNat) :=
  hornerVal_sh_nat X _ _

theorem norm_hv_le {X : C7} (hX : ‖X‖ ≤ 1) (z : ℕ) (lit : List (ℕ × ℕ)) : ‖hv z lit X‖ ≤ 1 :=
  UFlat.hornerVal_le hX _

theorem norm_hv_sub {X X' : C7} (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1) (z : ℕ)
    (lit : List (ℕ × ℕ)) : ‖hv z lit X' - hv z lit X‖ ≤ ‖X' - X‖ :=
  UFlat.hornerVal_sub_le hX' hX _

/-- The reduced row `η_ρ K + q N + η_a L_a + η_b L_b + η_R L_R` (times `X^{e₀}`). -/
def Tred (z i η0 η1 η2 η3 : ℕ) (X q : C7) : C7 :=
  (η3 : C7) * hv z (litK z i) X + q * hv z (litN z i) X + (η0 : C7) * hv z (litLa z i) X +
    (η1 : C7) * hv z (litLb z i) X + (η2 : C7) * hv z (litLR z i) X

/-- The derivative of the reduced row in `X`. -/
def Jred (z i η0 η1 η2 η3 : ℕ) (X q : C7) : C7 :=
  q * dv z (litN z i) X + (η3 : C7) * dv z (litK z i) X + (η0 : C7) * dv z (litLa z i) X +
    (η1 : C7) * dv z (litLb z i) X + (η2 : C7) * dv z (litLR z i) X

/-- **The first-order expansion of the reduced row.** -/
theorem tred_taylor {X X' q q' : C7} {rh : ℝ} (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hd : ‖X' - X‖ ≤ rh) (hdq : ‖q' - q‖ ≤ rh) (z i η0 η1 η2 η3 : ℕ) :
    ‖Tred z i η0 η1 η2 η3 X' q' - Tred z i η0 η1 η2 η3 X q -
      ((q' - q) * hv z (litN z i) X + (X' - X) * Jred z i η0 η1 η2 η3 X q)‖ ≤ rh * ‖X' - X‖ := by
  unfold Tred Jred hv dv
  exact norm_taylor_comb hX hX' hq hd hdq (shI z (litN z i)) (shI z (litK z i))
    (shI z (litLa z i)) (shI z (litLb z i)) (shI z (litLR z i)) η0 η1 η2 η3

/-- The reduced row and its derivative, in the unit disc and in the residue ring. -/
theorem tred_O7 {X q : C7} {XO qO : O7} (hXO : (XO : C7) = X) (hqO : (qO : C7) = q)
    (z i η0 η1 η2 η3 : ℕ) :
    ∃ NO JO : O7, (NO : C7) = hv z (litN z i) X ∧ (JO : C7) = Jred z i η0 η1 η2 η3 X q ∧
      res NO = fev (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litN z i)) (res XO) ∧
      res JO =
        res qO * fdev (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litN z i)) (res XO) +
          (η3 : k7) *
            fdev (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litK z i)) (res XO) +
          (η0 : k7) *
            fdev (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litLa z i)) (res XO) +
          (η1 : k7) *
            fdev (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litLb z i)) (res XO) +
          (η2 : k7) *
            fdev (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litLR z i)) (res XO) := by
  obtain ⟨HN, DN, hHN, rHN, hDN, rDN⟩ :=
    horner_O7' hXO (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litN z i))
  obtain ⟨HK, DK, hHK, rHK, hDK, rDK⟩ :=
    horner_O7' hXO (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litK z i))
  obtain ⟨HA, DA, hHA, rHA, hDA, rDA⟩ :=
    horner_O7' hXO (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litLa z i))
  obtain ⟨HB, DB, hHB, rHB, hDB, rDB⟩ :=
    horner_O7' hXO (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litLb z i))
  obtain ⟨HR, DR, hHR, rHR, hDR, rDR⟩ :=
    horner_O7' hXO (List.replicate (shiftZ z - 50) 0 ++ toF (shiftZ z) (litLR z i))
  refine ⟨HN, qO * DN + (η3 : O7) * DK + (η0 : O7) * DA + (η1 : O7) * DB + (η2 : O7) * DR, hHN,
    ?_, rHN, ?_⟩
  · have hJ : O7.subtype (qO * DN + (η3 : O7) * DK + (η0 : O7) * DA + (η1 : O7) * DB +
        (η2 : O7) * DR) = Jred z i η0 η1 η2 η3 X q := by
      unfold Jred dv shI
      simp only [map_add, map_mul, map_natCast]
      simp only [sub_apply, hqO, hDN, hDK, hDA, hDB, hDR]
    rw [← sub_apply]
    exact hJ
  · simp only [RingHom.map_add res, RingHom.map_mul res, map_natCast res, rDN, rDK, rDA, rDB,
      rDR]

/-! ## The main part of an equation at a place -/

/-- The polynomial, divisible by `7`, comparing the coefficient of the first-order variable `k`
with `X^{e₀} P(X)`. -/
def smL (z k : ℕ) (L : QPoly) (lit : List (ℕ × ℕ)) : QPoly :=
  normalize (sub (cancelL (groupAt k 1 L))
    (mul (pow nvL (xL 0) (shiftZ z - 50)) (liftF nvL 0 (toF (shiftZ z) lit))))

/-- The polynomial, divisible by `7`, comparing the base coefficient with `X^{4j+e₀} P_K(X)`. -/
def smK (z i : ℕ) : QPoly :=
  normalize (sub (kbar (i + 1) (baseE z i))
    (mul (pow nvZ (xZ 3) (4 * (i + 1) + shiftZ z - 50))
      (liftF nvZ 3 (toF (shiftZ z) (litK z i)))))

theorem res_of' {z i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1) :
    smallOK (smL z 5 (linE z i (KA (i + 1))).1 (litN z i)) = true ∧
      smallOK (smL z 6 (linE z i (KA (i + 1))).1 (litLa z i)) = true ∧
      smallOK (smL z 7 (linE z i (KA (i + 1))).1 (litLb z i)) = true ∧
      smallOK (smL z 8 (linE z i (KA (i + 1))).1 (litLR z i)) = true ∧
      smallOK (smK z i) = true :=
  res_of hi hz

theorem eval_smL (w : ℕ → C7) (hc : w 0 * w 1 = 1) (z k : ℕ) (L : QPoly)
    (lit : List (ℕ × ℕ)) :
    eval w (smL z k L lit) = eval w (groupAt k 1 L) -
      w 0 ^ (shiftZ z - 50) * hornerVal (w 0) ((toF (shiftZ z) lit).map Int.ofNat) := by
  unfold smL
  rw [eval_normalize, eval_sub, eval_cancelL w hc, eval_mul, eval_pow, eval_xL, liftF,
    eval_hornerQ, eval_var]

theorem eval_smK (w : ℕ → C7) (z i : ℕ) :
    eval w (smK z i) = eval w (kbar (i + 1) (baseE z i)) -
      w 3 ^ (4 * (i + 1) + shiftZ z - 50) *
        hornerVal (w 3) ((toF (shiftZ z) (litK z i)).map Int.ofNat) := by
  unfold smK
  rw [eval_normalize, eval_sub, eval_mul, eval_pow, eval_xZ, liftF, eval_hornerQ, eval_var]

/-- The main part of the equation `Eᵢ` at a place. -/
def mainE (z i : ℕ) (t u τ X Q ea eb eR : C7) : C7 :=
  u * τ * (X ^ (4 * (i + 1)))⁻¹ * eval (wB z t u τ X) (kbar (i + 1) (baseE z i)) +
    eval (wL z t u τ X Q ea eb eR) (linE z i (KA (i + 1))).1

/-- The terms of the main part that are divisible by `7`. -/
def Bsm (z i : ℕ) (t u τ X Q ea eb eR : C7) : C7 :=
  u * τ * (X ^ (4 * (i + 1)))⁻¹ * eval (wB z t u τ X) (smK z i) +
    Q * eval (wL z t u τ X Q ea eb eR) (smL z 5 (linE z i (KA (i + 1))).1 (litN z i)) +
    ea * eval (wL z t u τ X Q ea eb eR) (smL z 6 (linE z i (KA (i + 1))).1 (litLa z i)) +
    eb * eval (wL z t u τ X Q ea eb eR) (smL z 7 (linE z i (KA (i + 1))).1 (litLb z i)) +
    eR * eval (wL z t u τ X Q ea eb eR) (smL z 8 (linE z i (KA (i + 1))).1 (litLR z i))

/-- The errors of the direction `p ≈ c · η`. -/
def Csm (z i η0 η1 η2 η3 : ℕ) (c ρ ea eb eR X : C7) : C7 :=
  (ρ - c * (η3 : C7)) * hv z (litK z i) X + (ea - c * (η0 : C7)) * hv z (litLa z i) X +
    (eb - c * (η1 : C7)) * hv z (litLb z i) X + (eR - c * (η2 : C7)) * hv z (litLR z i) X

/-- **The main part of an equation at a place** is `c` times the reduced row, up to the terms
divisible by `7` and the errors of the direction. -/
theorem mainE_split {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) {i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1) {c : C7}
    (hc0 : c ≠ 0) (η0 η1 η2 η3 : ℕ) :
    mainE z i t u τ X Q ea eb eR = c * Tred z i η0 η1 η2 η3 X (Q / c) +
      Bsm z i t u τ X Q ea eb eR + Csm z i η0 η1 η2 η3 c (u * τ) ea eb eR X := by
  have hsh := shiftZ_ge hz
  have hXi : wL z t u τ X Q ea eb eR 0 * wL z t u τ X Q ea eb eR 1 = 1 := mul_inv_cancel₀ P.hX0
  have hedeg : ∀ m ∈ (linE z i (KA (i + 1))).1, edeg m.1 = 1 := by
    intro m hm
    rw [linE_fst] at hm
    simpa using (List.mem_filter.mp hm).2
  have e3 : wB z t u τ X 3 = X := rfl
  have heK : 4 * (i + 1) + shiftZ z - 50 = 4 * (i + 1) + (shiftZ z - 50) := by omega
  have h2 : c * (Q / c) = Q := by rw [mul_comm, div_mul_cancel₀ Q hc0]
  unfold mainE Bsm Csm Tred
  rw [eval_split4 (wL z t u τ X Q ea eb eR) _ hedeg, wL5, wL6, wL7, wL8, eval_smK, e3, heK,
    pow_add, eval_smL _ hXi, eval_smL _ hXi, eval_smL _ hXi, eval_smL _ hXi, wL0, hv_eq, hv_eq,
    hv_eq, hv_eq, hv_eq]
  generalize eval (wB z t u τ X) (kbar (i + 1) (baseE z i)) = kb
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 5 1 (linE z i (KA (i + 1))).1) = g5
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 6 1 (linE z i (KA (i + 1))).1) = g6
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 7 1 (linE z i (KA (i + 1))).1) = g7
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 8 1 (linE z i (KA (i + 1))).1) = g8
  generalize hornerVal X ((toF (shiftZ z) (litK z i)).map Int.ofNat) = HK
  generalize hornerVal X ((toF (shiftZ z) (litN z i)).map Int.ofNat) = HN
  generalize hornerVal X ((toF (shiftZ z) (litLa z i)).map Int.ofNat) = HA
  generalize hornerVal X ((toF (shiftZ z) (litLb z i)).map Int.ofNat) = HB
  generalize hornerVal X ((toF (shiftZ z) (litLR z i)).map Int.ofNat) = HR
  have h1 : (X ^ (4 * (i + 1)))⁻¹ * X ^ (4 * (i + 1)) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ P.hX0)
  generalize X ^ (4 * (i + 1)) = X4 at h1 ⊢
  generalize X ^ (shiftZ z - 50) = p
  linear_combination (-(p * HN)) * h2 + (u * τ * p * HK) * h1

end NahmDR.BP
