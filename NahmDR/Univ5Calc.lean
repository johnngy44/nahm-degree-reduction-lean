import NahmDR.Univ5Defs
import NahmDR.UnivCalc

/-!
# The universal calculator computes `Ψ₁, …, Ψ₅`

`eval_Psi5`: if the variables of `Univ5Defs.lean` take the values of a matrix `A = (a, b; b, d)`,
shifts `B, C` and a point `X, Y` (`UVal5`), and `D = hessDet a b d X Y ≠ 0`, then
`eval w (get Psi5s j) = Psi a b d B C X Y j` for `j = 1, …, 5`, where `Psi` is the frozen
definition of `Coefficients.lean`.

The proof follows `UnivCalc.lean` line by line, with the Gaussian moments up to degree 30, the
powers of `𝔇` up to 15, and the fifth logarithm coefficient
`λ₅ = T₅ - T₁T₄ - T₂T₃ + T₁²T₃ + T₁T₂² - T₁³T₂ + T₁⁵/5` (`lam_five`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

namespace Univ5

open Calc QPoly Finset Univ

/-! ## Multiplication -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_mulSplit (v : ℕ → R) (q : QPoly) :
    ∀ (n : ℕ) (p : QPoly), eval v (mulSplit n p q) = eval v p * eval v q
  | 0, p => by
    rw [mulSplit, TData.eval_foldr_add, List.map_map]
    exact sum_mulTerm v q p
  | n + 1, p => by
    rw [mulSplit]
    split_ifs
    · rw [TData.eval_foldr_add, List.map_map]
      exact sum_mulTerm v q p
    · rw [eval_add, eval_mulSplit v q n, eval_mulSplit v q n, ← add_mul, ← eval_append,
        List.take_append_drop]

theorem eval_mulL (v : ℕ → R) (p q : QPoly) : eval v (mulL p q) = eval v p * eval v q :=
  eval_mulSplit v q 30 p

end General

/-! ## The values of the variables -/

variable {F : Type*} [Field F] [CharZero F]

/-- The variables of `Univ5Defs.lean` take the values of `A = (a, b; b, d)`, `B, C` and `X, Y`. -/
structure UVal5 (w : ℕ → F) (a b d B C X Y : F) : Prop where
  hD : w 2 = hessDet a b d X Y
  h3 : w 3 = d + Y
  h4 : w 4 = -b
  h5 : w 5 = a + X
  h6 : w 6 = B
  h7 : w 7 = C
  hp : ∀ k ≤ 10, w (8 + k) = evalP k X
  hq : ∀ k ≤ 10, w (19 + k) = evalP k Y

theorem eval_UQ5 (w : ℕ → F) {B C X Y : F} (h6 : w 6 = B) (h7 : w 7 = C)
    (hp : ∀ k ≤ 10, w (8 + k) = evalP k X) (hq : ∀ k ≤ 10, w (19 + k) = evalP k Y)
    {n : ℕ} (hn : n ≤ 10) :
    eval (vz w) (UQ5 n) = U B C X Y n := by
  have hj : ∀ j, eval (vz w) (smul (ucoef n j)
      (add (mul (var nv5 (8 + (n - j))) (pow nv5 (var nv5 0) (n + 2 - 2 * j)))
        (mul (var nv5 (19 + (n - j))) (pow nv5 (var nv5 1) (n + 2 - 2 * j))))) =
      MvPolynomial.C ((bernoulli j : F) * (-1 : F) ^ (n + 2 - 2 * j) /
          ((Nat.factorial j : F) * (Nat.factorial (n + 2 - 2 * j) : F))) *
        (MvPolynomial.C (evalP (n - j) X) * MvPolynomial.X 0 ^ (n + 2 - 2 * j) +
          MvPolynomial.C (evalP (n - j) Y) * MvPolynomial.X 1 ^ (n + 2 - 2 * j)) := by
    intro j
    have e8 : vz w (8 + (n - j)) = MvPolynomial.C (evalP (n - j) X) := by
      rw [vz_ge w (show 2 ≤ 8 + (n - j) by omega), hp (n - j) (by omega)]
    have e19 : vz w (19 + (n - j)) = MvPolynomial.C (evalP (n - j) Y) := by
      rw [vz_ge w (show 2 ≤ 19 + (n - j) by omega), hq (n - j) (by omega)]
    rw [eval_smul, eval_add, eval_mul, eval_mul, eval_pow, eval_pow, eval_var, eval_var,
      eval_var, eval_var, e8, e19, algebraMap_mv, ucoef_cast, vz_zero, vz_one]
  have e6 : vz w 6 = MvPolynomial.C B := by rw [vz_ge w (show 2 ≤ 6 by norm_num), h6]
  have e7 : vz w 7 = MvPolynomial.C C := by rw [vz_ge w (show 2 ≤ 7 by norm_num), h7]
  unfold UQ5 U
  rw [eval_sub, eval_neg, eval_sumRange]
  simp only [hj]
  split_ifs
  · rw [eval_add, eval_mul, eval_mul, eval_var, eval_var, eval_var, eval_var, vz_zero, vz_one,
      e6, e7]
  · rw [eval_nil]

/-- The universal exponential: `E_m = [sᵐ] exp(∑ Uₙ sⁿ)`, `m ≤ 10`. -/
theorem eval_EU5 (w : ℕ → F) {B C X Y : F} (h6 : w 6 = B) (h7 : w 7 = C)
    (hp : ∀ k ≤ 10, w (8 + k) = evalP k X) (hq : ∀ k ≤ 10, w (19 + k) = evalP k Y)
    {m : ℕ} (hm : m ≤ 10) :
    eval (vz w) (get EU5 m) = expSeq (fun n => if n = 0 then 0 else U B C X Y n) m := by
  have hf : ∀ i ≤ 10,
      eval (vz w) (get (tab 10 fun n => if n = 0 then [] else UQ5 n) i) =
      if i = 0 then (0 : MvPolynomial (Fin 2) F) else U B C X Y i := by
    intro i hi
    rw [get_tab _ hi]
    split_ifs
    · rfl
    · exact eval_UQ5 w h6 h7 hp hq hi
  rw [EU5, eval_expS _ nv5 _ _ hm]
  simp only [expSeq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [algebraMap_mv, cpow_congr hf k hm, Rat.cast_inv, Rat.cast_natCast]

/-! ## `T_j` -/

theorem eval_Tfrom5 (w : ℕ → F) {a b d B C X Y : F} (hv : UVal5 w a b d B C X Y)
    (hD : hessDet a b d X Y ≠ 0) {j : ℕ} (hj : j ≤ 5)
    (hdeg : degOK (3 * j) (get EU5 (2 * j)) = true) :
    eval w (Tfrom5 EU5 j) = hessDet a b d X Y ^ (3 * j) * Tcoeff a b d B C X Y j := by
  have hmt : ∀ i k, i ≤ 30 → k ≤ 30 →
      eval w (get (getL mt5 i) k) = moment (w 3) (w 4) (w 5) i k := by
    intro i k hi hk
    rw [mt5, momTab, getL_map_range _ hi, get_tab _ hk, eval_momentQ, eval_var, eval_var,
      eval_var]
  have hDp : ∀ e ≤ 3 * j, eval w (get Dp5 e) = w 2 ^ e := by
    intro e he
    rw [Dp5, get_tab (N := 15) (n := e) _ (by omega), eval_pow, eval_var]
  have hw : eval w (Tfrom5 EU5 j) = eval w (wickQ mt5 Dp5 (3 * j) (get EU5 (2 * j))) := by
    rw [Tfrom5, TData.eval_bsum, TData.eval_wickQ_sum, List.map_map]
    rfl
  have hD2 : w 2 ≠ 0 := by rw [hv.hD]; exact hD
  rw [hw, eval_wickQ w (w 3) (w 4) (w 5) (w 2) hD2 mt5 Dp5 (3 * j) 30 (by omega) hmt hDp _ hdeg]
  simp only [Tcoeff]
  rw [← wick_eval_vz w, eval_EU5 w hv.h6 hv.h7 hv.hp hv.hq (m := 2 * j) (by omega), hv.hD, hv.h3,
    hv.h4, hv.h5]
  simp only [div_eq_inv_mul, mul_neg]

/-! ## The logarithm -/

set_option maxHeartbeats 4000000 in
theorem lam_five (a b d B C X Y : F) :
    lam a b d B C X Y 5 = Tcoeff a b d B C X Y 5 -
      Tcoeff a b d B C X Y 1 * Tcoeff a b d B C X Y 4 -
      Tcoeff a b d B C X Y 2 * Tcoeff a b d B C X Y 3 +
      Tcoeff a b d B C X Y 1 ^ 2 * Tcoeff a b d B C X Y 3 +
      Tcoeff a b d B C X Y 1 * Tcoeff a b d B C X Y 2 ^ 2 -
      Tcoeff a b d B C X Y 1 ^ 3 * Tcoeff a b d B C X Y 2 +
      Tcoeff a b d B C X Y 1 ^ 5 / 5 := by
  simp only [lam, logSeq, cpow, cauchy, unitSeq, Finset.sum_range_succ, Finset.sum_range_zero]
  try push_cast
  try ring

/-- The degree condition, from `degChk5`. -/
theorem degOK5 (hdeg : degChk5 EU5 = true) {j : ℕ} (hj : j ≤ 5) :
    degOK (3 * j) (get EU5 (2 * j)) = true :=
  List.all_eq_true.mp hdeg j (List.mem_range.mpr (by omega))

/-! ## The entries of `psi5From`

Stated for a variable list `E`, so that `rfl` never unfolds the polynomials of `EU5`. -/

theorem get_psi5From_one (E : List QPoly) : get (psi5From E) 1 = Tfrom5 E 1 := rfl

theorem get_psi5From_two (E : List QPoly) :
    get (psi5From E) 2 = sub (Tfrom5 E 2) (smul (1 / 2) (mulL (Tfrom5 E 1) (Tfrom5 E 1))) := rfl

theorem get_psi5From_three (E : List QPoly) :
    get (psi5From E) 3 = add (sub (Tfrom5 E 3) (mulL (Tfrom5 E 1) (Tfrom5 E 2)))
      (smul (1 / 3) (mulL (Tfrom5 E 1) (mulL (Tfrom5 E 1) (Tfrom5 E 1)))) := rfl

theorem get_psi5From_four (E : List QPoly) :
    get (psi5From E) 4 = add (sub (sub (Tfrom5 E 4) (mulL (Tfrom5 E 1) (Tfrom5 E 3)))
      (smul (1 / 2) (mulL (Tfrom5 E 2) (Tfrom5 E 2))))
      (sub (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1)) (Tfrom5 E 2))
        (smul (1 / 4) (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1))
          (mulL (Tfrom5 E 1) (Tfrom5 E 1))))) := rfl

theorem get6_five (a0 a1 a2 a3 a4 a5 : QPoly) : get [a0, a1, a2, a3, a4, a5] 5 = a5 := rfl

/-- The list itself. Both sides are the same term after unfolding `psi5From`, so `rfl` never
unfolds a polynomial operation. -/
theorem psi5From_eq (E : List QPoly) :
    psi5From E =
      [[], Tfrom5 E 1,
        sub (Tfrom5 E 2) (smul (1 / 2) (mulL (Tfrom5 E 1) (Tfrom5 E 1))),
        add (sub (Tfrom5 E 3) (mulL (Tfrom5 E 1) (Tfrom5 E 2)))
          (smul (1 / 3) (mulL (Tfrom5 E 1) (mulL (Tfrom5 E 1) (Tfrom5 E 1)))),
        add (sub (sub (Tfrom5 E 4) (mulL (Tfrom5 E 1) (Tfrom5 E 3)))
          (smul (1 / 2) (mulL (Tfrom5 E 2) (Tfrom5 E 2))))
          (sub (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1)) (Tfrom5 E 2))
            (smul (1 / 4) (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1))
              (mulL (Tfrom5 E 1) (Tfrom5 E 1))))),
        add (add (sub (sub (Tfrom5 E 5) (mulL (Tfrom5 E 1) (Tfrom5 E 4)))
            (mulL (Tfrom5 E 2) (Tfrom5 E 3)))
          (add (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1)) (Tfrom5 E 3))
            (mulL (Tfrom5 E 2) (mulL (Tfrom5 E 1) (Tfrom5 E 2)))))
          (sub (smul (1 / 5) (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1))
              (mulL (Tfrom5 E 1) (mulL (Tfrom5 E 1) (Tfrom5 E 1)))))
            (mulL (Tfrom5 E 2) (mulL (Tfrom5 E 1) (mulL (Tfrom5 E 1) (Tfrom5 E 1)))))] := rfl

theorem get_psi5From_five (E : List QPoly) :
    get (psi5From E) 5 =
      add (add (sub (sub (Tfrom5 E 5) (mulL (Tfrom5 E 1) (Tfrom5 E 4)))
          (mulL (Tfrom5 E 2) (Tfrom5 E 3)))
        (add (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1)) (Tfrom5 E 3))
          (mulL (Tfrom5 E 2) (mulL (Tfrom5 E 1) (Tfrom5 E 2)))))
        (sub (smul (1 / 5) (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1))
            (mulL (Tfrom5 E 1) (mulL (Tfrom5 E 1) (Tfrom5 E 1)))))
          (mulL (Tfrom5 E 2) (mulL (Tfrom5 E 1) (mulL (Tfrom5 E 1) (Tfrom5 E 1))))) := by
  rw [psi5From_eq, get6_five]

/-- **The universal calculator computes `Ψ₁, …, Ψ₅`.** -/
theorem eval_Psi5 (w : ℕ → F) {a b d B C X Y : F} (hv : UVal5 w a b d B C X Y)
    (hD : hessDet a b d X Y ≠ 0) (hdeg : degChk5 EU5 = true) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ 5) :
    eval w (get Psi5s j) = Psi a b d B C X Y j := by
  have t1 := eval_Tfrom5 w hv hD (j := 1) (by norm_num) (degOK5 hdeg (j := 1) (by norm_num))
  have t2 := eval_Tfrom5 w hv hD (j := 2) (by norm_num) (degOK5 hdeg (j := 2) (by norm_num))
  have t3 := eval_Tfrom5 w hv hD (j := 3) (by norm_num) (degOK5 hdeg (j := 3) (by norm_num))
  have t4 := eval_Tfrom5 w hv hD (j := 4) (by norm_num) (degOK5 hdeg (j := 4) (by norm_num))
  have t5 := eval_Tfrom5 w hv hD (j := 5) (by norm_num) (degOK5 hdeg (j := 5) (by norm_num))
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rw [Psi5s]
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [get_psi5From_one, t1, Psi, lam_oneT]
  · rw [get_psi5From_two]
    simp only [eval_sub, eval_smul, eval_mulL, t1, t2, algebraMap_F]
    rw [Psi, lam_two]
    push_cast
    ring
  · rw [get_psi5From_three]
    simp only [eval_add, eval_sub, eval_smul, eval_mulL, t1, t2, t3, algebraMap_F]
    rw [Psi, TData.lam_three]
    push_cast
    ring
  · rw [get_psi5From_four]
    simp only [eval_add, eval_sub, eval_smul, eval_mulL, t1, t2, t3, t4, algebraMap_F]
    rw [Psi, lam_four]
    push_cast
    ring
  · rw [get_psi5From_five]
    simp only [eval_add, eval_sub, eval_smul, eval_mulL, t1, t2, t3, t4, t5, algebraMap_F]
    rw [Psi, lam_five]
    push_cast
    ring

end Univ5

end NahmDR
