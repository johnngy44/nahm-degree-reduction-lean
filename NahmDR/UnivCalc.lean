import NahmDR.UnivDefs
import NahmDR.CalcCorrect

/-!
# The universal calculator computes `Ψⱼ`

`eval_PsiU`: if the variables of `UnivDefs.lean` take the values of a matrix `A = (a, b; b, d)`,
shifts `B, C` and a point `X, Y` (`UVal`), and `D = hessDet a b d X Y ≠ 0`, then
`eval w (get PsiUs j) = Psi a b d B C X Y j` for `j = 1, …, 4`.

The proof follows `CalcCorrect.lean` line by line: `UQu` evaluates to `U` because its variables
`8 + k`, `17 + k` take the values `P_k(X)`, `P_k(Y)`; `expS` evaluates like `expL` (the Cauchy
products are only written in the other order); the Wick sums use moments in the variables
`3, 4, 5` and powers of the variable `2`; the logarithm is expanded by `lam_two`, `lam_four`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

namespace Univ

open Calc QPoly Finset

/-! ## The exponential with the factors exchanged -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_cauchyS (v : ℕ → R) (N : ℕ) (a b : List QPoly) {n : ℕ} (hn : n ≤ N) :
    eval v (get (cauchyS N a b) n) =
      cauchy (fun i => eval v (get a i)) (fun i => eval v (get b i)) n := by
  rw [cauchyS, get_tab _ hn, eval_sumRange]
  simp only [cauchy]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, mul_comm]

/-- Coefficients `0..N` of `f^k`, with `cauchyS`. -/
def cpowS (nv N : ℕ) (f : List QPoly) : ℕ → List QPoly
  | 0 => unitL nv N
  | k + 1 => cauchyS N (cpowS nv N f k) f

theorem eval_cpowS (v : ℕ → R) (nv N : ℕ) (f : List QPoly) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    eval v (get (cpowS nv N f k) n) = cpow (fun i => eval v (get f i)) k n := by
  induction k generalizing n with
  | zero =>
    rw [cpowS, eval_unitL v nv N hn]
    rfl
  | succ k ih =>
    rw [cpowS, eval_cauchyS v N _ _ hn]
    simp only [cpow, cauchy]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih (n := i) (by have := Finset.mem_range.mp hi; omega)]

theorem cpowS_eq_iterate (nv N : ℕ) (f : List QPoly) (k : ℕ) :
    cpowS nv N f k = (fun L => cauchyS N L f)^[k] (unitL nv N) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cpowS, ih, Function.iterate_succ_apply']

theorem getL_powsAuxS (N : ℕ) (f : List QPoly) :
    ∀ (r k : ℕ) (L : List QPoly), k < r →
      getL (powsAuxS N f r L) k = (fun L => cauchyS N L f)^[k] L := by
  intro r
  induction r with
  | zero => intro k L h; omega
  | succ r ih =>
    intro k L h
    cases k with
    | zero => rfl
    | succ k =>
      rw [powsAuxS, Function.iterate_succ_apply]
      exact ih k _ (by omega)

theorem eval_expS (v : ℕ → R) (nv N : ℕ) (f : List QPoly) {m : ℕ} (hm : m ≤ N) :
    eval v (get (expS nv N f) m) =
      ∑ k ∈ range (m + 1), algebraMap ℚ R ((Nat.factorial k : ℚ)⁻¹) *
        cpow (fun i => eval v (get f i)) k m := by
  simp only [expS]
  rw [get_tab _ hm, eval_sumRange]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < N + 1 := by have := Finset.mem_range.mp hk; omega
  rw [eval_smul, getL_powsAuxS N f (N + 1) k _ hk', ← cpowS_eq_iterate, eval_cpowS v nv N f k hm]

/-- The partial products of `mulB`. -/
theorem sum_mulTerm (v : ℕ → R) (q : QPoly) :
    ∀ p : QPoly, (p.map fun t => eval v (mulTerm t.1 t.2 q)).sum = eval v p * eval v q
  | [] => by simp
  | (m, c) :: p => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_mulTerm v q p, eval_mulTerm, eval_cons]
    ring

theorem eval_mulB (v : ℕ → R) (p q : QPoly) : eval v (mulB p q) = eval v p * eval v q := by
  rw [mulB, TData.eval_bsum, List.map_map]
  exact sum_mulTerm v q p

end General

/-! ## The values of the variables -/

variable {F : Type*} [Field F] [CharZero F]

/-- The variables of `UnivDefs.lean` take the values of `A = (a, b; b, d)`, `B, C` and `X, Y`. -/
structure UVal (w : ℕ → F) (a b d B C X Y : F) : Prop where
  hD : w 2 = hessDet a b d X Y
  h3 : w 3 = d + Y
  h4 : w 4 = -b
  h5 : w 5 = a + X
  h6 : w 6 = B
  h7 : w 7 = C
  hp : ∀ k ≤ 8, w (8 + k) = evalP k X
  hq : ∀ k ≤ 8, w (17 + k) = evalP k Y

theorem vz_ge (w : ℕ → F) {i : ℕ} (hi : 2 ≤ i) : vz w i = MvPolynomial.C (w i) := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [vz, h0, h1]

theorem eval_UQu (w : ℕ → F) {B C X Y : F} (h6 : w 6 = B) (h7 : w 7 = C)
    (hp : ∀ k ≤ 8, w (8 + k) = evalP k X) (hq : ∀ k ≤ 8, w (17 + k) = evalP k Y)
    {n : ℕ} (hn : n ≤ 8) :
    eval (vz w) (UQu n) = U B C X Y n := by
  have hj : ∀ j, eval (vz w) (smul (ucoef n j)
      (add (mul (var nvU (8 + (n - j))) (pow nvU (var nvU 0) (n + 2 - 2 * j)))
        (mul (var nvU (17 + (n - j))) (pow nvU (var nvU 1) (n + 2 - 2 * j))))) =
      MvPolynomial.C ((bernoulli j : F) * (-1 : F) ^ (n + 2 - 2 * j) /
          ((Nat.factorial j : F) * (Nat.factorial (n + 2 - 2 * j) : F))) *
        (MvPolynomial.C (evalP (n - j) X) * MvPolynomial.X 0 ^ (n + 2 - 2 * j) +
          MvPolynomial.C (evalP (n - j) Y) * MvPolynomial.X 1 ^ (n + 2 - 2 * j)) := by
    intro j
    have e8 : vz w (8 + (n - j)) = MvPolynomial.C (evalP (n - j) X) := by
      rw [vz_ge w (show 2 ≤ 8 + (n - j) by omega), hp (n - j) (by omega)]
    have e17 : vz w (17 + (n - j)) = MvPolynomial.C (evalP (n - j) Y) := by
      rw [vz_ge w (show 2 ≤ 17 + (n - j) by omega), hq (n - j) (by omega)]
    rw [eval_smul, eval_add, eval_mul, eval_mul, eval_pow, eval_pow, eval_var, eval_var,
      eval_var, eval_var, e8, e17, algebraMap_mv, ucoef_cast, vz_zero, vz_one]
  have e6 : vz w 6 = MvPolynomial.C B := by rw [vz_ge w (show 2 ≤ 6 by norm_num), h6]
  have e7 : vz w 7 = MvPolynomial.C C := by rw [vz_ge w (show 2 ≤ 7 by norm_num), h7]
  unfold UQu U
  rw [eval_sub, eval_neg, eval_sumRange]
  simp only [hj]
  split_ifs
  · rw [eval_add, eval_mul, eval_mul, eval_var, eval_var, eval_var, eval_var, vz_zero, vz_one,
      e6, e7]
  · rw [eval_nil]

/-- The universal exponential: `E_m = [sᵐ] exp(∑ Uₙ sⁿ)`. -/
theorem eval_EU (w : ℕ → F) {B C X Y : F} (h6 : w 6 = B) (h7 : w 7 = C)
    (hp : ∀ k ≤ 8, w (8 + k) = evalP k X) (hq : ∀ k ≤ 8, w (17 + k) = evalP k Y)
    {m : ℕ} (hm : m ≤ 8) :
    eval (vz w) (get EU m) = expSeq (fun n => if n = 0 then 0 else U B C X Y n) m := by
  have hf : ∀ i ≤ 8,
      eval (vz w) (get (tab 8 fun n => if n = 0 then [] else UQu n) i) =
      if i = 0 then (0 : MvPolynomial (Fin 2) F) else U B C X Y i := by
    intro i hi
    rw [get_tab _ hi]
    split_ifs
    · rfl
    · exact eval_UQu w h6 h7 hp hq hi
  rw [EU, eval_expS _ nvU _ _ hm]
  simp only [expSeq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [algebraMap_mv, cpow_congr hf k hm, Rat.cast_inv, Rat.cast_natCast]

/-! ## `T_j` -/

theorem eval_TfromE (w : ℕ → F) {a b d B C X Y : F} (hv : UVal w a b d B C X Y)
    (hD : hessDet a b d X Y ≠ 0) {j : ℕ} (hj : j ≤ 4)
    (hdeg : degOK (3 * j) (get EU (2 * j)) = true) :
    eval w (TfromE EU j) = hessDet a b d X Y ^ (3 * j) * Tcoeff a b d B C X Y j := by
  have hmt : ∀ i k, i ≤ 24 → k ≤ 24 →
      eval w (get (getL mtU i) k) = moment (w 3) (w 4) (w 5) i k := by
    intro i k hi hk
    rw [mtU, momTab, getL_map_range _ hi, get_tab _ hk, eval_momentQ, eval_var, eval_var,
      eval_var]
  have hDp : ∀ e ≤ 3 * j, eval w (get DpU e) = w 2 ^ e := by
    intro e he
    rw [DpU, get_tab (N := 12) (n := e) _ (by omega), eval_pow, eval_var]
  have hw : eval w (TfromE EU j) = eval w (wickQ mtU DpU (3 * j) (get EU (2 * j))) := by
    rw [TfromE, TData.eval_bsum, TData.eval_wickQ_sum, List.map_map]
    rfl
  have hD2 : w 2 ≠ 0 := by rw [hv.hD]; exact hD
  rw [hw, eval_wickQ w (w 3) (w 4) (w 5) (w 2) hD2 mtU DpU (3 * j) 24 (by omega) hmt hDp _ hdeg]
  simp only [Tcoeff]
  rw [← wick_eval_vz w, eval_EU w hv.h6 hv.h7 hv.hp hv.hq (m := 2 * j) (by omega), hv.hD, hv.h3,
    hv.h4, hv.h5]
  simp only [div_eq_inv_mul, mul_neg]

/-! ## The logarithm -/

theorem lam_two (a b d B C X Y : F) :
    lam a b d B C X Y 2 = Tcoeff a b d B C X Y 2 - Tcoeff a b d B C X Y 1 ^ 2 / 2 := by
  simp only [lam, logSeq, cpow, cauchy, unitSeq, Finset.sum_range_succ, Finset.sum_range_zero]
  try push_cast
  try ring

theorem lam_four (a b d B C X Y : F) :
    lam a b d B C X Y 4 = Tcoeff a b d B C X Y 4 -
      Tcoeff a b d B C X Y 1 * Tcoeff a b d B C X Y 3 - Tcoeff a b d B C X Y 2 ^ 2 / 2 +
      Tcoeff a b d B C X Y 1 ^ 2 * Tcoeff a b d B C X Y 2 - Tcoeff a b d B C X Y 1 ^ 4 / 4 := by
  simp only [lam, logSeq, cpow, cauchy, unitSeq, Finset.sum_range_succ, Finset.sum_range_zero]
  try push_cast
  try ring

/-- The degree condition, from `degChk`. -/
theorem degOK_of_degChk (hdeg : degChk EU = true) {j : ℕ} (hj : j ≤ 4) :
    degOK (3 * j) (get EU (2 * j)) = true :=
  List.all_eq_true.mp hdeg j (List.mem_range.mpr (by omega))

/-! ## The entries of `psiFrom`

These are stated for a variable list `E`, so that `rfl` never unfolds the polynomials of `EU`
(a definitional unfolding of `TfromE EU j` would evaluate them). -/

theorem get_psiFrom_one (E : List QPoly) : get (psiFrom E) 1 = TfromE E 1 := rfl

theorem get_psiFrom_two (E : List QPoly) :
    get (psiFrom E) 2 = sub (TfromE E 2) (smul (1 / 2) (mulB (TfromE E 1) (TfromE E 1))) := rfl

theorem get_psiFrom_three (E : List QPoly) :
    get (psiFrom E) 3 = add (sub (TfromE E 3) (mulB (TfromE E 1) (TfromE E 2)))
      (smul (1 / 3) (mulB (TfromE E 1) (mulB (TfromE E 1) (TfromE E 1)))) := rfl

theorem get_psiFrom_four (E : List QPoly) :
    get (psiFrom E) 4 = add (sub (sub (TfromE E 4) (mulB (TfromE E 1) (TfromE E 3)))
      (smul (1 / 2) (mulB (TfromE E 2) (TfromE E 2))))
      (sub (mulB (mulB (TfromE E 1) (TfromE E 1)) (TfromE E 2))
        (smul (1 / 4) (mulB (mulB (TfromE E 1) (TfromE E 1))
          (mulB (TfromE E 1) (TfromE E 1))))) := rfl

theorem lam_oneT (a b d B C X Y : F) : lam a b d B C X Y 1 = Tcoeff a b d B C X Y 1 := by
  simp [lam, logSeq, cpow, cauchy, unitSeq, Finset.sum_range_succ]

/-- **The universal calculator computes `Ψⱼ`.** -/
theorem eval_PsiU (w : ℕ → F) {a b d B C X Y : F} (hv : UVal w a b d B C X Y)
    (hD : hessDet a b d X Y ≠ 0) (hdeg : degChk EU = true) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ 4) :
    eval w (get PsiUs j) = Psi a b d B C X Y j := by
  have t1 := eval_TfromE w hv hD (j := 1) (by norm_num)
    (degOK_of_degChk hdeg (j := 1) (by norm_num))
  have t2 := eval_TfromE w hv hD (j := 2) (by norm_num)
    (degOK_of_degChk hdeg (j := 2) (by norm_num))
  have t3 := eval_TfromE w hv hD (j := 3) (by norm_num)
    (degOK_of_degChk hdeg (j := 3) (by norm_num))
  have t4 := eval_TfromE w hv hD (j := 4) (by norm_num)
    (degOK_of_degChk hdeg (j := 4) (by norm_num))
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rw [PsiUs]
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [get_psiFrom_one, t1, Psi, lam_oneT]
  · rw [get_psiFrom_two]
    simp only [eval_sub, eval_smul, eval_mulB, t1, t2, algebraMap_F]
    rw [Psi, lam_two]
    push_cast
    ring
  · rw [get_psiFrom_three]
    simp only [eval_add, eval_sub, eval_smul, eval_mulB, t1, t2, t3, algebraMap_F]
    rw [Psi, TData.lam_three]
    push_cast
    ring
  · rw [get_psiFrom_four]
    simp only [eval_add, eval_sub, eval_smul, eval_mulB, t1, t2, t3, t4, algebraMap_F]
    rw [Psi, lam_four]
    push_cast
    ring

end Univ

end NahmDR
