import NahmDR.Calc
import NahmDR.QPolyEval
import NahmDR.Series

/-!
# Correctness of the λⱼ calculator

**`PsiL_correct`.** Let the parameters be `QPoly`s `qa, …, qY` in the variables `2, 3, …`, and let
`w` give these variables values in a field `F` of characteristic zero. If the four inputs of `U`
do not involve the Gaussian variables (`zfreeB`), the degree check `degAll` passes, and
`D = hessDet ≠ 0`, then for `j ≤ J`

  `eval w (get (PsiL nv qa … qY J) j) = Psi (eval w qa) … (eval w qY) j`.

So an identity `Ψⱼ = Q` between the frozen `Psi` and an explicit polynomial `Q` follows from
the single computation `sub (get (PsiL …) j) Q = []`, which is checked by running the calculator.

The proof follows the definitions in order: `P_k` (as coefficient lists, against `Pn`), `U_n`
(evaluated with `z₁, z₂` kept as the variables of `MvPolynomial (Fin 2) F`), powers and the
exponential, the Gaussian moments with the covariance scaled by `D`, and the logarithm
(`logSeq_scale` absorbs the powers `D^{3j}`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

namespace Calc

open QPoly Finset

/-! ## Sums and tables -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_sumRange (v : ℕ → R) (f : ℕ → QPoly) (n : ℕ) :
    eval v (sumRange f n) = ∑ j ∈ range n, eval v (f j) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, eval_add, ih, Finset.sum_range_succ]

theorem get_tab {N n : ℕ} (f : ℕ → QPoly) (hn : n ≤ N) : get (tab N f) n = f n := by
  have h : n < N + 1 := by omega
  unfold get tab
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem getL_map_range {M i : ℕ} (g : ℕ → List QPoly) (hi : i ≤ M) :
    getL ((List.range (M + 1)).map g) i = g i := by
  have h : i < M + 1 := by omega
  unfold getL
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem eval_cauchyL (v : ℕ → R) (N : ℕ) (a b : List QPoly) {n : ℕ} (hn : n ≤ N) :
    eval v (get (cauchyL N a b) n) =
      cauchy (fun i => eval v (get a i)) (fun i => eval v (get b i)) n := by
  rw [cauchyL, get_tab _ hn, eval_sumRange]
  simp only [cauchy, eval_mul]

theorem eval_unitL (v : ℕ → R) (nv N : ℕ) {n : ℕ} (hn : n ≤ N) :
    eval v (get (unitL nv N) n) = (unitSeq n : R) := by
  rw [unitL, get_tab _ hn]
  simp only [unitSeq]
  split_ifs
  · rw [eval_const, map_one]
  · rfl

theorem eval_cpowL (v : ℕ → R) (nv N : ℕ) (f : List QPoly) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    eval v (get (cpowL nv N f k) n) = cpow (fun i => eval v (get f i)) k n := by
  induction k generalizing n with
  | zero =>
    rw [cpowL, eval_unitL v nv N hn]
    rfl
  | succ k ih =>
    rw [cpowL, eval_cauchyL v N _ _ hn]
    simp only [cpow, cauchy]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih (n := i) (by have := Finset.mem_range.mp hi; omega)]

theorem cpowL_eq_iterate (nv N : ℕ) (f : List QPoly) (k : ℕ) :
    cpowL nv N f k = (fun L => cauchyL N L f)^[k] (unitL nv N) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cpowL, ih, Function.iterate_succ_apply']

theorem getL_powsAux (N : ℕ) (f : List QPoly) :
    ∀ (r k : ℕ) (L : List QPoly), k < r →
      getL (powsAux N f r L) k = (fun L => cauchyL N L f)^[k] L := by
  intro r
  induction r with
  | zero => intro k L h; omega
  | succ r ih =>
    intro k L h
    cases k with
    | zero => rfl
    | succ k =>
      rw [powsAux, Function.iterate_succ_apply]
      exact ih k _ (by omega)

theorem getL_powsL (nv N : ℕ) (f : List QPoly) {k : ℕ} (hk : k ≤ N) :
    getL (powsL nv N f) k = cpowL nv N f k := by
  rw [powsL, getL_powsAux N f (N + 1) k _ (by omega), cpowL_eq_iterate]

theorem eval_expL (v : ℕ → R) (nv N : ℕ) (f : List QPoly) {m : ℕ} (hm : m ≤ N) :
    eval v (get (expL nv N f) m) =
      ∑ k ∈ range (m + 1), algebraMap ℚ R ((Nat.factorial k : ℚ)⁻¹) *
        cpow (fun i => eval v (get f i)) k m := by
  simp only [expL]
  rw [get_tab _ hm, eval_sumRange]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [eval_smul, getL_powsL nv N f (k := k) (by have := Finset.mem_range.mp hk; omega),
    eval_cpowL v nv N f k hm]

/-- `cpow` only depends on the coefficients up to the index. -/
theorem cpow_congr {S : Type*} [CommSemiring S] {f g : ℕ → S} {N : ℕ} (h : ∀ i ≤ N, f i = g i)
    (k : ℕ) {m : ℕ} (hm : m ≤ N) : cpow f k m = cpow g k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [cpow, cauchy]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [ih (m := i) (by omega), h (m - i) (by omega)]

/-- The first two exponents of a monomial, and the rest. -/
theorem evalMon_split (v : ℕ → R) (m : Mon) :
    evalMon v m = v 0 ^ m.getD 0 0 * v 1 ^ m.getD 1 0 * evalMonAux v 2 (m.drop 2) := by
  match m with
  | [] => simp [evalMon, evalMonAux]
  | [e] => simp [evalMon, evalMonAux]
  | e :: e' :: rest => simp [evalMon, evalMonAux, mul_assoc]

end General

/-! ## The polynomials `P_k` -/

/-- `∑ cᵢ xⁱ` by Horner's rule. -/
def hornerVal {S : Type*} [CommRing S] (x : S) : List ℤ → S
  | [] => 0
  | c :: cs => (c : S) + x * hornerVal x cs

theorem eval_hornerQ {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℕ → R) (nv : ℕ) (u : QPoly)
    (l : List ℤ) : eval v (hornerQ nv u l) = hornerVal (eval v u) l := by
  induction l with
  | nil => rfl
  | cons c cs ih => rw [hornerQ, eval_add, eval_const, eval_mul, ih, hornerVal, map_intCast]

theorem map_hornerVal {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (x : S) (l : List ℤ) :
    φ (hornerVal x l) = hornerVal (φ x) l := by
  induction l with
  | nil => simp [hornerVal]
  | cons c cs ih => rw [hornerVal, hornerVal, map_add, map_mul, map_intCast, ih]

section Pn

open Polynomial

/-- The polynomial with coefficient list `l`. -/
def listPoly (l : List ℤ) : ℤ[X] := hornerVal X l

theorem listPoly_addL (l₁ l₂ : List ℤ) : listPoly (addL l₁ l₂) = listPoly l₁ + listPoly l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [addL, listPoly, hornerVal]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [addL, listPoly, hornerVal]
    | cons b bs =>
      simp only [addL, listPoly, hornerVal] at ih ⊢
      rw [ih]
      push_cast
      ring

theorem listPoly_derivAux (i : ℕ) (l : List ℤ) :
    listPoly (derivAux i l) = (i : ℤ[X]) * listPoly l + X * derivative (listPoly l) := by
  induction l generalizing i with
  | nil => simp [derivAux, listPoly, hornerVal]
  | cons c cs ih =>
    simp only [derivAux, listPoly, hornerVal] at ih ⊢
    rw [ih]
    simp only [derivative_add, derivative_mul, derivative_intCast, derivative_X, zero_add,
      one_mul]
    push_cast
    ring

theorem listPoly_derivL (l : List ℤ) : listPoly (derivL l) = derivative (listPoly l) := by
  cases l with
  | nil => simp [derivL, derivAux, listPoly, hornerVal]
  | cons c cs =>
    rw [derivL, List.tail_cons, listPoly_derivAux]
    simp only [listPoly, hornerVal, derivative_add, derivative_mul, derivative_intCast,
      derivative_X, zero_add, one_mul]
    push_cast
    ring

theorem listPoly_xMul (l : List ℤ) : listPoly (xMul l) = X * (1 + X) * listPoly l := by
  rw [xMul, listPoly_addL]
  simp only [listPoly, hornerVal]
  push_cast
  ring

theorem listPoly_pnc (k : ℕ) : listPoly (pnc k) = Pn k := by
  induction k with
  | zero =>
    simp only [pnc, Pn, listPoly, hornerVal]
    push_cast
    ring
  | succ k ih => rw [pnc, Pn, listPoly_xMul, listPoly_derivL, ih]

theorem evalP_eq_hornerVal {F : Type*} [Field F] [CharZero F] (k : ℕ) (x : F) :
    evalP k x = hornerVal x (pnc k) := by
  have h := map_hornerVal (Polynomial.eval₂RingHom (Int.castRingHom F) x) X (pnc k)
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
  rw [evalP, ← listPoly_pnc, ← h]
  rfl

end Pn

/-! ## The Gaussian variables -/

variable {F : Type*} [Field F] [CharZero F]

/-- `z₁, z₂` as the variables of `MvPolynomial (Fin 2) F`, the parameters as constants. -/
def vz (w : ℕ → F) : ℕ → MvPolynomial (Fin 2) F :=
  fun i => if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else
    MvPolynomial.C (w i)

theorem vz_zero (w : ℕ → F) : vz w 0 = MvPolynomial.X 0 := rfl

theorem vz_one (w : ℕ → F) : vz w 1 = MvPolynomial.X 1 := rfl

theorem algebraMap_mv (q : ℚ) :
    algebraMap ℚ (MvPolynomial (Fin 2) F) q = MvPolynomial.C (q : F) := by
  rw [MvPolynomial.algebraMap_apply, eq_ratCast (algebraMap ℚ F)]

theorem algebraMap_F (q : ℚ) : algebraMap ℚ F q = (q : F) := eq_ratCast (algebraMap ℚ F) q

theorem evalMonAux_vz (w : ℕ → F) (m : Mon) :
    ∀ i, 2 ≤ i → evalMonAux (vz w) i m = MvPolynomial.C (evalMonAux w i m) := by
  induction m with
  | nil => intro i _; simp [evalMonAux]
  | cons e es ih =>
    intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have hv : vz w i = MvPolynomial.C (w i) := by simp [vz, h0, h1]
    rw [evalMonAux, evalMonAux, hv, ih (i + 1) (by omega), map_mul, map_pow]

theorem evalMon_vz (w : ℕ → F) (m : Mon) :
    evalMon (vz w) m = MvPolynomial.X 0 ^ m.getD 0 0 * MvPolynomial.X 1 ^ m.getD 1 0 *
      MvPolynomial.C (evalMonAux w 2 (m.drop 2)) := by
  rw [evalMon_split, vz_zero, vz_one, evalMonAux_vz w _ 2 le_rfl]

/-- No term involves the Gaussian variables. -/
def zfreeB (q : QPoly) : Bool :=
  q.all fun t => t.1.getD 0 0 == 0 && t.1.getD 1 0 == 0

theorem eval_vz_zfree (w : ℕ → F) (q : QPoly) (h : zfreeB q = true) :
    eval (vz w) q = MvPolynomial.C (eval w q) := by
  induction q with
  | nil => simp
  | cons t q ih =>
    obtain ⟨m, c⟩ := t
    simp only [zfreeB, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, h1⟩, hq⟩ := h
    rw [eval_cons, eval_cons, ih hq, evalMon_vz, evalMon_split w m, h0, h1, algebraMap_mv,
      algebraMap_F]
    simp

/-! ## `U_n` -/

theorem eval_evalPQ (w : ℕ → F) (nv k : ℕ) (u : QPoly) (hu : zfreeB u = true) :
    eval (vz w) (evalPQ nv k u) = MvPolynomial.C (evalP k (eval w u)) := by
  rw [evalPQ, eval_hornerQ, eval_vz_zfree w u hu, ← map_hornerVal, evalP_eq_hornerVal]

/-! ## The Bernoulli table -/

theorem bernoulli'_five : bernoulli' 5 = 0 := bernoulli'_odd_eq_zero ⟨2, by norm_num⟩ (by norm_num)

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, c2, c3, c4, c5]

theorem bernTab_eq (j : ℕ) : bernTab j = bernoulli j := by
  match j with
  | 0 => rw [bernoulli_zero]; rfl
  | 1 => rw [bernoulli_one]; rfl
  | 2 => rw [bernoulli_eq_bernoulli'_of_ne_one (n := 2) (by norm_num), bernoulli'_two]; rfl
  | 3 => rw [bernoulli_eq_bernoulli'_of_ne_one (n := 3) (by norm_num), bernoulli'_three]; rfl
  | 4 => rw [bernoulli_eq_bernoulli'_of_ne_one (n := 4) (by norm_num), bernoulli'_four]; rfl
  | 5 => rw [bernoulli_eq_bernoulli'_of_ne_one (n := 5) (by norm_num), bernoulli'_five]; rfl
  | 6 => rw [bernoulli_eq_bernoulli'_of_ne_one (n := 6) (by norm_num), bernoulli'_six]; rfl
  | j + 7 => rfl

theorem ucoef_cast (n j : ℕ) :
    ((ucoef n j : ℚ) : F) = (bernoulli j : F) * (-1 : F) ^ (n + 2 - 2 * j) /
      ((Nat.factorial j : F) * (Nat.factorial (n + 2 - 2 * j) : F)) := by
  unfold ucoef
  rw [bernTab_eq]
  push_cast
  ring

theorem eval_UQ (w : ℕ → F) (nv : ℕ) (qB qC qX qY : QPoly) (hB : zfreeB qB = true)
    (hC : zfreeB qC = true) (hX : zfreeB qX = true) (hY : zfreeB qY = true) (n : ℕ) :
    eval (vz w) (UQ nv qB qC qX qY n) = U (eval w qB) (eval w qC) (eval w qX) (eval w qY) n := by
  have hj : ∀ j, eval (vz w) (smul (ucoef n j)
      (add (mul (evalPQ nv (n - j) qX) (pow nv (var nv 0) (n + 2 - 2 * j)))
        (mul (evalPQ nv (n - j) qY) (pow nv (var nv 1) (n + 2 - 2 * j))))) =
      MvPolynomial.C ((bernoulli j : F) * (-1 : F) ^ (n + 2 - 2 * j) /
          ((Nat.factorial j : F) * (Nat.factorial (n + 2 - 2 * j) : F))) *
        (MvPolynomial.C (evalP (n - j) (eval w qX)) * MvPolynomial.X 0 ^ (n + 2 - 2 * j) +
          MvPolynomial.C (evalP (n - j) (eval w qY)) * MvPolynomial.X 1 ^ (n + 2 - 2 * j)) := by
    intro j
    rw [eval_smul, eval_add, eval_mul, eval_mul, eval_pow, eval_pow, eval_var, eval_var,
      eval_evalPQ w nv _ qX hX, eval_evalPQ w nv _ qY hY, algebraMap_mv, ucoef_cast, vz_zero,
      vz_one]
  unfold UQ U
  rw [eval_sub, eval_neg, eval_sumRange]
  simp only [hj]
  split_ifs
  · rw [eval_add, eval_mul, eval_mul, eval_var, eval_var, vz_zero, vz_one, eval_vz_zfree w qB hB,
      eval_vz_zfree w qC hC]
  · rw [eval_nil]

/-- The Gaussian exponential: `E_m = [sᵐ] exp(∑ Uₙ sⁿ)`. -/
theorem eval_expU (w : ℕ → F) (nv : ℕ) (qB qC qX qY : QPoly) (hB : zfreeB qB = true)
    (hC : zfreeB qC = true) (hX : zfreeB qX = true) (hY : zfreeB qY = true) (J : ℕ) {m : ℕ}
    (hm : m ≤ 2 * J) :
    eval (vz w) (get (expU nv qB qC qX qY J) m) =
      expSeq (fun n => if n = 0 then 0 else U (eval w qB) (eval w qC) (eval w qX) (eval w qY) n)
        m := by
  have hf : ∀ i ≤ 2 * J,
      eval (vz w) (get (tab (2 * J) fun n => if n = 0 then [] else UQ nv qB qC qX qY n) i) =
      if i = 0 then (0 : MvPolynomial (Fin 2) F) else
        U (eval w qB) (eval w qC) (eval w qX) (eval w qY) i := by
    intro i hi
    rw [get_tab _ hi]
    split_ifs
    · rfl
    · exact eval_UQ w nv qB qC qX qY hB hC hX hY i
  rw [expU, eval_expL _ nv _ _ hm]
  simp only [expSeq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [algebraMap_mv, cpow_congr hf k hm, Rat.cast_inv, Rat.cast_natCast]

/-! ## Moments and the Wick expectation -/

theorem eval_momentQ (v : ℕ → F) (nv : ℕ) (s11 s12 s22 : QPoly) (i k : ℕ) :
    eval v (momentQ nv s11 s12 s22 i k) = moment (eval v s11) (eval v s12) (eval v s22) i k := by
  rw [momentQ, eval_sumRange, moment]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [eval_smul, eval_mul, eval_mul, eval_pow, eval_pow, eval_pow, algebraMap_F]
    push_cast
    ring
  · rfl

/-- A moment of total degree `i + k` scales by `c^((i+k)/2)` with the covariance. -/
theorem moment_smul (c s11 s12 s22 : F) (i k : ℕ) :
    moment (c * s11) (c * s12) (c * s22) i k = c ^ ((i + k) / 2) * moment s11 s12 s22 i k := by
  unfold moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ min i k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  split_ifs with h
  · have he : (i + k) / 2 = (i - m) / 2 + (k - m) / 2 + m := by omega
    rw [he]
    ring
  · simp

/-- The Wick expectation of a polynomial written in the Gaussian variables. -/
def wickList (w : ℕ → F) (s11 s12 s22 : F) : QPoly → F
  | [] => 0
  | (m, c) :: p => (c : F) * evalMonAux w 2 (m.drop 2) * moment s11 s12 s22 (m.getD 0 0)
      (m.getD 1 0) + wickList w s11 s12 s22 p

theorem wick_eval_vz (w : ℕ → F) (s11 s12 s22 : F) (p : QPoly) :
    wick s11 s12 s22 (eval (vz w) p) = wickList w s11 s12 s22 p := by
  induction p with
  | nil => exact wick_zero s11 s12 s22
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    have h : algebraMap ℚ (MvPolynomial (Fin 2) F) c * evalMon (vz w) m =
        MvPolynomial.C ((c : F) * evalMonAux w 2 (m.drop 2)) *
          (MvPolynomial.X 0 ^ m.getD 0 0 * MvPolynomial.X 1 ^ m.getD 1 0) := by
      rw [algebraMap_mv, evalMon_vz, map_mul]
      ring
    rw [eval_cons, wick_add, h, wick_C_mul, wick_X_pow_mul_X_pow, ih, wickList]

theorem eval_wickQ (w : ℕ → F) (s11 s12 s22 D : F) (hD : D ≠ 0) (mt : List (List QPoly))
    (Dp : List QPoly) (N M : ℕ) (hNM : 2 * N ≤ M)
    (hmt : ∀ i k, i ≤ M → k ≤ M → eval w (get (getL mt i) k) = moment s11 s12 s22 i k)
    (hDp : ∀ e ≤ N, eval w (get Dp e) = D ^ e) (p : QPoly) (hdeg : degOK N p = true) :
    eval w (wickQ mt Dp N p) = D ^ N * wickList w (D⁻¹ * s11) (D⁻¹ * s12) (D⁻¹ * s22) p := by
  induction p with
  | nil => simp [wickQ, wickList, eval_nil]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [degOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    obtain ⟨hmk, hp⟩ := hdeg
    have hcons : wickQ mt Dp N ((m, c) :: p) =
        add (mulTerm (zeroZ m) c (mul (get (getL mt (m.getD 0 0)) (m.getD 1 0))
          (get Dp (N - (m.getD 0 0 + m.getD 1 0) / 2)))) (wickQ mt Dp N p) := rfl
    have hz : evalMon w (zeroZ m) = evalMonAux w 2 (m.drop 2) := by
      simp [zeroZ, evalMon, evalMonAux]
    have hpow : D ^ N = D ^ (N - (m.getD 0 0 + m.getD 1 0) / 2) *
        D ^ ((m.getD 0 0 + m.getD 1 0) / 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hDh : D ^ ((m.getD 0 0 + m.getD 1 0) / 2) * (D ^ ((m.getD 0 0 + m.getD 1 0) / 2))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hD)
    rw [hcons, eval_add, ih hp, eval_mulTerm, eval_mul,
      hmt (m.getD 0 0) (m.getD 1 0) (by omega) (by omega),
      hDp (N - (m.getD 0 0 + m.getD 1 0) / 2) (by omega), wickList, moment_smul, algebraMap_F, hz,
      hpow, inv_pow]
    linear_combination (-((c : F) * evalMonAux w 2 (m.drop 2) *
      moment s11 s12 s22 (m.getD 0 0) (m.getD 1 0) * D ^ (N - (m.getD 0 0 + m.getD 1 0) / 2))) * hDh

/-! ## `T_j` and `Ψⱼ` -/

theorem eval_hessQ (w : ℕ → F) (qa qb qd qX qY : QPoly) :
    eval w (hessQ qa qb qd qX qY) =
      hessDet (eval w qa) (eval w qb) (eval w qd) (eval w qX) (eval w qY) := by
  rw [hessQ, eval_sub, eval_mul, eval_mul, eval_add, eval_add, hessDet]
  ring

theorem eval_TtL (w : ℕ → F) (nv : ℕ) (qa qb qd qB qC qX qY : QPoly) (hB : zfreeB qB = true)
    (hC : zfreeB qC = true) (hX : zfreeB qX = true) (hY : zfreeB qY = true) (J : ℕ)
    (hdeg : degAll nv qB qC qX qY J = true)
    (hD : hessDet (eval w qa) (eval w qb) (eval w qd) (eval w qX) (eval w qY) ≠ 0)
    {j : ℕ} (hj : j ≤ J) :
    eval w (get (TtL nv qa qb qd qB qC qX qY J) j) =
      if j = 0 then 0 else
        hessDet (eval w qa) (eval w qb) (eval w qd) (eval w qX) (eval w qY) ^ (3 * j) *
          Tcoeff (eval w qa) (eval w qb) (eval w qd) (eval w qB) (eval w qC) (eval w qX)
            (eval w qY) j := by
  simp only [TtL]
  rw [get_tab _ hj]
  split_ifs with h0
  · rfl
  · have hdj : degOK (3 * j) (get (expU nv qB qC qX qY J) (2 * j)) = true := by
      simp only [degAll, List.all_eq_true, List.mem_range] at hdeg
      exact hdeg j (by omega)
    have hmt : ∀ i k, i ≤ 6 * J → k ≤ 6 * J →
        eval w (get (getL (momTab nv (add qd qY) (neg qb) (add qa qX) (6 * J)) i) k) =
          moment (eval w qd + eval w qY) (-eval w qb) (eval w qa + eval w qX) i k := by
      intro i k hi hk
      rw [momTab, getL_map_range _ hi, get_tab _ hk, eval_momentQ, eval_add, eval_add, eval_neg]
    have hDp : ∀ e ≤ 3 * j, eval w (get (tab (3 * J) (pow nv (hessQ qa qb qd qX qY))) e) =
        hessDet (eval w qa) (eval w qb) (eval w qd) (eval w qX) (eval w qY) ^ e := by
      intro e he
      rw [get_tab (N := 3 * J) (n := e) _ (by omega), eval_pow, eval_hessQ]
    rw [eval_wickQ w _ _ _ _ hD _ _ (3 * j) (6 * J) (by omega) hmt hDp _ hdj]
    simp only [Tcoeff]
    rw [← wick_eval_vz w, eval_expU w nv qB qC qX qY hB hC hX hY J (m := 2 * j) (by omega)]
    simp only [div_eq_inv_mul, mul_neg]

/-- **The calculator computes `Ψⱼ`.** -/
theorem PsiL_correct (w : ℕ → F) (nv : ℕ) (qa qb qd qB qC qX qY : QPoly)
    (hB : zfreeB qB = true) (hC : zfreeB qC = true) (hX : zfreeB qX = true)
    (hY : zfreeB qY = true) (J : ℕ) (hdeg : degAll nv qB qC qX qY J = true)
    (hD : hessDet (eval w qa) (eval w qb) (eval w qd) (eval w qX) (eval w qY) ≠ 0)
    {j : ℕ} (hj : j ≤ J) :
    eval w (get (PsiL nv qa qb qd qB qC qX qY J) j) =
      Psi (eval w qa) (eval w qb) (eval w qd) (eval w qB) (eval w qC) (eval w qX) (eval w qY)
        j := by
  have htt : ∀ i ≤ J, eval w (get (TtL nv qa qb qd qB qC qX qY J) i) =
      (hessDet (eval w qa) (eval w qb) (eval w qd) (eval w qX) (eval w qY) ^ 3) ^ i *
        (if i = 0 then 0 else Tcoeff (eval w qa) (eval w qb) (eval w qd) (eval w qB) (eval w qC)
          (eval w qX) (eval w qY) i) := by
    intro i hi
    rw [eval_TtL w nv qa qb qd qB qC qX qY hB hC hX hY J hdeg hD hi]
    split_ifs
    · simp
    · rw [← pow_mul]
  simp only [PsiL]
  rw [get_tab _ hj, eval_sumRange]
  have hlog : ∑ k ∈ range (j + 1), eval w (if k = 0 then [] else
        smul ((-1 : ℚ) ^ (k + 1) / (k : ℚ))
          (get (getL (powsL nv J (TtL nv qa qb qd qB qC qX qY J)) k) j)) =
      logSeq (fun i => (hessDet (eval w qa) (eval w qb) (eval w qd) (eval w qX) (eval w qY) ^ 3) ^ i *
        (if i = 0 then 0 else Tcoeff (eval w qa) (eval w qb) (eval w qd) (eval w qB) (eval w qC)
          (eval w qX) (eval w qY) i)) j := by
    simp only [logSeq]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    split_ifs
    · rfl
    · rw [eval_smul, getL_powsL nv J _ (k := k) (by omega), eval_cpowL w nv J _ k hj, algebraMap_F,
        cpow_congr htt k hj]
      simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
  rw [hlog, logSeq_scale, Psi, lam, ← pow_mul]

end Calc

end NahmDR
