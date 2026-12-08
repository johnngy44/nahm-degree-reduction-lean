import NahmDR.Wt22Defs
import NahmDR.Cen22

/-!
# The weighted forms of Section 22.2: soundness of the computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2. Let
`(a, b; b, d)` be a matrix, `B, C` shifts and `(X, Y)` a point with `h = a + X ≠ 0` and
`D = (a + X)(d + Y) - b² ≠ 0`. Put

  `Y₀ = Y - D/h`,  `U = DB`,  `V = DC`,  `q = h³ Y₀(1 + Y₀) - b³ X(1 + X)`,
  `L = h(bU - hV)`,  `T = q/6`,  `W = HD`,  `H = b X(1 + X) q'(h) h/24`.

* `weighted`: `h^{3j} Ψⱼ = Cⱼ(L, T, W) + Eⱼ` for `j = 1, 2, 3, 4`, where `Eⱼ` is the value of the
  polynomial `errN j` at the point `ptW` of the chart.
* `err_le`: over `ℂ₇`, if `h, 1/h, q, b, X, Y₀, D` are integral and `‖U‖, ‖V‖ ≤ R`, then
  `‖Eⱼ‖ ≤ M` for every `M` that bounds the products `‖q‖^{n₁} R^{n₂} ‖D‖^{n₃}` with `n₂ ≤ j + 1`,
  `n₃ ≥ 1` and `n₁ + n₂ + 2n₃ ≥ 2j + 1`: every term of `Eⱼ` contains `D`, has weight at least
  `2j + 1` (`q, U, V`: one, `D`: two) and degree at most `j + 1` in `U, V`.

Both statements take the Boolean checks `baseW` and `wtChk j` of `Wt22Defs.lean` as hypotheses;
`Wt22Data.lean` evaluates them.

The proof follows the computation. `eval_psi4`: the universal polynomial has the value `Ψⱼ` at the
point of the universal calculator. `eval_divD`: dividing the part of shift degree `i` by `𝔇ⁱ`
replaces `B, C` by `𝔇B, 𝔇C`. `eval_chart0`, `eval_clearH`: the substitution of the chart and the
multiplication by `h^{3j}`. `eval_nfOf`: the normal form in `Y₀` has the same value where
`h · (1/h) = 1` and `Y₀² + Y₀ = (q + b³X(1 + X))/h³`. `eval_formOf`: the value of `Cⱼ(L, T, W)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22

namespace NahmDR.Wt22

/-! ## Lists -/

theorem getD_set_eq : ∀ (m : Mon) (i x : ℕ), i < m.length → (m.set i x).getD i 0 = x
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: es, i + 1, x, h => getD_set_eq es i x (Nat.lt_of_succ_lt_succ h)

theorem set_set0 : ∀ (m : Mon) (i x : ℕ), (m.set i x).set i 0 = m.set i 0
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | e :: es, i + 1, x => congrArg (List.cons e) (set_set0 es i x)

/-- A variable that occurs after another one was removed is a different one, and occurs. -/
theorem getD_set_ne_zero {m : Mon} {i k : ℕ} (h : (m.set i 0).getD k 0 ≠ 0) :
    k ≠ i ∧ m.getD k 0 ≠ 0 := by
  have hki : k ≠ i := by
    intro e
    rw [e] at h
    exact h (getD_set_self m i)
  refine ⟨hki, ?_⟩
  rwa [getD_set_ne m i k 0 hki] at h

theorem mid_of {p : QPoly} (hp : Cen22.midChk p = true) {t : Mon × ℚ} (ht : t ∈ p) :
    t.1.length = 30 ∧ t.1.getD 0 0 = 0 ∧ t.1.getD 1 0 = 0 := by
  have hm : (decide (t.1.length = 30) && decide (t.1.getD 0 0 = 0) &&
      decide (t.1.getD 1 0 = 0)) = true := List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at hm
  exact ⟨of_decide_eq_true hm.1.1, of_decide_eq_true hm.1.2, of_decide_eq_true hm.2⟩

/-- The variables of a polynomial of the universal variables are `2, …, 29`. -/
theorem mid_support {p : QPoly} (hp : Cen22.midChk p = true) {t : Mon × ℚ} (ht : t ∈ p)
    {k : ℕ} (hk : t.1.getD k 0 ≠ 0) : 2 ≤ k ∧ k < 30 := by
  obtain ⟨hl, h0, h1⟩ := mid_of hp ht
  have hk0 : k ≠ 0 := by
    intro e
    rw [e] at hk
    exact hk h0
  have hk1 : k ≠ 1 := by
    intro e
    rw [e] at hk
    exact hk h1
  have hk30 : k < 30 := by
    by_contra hge
    exact hk (Cen22.getD_of_length_le t.1 k (by omega))
  omega

/-! ## Substitution with balanced products -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_hornerB (w : ℕ → R) (u : QPoly) :
    ∀ gs : List QPoly, eval w (hornerB u gs) = TData.hval (eval w u) (gs.map (eval w))
  | [] => by simp [hornerB, TData.hval]
  | g :: gs => by
    rw [hornerB, eval_add, eval_mulB, eval_hornerB w u gs, List.map_cons, TData.hval]

theorem map_eval_groups (v : ℕ → R) (i : ℕ) (p : QPoly) (N : ℕ) :
    ((List.range N).map fun k => groupAt i k p).map (eval v) =
      (List.range N).map fun k => eval v (groupAt i k p) := by
  rw [List.map_map]
  first
    | done
    | rfl

/-- **Substitution is evaluation at the updated point.** -/
theorem eval_substVarB (v : ℕ → R) (i : ℕ) (s p : QPoly) :
    eval v (substVarB i s p) = eval (Function.update v i (eval v s)) p := by
  rw [substVarB, eval_hornerB, map_eval_groups]
  exact Trunc22.hval_groups v i (eval v s) p (maxExp i p + 1) (Nat.lt_succ_self _)

/-- **A chain of substitutions** of variables in `[lo, n)` by polynomials in the other
variables. -/
theorem eval_substAllB (v : ℕ → R) {lo n : ℕ} :
    ∀ (L : List (ℕ × QPoly)) (p : QPoly),
      (∀ is ∈ L, (lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) →
      eval v (substAllB L p) = eval (applyAll v L) p
  | [], _, _ => rfl
  | (i, s) :: L, p, h => by
    have hL : ∀ is ∈ L, (lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0 :=
      fun is his => h is (List.mem_cons_of_mem _ his)
    have hs := h (i, s) (by simp)
    rw [substAllB, eval_substAllB v L _ hL, eval_substVarB, applyAll]
    congr 2
    refine eval_congr s fun t ht k hk => ?_
    refine UProd.applyAll_of_out v L (fun is his => (hL is his).1) k ?_
    by_contra hin
    push_neg at hin
    exact hk (hs.2 t ht k hin.1 hin.2)

/-! ## Dividing by powers of the determinant -/

/-- **Dividing the part of shift degree `i` by `𝔇ⁱ`**: the value at a point `w'` with
`w' 6 = 𝔇B`, `w' 7 = 𝔇C` is the value of the polynomial at the point `w` with `B, C`. -/
theorem eval_divD (w w' : ℕ → R) (p : QPoly) (hmid : Cen22.midChk p = true)
    (hp : divDOK p = true) (h2 : w' 2 = w 2) (h6 : w' 6 = w 2 * w 6) (h7 : w' 7 = w 2 * w 7)
    (hw : ∀ i, 2 ≤ i → i < 30 → i ≠ 2 → i ≠ 6 → i ≠ 7 → w' i = w i) :
    eval w' (divD p) = eval w p := by
  rw [divD, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨m, c⟩ := t
  have hmc : m.getD 6 0 + m.getD 7 0 ≤ m.getD 2 0 :=
    of_decide_eq_true (List.all_eq_true.mp hp (m, c) ht)
  have hl : m.length = 30 := (mid_of hmid ht).1
  simp only [Function.comp_apply]
  have e1 : (divMon m).getD 2 0 = m.getD 2 0 - (m.getD 6 0 + m.getD 7 0) :=
    getD_set_eq m 2 _ (by omega)
  have e2 : (divMon m).set 2 0 = m.set 2 0 := set_set0 m 2 _
  have k1 := evalMon_extract w' (divMon m) 2
  rw [e1, e2] at k1
  have k2 := evalMon_extract w m 2
  have k3 := evalMon_extract w' (m.set 2 0) 6
  have k4 := evalMon_extract w (m.set 2 0) 6
  rw [getD_set_ne m 2 6 0 (by norm_num)] at k3 k4
  have k5 := evalMon_extract w' ((m.set 2 0).set 6 0) 7
  have k6 := evalMon_extract w ((m.set 2 0).set 6 0) 7
  rw [getD_set_ne (m.set 2 0) 6 7 0 (by norm_num), getD_set_ne m 2 7 0 (by norm_num)] at k5 k6
  have k7 : evalMon w' (((m.set 2 0).set 6 0).set 7 0) =
      evalMon w (((m.set 2 0).set 6 0).set 7 0) := by
    refine evalMon_congr _ fun k hk => ?_
    obtain ⟨hk7, hk'⟩ := getD_set_ne_zero hk
    obtain ⟨hk6, hk''⟩ := getD_set_ne_zero hk'
    obtain ⟨hk2, hk3⟩ := getD_set_ne_zero hk''
    have hr : 2 ≤ k ∧ k < 30 := mid_support hmid ht hk3
    exact hw k hr.1 hr.2 hk2 hk6 hk7
  rw [k1, k2, k3, k4, k5, k6, k7, h2, h6, h7, mul_pow, mul_pow]
  have he : w 2 ^ m.getD 2 0 = w 2 ^ (m.getD 2 0 - (m.getD 6 0 + m.getD 7 0)) *
      w 2 ^ m.getD 6 0 * w 2 ^ m.getD 7 0 := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [he]
  ring

/-! ## Clearing the denominator and the normal form -/

/-- Multiplying by `h^N` and cancelling `h · (1/h)`. -/
theorem eval_clearH (v : ℕ → R) (h : v 0 * v 26 = 1) (N : ℕ) (p : QPoly) :
    eval v (clearH N p) = v 0 ^ N * eval (Function.update v 1 (v 26)) p := by
  rw [clearH, UProd.eval_cancelXW v h, eval_mul, eval_pow, eval_substVar]
  simp only [wh, xC, eval_var]

/-- One Horner step of the normal form. -/
theorem eval_normY_aux (w : ℕ → R) (h : w 0 * w 26 = 1)
    (hy : w 32 * w 32 = eval w cY - w 32) :
    ∀ gs : List QPoly,
      eval w (gs.foldr stepY ([], [])).1 + w 32 * eval w (gs.foldr stepY ([], [])).2 =
        TData.hval (w 32) (gs.map (eval w))
  | [] => by simp [TData.hval]
  | g :: gs => by
    have ih := eval_normY_aux w h hy gs
    rw [List.foldr_cons, List.map_cons, TData.hval, ← ih, stepY]
    simp only [eval_add, eval_sub, UProd.eval_cancelXW w h, eval_mulB]
    linear_combination (-(eval w (gs.foldr stepY ([], [])).2)) * hy

/-- **The normal form has the same value** where `h · (1/h) = 1` and `Y₀² = cY - Y₀`. -/
theorem eval_nfOf (w : ℕ → R) (h : w 0 * w 26 = 1) (hy : w 32 * w 32 = eval w cY - w 32)
    (p : QPoly) : eval w (nfOf p) = eval w p := by
  have h1 := eval_normY_aux w h hy ((List.range (maxExp 32 p + 1)).map fun k => groupAt 32 k p)
  rw [map_eval_groups, Trunc22.hval_groups w 32 (w 32) p (maxExp 32 p + 1) (Nat.lt_succ_self _),
    Function.update_eq_self] at h1
  rw [← h1]
  simp only [nfOf, normY, eval_add, eval_mul, wY0, xC, eval_var]

end Alg

/-! ## The point of the chart -/

section Point

variable {F : Type*} [Field F] [CharZero F]

/-- The point of the chart: `h` at `0`, `q` at `2`, `1/h` at `26`, and `b, X, Y₀, D, U, V` at
`30, …, 35`. -/
def ptW (h hi q b X Y0 D U V : F) (i : ℕ) : F :=
  if i = 0 then h else if i = 2 then q else if i = 26 then hi else if i = 30 then b else
    if i = 31 then X else if i = 32 then Y0 else if i = 33 then D else if i = 34 then U else
      if i = 35 then V else 0

theorem pt0 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 0 = h := by simp [ptW]

theorem pt2 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 2 = q := by simp [ptW]

theorem pt26 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 26 = hi := by simp [ptW]

theorem pt30 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 30 = b := by simp [ptW]

theorem pt31 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 31 = X := by simp [ptW]

theorem pt32 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 32 = Y0 := by simp [ptW]

theorem pt33 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 33 = D := by simp [ptW]

theorem pt34 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 34 = U := by simp [ptW]

theorem pt35 (h hi q b X Y0 D U V : F) : ptW h hi q b X Y0 D U V 35 = V := by simp [ptW]

theorem pt_else (h hi q b X Y0 D U V : F) {i : ℕ} (h0 : ¬i = 0) (h2 : ¬i = 2) (h26 : ¬i = 26)
    (h30 : ¬i = 30) (h31 : ¬i = 31) (h32 : ¬i = 32) (h33 : ¬i = 33) (h34 : ¬i = 34)
    (h35 : ¬i = 35) : ptW h hi q b X Y0 D U V i = 0 := by
  unfold ptW
  rw [if_neg h0, if_neg h2, if_neg h26, if_neg h30, if_neg h31, if_neg h32, if_neg h33,
    if_neg h34, if_neg h35]

/-- `q = h³ Y₀(1 + Y₀) - b³ X(1 + X)`. -/
def qW (b h X Y0 : F) : F := h ^ 3 * (Y0 * (1 + Y0)) - b ^ 3 * (X * (1 + X))

/-- `q'(h)`, the derivative of `q` at fixed `a, b, d`, written with `dh = b² - h Y₀`:
`3 dh (dh - h) - 2b²(bh + 2dh - h) + b³(2(h - X) - 1 + b)`. -/
def dqW (b h X Y0 : F) : F :=
  3 * ((b * b - h * Y0) * (b * b - h * Y0 - h)) -
      2 * (b * b * (b * h + 2 * (b * b - h * Y0) - h)) +
    b ^ 3 * (2 * (h - X) - 1 + b)

/-- `H = b X(1 + X) q'(h) h / 24`. -/
def HW (b h X Y0 : F) : F := 1 / 24 * (b * (X * (1 + X)) * (dqW b h X Y0 * h))

/-- `Cⱼ(L, T, W)`. -/
def cVal (j : ℕ) (L T W : F) : F :=
  ((cTab j).map fun t => (t.1 : F) * (L ^ t.2.1 * (T ^ t.2.2.1 * W ^ t.2.2.2))).sum

theorem eval_cCF (w : ℕ → F) (n : ℕ) : eval w (cC n) = (n : F) := by
  rw [cC, eval_const, algebraMap_F, Rat.cast_natCast]

theorem eval_cY (w : ℕ → F) :
    eval w cY = (w 2 + w 30 ^ 3 * (w 31 * (1 + w 31))) * w 26 ^ 3 := by
  simp only [cY, wQ, wb, wX, xC, eval_mul, eval_add, eval_pow, eval_var, eval_cCF]
  push_cast
  ring

theorem eval_wL (w : ℕ → F) : eval w wL = w 0 * (w 30 * w 34 - w 0 * w 35) := by
  simp only [wL, wh, wb, wU, wV, xC, eval_mul, eval_sub, eval_var]

theorem eval_wT (w : ℕ → F) : eval w wT = w 2 / 6 := by
  simp only [wT, wQ, xC, eval_smul, eval_var, algebraMap_F]
  push_cast
  ring

theorem eval_wW (w : ℕ → F) : eval w wW = HW (w 30) (w 0) (w 31) (w 32) * w 33 := by
  simp only [wW, wH, wdq, wdh, wb, wh, wX, wY0, wD, xC, eval_mul, eval_add, eval_sub, eval_smul,
    eval_pow, eval_var, eval_cCF, algebraMap_F, HW, dqW]
  push_cast
  ring

/-- The value of `Cⱼ(L, T, W)` for polynomials `L, T, W`. -/
theorem eval_formOf (w : ℕ → F) (j : ℕ) (L T W : QPoly) :
    eval w (formOf j L T W) = cVal j (eval w L) (eval w T) (eval w W) := by
  rw [formOf, TData.eval_bsum, List.map_map, cVal]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, cTerm, eval_smul, eval_mulB, eval_pow, algebraMap_F]

/-! ## The universal polynomials -/

theorem psi4From_eq (E : List QPoly) :
    psi4From E =
      [[], Tfrom5 E 1,
        sub (Tfrom5 E 2) (smul (1 / 2) (mulL (Tfrom5 E 1) (Tfrom5 E 1))),
        add (sub (Tfrom5 E 3) (mulL (Tfrom5 E 1) (Tfrom5 E 2)))
          (smul (1 / 3) (mulL (Tfrom5 E 1) (mulL (Tfrom5 E 1) (Tfrom5 E 1)))),
        add (sub (sub (Tfrom5 E 4) (mulL (Tfrom5 E 1) (Tfrom5 E 3)))
          (smul (1 / 2) (mulL (Tfrom5 E 2) (Tfrom5 E 2))))
          (sub (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1)) (Tfrom5 E 2))
            (smul (1 / 4) (mulL (mulL (Tfrom5 E 1) (Tfrom5 E 1))
              (mulL (Tfrom5 E 1) (Tfrom5 E 1)))))] := rfl

theorem get5_one (a0 a1 a2 a3 a4 : QPoly) : get [a0, a1, a2, a3, a4] 1 = a1 := rfl

theorem get5_two (a0 a1 a2 a3 a4 : QPoly) : get [a0, a1, a2, a3, a4] 2 = a2 := rfl

theorem get5_three (a0 a1 a2 a3 a4 : QPoly) : get [a0, a1, a2, a3, a4] 3 = a3 := rfl

theorem get5_four (a0 a1 a2 a3 a4 : QPoly) : get [a0, a1, a2, a3, a4] 4 = a4 := rfl

/-- The first four universal polynomials are those of `Univ5`. -/
theorem get_psi4s {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) : get psi4s j = get Psi5s j := by
  have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
  rw [psi4s, Psi5s, psi4From_eq]
  rcases hc with rfl | rfl | rfl | rfl
  · rw [get_psi5From_one, get5_one]
  · rw [get_psi5From_two, get5_two]
  · rw [get_psi5From_three, get5_three]
  · rw [get_psi5From_four, get5_four]

/-- **The universal polynomial has the value `Ψⱼ`.** -/
theorem eval_psi4 {a b d B C X Y : F} (hD : hessDet a b d X Y ≠ 0) {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) :
    eval (uval5 a b d B C X Y) (get psi4s j) = Psi a b d B C X Y j := by
  have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
  have h1 : 1 ≤ j := by omega
  have h5 : j ≤ 5 := by omega
  rw [get_psi4s hj]
  exact eval_Psi5 _ (uval5_UVal a b d B C X Y) hD univ5_split.1 h1 h5

/-! ## The substitution of the chart -/

theorem memW4 : ((4 : ℕ), neg wb) ∈ subsW := by
  unfold subsW
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem memW5 : ((5 : ℕ), wh) ∈ subsW := by
  unfold subsW
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem memW2 : ((2 : ℕ), wD) ∈ subsW := by
  unfold subsW
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem memW6 : ((6 : ℕ), wU) ∈ subsW := by
  unfold subsW
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem memW7 : ((7 : ℕ), wV) ∈ subsW := by
  unfold subsW
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem memWP {k : ℕ} (hk : k ≤ 10) : (8 + k, evalPQ nvC k wX) ∈ subsW := by
  unfold subsW
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem memWQ {k : ℕ} (hk : k ≤ 10) : (19 + k, evalPQ nvC k (xC 32)) ∈ subsW := by
  unfold subsW
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem memW3 : ((3 : ℕ), wS11) ∈ subsW := by
  unfold subsW
  apply List.mem_append_right
  simp

theorem baseW_subs (h : baseW = true) : Cen22.subsChk 2 30 subsW = true := by
  unfold baseW at h
  rw [Bool.and_eq_true] at h
  exact h.1

/-- **The chart.** At a point `v0` with `h` at `0`, `1/h` at `1`, `b, X, Y₀, D, DB, DC` at
`30, …, 35`, a polynomial of the universal variables, divided by the powers of `𝔇` and
substituted into the chart, has its value at the point of the universal calculator. -/
theorem eval_chart0 (hb : Cen22.subsChk 2 30 subsW = true) {a b d B C X Y : F} (v0 : ℕ → F)
    (h0 : v0 0 * v0 1 = 1) (e0 : v0 0 = a + X) (e30 : v0 30 = b) (e31 : v0 31 = X)
    (e32 : v0 32 + v0 33 * v0 1 = Y) (e33 : v0 33 = hessDet a b d X Y)
    (e34 : v0 34 = hessDet a b d X Y * B) (e35 : v0 35 = hessDet a b d X Y * C)
    (p : QPoly) (hmid : Cen22.midChk p = true) (hdiv : divDOK p = true) :
    eval v0 (chart0 p) = eval (uval5 a b d B C X Y) p := by
  obtain ⟨hs1, hnd⟩ := Cen22.subsChk_facts hb
  have eY : eval v0 wY = Y := by
    simp only [wY, wY0, wD, whi, xC, eval_add, eval_mul, eval_var]
    exact e32
  obtain ⟨v1, hv1⟩ : ∃ v1 : ℕ → F, v1 = Function.update v0 32 Y := ⟨_, rfl⟩
  have v1_ne : ∀ k, k ≠ 32 → v1 k = v0 k := by
    intro k hk
    rw [hv1, Function.update_of_ne hk]
  have v1_32 : v1 32 = Y := by rw [hv1, Function.update_self]
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = applyAll v1 subsW := ⟨_, rfl⟩
  have hwm : ∀ i s, (i, s) ∈ subsW → w i = eval v1 s := by
    rw [hw]
    exact Cen22.applyAll_mem _ subsW hnd
  have step1 : eval v0 (chart0 p) = eval w (divD p) := by
    rw [chart0, eval_substVarB, eY, ← hv1, eval_substAllB v1 subsW _ hs1, ← hw,
      Cen22.eval_padC, eval_normalize]
  have w2 : w 2 = hessDet a b d X Y := by
    rw [hwm 2 _ memW2]
    simp only [wD, xC, eval_var]
    rw [v1_ne 33 (by norm_num), e33]
  have w3 : w 3 = d + Y := by
    rw [hwm 3 _ memW3]
    simp only [wS11, wD, wb, whi, xC, eval_mul, eval_add, eval_var]
    rw [v1_ne 33 (by norm_num), v1_ne 30 (by norm_num), v1_ne 1 (by norm_num), e33, e30]
    have hx : (a + X) * v0 1 = 1 := by
      rw [← e0]
      exact h0
    rw [hessDet]
    linear_combination (d + Y) * hx
  have w4 : w 4 = -b := by
    rw [hwm 4 _ memW4]
    simp only [wb, xC, eval_neg, eval_var]
    rw [v1_ne 30 (by norm_num), e30]
  have w5 : w 5 = a + X := by
    rw [hwm 5 _ memW5]
    simp only [wh, xC, eval_var]
    rw [v1_ne 0 (by norm_num), e0]
  have w6 : w 6 = hessDet a b d X Y * B := by
    rw [hwm 6 _ memW6]
    simp only [wU, xC, eval_var]
    rw [v1_ne 34 (by norm_num), e34]
  have w7 : w 7 = hessDet a b d X Y * C := by
    rw [hwm 7 _ memW7]
    simp only [wV, xC, eval_var]
    rw [v1_ne 35 (by norm_num), e35]
  have hwP : ∀ k ≤ 10, w (8 + k) = evalP k X := by
    intro k hk
    rw [hwm _ _ (memWP hk), Cen22.eval_evalPQC]
    simp only [wX, xC, eval_var]
    rw [v1_ne 31 (by norm_num), e31]
  have hwQ : ∀ k ≤ 10, w (19 + k) = evalP k Y := by
    intro k hk
    rw [hwm _ _ (memWQ hk), Cen22.eval_evalPQC, xC, eval_var, v1_32]
  rw [step1]
  refine eval_divD (uval5 a b d B C X Y) w p hmid hdiv ?_ ?_ ?_ ?_
  · rw [w2, uv2]
  · rw [w6, uv2, uv6]
  · rw [w7, uv2, uv7]
  · intro i hi2 hi30 hn2 hn6 hn7
    have hcases : i = 3 ∨ i = 4 ∨ i = 5 ∨ (8 ≤ i ∧ i ≤ 18) ∨ (19 ≤ i ∧ i ≤ 29) := by omega
    rcases hcases with h | h | h | h | h
    · rw [h, w3, uv3]
    · rw [h, w4, uv4]
    · rw [h, w5, uv5]
    · rw [uv_P a b d B C X Y h.1 h.2]
      have e := hwP (i - 8) (by omega)
      rw [show 8 + (i - 8) = i by omega] at e
      exact e
    · rw [uv_Q a b d B C X Y h.1 h.2]
      have e := hwQ (i - 19) (by omega)
      rw [show 19 + (i - 19) = i by omega] at e
      exact e

/-! ## The facts from the checks -/

/-- `Eⱼ`, with the definitions unfolded by hand. -/
theorem errN_eq (j : ℕ) :
    errN j =
      normalize (sub (nfOf (clearH (3 * j) (chart0 (get psi4s j)))) (nfOf (formC j))) := by
  unfold errN chartN formN chartW
  with_reducible rfl

/-- What `wtChk j` says about the universal polynomial and about `Eⱼ`. -/
theorem wt_facts {j : ℕ} (h : wtChk j = true) :
    Cen22.midChk (get psi4s j) = true ∧ divDOK (get psi4s j) = true ∧
      intOK (errN j) = true ∧ wtGE (2 * j + 1) (errN j) = true ∧ hasD (errN j) = true ∧
        uvLE (j + 1) (errN j) = true := by
  rw [errN_eq]
  simp only [wtChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h8, h9, h10, h11⟩

/-! ## The weighted identity -/

/-- The chart at a point: `h = a + X`, `hi = 1/h`, `D` the determinant, `Y₀ = Y - D/h`,
`U = DB`, `V = DC` and `q = h³ Y₀(1 + Y₀) - b³ X(1 + X)`. -/
structure WPt (a b d B C X Y h hi Y0 D U V q : F) : Prop where
  hh : h = a + X
  hhi : h * hi = 1
  hD : D = hessDet a b d X Y
  hD0 : D ≠ 0
  hY : Y0 + D * hi = Y
  hU : U = D * B
  hV : V = D * C
  hq : q = qW b h X Y0

/-- **The weighted identity** `h^{3j} Ψⱼ = Cⱼ(L, T, W) + Eⱼ`, `j = 1, 2, 3, 4`, with
`L = h(bU - hV)`, `T = q/6`, `W = HD`; `Eⱼ` is the value of `errN j` at the point of the chart. -/
theorem weighted {a b d B C X Y h hi Y0 D U V q : F} (P : WPt a b d B C X Y h hi Y0 D U V q)
    (hb : baseW = true) {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (hc : wtChk j = true) :
    h ^ (3 * j) * Psi a b d B C X Y j =
      cVal j (h * (b * U - h * V)) (q / 6) (HW b h X Y0 * D) +
        eval (ptW h hi q b X Y0 D U V) (errN j) := by
  obtain ⟨hmid, hdiv, -, -, -, -⟩ := wt_facts hc
  have hDne : hessDet a b d X Y ≠ 0 := by
    rw [← P.hD]
    exact P.hD0
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = ptW h hi q b X Y0 D U V := ⟨_, rfl⟩
  have w0 : w 0 = h := by rw [hw, pt0]
  have w2 : w 2 = q := by rw [hw, pt2]
  have w26 : w 26 = hi := by rw [hw, pt26]
  have w30 : w 30 = b := by rw [hw, pt30]
  have w31 : w 31 = X := by rw [hw, pt31]
  have w32 : w 32 = Y0 := by rw [hw, pt32]
  have w33 : w 33 = D := by rw [hw, pt33]
  have w34 : w 34 = U := by rw [hw, pt34]
  have w35 : w 35 = V := by rw [hw, pt35]
  have hinv : w 0 * w 26 = 1 := by
    rw [w0, w26]
    exact P.hhi
  have h3 : h ^ 3 * hi ^ 3 = 1 := by rw [← mul_pow, P.hhi, one_pow]
  have hcY : eval w cY = Y0 * Y0 + Y0 := by
    rw [eval_cY, w2, w30, w31, w26, P.hq, qW]
    linear_combination (Y0 * (1 + Y0)) * h3
  have hy : w 32 * w 32 = eval w cY - w 32 := by
    rw [hcY, w32]
    ring
  have v0_ne : ∀ k, k ≠ 1 → Function.update w 1 hi k = w k := by
    intro k hk
    rw [Function.update_of_ne hk]
  have c0 : eval (Function.update w 1 hi) (chart0 (get psi4s j)) =
      eval (uval5 a b d B C X Y) (get psi4s j) := by
    refine eval_chart0 (baseW_subs hb) (Function.update w 1 hi) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (get psi4s j) hmid hdiv
    · rw [v0_ne 0 (by norm_num), Function.update_self, w0]
      exact P.hhi
    · rw [v0_ne 0 (by norm_num), w0]
      exact P.hh
    · rw [v0_ne 30 (by norm_num), w30]
    · rw [v0_ne 31 (by norm_num), w31]
    · rw [v0_ne 32 (by norm_num), v0_ne 33 (by norm_num), Function.update_self, w32, w33]
      exact P.hY
    · rw [v0_ne 33 (by norm_num), w33]
      exact P.hD
    · rw [v0_ne 34 (by norm_num), w34, P.hU, P.hD]
    · rw [v0_ne 35 (by norm_num), w35, P.hV, P.hD]
  have e1 : eval w (chartW j) = h ^ (3 * j) * Psi a b d B C X Y j := by
    rw [chartW, eval_clearH w hinv, w0, w26, c0, eval_psi4 hDne hj]
  have e2 : eval w (formC j) = cVal j (h * (b * U - h * V)) (q / 6) (HW b h X Y0 * D) := by
    rw [formC, eval_formOf, eval_wL, eval_wT, eval_wW, w0, w2, w30, w31, w32, w33, w34, w35]
  have e3 : eval w (errN j) = eval w (chartW j) - eval w (formC j) := by
    rw [errN, eval_normalize, eval_sub, chartN, formN, eval_nfOf w hinv hy,
      eval_nfOf w hinv hy]
  rw [← hw, e3, e1, e2]
  ring

end Point

/-! ## The bound for `Eⱼ` -/

/-- An integral point of the chart, apart from `U, V`. -/
theorem ptW_le {h hi q b X Y0 D U V : C7} (ih : ‖h‖ ≤ 1) (ihi : ‖hi‖ ≤ 1) (iq : ‖q‖ ≤ 1)
    (ib : ‖b‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y0‖ ≤ 1) (iD : ‖D‖ ≤ 1) (i : ℕ) (n34 : i ≠ 34)
    (n35 : i ≠ 35) : ‖ptW h hi q b X Y0 D U V i‖ ≤ 1 := by
  by_cases h0 : i = 0
  · rw [h0, pt0]
    exact ih
  by_cases h2 : i = 2
  · rw [h2, pt2]
    exact iq
  by_cases h26 : i = 26
  · rw [h26, pt26]
    exact ihi
  by_cases h30 : i = 30
  · rw [h30, pt30]
    exact ib
  by_cases h31 : i = 31
  · rw [h31, pt31]
    exact iX
  by_cases h32 : i = 32
  · rw [h32, pt32]
    exact iY
  by_cases h33 : i = 33
  · rw [h33, pt33]
    exact iD
  rw [pt_else h hi q b X Y0 D U V h0 h2 h26 h30 h31 h32 h33 n34 n35, norm_zero]
  exact zero_le_one

/-- A monomial at a point that is integral apart from the coordinates `34, 35`, which are at
most `R`. -/
theorem norm_evalMon_pt {w : ℕ → C7} (hw : ∀ i, i ≠ 34 → i ≠ 35 → ‖w i‖ ≤ 1) {R : ℝ}
    (hU : ‖w 34‖ ≤ R) (hV : ‖w 35‖ ≤ R) (m : Mon) :
    ‖evalMon w m‖ ≤
      ‖w 2‖ ^ m.getD 2 0 * R ^ (m.getD 34 0 + m.getD 35 0) * ‖w 33‖ ^ m.getD 33 0 := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hU
  have k1 := evalMon_extract w m 2
  have k2 := evalMon_extract w (m.set 2 0) 33
  rw [getD_set_ne m 2 33 0 (by norm_num)] at k2
  have k3 := evalMon_extract w ((m.set 2 0).set 33 0) 34
  rw [getD_set_ne (m.set 2 0) 33 34 0 (by norm_num), getD_set_ne m 2 34 0 (by norm_num)] at k3
  have k4 := evalMon_extract w (((m.set 2 0).set 33 0).set 34 0) 35
  rw [getD_set_ne ((m.set 2 0).set 33 0) 34 35 0 (by norm_num),
    getD_set_ne (m.set 2 0) 33 35 0 (by norm_num), getD_set_ne m 2 35 0 (by norm_num)] at k4
  have k5 : ‖evalMon w ((((m.set 2 0).set 33 0).set 34 0).set 35 0)‖ ≤ 1 := by
    have e : evalMon w ((((m.set 2 0).set 33 0).set 34 0).set 35 0) =
        evalMon (Function.update (Function.update w 34 0) 35 0)
          ((((m.set 2 0).set 33 0).set 34 0).set 35 0) := by
      refine evalMon_congr _ fun k hk => ?_
      obtain ⟨hk35, hk'⟩ := getD_set_ne_zero hk
      obtain ⟨hk34, -⟩ := getD_set_ne_zero hk'
      rw [Function.update_of_ne hk35, Function.update_of_ne hk34]
    rw [e]
    refine norm_evalMonAux_le_one (fun i => ?_) _ 0
    by_cases h35 : i = 35
    · rw [h35, Function.update_self, norm_zero]
      exact zero_le_one
    · rw [Function.update_of_ne h35]
      by_cases h34 : i = 34
      · rw [h34, Function.update_self, norm_zero]
        exact zero_le_one
      · rw [Function.update_of_ne h34]
        exact hw i h34 h35
  have a34 : ‖w 34‖ ^ m.getD 34 0 ≤ R ^ m.getD 34 0 :=
    pow_le_pow_left₀ (norm_nonneg _) hU _
  have a35 : ‖w 35‖ ^ m.getD 35 0 ≤ R ^ m.getD 35 0 :=
    pow_le_pow_left₀ (norm_nonneg _) hV _
  have b1 : ‖w 35‖ ^ m.getD 35 0 *
      ‖evalMon w ((((m.set 2 0).set 33 0).set 34 0).set 35 0)‖ ≤ R ^ m.getD 35 0 := by
    have hx := mul_le_mul a35 k5 (norm_nonneg _) (pow_nonneg hR0 _)
    rwa [mul_one] at hx
  have b2 : ‖w 34‖ ^ m.getD 34 0 * (‖w 35‖ ^ m.getD 35 0 *
      ‖evalMon w ((((m.set 2 0).set 33 0).set 34 0).set 35 0)‖) ≤
      R ^ (m.getD 34 0 + m.getD 35 0) := by
    rw [pow_add]
    exact mul_le_mul a34 b1 (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      (pow_nonneg hR0 _)
  have b3 : ‖w 33‖ ^ m.getD 33 0 * (‖w 34‖ ^ m.getD 34 0 * (‖w 35‖ ^ m.getD 35 0 *
      ‖evalMon w ((((m.set 2 0).set 33 0).set 34 0).set 35 0)‖)) ≤
      ‖w 33‖ ^ m.getD 33 0 * R ^ (m.getD 34 0 + m.getD 35 0) :=
    mul_le_mul_of_nonneg_left b2 (pow_nonneg (norm_nonneg _) _)
  rw [k1, k2, k3, k4]
  simp only [norm_mul, norm_pow]
  refine le_trans (mul_le_mul_of_nonneg_left b3 (pow_nonneg (norm_nonneg _) _))
    (le_of_eq ?_)
  ring

/-- **The bound for `Eⱼ`.** Every term of `Eⱼ` is `7`-integral, contains `D`, has weight at
least `2j + 1` and degree at most `j + 1` in `U, V`. -/
theorem err_le {j : ℕ} (hc : wtChk j = true) {h hi q b X Y0 D U V : C7} (ih : ‖h‖ ≤ 1)
    (ihi : ‖hi‖ ≤ 1) (iq : ‖q‖ ≤ 1) (ib : ‖b‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y0‖ ≤ 1)
    (iD : ‖D‖ ≤ 1) {R M : ℝ} (hU : ‖U‖ ≤ R) (hV : ‖V‖ ≤ R)
    (hM : ∀ n1 n2 n3 : ℕ, n2 ≤ j + 1 → 1 ≤ n3 → 2 * j + 1 ≤ n1 + n2 + 2 * n3 →
      ‖q‖ ^ n1 * R ^ n2 * ‖D‖ ^ n3 ≤ M) :
    ‖eval (ptW h hi q b X Y0 D U V) (errN j)‖ ≤ M := by
  obtain ⟨-, -, hint, hwt, hd, huv⟩ := wt_facts hc
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hU
  have hM0 : 0 ≤ M := by
    have h1 := hM (2 * j + 1) 0 1 (Nat.zero_le _) le_rfl (by omega)
    have h2 : 0 ≤ ‖q‖ ^ (2 * j + 1) * R ^ 0 * ‖D‖ ^ 1 :=
      mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR0 _))
        (pow_nonneg (norm_nonneg _) _)
    exact le_trans h2 h1
  refine Top5.norm_eval_le_of_terms hM0 _ fun t ht => ?_
  have hc1 : ‖algebraMap ℚ C7 t.2‖ ≤ 1 :=
    UTop.norm_coeff_le (of_decide_eq_true (List.all_eq_true.mp hint t ht))
  have hd1 : t.1.getD 33 0 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp hd t ht)
  have hw1 : 2 * j + 1 ≤ wtOf t.1 := of_decide_eq_true (List.all_eq_true.mp hwt t ht)
  have hu1 : t.1.getD 34 0 + t.1.getD 35 0 ≤ j + 1 :=
    of_decide_eq_true (List.all_eq_true.mp huv t ht)
  unfold wtOf at hw1
  have hm := norm_evalMon_pt (w := ptW h hi q b X Y0 D U V)
    (fun i n34 n35 => ptW_le ih ihi iq ib iX iY iD i n34 n35) (R := R)
    (by rw [pt34]; exact hU) (by rw [pt35]; exact hV) t.1
  rw [pt2, pt33] at hm
  have hx := mul_le_mul hc1 hm (norm_nonneg _) zero_le_one
  rw [one_mul] at hx
  exact le_trans hx (hM (t.1.getD 2 0) (t.1.getD 34 0 + t.1.getD 35 0) (t.1.getD 33 0) hu1
    (by omega) (by omega))

end NahmDR.Wt22
