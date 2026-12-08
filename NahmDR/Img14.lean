import NahmDR.Const14

/-!
# The curve series modulo `7ᵏ` (Section 14, the single-point test)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
Along the Nahm curve near an approximate centre, with `s = (x - x₀)/x₀`,

  `x(s) = x₀(1 + s)`,  `y(s) = y₀ C₁ (1 + κs)^{e₁}(1 + s)^{e₂}`,  `X = x/(1 - x)`,  `Y = y/(1 - y)`

(`Curve14`), and the blocks of the single-point test are polynomials in the parameters and in
`X, Y`. This file computes the first `N` coefficients of all of these series modulo `7ᵏ` in any
commutative ring `R` with a map `ψ : R →+* O7 ⧸ 7ᵏ` (the relation `Mod14.Rep`):

* residues of quotients (`πk_div`) and of binomial coefficients `C(c, n)`, from the absorption
  recursion `(n + 1) C(c, n + 1) = c C(c - 1, n)` (`chooseR`, `πk_choose`);
* `(1 + κs)^c` (`lBs`, `Rep_Bs`), `x(s)`, `y(s)`, `z/(1 - z)` and the series `G` of `Disc14`
  (`Rep_xs`, `Rep_ys`, `Rep_frac`, `Rep_Gc`);
* a polynomial with `7`-integral rational coefficients at series (`evalPS`, `evalL`,
  `Rep_evalL`), and its value at a point of the open disc (`evO_evalPS`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Soft22 NahmDR.Cubic22
  NahmDR.Mod14 NahmDR.Curve14

namespace NahmDR.Img14

variable {R : Type*} [CommRing R] {k N : ℕ} {ψ : R →+* Rk k}

/-! ## Quotients and binomial coefficients -/

/-- **The residue of a quotient.** If `xy = z` and `x'` is invertible, `y ≡ z' x'⁻¹`. -/
theorem πk_div {x y z : O7} (h : x * y = z) {x' z' xi : R} (hx : πk k x = ψ x')
    (hz : πk k z = ψ z') (hxi : x' * xi = 1) : πk k y = ψ (z' * xi) := by
  have h1 : πk k x * πk k y = πk k z := by rw [← map_mul, h]
  calc πk k y = πk k y * ψ (x' * xi) := by rw [hxi, map_one, mul_one]
    _ = (πk k x * πk k y) * ψ xi := by rw [map_mul, hx]; ring
    _ = ψ (z' * xi) := by rw [h1, hz, map_mul]

/-- Binomial coefficients from the absorption recursion `(n + 1) C(c, n + 1) = c C(c - 1, n)`
(`inv j` an inverse of `j`). -/
def chooseR (inv : ℕ → R) : R → ℕ → R
  | _, 0 => 1
  | c, n + 1 => inv (n + 1) * (c * chooseR inv (c - 1) n)

/-- **Binomial coefficients modulo `7ᵏ`.** -/
theorem πk_choose (inv : ℕ → R) :
    ∀ n : ℕ, (∀ j, j < n → ((j + 1 : ℕ) : R) * inv (j + 1) = 1) →
      ∀ (c : ℤ_[7]) (c' : R), πk k (ιZ c) = ψ c' →
        πk k (ιZ (Ring.choose c n)) = ψ (chooseR inv c' n) := by
  intro n
  induction n with
  | zero =>
    intro _ c c' _
    simp only [Ring.choose_zero_right, map_one, chooseR]
  | succ n ih =>
    intro hinv c c' hc
    have hc1 : πk k (ιZ (c - 1)) = ψ (c' - 1) := by
      simp only [map_sub, map_one, hc]
    have ih' := ih (fun j hj => hinv j (by omega)) (c - 1) (c' - 1) hc1
    have habs : ((n : O7) + 1) * ιZ (Ring.choose c (n + 1)) =
        ιZ c * ιZ (Ring.choose (c - 1) n) := by
      have h := congrArg ιZ (choose_absorb c n)
      simp only [map_mul, map_add, map_natCast, map_one] at h
      exact h
    have hx : πk k ((n : O7) + 1) = ψ ((n + 1 : ℕ) : R) := by
      simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    have hz : πk k (ιZ c * ιZ (Ring.choose (c - 1) n)) =
        ψ (c' * chooseR inv (c' - 1) n) := by
      simp only [map_mul, hc, ih']
    rw [πk_div habs hx hz (hinv n (by omega))]
    have e : c' * chooseR inv (c' - 1) n * inv (n + 1) = chooseR inv c' (n + 1) := by
      show c' * chooseR inv (c' - 1) n * inv (n + 1) =
        inv (n + 1) * (c' * chooseR inv (c' - 1) n)
      ring
    rw [e]

/-! ## The binomial series and the coordinates -/

/-- The first `N` coefficients of `(1 + κs)^c`, from residues `cs n` of `C(c, n)` and `κ'`. -/
def lBs (N : ℕ) (cs : ℕ → R) (κ' : R) : List R := (List.range N).map fun n => cs n * κ' ^ n

theorem Rep_Bs (c : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (κO : O7) (hκO : (κO : C7) = κ)
    {cs : ℕ → R} {κ' : R} (hcs : ∀ n < N, πk k (ιZ (Ring.choose c n)) = ψ (cs n))
    (hκ' : πk k κO = ψ κ') : Rep k N ψ (lBs N cs κ') (Bs c hκ) := by
  intro n hn
  have hco : coeff n (Bs c hκ) = ιZ (Ring.choose c n) * κO ^ n := by
    apply Subtype.ext
    rw [coe_coeff_Bs, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hκO]
    rfl
  rw [lBs, lget_map_range _ hn, hco]
  simp only [map_mul, map_pow, hcs n hn, hκ']

theorem Rep_Bs1 (c : ℤ_[7]) {cs : ℕ → R}
    (hcs : ∀ n < N, πk k (ιZ (Ring.choose c n)) = ψ (cs n)) :
    Rep k N ψ (lBs N cs 1) (Bs c i_one) :=
  Rep_Bs c i_one 1 rfl hcs (by simp only [map_one])

/-- `x(s) = x₀(1 + s)`. -/
def lxs (N : ℕ) (x0' : R) : List R := lmul N (lC N x0') (ladd N (lC N 1) (lX N))

theorem Rep_xs (x0 : O7) {x0' : R} (h : πk k x0 = ψ x0') : Rep k N ψ (lxs N x0') (xs x0) :=
  Rep_mul (Rep_C x0 x0' h) (Rep_add Rep_one Rep_X)

/-- `C₁ (1 + κs)^{e₁}(1 + s)^{e₂}`. -/
def ltser (N : ℕ) (C1' : R) (L1 L2 : List R) : List R := lmul N (lC N C1') (lmul N L1 L2)

theorem Rep_tser (e1 e2 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (κO : O7) (hκO : (κO : C7) = κ)
    (C1 : O7) {C1' κ' : R} {cs1 cs2 : ℕ → R} (hC1 : πk k C1 = ψ C1') (hκ' : πk k κO = ψ κ')
    (hcs1 : ∀ n < N, πk k (ιZ (Ring.choose e1 n)) = ψ (cs1 n))
    (hcs2 : ∀ n < N, πk k (ιZ (Ring.choose e2 n)) = ψ (cs2 n)) :
    Rep k N ψ (ltser N C1' (lBs N cs1 κ') (lBs N cs2 1)) (tser e1 e2 hκ C1) :=
  Rep_mul (Rep_C C1 C1' hC1) (Rep_mul (Rep_Bs e1 hκ κO hκO hcs1 hκ') (Rep_Bs1 e2 hcs2))

/-- `y(s) = y₀ C₁ (1 + κs)^{e₁}(1 + s)^{e₂}`. -/
def lys (N : ℕ) (y0' C1' : R) (L1 L2 : List R) : List R := lmul N (lC N y0') (ltser N C1' L1 L2)

theorem Rep_ys (e1 e2 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (κO : O7) (hκO : (κO : C7) = κ)
    (y0 C1 : O7) {y0' C1' κ' : R} {cs1 cs2 : ℕ → R} (hy0 : πk k y0 = ψ y0')
    (hC1 : πk k C1 = ψ C1') (hκ' : πk k κO = ψ κ')
    (hcs1 : ∀ n < N, πk k (ιZ (Ring.choose e1 n)) = ψ (cs1 n))
    (hcs2 : ∀ n < N, πk k (ιZ (Ring.choose e2 n)) = ψ (cs2 n)) :
    Rep k N ψ (lys N y0' C1' (lBs N cs1 κ') (lBs N cs2 1)) (ys e1 e2 hκ y0 C1) :=
  Rep_mul (Rep_C y0 y0' hy0) (Rep_tser e1 e2 hκ κO hκO C1 hC1 hκ' hcs1 hcs2)

/-- `z/(1 - z)`. -/
def lfrac (N : ℕ) (a : List R) (ui : R) : List R := lmul N a (linv N (lsub N (lC N 1) a) ui)

theorem Rep_frac {z : PowerSeries O7} {a : List R} (hz : Rep k N ψ a z) (u : O7ˣ)
    (hu : constantCoeff (1 - z) = (u : O7)) {ui : R} (hui : πk k (↑u⁻¹ : O7) = ψ ui) :
    Rep k N ψ (lfrac N a ui) (frac z u) :=
  Rep_mul hz (Rep_inv (Rep_sub Rep_one hz) u hu ui hui)

/-- The series `G = 1 - Y(C₁B₁B₂ - 1) - C₂B₃B₄` of `Disc14`. -/
def lGc (N : ℕ) (Y' C1' C2' : R) (L1 L2 L3 L4 : List R) : List R :=
  lsub N (lsub N (lC N 1) (lmul N (lC N Y') (lsub N (ltser N C1' L1 L2) (lC N 1))))
    (ltser N C2' L3 L4)

theorem Rep_Gc (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (κO : O7) (hκO : (κO : C7) = κ)
    (YO C1 C2 : O7) {Y' C1' C2' κ' : R} {cs1 cs2 cs3 cs4 : ℕ → R}
    (hY : πk k YO = ψ Y') (hC1 : πk k C1 = ψ C1') (hC2 : πk k C2 = ψ C2')
    (hκ' : πk k κO = ψ κ')
    (hcs1 : ∀ n < N, πk k (ιZ (Ring.choose e1 n)) = ψ (cs1 n))
    (hcs2 : ∀ n < N, πk k (ιZ (Ring.choose e2 n)) = ψ (cs2 n))
    (hcs3 : ∀ n < N, πk k (ιZ (Ring.choose e3 n)) = ψ (cs3 n))
    (hcs4 : ∀ n < N, πk k (ιZ (Ring.choose e4 n)) = ψ (cs4 n)) :
    Rep k N ψ (lGc N Y' C1' C2' (lBs N cs1 κ') (lBs N cs2 1) (lBs N cs3 κ') (lBs N cs4 1))
      (Disc14.Gc e1 e2 e3 e4 hκ YO C1 C2) :=
  Rep_sub (Rep_sub Rep_one (Rep_mul (Rep_C YO Y' hY)
      (Rep_sub (Rep_tser e1 e2 hκ κO hκO C1 hC1 hκ' hcs1 hcs2) Rep_one)))
    (Rep_tser e3 e4 hκ κO hκO C2 hC2 hκ' hcs3 hcs4)

/-! ## Polynomials at series -/

/-- A polynomial at power series (coefficients that are not `7`-integral are replaced by `0`,
as in `Mod14.evalO`). -/
def evalPS (w : ℕ → PowerSeries O7) : QPoly → PowerSeries O7
  | [] => 0
  | (m, c) :: p =>
      C (if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m + evalPS w p

/-- A constant times a list. -/
def lscale (N : ℕ) (c : R) (a : List R) : List R := (List.range N).map fun n => c * lget a n

theorem Rep_scale (c : O7) {c' : R} (hc : πk k c = ψ c') {a : List R} {f : PowerSeries O7}
    (ha : Rep k N ψ a f) : Rep k N ψ (lscale N c' a) (C c * f) := by
  intro n hn
  rw [lscale, lget_map_range _ hn, coeff_C_mul, map_mul, map_mul, hc, ha n hn]

/-- A monomial at lists (zero exponents are skipped). -/
def evalMonL (N : ℕ) (v : ℕ → List R) : ℕ → Mon → List R
  | _, [] => lC N 1
  | i, e :: es =>
      if e = 0 then evalMonL N v (i + 1) es else lmul N (lpow N (v i) e) (evalMonL N v (i + 1) es)

/-- A polynomial at lists, with coefficient residues `qr c`. -/
def evalL (N : ℕ) (qr : ℚ → R) (v : ℕ → List R) : QPoly → List R
  | [] => lC N 0
  | (m, c) :: p => ladd N (lscale N (qr c) (evalMonL N v 0 m)) (evalL N qr v p)

theorem Rep_evalMonL {v : ℕ → List R} {w : ℕ → PowerSeries O7}
    (hv : ∀ i, Rep k N ψ (v i) (w i)) :
    ∀ (m : Mon) (i : ℕ), Rep k N ψ (evalMonL N v i m) (evalMonZ w i m) := by
  intro m
  induction m with
  | nil => intro i; exact Rep_one
  | cons e es ih =>
    intro i
    by_cases he : e = 0
    · have h1 : evalMonZ w i (e :: es) = evalMonZ w (i + 1) es := by
        show w i ^ e * evalMonZ w (i + 1) es = evalMonZ w (i + 1) es
        rw [he, pow_zero, one_mul]
      have h2 : evalMonL N v i (e :: es) = evalMonL N v (i + 1) es := by
        rw [evalMonL, if_pos he]
      rw [h1, h2]
      exact ih (i + 1)
    · have h2 : evalMonL N v i (e :: es) = lmul N (lpow N (v i) e) (evalMonL N v (i + 1) es) := by
        rw [evalMonL, if_neg he]
      rw [h2]
      exact Rep_mul (Rep_pow (hv i) e) (ih (i + 1))

/-- **A polynomial along the curve modulo `7ᵏ`.** -/
theorem Rep_evalL {v : ℕ → List R} {w : ℕ → PowerSeries O7} (hv : ∀ i, Rep k N ψ (v i) (w i))
    {qr : ℚ → R} (hq : ∀ (c : ℚ) (h : Nat.Coprime 7 c.den), πk k (qO c h) = ψ (qr c)) :
    ∀ P : QPoly, Integral P → Rep k N ψ (evalL N qr v P) (evalPS w P) := by
  intro P
  induction P with
  | nil =>
    intro _
    have h := Rep_C (k := k) (N := N) (ψ := ψ) (0 : O7) (0 : R) (by simp only [map_zero])
    simpa only [evalL, evalPS, map_zero] using h
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    intro hP
    have hc : Nat.Coprime 7 c.den := hP (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have hp : Integral p := fun t ht => hP t (List.mem_cons.mpr (Or.inr ht))
    show Rep k N ψ (ladd N (lscale N (qr c) (evalMonL N v 0 m)) (evalL N qr v p))
      (C (if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m + evalPS w p)
    rw [dif_pos hc]
    exact Rep_add (Rep_scale _ (hq c hc) (Rep_evalMonL hv m 0)) (ih hp)

theorem evO_evalMonZ (w : ℕ → PowerSeries O7) {t : O7} (ht : ‖(t : C7)‖ < 1) :
    ∀ (m : Mon) (i : ℕ), evO t ht (evalMonZ w i m) = evalMonZ (fun j => evO t ht (w j)) i m := by
  intro m
  induction m with
  | nil => intro i; exact map_one _
  | cons e es ih =>
    intro i
    show evO t ht (w i ^ e * evalMonZ w (i + 1) es) =
      evO t ht (w i) ^ e * evalMonZ (fun j => evO t ht (w j)) (i + 1) es
    rw [map_mul, map_pow, ih]

/-- **The value at a point** is the polynomial at the values. -/
theorem evO_evalPS (w : ℕ → PowerSeries O7) {t : O7} (ht : ‖(t : C7)‖ < 1) (P : QPoly) :
    evO t ht (evalPS w P) = evalO (fun i => evO t ht (w i)) P := by
  induction P with
  | nil => exact map_zero _
  | cons t' p ih =>
    obtain ⟨m, c⟩ := t'
    show evO t ht (C (if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m +
        evalPS w p) =
      (if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ (fun i => evO t ht (w i)) 0 m +
        evalO (fun i => evO t ht (w i)) p
    rw [map_add, map_mul, NahmDR.TCount.evO_C, evO_evalMonZ, ih]

/-- The value in `ℂ₇`. -/
theorem coe_evO_evalPS (w : ℕ → PowerSeries O7) {t : O7} (ht : ‖(t : C7)‖ < 1) (P : QPoly)
    (hP : Integral P) :
    ((evO t ht (evalPS w P) : O7) : C7) = QPoly.eval (fun i => ((evO t ht (w i) : O7) : C7)) P := by
  rw [evO_evalPS, coe_evalO _ P hP]

end NahmDR.Img14
