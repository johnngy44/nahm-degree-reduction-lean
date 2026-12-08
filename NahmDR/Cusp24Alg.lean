import NahmDR.Cusp24Data
import NahmDR.Wt22Data
import NahmDR.Wt22
import NahmDR.Norm22
import NahmDR.BP24Est

/-!
# The rank-one cusp of the zero-cubic rows: the identities

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 20 (row
`R1.int`). The checks of `Cusp24Data.lean` are turned into identities. At a place with `D ≠ 0`
write `h = a + X` and `q` for the cubic of the cusp. Then

  `h³ Ψ₁ = (5/24) q² + D K̃₁₁ + D² K̃₁₂ + D³ K̃₁₃`,
  `h⁹ Ψ₃ = (1105/1152) q⁶ + D q⁴ K̃₃₁ + D² q² K̃₃₂ + D³ K̃₃₃ + D⁴ K̃₃₄ + R₅`

(`psi1_id`, `psi3_id`), where `K̃_{j,m}` is the value of `kTil j m (chartN j)` at the point `ptK`
and `R₅` collects the terms of degree at least five in `D`. `eval_scK` is the scaling
`a = tα`, `b - 1 = tz`, `d = t`: `K̃ = tᵒ K + (terms of degree at least `o + 2`)`, and `norm_kRest`,
`norm_c5Rest`, `norm_c5` bound what is left.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22

namespace NahmDR.Cusp24

/-! ## Substitutions, the division by `Q^n`, and the degree in `D, U, V` -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_xC' (v : ℕ → R) (i : ℕ) : eval v (xC i) = v i := by rw [xC, eval_var]

theorem eval_cC' (v : ℕ → R) (n : ℕ) : eval v (cC n) = (n : R) := by
  rw [cC, eval_const, map_natCast]

/-- Substituting for a variable its own value does not change the value. -/
theorem eval_subst_self (v : ℕ → R) (i : ℕ) (s p : QPoly) (h : v i = eval v s) :
    eval v (Wt22.substVarB i s p) = eval v p := by
  rw [Wt22.eval_substVarB, ← h, Function.update_eq_self]

/-- Dividing by `Q^n`. -/
theorem eval_lowerD' (w : ℕ → R) (n : ℕ) :
    ∀ p : QPoly, (∀ t ∈ p, n ≤ t.1.getD 2 0 ∧ 2 < t.1.length) →
      eval w p = w 2 ^ n * eval w (lowerD n p)
  | [], _ => by
    have e : lowerD n ([] : QPoly) = [] := rfl
    rw [e, eval_nil, mul_zero]
  | (m, c) :: p, h => by
    have ih := eval_lowerD' w n p fun t ht => h t (List.mem_cons_of_mem _ ht)
    have h0 := h (m, c) (by simp)
    have hn : n ≤ m.getD 2 0 := h0.1
    have hl : 2 < m.length := h0.2
    have e : lowerD n ((m, c) :: p) = (m.set 2 (m.getD 2 0 - n), c) :: lowerD n p := rfl
    have k1 := Univ.evalMon_extract w m 2
    have k2 := Univ.evalMon_extract w (m.set 2 (m.getD 2 0 - n)) 2
    rw [Wt22.getD_set_eq m 2 _ hl, Wt22.set_set0 m 2 _] at k2
    have hp : w 2 ^ m.getD 2 0 = w 2 ^ n * w 2 ^ (m.getD 2 0 - n) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e, eval_cons, eval_cons, ih, k1, k2, hp]
    ring

/-- The point with `D ↦ 1`, `U ↦ B`, `V ↦ C`. -/
def ptD (w : ℕ → R) : ℕ → R :=
  Function.update (Function.update (Function.update w 35 (w 7)) 34 (w 6)) 33 1

theorem ptD_33 (w : ℕ → R) : ptD w 33 = 1 := by rw [ptD, Function.update_self]

theorem ptD_34 (w : ℕ → R) : ptD w 34 = w 6 := by
  rw [ptD, Function.update_of_ne (by norm_num : (34 : ℕ) ≠ 33), Function.update_self]

theorem ptD_35 (w : ℕ → R) : ptD w 35 = w 7 := by
  rw [ptD, Function.update_of_ne (by norm_num : (35 : ℕ) ≠ 33),
    Function.update_of_ne (by norm_num : (35 : ℕ) ≠ 34), Function.update_self]

theorem ptD_ne (w : ℕ → R) {k : ℕ} (h33 : k ≠ 33) (h34 : k ≠ 34) (h35 : k ≠ 35) :
    ptD w k = w k := by
  rw [ptD, Function.update_of_ne h33, Function.update_of_ne h34, Function.update_of_ne h35]

/-- `unD` is the evaluation at `ptD`. -/
theorem eval_unD (w : ℕ → R) (p : QPoly) : eval w (unD p) = eval (ptD w) p := by
  have e1 : eval w zC = w 7 := by rw [zC, eval_xC']
  have e2 : eval (Function.update w 35 (w 7)) zB = w 6 := by
    rw [zB, eval_xC', Function.update_of_ne (by norm_num : (6 : ℕ) ≠ 35)]
  have e3 : ∀ v : ℕ → R, eval v (cC 1) = 1 := fun v => by rw [eval_cC', Nat.cast_one]
  rw [unD, Wt22.eval_substVarB, e1, Wt22.eval_substVarB, e2, Wt22.eval_substVarB, e3]
  rfl

/-- A monomial is homogeneous in `D, U, V` when `U = DB`, `V = DC`. -/
theorem evalMon_D (w : ℕ → R) (h34 : w 34 = w 33 * w 6) (h35 : w 35 = w 33 * w 7) (μ : Mon) :
    evalMon w μ = w 33 ^ dTot μ * evalMon (ptD w) μ := by
  have n1 : (34 : ℕ) ≠ 35 := by norm_num
  have n2 : (33 : ℕ) ≠ 35 := by norm_num
  have n3 : (33 : ℕ) ≠ 34 := by norm_num
  have k1 := Univ.evalMon_extract w μ 35
  have k2 := Univ.evalMon_extract w (μ.set 35 0) 34
  have k3 := Univ.evalMon_extract w ((μ.set 35 0).set 34 0) 33
  have l1 := Univ.evalMon_extract (ptD w) μ 35
  have l2 := Univ.evalMon_extract (ptD w) (μ.set 35 0) 34
  have l3 := Univ.evalMon_extract (ptD w) ((μ.set 35 0).set 34 0) 33
  rw [Univ.getD_set_ne μ 35 34 0 n1] at k2 l2
  rw [Univ.getD_set_ne (μ.set 35 0) 34 33 0 n3, Univ.getD_set_ne μ 35 33 0 n2] at k3 l3
  have k7 : evalMon w (((μ.set 35 0).set 34 0).set 33 0) =
      evalMon (ptD w) (((μ.set 35 0).set 34 0).set 33 0) := by
    refine Univ.evalMon_congr _ fun k hk => ?_
    obtain ⟨hk33, hk'⟩ := Wt22.getD_set_ne_zero hk
    obtain ⟨hk34, hk''⟩ := Wt22.getD_set_ne_zero hk'
    obtain ⟨hk35, -⟩ := Wt22.getD_set_ne_zero hk''
    exact (ptD_ne w hk33 hk34 hk35).symm
  rw [k1, k2, k3, l1, l2, l3, k7, ptD_33, ptD_34, ptD_35, h34, h35, dTot]
  ring

/-- A polynomial that is homogeneous of degree `m` in `D, U, V`. -/
theorem eval_homD (w : ℕ → R) (h34 : w 34 = w 33 * w 6) (h35 : w 35 = w 33 * w 7) (m : ℕ) :
    ∀ G : QPoly, (∀ t ∈ G, dTot t.1 = m) → eval w G = w 33 ^ m * eval (ptD w) G
  | [], _ => by rw [eval_nil, eval_nil, mul_zero]
  | (μ, c) :: G, h => by
    have ih := eval_homD w h34 h35 m G fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hm : dTot μ = m := h (μ, c) (by simp)
    rw [eval_cons, eval_cons, ih, evalMon_D w h34 h35 μ, hm]
    ring

theorem restD_succ (m : ℕ) (p : QPoly) :
    restD (m + 1) p = (restD m p).filter fun t => !(dTot t.1 == m) := rfl

/-- Splitting off the terms of degree `m`. -/
theorem eval_restD (w : ℕ → R) (m : ℕ) (p : QPoly) :
    eval w (restD m p) = eval w (grpD m p) + eval w (restD (m + 1) p) := by
  rw [restD_succ, grpD]
  exact BP.eval_filter_add w (fun t => dTot t.1 == m) (restD m p)

theorem mem_grpD {m : ℕ} {p : QPoly} {t : Mon × ℚ} (h : t ∈ grpD m p) : dTot t.1 = m := by
  unfold grpD at h
  have h2 := (List.mem_filter.mp h).2
  simpa using h2

theorem mem_restD : ∀ (m : ℕ) (p : QPoly) (t : Mon × ℚ), t ∈ restD m p → m ≤ dTot t.1
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, p, t, h => by
    rw [restD_succ] at h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    have ih := mem_restD m p t h1
    have hne : dTot t.1 ≠ m := by simpa using h2
    omega

theorem restD_sub : ∀ (m : ℕ) (p : QPoly) (t : Mon × ℚ), t ∈ restD m p → t ∈ p
  | 0, _, _, h => h
  | m + 1, p, t, h => by
    rw [restD_succ] at h
    exact restD_sub m p t (List.mem_filter.mp h).1

/-- `Q ↦ q`, `X ↦ h - a`, `Y₀ ↦ b²/h - d`, `b ↦ 1 + β` at a point where these hold. -/
theorem eval_toK (w : ℕ → R) (h : w 0 * w 26 = 1) (h2 : w 2 = eval w qP)
    (h31 : w 31 = eval w sX) (h32 : w 32 = eval w sY0) (h30 : w 30 = eval w zb) (p : QPoly) :
    eval w (toK p) = eval w p := by
  rw [toK, UProd.eval_cancelXW w h, eval_subst_self w 30 zb _ h30,
    eval_subst_self w 32 sY0 _ h32, eval_subst_self w 31 sX _ h31, eval_subst_self w 2 qP _ h2]

/-- **The part of degree `m`** is `D^m q^{2j-2m} K̃_{j,m}`. -/
theorem eval_grp (w : ℕ → R) (h : w 0 * w 26 = 1) (h2 : w 2 = eval w qP)
    (h31 : w 31 = eval w sX) (h32 : w 32 = eval w sY0) (h30 : w 30 = eval w zb)
    (h34 : w 34 = w 33 * w 6) (h35 : w 35 = w 33 * w 7) (j m : ℕ) (p : QPoly)
    (hpre : preOK j m p = true) :
    eval w (grpD m p) = w 33 ^ m * (w 2 ^ qExp j m * eval w (kTil j m p)) := by
  have hpre' := hpre
  unfold preOK at hpre'
  have hall : ∀ t ∈ unD (grpD m p), qExp j m ≤ t.1.getD 2 0 ∧ 2 < t.1.length := fun t ht => by
    have h0 := List.all_eq_true.mp hpre' t ht
    simpa using h0
  have hg : ∀ t ∈ grpD m p, dTot t.1 = m := fun t ht => mem_grpD ht
  rw [eval_homD w h34 h35 m (grpD m p) hg, ← eval_unD,
    eval_lowerD' w (qExp j m) _ hall, kTil, eval_toK w h h2 h31 h32 h30, preK]

/-! ## The scaling -/

/-- A monomial at `a = tα`, `β = tz`, `d = t·1`. -/
theorem evalMon_sc {w w' : ℕ → R} {t : R} (h3 : w 3 = t * w' 3) (h4 : w 4 = t * w' 4)
    (h5 : w 5 = t * w' 5) (ho : ∀ k, k ≠ 3 → k ≠ 4 → k ≠ 5 → w k = w' k) (μ : Mon) :
    evalMon w μ = t ^ deg3 μ * evalMon w' μ := by
  have n1 : (4 : ℕ) ≠ 5 := by norm_num
  have n2 : (3 : ℕ) ≠ 5 := by norm_num
  have n3 : (3 : ℕ) ≠ 4 := by norm_num
  have k1 := Univ.evalMon_extract w μ 5
  have k2 := Univ.evalMon_extract w (μ.set 5 0) 4
  have k3 := Univ.evalMon_extract w ((μ.set 5 0).set 4 0) 3
  have l1 := Univ.evalMon_extract w' μ 5
  have l2 := Univ.evalMon_extract w' (μ.set 5 0) 4
  have l3 := Univ.evalMon_extract w' ((μ.set 5 0).set 4 0) 3
  rw [Univ.getD_set_ne μ 5 4 0 n1] at k2 l2
  rw [Univ.getD_set_ne (μ.set 5 0) 4 3 0 n3, Univ.getD_set_ne μ 5 3 0 n2] at k3 l3
  have k7 : evalMon w (((μ.set 5 0).set 4 0).set 3 0) =
      evalMon w' (((μ.set 5 0).set 4 0).set 3 0) := by
    refine Univ.evalMon_congr _ fun k hk => ?_
    obtain ⟨hk3, hk'⟩ := Wt22.getD_set_ne_zero hk
    obtain ⟨hk4, hk''⟩ := Wt22.getD_set_ne_zero hk'
    obtain ⟨hk5, -⟩ := Wt22.getD_set_ne_zero hk''
    exact ho k hk3 hk4 hk5
  have ed : deg3 μ = μ.getD 3 0 + (μ.getD 4 0 + (μ.getD 5 0 + 0)) := rfl
  rw [k1, k2, k3, l1, l2, l3, k7, h3, h4, h5, ed]
  ring

/-- A polynomial that is homogeneous of degree `k` in `a, β, d`. -/
theorem eval_sc {w w' : ℕ → R} {t : R} (h3 : w 3 = t * w' 3) (h4 : w 4 = t * w' 4)
    (h5 : w 5 = t * w' 5) (ho : ∀ k, k ≠ 3 → k ≠ 4 → k ≠ 5 → w k = w' k) (k : ℕ) :
    ∀ P : QPoly, (∀ s ∈ P, deg3 s.1 = k) → eval w P = t ^ k * eval w' P
  | [], _ => by rw [eval_nil, eval_nil, mul_zero]
  | (μ, c) :: P, h => by
    have ih := eval_sc h3 h4 h5 ho k P fun s hs => h s (List.mem_cons_of_mem _ hs)
    have hm : deg3 μ = k := h (μ, c) (by simp)
    rw [eval_cons, eval_cons, ih, evalMon_sc h3 h4 h5 ho μ, hm]
    ring

end Alg

/-! ## The polynomials of the chart -/

section Point

variable {F : Type*} [Field F] [CharZero F]

theorem eval_zb (w : ℕ → F) : eval w zb = 1 + w 4 := by
  simp only [zb, zbe, eval_add, eval_xC', eval_cC', Nat.cast_one]

theorem eval_sX (w : ℕ → F) : eval w sX = w 0 - w 3 := by
  simp only [sX, zh, za, eval_sub, eval_xC']

theorem eval_sY0 (w : ℕ → F) : eval w sY0 = (1 + w 4) * (1 + w 4) * w 26 - w 5 := by
  simp only [sY0, zb, zbe, zhi, zd, eval_sub, eval_mul, eval_add, eval_xC', eval_cC',
    Nat.cast_one]

theorem eval_qP (w : ℕ → F) :
    eval w qP = w 5 * (w 5 - 1) * w 0 ^ 3 - (1 + w 4) * (1 + w 4) * (w 4 + 2 * w 5) * w 0 ^ 2 +
      (1 + w 4) ^ 3 * (2 * w 3 + w 4) * w 0 - (1 + w 4) ^ 3 * (w 3 * (w 3 - 1)) := by
  simp only [qP, zb, zh, za, zbe, zd, eval_sub, eval_add, eval_mul, eval_pow, eval_smul,
    eval_xC', eval_cC', Nat.cast_one, algebraMap_F]
  try push_cast
  try ring

/-- The point: `h, q, a, b - 1, d, B, C` at `0, 2, 3, 4, 5, 6, 7`, `1/h` at `26`, and
`b, X, Y₀, D, DB, DC` at `30, …, 35`. -/
def ptK (h hi q a b d B C X Y0 D : F) (i : ℕ) : F :=
  if i = 0 then h else if i = 2 then q else if i = 3 then a else if i = 4 then b - 1 else
    if i = 5 then d else if i = 6 then B else if i = 7 then C else if i = 26 then hi else
      if i = 30 then b else if i = 31 then X else if i = 32 then Y0 else if i = 33 then D else
        if i = 34 then D * B else if i = 35 then D * C else 0

theorem pk0 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 0 = h := by simp [ptK]

theorem pk2 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 2 = q := by simp [ptK]

theorem pk3 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 3 = a := by simp [ptK]

theorem pk4 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 4 = b - 1 := by
  simp [ptK]

theorem pk5 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 5 = d := by simp [ptK]

theorem pk6 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 6 = B := by simp [ptK]

theorem pk7 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 7 = C := by simp [ptK]

theorem pk26 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 26 = hi := by
  simp [ptK]

theorem pk30 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 30 = b := by simp [ptK]

theorem pk31 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 31 = X := by simp [ptK]

theorem pk32 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 32 = Y0 := by
  simp [ptK]

theorem pk33 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 33 = D := by simp [ptK]

theorem pk34 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 34 = D * B := by
  simp [ptK]

theorem pk35 (h hi q a b d B C X Y0 D : F) : ptK h hi q a b d B C X Y0 D 35 = D * C := by
  simp [ptK]

/-- The normal form has the value `h^{3j} Ψⱼ` at `ptK`. -/
theorem eval_chartN {a b d B C X Y h hi Y0 D U V q : F}
    (P : Wt22.WPt a b d B C X Y h hi Y0 D U V q) {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) :
    eval (ptK h hi q a b d B C X Y0 D) (Wt22.chartN j) = h ^ (3 * j) * Psi a b d B C X Y j := by
  have hb := Wt22.baseW_ok
  obtain ⟨hmid, hdiv, -, -, -, -⟩ := Wt22.wt_facts (Wt22.wtChk_ok hj)
  have hDne : hessDet a b d X Y ≠ 0 := by
    rw [← P.hD]
    exact P.hD0
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = ptK h hi q a b d B C X Y0 D := ⟨_, rfl⟩
  have w0 : w 0 = h := by rw [hw, pk0]
  have w2 : w 2 = q := by rw [hw, pk2]
  have w26 : w 26 = hi := by rw [hw, pk26]
  have w30 : w 30 = b := by rw [hw, pk30]
  have w31 : w 31 = X := by rw [hw, pk31]
  have w32 : w 32 = Y0 := by rw [hw, pk32]
  have w33 : w 33 = D := by rw [hw, pk33]
  have w34 : w 34 = D * B := by rw [hw, pk34]
  have w35 : w 35 = D * C := by rw [hw, pk35]
  have hinv : w 0 * w 26 = 1 := by
    rw [w0, w26]
    exact P.hhi
  have h3 : h ^ 3 * hi ^ 3 = 1 := by rw [← mul_pow, P.hhi, one_pow]
  have hcY : eval w Wt22.cY = Y0 * Y0 + Y0 := by
    rw [Wt22.eval_cY, w2, w30, w31, w26, P.hq, Wt22.qW]
    linear_combination (Y0 * (1 + Y0)) * h3
  have hy : w 32 * w 32 = eval w Wt22.cY - w 32 := by
    rw [hcY, w32]
    ring
  have v0_ne : ∀ k, k ≠ 1 → Function.update w 1 hi k = w k := by
    intro k hk
    rw [Function.update_of_ne hk]
  have c0 : eval (Function.update w 1 hi) (Wt22.chart0 (get Wt22.psi4s j)) =
      eval (uval5 a b d B C X Y) (get Wt22.psi4s j) := by
    refine Wt22.eval_chart0 (Wt22.baseW_subs hb) (Function.update w 1 hi) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (get Wt22.psi4s j) hmid hdiv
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
    · rw [v0_ne 34 (by norm_num), w34, P.hD]
    · rw [v0_ne 35 (by norm_num), w35, P.hD]
  have e1 : eval w (Wt22.chartW j) = h ^ (3 * j) * Psi a b d B C X Y j := by
    rw [Wt22.chartW, Wt22.eval_clearH w hinv, w0, w26, c0, Wt22.eval_psi4 hDne hj]
  rw [← hw, Wt22.chartN, Wt22.eval_nfOf w hinv hy, e1]

/-- The hypotheses of `eval_grp` at `ptK`. -/
theorem ptK_facts {a b d B C X Y h hi Y0 D U V q : F}
    (P : Wt22.WPt a b d B C X Y h hi Y0 D U V q) :
    ptK h hi q a b d B C X Y0 D 0 * ptK h hi q a b d B C X Y0 D 26 = 1 ∧
      ptK h hi q a b d B C X Y0 D 2 = eval (ptK h hi q a b d B C X Y0 D) qP ∧
      ptK h hi q a b d B C X Y0 D 31 = eval (ptK h hi q a b d B C X Y0 D) sX ∧
      ptK h hi q a b d B C X Y0 D 32 = eval (ptK h hi q a b d B C X Y0 D) sY0 ∧
      ptK h hi q a b d B C X Y0 D 30 = eval (ptK h hi q a b d B C X Y0 D) zb ∧
      ptK h hi q a b d B C X Y0 D 34 =
        ptK h hi q a b d B C X Y0 D 33 * ptK h hi q a b d B C X Y0 D 6 ∧
      ptK h hi q a b d B C X Y0 D 35 =
        ptK h hi q a b d B C X Y0 D 33 * ptK h hi q a b d B C X Y0 D 7 := by
  have hhi := P.hhi
  have hX : X = h - a := by
    rw [P.hh]
    ring
  have hY0 : Y0 = b * b * hi - d := by
    have e1 := P.hY
    have e2 := P.hD
    rw [hessDet, ← P.hh] at e2
    linear_combination e1 - hi * e2 - (d + Y) * hhi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pk0, pk26]
    exact hhi
  · rw [eval_qP, pk2, pk0, pk3, pk4, pk5, P.hq, Wt22.qW, hX, hY0]
    linear_combination (b ^ 4 * h * (h * hi + 1) + b ^ 2 * (1 - 2 * d) * h ^ 2) * hhi
  · rw [eval_sX, pk31, pk0, pk3]
    exact hX
  · rw [eval_sY0, pk32, pk4, pk26, pk5, hY0]
    ring
  · rw [eval_zb, pk30, pk4]
    ring
  · rw [pk34, pk33, pk6]
  · rw [pk35, pk33, pk7]

/-! ## The facts from the checks -/

theorem allChk_eq : allChk = allOf (Wt22.chartN 1) (Wt22.chartN 3) := by
  unfold allChk Wt22.chartN Wt22.chartW
  rfl

theorem allOf_ok : allOf (Wt22.chartN 1) (Wt22.chartN 3) = true := by
  rw [← allChk_eq]
  exact allChk_ok

/-- `K₁₁` modulo `t²`. -/
def K11s : QPoly := kSc 1 (kTil 1 1 (Wt22.chartN 1))

/-- `Γ₃`. -/
def G3s : QPoly :=
  gamP (kSc 1 (kTil 3 1 (Wt22.chartN 3))) (kSc 2 (kTil 3 2 (Wt22.chartN 3)))
    (kSc 3 (kTil 3 3 (Wt22.chartN 3))) (kSc 2 (kTil 3 4 (Wt22.chartN 3)))

theorem all_facts :
    chk1 (Wt22.chartN 1) (kTil 1 0 (Wt22.chartN 1)) (kTil 1 1 (Wt22.chartN 1))
        (kTil 1 2 (Wt22.chartN 1)) (kTil 1 3 (Wt22.chartN 1)) = true ∧
      chk3 (Wt22.chartN 3) (kTil 3 0 (Wt22.chartN 3)) (kTil 3 1 (Wt22.chartN 3))
        (kTil 3 2 (Wt22.chartN 3)) (kTil 3 3 (Wt22.chartN 3)) (kTil 3 4 (Wt22.chartN 3)) = true ∧
      ([1, 2, 3, 4, 5].all fun H => sOK H && clsH K11s G3s H) = true := by
  have h := allOf_ok
  simp only [allOf, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- What `chk1` says. -/
theorem chk1_facts :
    restD 4 (Wt22.chartN 1) = [] ∧
      (preOK 1 0 (Wt22.chartN 1) = true ∧ preOK 1 1 (Wt22.chartN 1) = true ∧
        preOK 1 2 (Wt22.chartN 1) = true ∧ preOK 1 3 (Wt22.chartN 1) = true) ∧
      kTil 1 0 (Wt22.chartN 1) = const nvC (5 / 24) ∧
      (intOK (kTil 1 1 (Wt22.chartN 1)) = true ∧
        Norm22.varsOK varsK (kTil 1 1 (Wt22.chartN 1)) = true ∧
        kRestOK 1 (kTil 1 1 (Wt22.chartN 1)) = true) ∧
      (intOK (kTil 1 2 (Wt22.chartN 1)) = true ∧
        Norm22.varsOK varsK (kTil 1 2 (Wt22.chartN 1)) = true) ∧
      (intOK (kTil 1 3 (Wt22.chartN 1)) = true ∧
        Norm22.varsOK varsK (kTil 1 3 (Wt22.chartN 1)) = true) := by
  have h := all_facts.1
  simp only [chk1, shapeK, ordOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, -⟩, ⟨⟨p0, -⟩, -⟩⟩, ⟨⟨p1, i1⟩, v1⟩⟩, ⟨⟨p2, i2⟩, v2⟩⟩, ⟨⟨p3, i3⟩, v3⟩⟩, k0⟩,
    ⟨r1, -⟩⟩ := h
  exact ⟨of_decide_eq_true c1, ⟨p0, p1, p2, p3⟩, of_decide_eq_true k0, ⟨i1, v1, r1⟩, ⟨i2, v2⟩,
    ⟨i3, v3⟩⟩

/-- What `chk3` says about the shapes. -/
theorem chk3_facts :
    (preOK 3 0 (Wt22.chartN 3) = true ∧ preOK 3 1 (Wt22.chartN 3) = true ∧
        preOK 3 2 (Wt22.chartN 3) = true ∧ preOK 3 3 (Wt22.chartN 3) = true ∧
        preOK 3 4 (Wt22.chartN 3) = true) ∧
      kTil 3 0 (Wt22.chartN 3) = const nvC (1105 / 1152) ∧
      (intOK (kTil 3 1 (Wt22.chartN 3)) = true ∧
        Norm22.varsOK varsK (kTil 3 1 (Wt22.chartN 3)) = true ∧
        kRestOK 1 (kTil 3 1 (Wt22.chartN 3)) = true) ∧
      (intOK (kTil 3 2 (Wt22.chartN 3)) = true ∧
        Norm22.varsOK varsK (kTil 3 2 (Wt22.chartN 3)) = true ∧
        kRestOK 2 (kTil 3 2 (Wt22.chartN 3)) = true) ∧
      (intOK (kTil 3 3 (Wt22.chartN 3)) = true ∧
        Norm22.varsOK varsK (kTil 3 3 (Wt22.chartN 3)) = true ∧
        kRestOK 3 (kTil 3 3 (Wt22.chartN 3)) = true) ∧
      (intOK (kTil 3 4 (Wt22.chartN 3)) = true ∧
        Norm22.varsOK varsK (kTil 3 4 (Wt22.chartN 3)) = true ∧
        kRestOK 2 (kTil 3 4 (Wt22.chartN 3)) = true) ∧
      (intOK (Wt22.chartN 3) = true ∧ c5RestOK (Wt22.chartN 3) = true ∧
        c5Base (Wt22.chartN 3) = [] ∧ intOK (unD (c5 (Wt22.chartN 3))) = true) := by
  have h := all_facts.2.1
  simp only [chk3, shapeK, ordOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ci, ⟨⟨p0, -⟩, -⟩⟩, k0⟩, ⟨⟨p1, i1⟩, v1⟩⟩, ⟨r1, -⟩⟩, ⟨⟨p2, i2⟩, v2⟩⟩,
    ⟨r2, -⟩⟩, ⟨⟨p3, i3⟩, v3⟩⟩, ⟨r3, -⟩⟩, ⟨⟨p4, i4⟩, v4⟩⟩, ⟨r4, -⟩⟩, cr⟩, cb⟩, cu⟩ := h
  exact ⟨⟨p0, p1, p2, p3, p4⟩, of_decide_eq_true k0, ⟨i1, v1, r1⟩, ⟨i2, v2, r2⟩, ⟨i3, v3, r3⟩,
    ⟨i4, v4, r4⟩, ⟨ci, cr, of_decide_eq_true cb, cu⟩⟩

/-- What the checks say about the classes over `H`. -/
theorem cls_facts {H : ℕ} (hH : H ∈ [1, 2, 3, 4, 5]) :
    sOK H = true ∧ clsH K11s G3s H = true := by
  have h := List.all_eq_true.mp all_facts.2.2 H hH
  simp only [Bool.and_eq_true] at h
  exact h

/-! ## The two identities -/

/-- **The first equation**: `h³ Ψ₁ = (5/24) q² + D K̃₁₁ + D² K̃₁₂ + D³ K̃₁₃`. -/
theorem psi1_id {a b d B C X Y h hi Y0 D U V q : F}
    (P : Wt22.WPt a b d B C X Y h hi Y0 D U V q) :
    h ^ 3 * Psi a b d B C X Y 1 = 5 / 24 * q ^ 2 +
      D * eval (ptK h hi q a b d B C X Y0 D) (kTil 1 1 (Wt22.chartN 1)) +
      D ^ 2 * eval (ptK h hi q a b d B C X Y0 D) (kTil 1 2 (Wt22.chartN 1)) +
      D ^ 3 * eval (ptK h hi q a b d B C X Y0 D) (kTil 1 3 (Wt22.chartN 1)) := by
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  obtain ⟨c1, ⟨p0, p1, p2, p3⟩, k0, -, -, -⟩ := chk1_facts
  have hN : eval (ptK h hi q a b d B C X Y0 D) (Wt22.chartN 1) = h ^ 3 * Psi a b d B C X Y 1 :=
    eval_chartN P (by simp)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = ptK h hi q a b d B C X Y0 D := ⟨_, rfl⟩
  rw [← hw] at f0 f2 f31 f32 f30 f34 f35 hN ⊢
  have w33 : w 33 = D := by rw [hw, pk33]
  have w2 : w 2 = q := by rw [hw, pk2]
  obtain ⟨p, hp⟩ : ∃ p : QPoly, p = Wt22.chartN 1 := ⟨_, rfl⟩
  rw [← hp] at c1 p0 p1 p2 p3 k0 hN ⊢
  have s0 : eval w p = eval w (grpD 0 p) + eval w (restD 1 p) := eval_restD w 0 p
  have s1 : eval w (restD 1 p) = eval w (grpD 1 p) + eval w (restD 2 p) := eval_restD w 1 p
  have s2 : eval w (restD 2 p) = eval w (grpD 2 p) + eval w (restD 3 p) := eval_restD w 2 p
  have s3 : eval w (restD 3 p) = eval w (grpD 3 p) + eval w (restD 4 p) := eval_restD w 3 p
  have g0 := eval_grp w f0 f2 f31 f32 f30 f34 f35 1 0 p p0
  have g1 := eval_grp w f0 f2 f31 f32 f30 f34 f35 1 1 p p1
  have g2 := eval_grp w f0 f2 f31 f32 f30 f34 f35 1 2 p p2
  have g3 := eval_grp w f0 f2 f31 f32 f30 f34 f35 1 3 p p3
  have q0 : qExp 1 0 = 2 := rfl
  have q1 : qExp 1 1 = 0 := rfl
  have q2 : qExp 1 2 = 0 := rfl
  have q3 : qExp 1 3 = 0 := rfl
  have e4 : eval w (restD 4 p) = 0 := by rw [c1, eval_nil]
  have kv : eval w (kTil 1 0 p) = 5 / 24 := by
    rw [k0, eval_const, algebraMap_F]
    norm_num
  rw [← hN, s0, s1, s2, s3, g0, g1, g2, g3, e4, q0, q1, q2, q3, kv, w33, w2]
  ring

/-- **The third equation**: `h⁹ Ψ₃ = (1105/1152) q⁶ + D q⁴ K̃₃₁ + D² q² K̃₃₂ + D³ K̃₃₃ + D⁴ K̃₃₄`
plus the terms of degree at least five in `D`. -/
theorem psi3_id {a b d B C X Y h hi Y0 D U V q : F}
    (P : Wt22.WPt a b d B C X Y h hi Y0 D U V q) :
    h ^ 9 * Psi a b d B C X Y 3 = 1105 / 1152 * q ^ 6 +
      D * (q ^ 4 * eval (ptK h hi q a b d B C X Y0 D) (kTil 3 1 (Wt22.chartN 3))) +
      D ^ 2 * (q ^ 2 * eval (ptK h hi q a b d B C X Y0 D) (kTil 3 2 (Wt22.chartN 3))) +
      D ^ 3 * eval (ptK h hi q a b d B C X Y0 D) (kTil 3 3 (Wt22.chartN 3)) +
      D ^ 4 * eval (ptK h hi q a b d B C X Y0 D) (kTil 3 4 (Wt22.chartN 3)) +
      (eval (ptK h hi q a b d B C X Y0 D) (c5 (Wt22.chartN 3)) +
        eval (ptK h hi q a b d B C X Y0 D) (c5Rest (Wt22.chartN 3))) := by
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  obtain ⟨⟨p0, p1, p2, p3, p4⟩, k0, -, -, -, -, -⟩ := chk3_facts
  have hN : eval (ptK h hi q a b d B C X Y0 D) (Wt22.chartN 3) = h ^ 9 * Psi a b d B C X Y 3 :=
    eval_chartN P (by simp)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = ptK h hi q a b d B C X Y0 D := ⟨_, rfl⟩
  rw [← hw] at f0 f2 f31 f32 f30 f34 f35 hN ⊢
  have w33 : w 33 = D := by rw [hw, pk33]
  have w2 : w 2 = q := by rw [hw, pk2]
  obtain ⟨p, hp⟩ : ∃ p : QPoly, p = Wt22.chartN 3 := ⟨_, rfl⟩
  rw [← hp] at p0 p1 p2 p3 p4 k0 hN ⊢
  have s0 : eval w p = eval w (grpD 0 p) + eval w (restD 1 p) := eval_restD w 0 p
  have s1 : eval w (restD 1 p) = eval w (grpD 1 p) + eval w (restD 2 p) := eval_restD w 1 p
  have s2 : eval w (restD 2 p) = eval w (grpD 2 p) + eval w (restD 3 p) := eval_restD w 2 p
  have s3 : eval w (restD 3 p) = eval w (grpD 3 p) + eval w (restD 4 p) := eval_restD w 3 p
  have s4 : eval w (restD 4 p) = eval w (grpD 4 p) + eval w (restD 5 p) := eval_restD w 4 p
  have s5 : eval w (restD 5 p) = eval w (c5 p) + eval w (c5Rest p) :=
    BP.eval_filter_add w (fun t => dTot t.1 == 5 && t.1.getD 2 0 == 0) (restD 5 p)
  have g0 := eval_grp w f0 f2 f31 f32 f30 f34 f35 3 0 p p0
  have g1 := eval_grp w f0 f2 f31 f32 f30 f34 f35 3 1 p p1
  have g2 := eval_grp w f0 f2 f31 f32 f30 f34 f35 3 2 p p2
  have g3 := eval_grp w f0 f2 f31 f32 f30 f34 f35 3 3 p p3
  have g4 := eval_grp w f0 f2 f31 f32 f30 f34 f35 3 4 p p4
  have q0 : qExp 3 0 = 6 := rfl
  have q1 : qExp 3 1 = 4 := rfl
  have q2 : qExp 3 2 = 2 := rfl
  have q3 : qExp 3 3 = 0 := rfl
  have q4 : qExp 3 4 = 0 := rfl
  have kv : eval w (kTil 3 0 p) = 1105 / 1152 := by
    rw [k0, eval_const, algebraMap_F]
    norm_num
  rw [← hN, s0, s1, s2, s3, s4, s5, g0, g1, g2, g3, g4, q0, q1, q2, q3, q4, kv, w33, w2]
  ring

end Point

/-! ## Bounds -/

section C7

/-- **The scaling** `a = tα`, `β = tz`, `d = t`: `K̃ = tᵒ K + (the terms of degree at least
`o + 2`)`, where `K` is the value of `kSc o K̃` at a point `w'` with `α, z, 1` at `3, 4, 5` and
`t` at `16`. -/
theorem eval_scK {w w' : ℕ → C7} {t : C7} (h3 : w 3 = t * w' 3) (h4 : w 4 = t * w' 4)
    (h5 : w 5 = t) (h0 : w 0 = w' 0) (h6 : w 6 = w' 6) (h7 : w 7 = w' 7) (h5' : w' 5 = 1)
    (h16 : w' 16 = t) (o : ℕ) {K : QPoly} (hv : Norm22.varsOK varsK K = true) :
    eval w K = t ^ o * eval w' (kSc o K) + eval w (kRest o K) := by
  obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ → C7,
      w2 = Function.update (Function.update (Function.update w 3 (w' 3)) 4 (w' 4)) 5 1 :=
    ⟨_, rfl⟩
  have w2_3 : w2 3 = w' 3 := by
    rw [hw2, Function.update_of_ne (by norm_num : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by norm_num : (3 : ℕ) ≠ 4), Function.update_self]
  have w2_4 : w2 4 = w' 4 := by
    rw [hw2, Function.update_of_ne (by norm_num : (4 : ℕ) ≠ 5), Function.update_self]
  have w2_5 : w2 5 = 1 := by rw [hw2, Function.update_self]
  have w2_ne : ∀ k, k ≠ 3 → k ≠ 4 → k ≠ 5 → w k = w2 k := by
    intro k k3 k4 k5
    rw [hw2, Function.update_of_ne k5, Function.update_of_ne k4, Function.update_of_ne k3]
  have a3 : w 3 = t * w2 3 := by rw [w2_3, h3]
  have a4 : w 4 = t * w2 4 := by rw [w2_4, h4]
  have a5 : w 5 = t * w2 5 := by rw [w2_5, h5, mul_one]
  have hsub : ∀ P : QPoly, (∀ s ∈ P, s ∈ K) → eval w2 P = eval w' P := by
    intro P hP
    have hv' := hv
    have hvP : Norm22.varsOK varsK P = true := by
      unfold Norm22.varsOK at hv' ⊢
      exact List.all_eq_true.mpr fun s hs => List.all_eq_true.mp hv' s (hP s hs)
    refine Norm22.eval_congr_vars varsK P hvP fun k hk => ?_
    have hk' : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by simpa [varsK] using hk
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← w2_ne 0 (by norm_num) (by norm_num) (by norm_num), h0]
    · exact w2_3
    · exact w2_4
    · rw [w2_5, h5']
    · rw [← w2_ne 6 (by norm_num) (by norm_num) (by norm_num), h6]
    · rw [← w2_ne 7 (by norm_num) (by norm_num) (by norm_num), h7]
  have mLo : ∀ s ∈ kLo o K, s ∈ K := fun s hs => by
    unfold kLo at hs
    exact (List.mem_filter.mp hs).1
  have mMid : ∀ s ∈ kMid o K, s ∈ K := fun s hs => by
    unfold kMid kR1 at hs
    exact (List.mem_filter.mp (List.mem_filter.mp hs).1).1
  have dLo : ∀ s ∈ kLo o K, deg3 s.1 = o := fun s hs => by
    unfold kLo at hs
    simpa using (List.mem_filter.mp hs).2
  have dMid : ∀ s ∈ kMid o K, deg3 s.1 = o + 1 := fun s hs => by
    unfold kMid at hs
    simpa using (List.mem_filter.mp hs).2
  have a1 : eval w (kLo o K) = t ^ o * eval w' (kLo o K) := by
    rw [eval_sc a3 a4 a5 w2_ne o (kLo o K) dLo, hsub _ mLo]
  have a2 : eval w (kMid o K) = t ^ (o + 1) * eval w' (kMid o K) := by
    rw [eval_sc a3 a4 a5 w2_ne (o + 1) (kMid o K) dMid, hsub _ mMid]
  have c1 : ∀ P : QPoly, eval w' (Wt22.substVarB 5 (cC 1) P) = eval w' P := fun P =>
    eval_subst_self w' 5 _ P (by rw [eval_cC', Nat.cast_one, h5'])
  have e3 : eval w' (kSc o K) = eval w' (kLo o K) + t * eval w' (kMid o K) := by
    rw [kSc, eval_add, eval_mul, c1, c1, zt, eval_xC', h16]
  have e1 : eval w K = eval w (kLo o K) + eval w (kR1 o K) :=
    BP.eval_filter_add w (fun s => deg3 s.1 == o) K
  have e2 : eval w (kR1 o K) = eval w (kMid o K) + eval w (kRest o K) :=
    BP.eval_filter_add w (fun s => deg3 s.1 == o + 1) (kR1 o K)
  rw [e1, e2, a1, a2, e3, pow_succ]
  ring

/-- The terms of degree at least `o + 2` in `a, β, d`. -/
theorem norm_kRest {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h3 : ‖w 3‖ ≤ ε) (h4 : ‖w 4‖ ≤ ε) (h5 : ‖w 5‖ ≤ ε) {o : ℕ} {K : QPoly}
    (hint : intOK K = true) (hr : kRestOK o K = true) :
    ‖eval w (kRest o K)‖ ≤ ε ^ (o + 2) := by
  refine BP.norm_eval_le (pow_nonneg hε0 _) _ fun s hs => ?_
  have hsK : s ∈ K := by
    have hs' := hs
    unfold kRest kR1 at hs'
    exact (List.mem_filter.mp (List.mem_filter.mp hs').1).1
  have hr' := hr
  unfold kRestOK at hr'
  have hd : o + 2 ≤ sdegL [3, 4, 5] s.1 := of_decide_eq_true (List.all_eq_true.mp hr' s hs)
  have hsi : ¬ 7 ∣ s.2.den := of_decide_eq_true (List.all_eq_true.mp hint s hsK)
  refine ⟨hsi, ?_⟩
  have hL : ∀ i ∈ [3, 4, 5], ‖w i‖ ≤ ε := by
    intro i hi
    have hi' : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using hi
    rcases hi' with rfl | rfl | rfl
    · exact h3
    · exact h4
    · exact h5
  have h1 := Trunc22.norm_evalMon_le_sdeg hw hε0 [3, 4, 5] (by decide) hL s.1
  exact h1.trans (pow_le_pow_of_le_one hε0 hε1 hd)

theorem ptD_le {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (i : ℕ) : ‖ptD w i‖ ≤ 1 := by
  by_cases h33 : i = 33
  · rw [h33, ptD_33, norm_one]
  by_cases h34 : i = 34
  · rw [h34, ptD_34]
    exact hw 6
  by_cases h35 : i = 35
  · rw [h35, ptD_35]
    exact hw 7
  rw [ptD_ne w h33 h34 h35]
  exact hw i

/-- The terms of degree at least five in `D, U, V` that contain `Q` or have degree at least
six: with `‖D‖ ≤ τσ²` and `‖q‖ ≤ τσ` they are at most `τ⁶σ¹⁰`. -/
theorem norm_c5Rest {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (h34 : w 34 = w 33 * w 6)
    (h35 : w 35 = w 33 * w 7) {τ σ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hD : ‖w 33‖ ≤ τ * σ ^ 2) (hq : ‖w 2‖ ≤ τ * σ) {p : QPoly} (hint : intOK p = true)
    (hr : c5RestOK p = true) : ‖eval w (c5Rest p)‖ ≤ τ ^ 6 * σ ^ 10 := by
  have hM : 0 ≤ τ ^ 6 * σ ^ 10 := mul_nonneg (pow_nonneg hτ0 _) (pow_nonneg hσ0 _)
  refine BP.norm_eval_le hM _ fun s hs => ?_
  have hs5 : s ∈ restD 5 p := by
    have hs' := hs
    unfold c5Rest at hs'
    exact (List.mem_filter.mp hs').1
  have hsp : s ∈ p := restD_sub 5 p s hs5
  have hn : 5 ≤ dTot s.1 := mem_restD 5 p s hs5
  have hr' := hr
  unfold c5RestOK at hr'
  have he : 6 ≤ s.1.getD 2 0 + dTot s.1 := of_decide_eq_true (List.all_eq_true.mp hr' s hs)
  have hsi : ¬ 7 ∣ s.2.den := of_decide_eq_true (List.all_eq_true.mp hint s hsp)
  refine ⟨hsi, ?_⟩
  have k1 := evalMon_D w h34 h35 s.1
  have k2 := Univ.evalMon_extract (ptD w) s.1 2
  rw [ptD_ne w (k := 2) (by norm_num) (by norm_num) (by norm_num)] at k2
  have k3 : ‖evalMon (ptD w) (s.1.set 2 0)‖ ≤ 1 := norm_evalMonAux_le_one (ptD_le hw) _ 0
  rw [k1, k2, norm_mul, norm_mul, norm_pow, norm_pow]
  have hτσ : 0 ≤ τ * σ := mul_nonneg hτ0 hσ0
  have hτσ2 : 0 ≤ τ * σ ^ 2 := mul_nonneg hτ0 (pow_nonneg hσ0 _)
  have b1 : ‖w 33‖ ^ dTot s.1 ≤ (τ * σ ^ 2) ^ dTot s.1 :=
    pow_le_pow_left₀ (norm_nonneg _) hD _
  have b2 : ‖w 2‖ ^ s.1.getD 2 0 ≤ (τ * σ) ^ s.1.getD 2 0 :=
    pow_le_pow_left₀ (norm_nonneg _) hq _
  have b3 : ‖w 2‖ ^ s.1.getD 2 0 * ‖evalMon (ptD w) (s.1.set 2 0)‖ ≤ (τ * σ) ^ s.1.getD 2 0 :=
    (mul_le_mul b2 k3 (norm_nonneg _) (pow_nonneg hτσ _)).trans_eq (mul_one _)
  have b4 : ‖w 33‖ ^ dTot s.1 * (‖w 2‖ ^ s.1.getD 2 0 * ‖evalMon (ptD w) (s.1.set 2 0)‖) ≤
      (τ * σ ^ 2) ^ dTot s.1 * (τ * σ) ^ s.1.getD 2 0 :=
    mul_le_mul b1 b3 (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      (pow_nonneg hτσ2 _)
  have e : (τ * σ ^ 2) ^ dTot s.1 * (τ * σ) ^ s.1.getD 2 0 =
      τ ^ (dTot s.1 + s.1.getD 2 0) * σ ^ (2 * dTot s.1 + s.1.getD 2 0) := by ring
  have c1 : τ ^ (dTot s.1 + s.1.getD 2 0) ≤ τ ^ 6 := pow_le_pow_of_le_one hτ0 hτ1 (by omega)
  have c2 : σ ^ (2 * dTot s.1 + s.1.getD 2 0) ≤ σ ^ 10 :=
    pow_le_pow_of_le_one hσ0 hσ1 (by omega)
  exact b4.trans (e.le.trans (mul_le_mul c1 c2 (pow_nonneg hσ0 _) (pow_nonneg hτ0 _)))

/-- The terms of degree five in `D, U, V` without `Q`: their coefficient vanishes at the base
point `X = h`, `b = 1`, `Y₀ = 1/h`, so it is at most the distance `ε` to the base point. -/
theorem norm_c5 {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (hinv : w 0 * w 26 = 1)
    (h34 : w 34 = w 33 * w 6) (h35 : w 35 = w 33 * w 7) {ε : ℝ} (hε : 0 ≤ ε)
    (d31 : ‖w 31 - w 0‖ ≤ ε) (d30 : ‖w 30 - 1‖ ≤ ε) (d32 : ‖w 32 - w 26‖ ≤ ε) {p : QPoly}
    (hb : c5Base p = []) (hint : intOK (unD (c5 p)) = true) :
    ‖eval w (c5 p)‖ ≤ ‖w 33‖ ^ 5 * ε := by
  have hd5 : ∀ t ∈ c5 p, dTot t.1 = 5 := fun t ht => by
    have ht' := ht
    unfold c5 at ht'
    have h2 := (List.mem_filter.mp ht').2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact h2.1
  obtain ⟨v, hv⟩ : ∃ v : ℕ → C7,
      v = Function.update (Function.update (Function.update w 32 (w 26)) 30 1) 31 (w 0) :=
    ⟨_, rfl⟩
  have v31 : v 31 = w 0 := by rw [hv, Function.update_self]
  have v30 : v 30 = 1 := by
    rw [hv, Function.update_of_ne (by norm_num : (30 : ℕ) ≠ 31), Function.update_self]
  have v32 : v 32 = w 26 := by
    rw [hv, Function.update_of_ne (by norm_num : (32 : ℕ) ≠ 31),
      Function.update_of_ne (by norm_num : (32 : ℕ) ≠ 30), Function.update_self]
  have v_ne : ∀ k, k ≠ 31 → k ≠ 30 → k ≠ 32 → v k = w k := by
    intro k k31 k30 k32
    rw [hv, Function.update_of_ne k31, Function.update_of_ne k30, Function.update_of_ne k32]
  have ebase : eval w (c5Base p) = eval v (unD (c5 p)) := by
    have e1 : eval w zhi = w 26 := by rw [zhi, eval_xC']
    have e2 : ∀ u : ℕ → C7, eval u (cC 1) = 1 := fun u => by rw [eval_cC', Nat.cast_one]
    have e3 : eval (Function.update (Function.update w 32 (w 26)) 30 1) zh = w 0 := by
      rw [zh, eval_xC', Function.update_of_ne (by norm_num : (0 : ℕ) ≠ 30),
        Function.update_of_ne (by norm_num : (0 : ℕ) ≠ 32)]
    rw [c5Base, UProd.eval_cancelXW w hinv, Wt22.eval_substVarB, e1, Wt22.eval_substVarB, e2,
      Wt22.eval_substVarB, e3, hv]
  have hz : eval v (unD (c5 p)) = 0 := by rw [← ebase, hb, eval_nil]
  have hvle : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    by_cases k31 : i = 31
    · rw [k31, v31]
      exact hw 0
    by_cases k30 : i = 30
    · rw [k30, v30, norm_one]
    by_cases k32 : i = 32
    · rw [k32, v32]
      exact hw 26
    rw [v_ne i k31 k30 k32]
    exact hw i
  have hd : ∀ i, ‖w i - v i‖ ≤ ε := by
    intro i
    by_cases k31 : i = 31
    · rw [k31, v31]
      exact d31
    by_cases k30 : i = 30
    · rw [k30, v30]
      exact d30
    by_cases k32 : i = 32
    · rw [k32, v32]
      exact d32
    rw [v_ne i k31 k30 k32, sub_self, norm_zero]
    exact hε
  have hl := Univ.norm_eval_sub_le hw hvle hε hd (unD (c5 p)) fun t ht =>
    of_decide_eq_true (List.all_eq_true.mp hint t ht)
  rw [hz, sub_zero] at hl
  rw [eval_homD w h34 h35 5 (c5 p) hd5, ← eval_unD, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hl (pow_nonneg (norm_nonneg _) _)

end C7

end NahmDR.Cusp24
