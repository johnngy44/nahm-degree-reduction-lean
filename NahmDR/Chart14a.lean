import NahmDR.Div14

/-!
# The chart at a centre: expansion of the divided forms in `(t, D)` (Section 14.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.4.
Fix a centre `H` and write `h = a + X`, `t = h - H`, `D = (a + X)(d + Y) - b²`. Then
`hY = W₀ + D` with `W₀ = b² - dh`, so for a polynomial `F(a, b, d, B, C, X, Y)` of degree at most
`j` in `Y`, `h^j F = G(h, W₀ + D)` with `G(h, W) = h^j F(h - a, W/h)` a polynomial. Expanding in
`D` and then (with `h = H + t`) in `t`,

  `h^j F = Σ_{l < L₀} t^l J_{l,0} + t^{L₀} r₀ + D (Σ_{l < L₁} t^l J_{l,1} + t^{L₁} r₁) + D² r₂`,

where the *jets* `J_{l,k}` are the values of polynomials in `a, b, d, B, C, H` (`jet j k l F`) and
`‖r₀‖, ‖r₁‖, ‖r₂‖ ≤ 1` when everything is integral (`chart_expand`).

The polynomials are computed: `chartG` (the homogenization `homY` and the Horner substitutions
`X ↦ h - a`, `W ↦ b² - dh + D`), `chartP` (`h ↦ H + t` in the coefficient of `D^k`) and `jet`.
`chartOK j F` is the compiled check that `F` has degree at most `j` in `Y`, only involves the
variables `0, …, 36`, and that `chartG j F` and the two `chartP j k F` have `7`-integral
coefficients. Variables: `30, …, 34` are `a, b, d, B, C`; `35` is `X` (in `F`) and `H` (in
`chartP` and the jets); `36` is `Y`, then `W`; `37` is `D`, `38` is `t`, `39` is `h`. One point
`wS` carries all of them.

* `eval_homY`: multiplying every term by `x_h^{j - e_Y}` is the homogenization.
* `split_tail`: a `7`-integral polynomial at an integral point, split by the exponent of one
  variable, with the terms beyond order `L` bounded.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.QPoly NahmDR.Calc NahmDR.Univ Finset

namespace NahmDR.Chart14

/-! ## Homogenization in `Y` -/

/-- The monomial `xᵢᵉ`. -/
def monV (i e : ℕ) : Mon := List.replicate i 0 ++ [e]

/-- Multiply every term by `x_{iH}^{j - e_{iY}}`. -/
def homY (iY iH j : ℕ) (p : QPoly) : QPoly :=
  p.map fun t => (mulMon t.1 (monV iH (j - t.1.getD iY 0)), t.2)

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem evalMon_monV (v : ℕ → R) (i e : ℕ) : evalMon v (monV i e) = v i ^ e := by
  unfold evalMon monV
  rw [evalMonAux_replicate_zero, evalMonAux, evalMonAux, mul_one, Nat.zero_add]

/-- **The homogenization.** If `x_{iY} = x_{iH} y`, the homogenized polynomial is `x_{iH}^j`
times `p` at `x_{iY} = y`. -/
theorem eval_homY (iY iH j : ℕ) (p : QPoly) (hp : ∀ t ∈ p, t.1.getD iY 0 ≤ j)
    (v : ℕ → R) (y : R) (hv : v iY = v iH * y) :
    eval v (homY iY iH j p) = v iH ^ j * eval (Function.update v iY y) p := by
  rw [homY, eval_eq_sum v, eval_eq_sum (Function.update v iY y), List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨m, c⟩ := t
  have hm : m.getD iY 0 ≤ j := hp (m, c) ht
  simp only [Function.comp_apply]
  rw [evalMon_mulMon, evalMon_monV, evalMon_update, evalMon_extract v m iY, hv, mul_pow]
  have he : v iH ^ j = v iH ^ m.getD iY 0 * v iH ^ (j - m.getD iY 0) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

end Alg

/-! ## Splitting by one exponent -/

theorem eval_groupAt_cons (v : ℕ → C7) (i k : ℕ) (m : Mon) (c : ℚ) (p : QPoly) :
    eval v (groupAt i k ((m, c) :: p)) =
      (if m.getD i 0 = k then algebraMap ℚ C7 c * evalMon v (m.set i 0) else 0) +
        eval v (groupAt i k p) := by
  rw [eval_groupAt, eval_groupAt]
  by_cases h : m.getD i 0 = k
  · have hp : (m.getD i 0 == k) = true := beq_iff_eq.mpr h
    rw [List.filter_cons, if_pos hp, List.map_cons, List.sum_cons, if_pos h]
    try rfl
  · have hp : ¬ (m.getD i 0 == k) = true := fun e => h (beq_iff_eq.mp e)
    rw [List.filter_cons, if_neg hp, if_neg h, zero_add]
    try rfl

/-- **Split by the exponent of `xᵢ`, with a tail.** For a `7`-integral polynomial at an integral
point, the terms of order at least `L` in `xᵢ` contribute `xᵢ^L r` with `‖r‖ ≤ 1`. -/
theorem split_tail (v : ℕ → C7) (hv : ∀ k, ‖v k‖ ≤ 1) (i L : ℕ) :
    ∀ p : QPoly, (∀ t ∈ p, ¬ 7 ∣ t.2.den) →
      ∃ r : C7, ‖r‖ ≤ 1 ∧
        eval v p = ∑ k ∈ range L, v i ^ k * eval v (groupAt i k p) + v i ^ L * r
  | [], _ => ⟨0, by simp, by simp [groupAt]⟩
  | (m, c) :: p, hp => by
    obtain ⟨r, hr, e⟩ := split_tail v hv i L p fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hc : ‖algebraMap ℚ C7 c‖ ≤ 1 := UTop.norm_coeff_le (hp (m, c) (by simp))
    have hE : ‖evalMon v (m.set i 0)‖ ≤ 1 := norm_evalMonAux_le_one hv _ _
    by_cases hL : m.getD i 0 < L
    · refine ⟨r, hr, ?_⟩
      rw [eval_cons, e, evalMon_extract v m i]
      simp only [eval_groupAt_cons, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hL)]
      ring
    · push_neg at hL
      refine ⟨r + algebraMap ℚ C7 c * v i ^ (m.getD i 0 - L) * evalMon v (m.set i 0), ?_, ?_⟩
      · refine (C7.isNonarchimedean _ _).trans (max_le hr ?_)
        rw [norm_mul, norm_mul, norm_pow]
        exact mul_le_one₀ (mul_le_one₀ hc (by positivity) (pow_le_one₀ (norm_nonneg _) (hv i)))
          (norm_nonneg _) hE
      · rw [eval_cons, e, evalMon_extract v m i]
        simp only [eval_groupAt_cons, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq,
          if_neg fun h => absurd (Finset.mem_range.mp h) (not_lt.mpr hL)]
        have hp' : v i ^ m.getD i 0 = v i ^ L * v i ^ (m.getD i 0 - L) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hp']
        ring

/-! ## The chart polynomials -/

/-- `X ↦ h - a`. -/
def sX : QPoly := sub (var 40 39) (var 40 30)

/-- `W ↦ b² - d h + D`. -/
def sW : QPoly := add (sub (mul (var 40 31) (var 40 31)) (mul (var 40 32) (var 40 39))) (var 40 37)

/-- `h ↦ H + t`. -/
def sH : QPoly := add (var 40 35) (var 40 38)

/-- `G = h^j F(h - a, W/h)` at `W = b² - dh + D`: a polynomial in `a, b, d, B, C, h, D`. -/
def chartG (j : ℕ) (F : QPoly) : QPoly := substVar 36 sW (substVar 35 sX (homY 36 39 j F))

/-- The coefficient of `D^k`, at `h = H + t`. -/
def chartP (j k : ℕ) (F : QPoly) : QPoly := substVar 39 sH (groupAt 37 k (chartG j F))

/-- **The jet** `J_{l,k}`: the coefficient of `t^l D^k`, a polynomial in `a, b, d, B, C, H`. -/
def jet (j k l : ℕ) (F : QPoly) : QPoly := groupAt 38 l (chartP j k F)

/-- The coefficients are `7`-integral. -/
def intB (p : QPoly) : Bool := p.all fun t => decide (¬ 7 ∣ t.2.den)

/-- **The compiled check of a chart.** -/
def chartOK (j : ℕ) (F : QPoly) : Bool :=
  (F.all fun t => decide (t.1.length ≤ 37) && decide (t.1.getD 36 0 ≤ j)) &&
    intB (chartG j F) && intB (chartP j 0 F) && intB (chartP j 1 F)

theorem intB_spec {p : QPoly} (h : intB p = true) : ∀ t ∈ p, ¬ 7 ∣ t.2.den := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

/-! ## The point -/

/-- `a, b, d, B, C` at `30, …, 34`, `H` at `35`, `D` at `37`, `t` at `38`, `h` at `39`. -/
def wS (a b d B C H D t h : C7) (i : ℕ) : C7 :=
  if i = 30 then a else if i = 31 then b else if i = 32 then d else if i = 33 then B else
    if i = 34 then C else if i = 35 then H else if i = 37 then D else if i = 38 then t else
      if i = 39 then h else 0

theorem wS_le {a b d B C H D t h : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hH : ‖H‖ ≤ 1) (hD : ‖D‖ ≤ 1) (ht : ‖t‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (i : ℕ) : ‖wS a b d B C H D t h i‖ ≤ 1 := by
  unfold wS
  split_ifs <;> first | assumption | simp

/-! ## The expansion -/

/-- `G` at the point is `h^j F`. -/
theorem eval_chartG {j : ℕ} {F : QPoly} (hF : ∀ t ∈ F, t.1.length ≤ 37 ∧ t.1.getD 36 0 ≤ j)
    (a b d B C X Y H : C7) :
    eval (wS a b d B C H (hessDet a b d X Y) (a + X - H) (a + X)) (chartG j F) =
      (a + X) ^ j * eval (Div14.pt a b d B C X Y) F := by
  set w := wS a b d B C H (hessDet a b d X Y) (a + X - H) (a + X) with hw
  have e30 : w 30 = a := by simp [hw, wS]
  have e31 : w 31 = b := by simp [hw, wS]
  have e32 : w 32 = d := by simp [hw, wS]
  have e37 : w 37 = hessDet a b d X Y := by simp [hw, wS]
  have e39 : w 39 = a + X := by simp [hw, wS]
  have hs : eval w sW = (a + X) * Y := by
    simp only [sW, eval_add, eval_sub, eval_mul, eval_var, e31, e32, e37, e39]
    unfold hessDet
    ring
  have hx : eval (Function.update w 36 ((a + X) * Y)) sX = X := by
    simp only [sX, eval_sub, eval_var]
    rw [Function.update_of_ne (by norm_num : (39 : ℕ) ≠ 36),
      Function.update_of_ne (by norm_num : (30 : ℕ) ≠ 36), e30, e39]
    ring
  rw [chartG, eval_substVar, hs, eval_substVar, hx]
  have h39 : Function.update (Function.update w 36 ((a + X) * Y)) 35 X 39 = a + X := by
    rw [Function.update_of_ne (by norm_num : (39 : ℕ) ≠ 35),
      Function.update_of_ne (by norm_num : (39 : ℕ) ≠ 36), e39]
  have h36 : Function.update (Function.update w 36 ((a + X) * Y)) 35 X 36 =
      Function.update (Function.update w 36 ((a + X) * Y)) 35 X 39 * Y := by
    rw [h39, Function.update_of_ne (by norm_num : (36 : ℕ) ≠ 35), Function.update_self]
  rw [eval_homY 36 39 j F (fun t ht => (hF t ht).2) _ Y h36, h39]
  congr 1
  apply eval_congr
  intro t ht k hk
  have hk37 : k < 37 := by
    by_contra hc
    exact hk (List.getD_eq_default _ _ (by have := (hF t ht).1; omega))
  interval_cases k <;> simp [Function.update_apply, hw, wS, Div14.pt]

/-- **The chart expansion.** -/
theorem chart_expand {j L0 L1 : ℕ} {F : QPoly} (hF : chartOK j F = true)
    {a b d B C X Y H : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hC : ‖C‖ ≤ 1) (hH : ‖H‖ ≤ 1) (hh : ‖a + X‖ ≤ 1) (hDn : ‖hessDet a b d X Y‖ ≤ 1) :
    ∃ r0 r1 r2 : C7, ‖r0‖ ≤ 1 ∧ ‖r1‖ ≤ 1 ∧ ‖r2‖ ≤ 1 ∧
      (a + X) ^ j * eval (Div14.pt a b d B C X Y) F =
        (∑ l ∈ range L0, (a + X - H) ^ l *
            eval (wS a b d B C H (hessDet a b d X Y) (a + X - H) (a + X)) (jet j 0 l F) +
          (a + X - H) ^ L0 * r0) +
        hessDet a b d X Y * (∑ l ∈ range L1, (a + X - H) ^ l *
            eval (wS a b d B C H (hessDet a b d X Y) (a + X - H) (a + X)) (jet j 1 l F) +
          (a + X - H) ^ L1 * r1) +
        hessDet a b d X Y ^ 2 * r2 := by
  have hF' := hF
  unfold chartOK at hF'
  simp only [Bool.and_eq_true] at hF'
  obtain ⟨⟨⟨h1, hG⟩, hP0⟩, hP1⟩ := hF'
  have hF1 : ∀ t ∈ F, t.1.length ≤ 37 ∧ t.1.getD 36 0 ≤ j := by
    intro t ht
    have h := List.all_eq_true.mp h1 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have ht : ‖a + X - H‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (C7.isNonarchimedean _ _).trans (max_le hh (by rw [norm_neg]; exact hH))
  rw [← eval_chartG hF1 a b d B C X Y H]
  set w := wS a b d B C H (hessDet a b d X Y) (a + X - H) (a + X) with hw
  have hwl : ∀ k, ‖w k‖ ≤ 1 := wS_le ha hb hd hB hC hH hDn ht hh
  have e35 : w 35 = H := by simp [hw, wS]
  have e37 : w 37 = hessDet a b d X Y := by simp [hw, wS]
  have e38 : w 38 = a + X - H := by simp [hw, wS]
  have e39 : w 39 = a + X := by simp [hw, wS]
  obtain ⟨r2, hr2, e2⟩ := split_tail w hwl 37 2 (chartG j F) (intB_spec hG)
  have hsH : eval w sH = w 39 := by
    simp only [sH, eval_add, eval_var]
    rw [e35, e38, e39]
    ring
  have eP : ∀ k, eval w (chartP j k F) = eval w (groupAt 37 k (chartG j F)) := by
    intro k
    rw [chartP, eval_substVar, hsH, Function.update_eq_self]
  obtain ⟨r0, hr0, e0⟩ := split_tail w hwl 38 L0 (chartP j 0 F) (intB_spec hP0)
  obtain ⟨r1, hr1, e1⟩ := split_tail w hwl 38 L1 (chartP j 1 F) (intB_spec hP1)
  refine ⟨r0, r1, r2, hr0, hr1, hr2, ?_⟩
  rw [e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul, zero_add]
  rw [← eP 0, ← eP 1, e0, e1]
  simp only [e37, e38, jet]

end NahmDR.Chart14
