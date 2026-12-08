import NahmDR.Mix23
import NahmDR.Mix23S1
import NahmDR.Mix23P1
import NahmDR.Mix23P2
import NahmDR.Norm22Fam

/-!
# The mixed chart at a place: the three computed families

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
The statements of `Mix23.lean` for the families `S₁`, `P₁`, `P₂` of `Mix23Defs.lean`, in the
variables of the place: `θ = 1/B`, `v = θ C`, `ρ = θ² r` with `λ₁ = r`, and the chart
coordinates

| family | `Ω` | `u` | `e₁` | `e₂` | `e₃` |
|---|---|---|---|---|---|
| `S₁` | `Y + 1 + X` | `b - a` | `d - (1 + a + 2u)` | `v - 1 + θ/2` | `ρ - θ²/12` |
| `P₁` | `Y - 1/X` | `v - θ` | `b - (1 + a u)` | `d - a u²` | `2aρ - 1 - aθ²/12` |
| `P₂` | `Y - 1/X` | `v + 1` | `b - (1 - a + a u)` | `d - a (u - 1)²` | `2aρ - 1 - aθ²/12` |

* `rep_S1`, `rep_P1`, `rep_P2`: the point of the chart represents the place.
* `S1_dir`, `S1_phase`, `S1_point` (and for `P₁`, `P₂`): as `Norm22Fam.sum_dir`, `sum_phase`,
  `sum_point`, with the normal coordinates `e₁, e₂, e₃, θu` of the mixed chart.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Norm22

namespace NahmDR.Mix23

/-! ## The polynomials of the families -/

theorem mixS1_X : mixS1.X = yT := by
  unfold mixS1
  with_reducible rfl

theorem mixS1_Yc : mixS1.Yc = sub (neg (cC 1)) yT := by
  unfold mixS1
  with_reducible rfl

theorem mixS1_b : mixS1.b = add yA zU := by
  unfold mixS1
  with_reducible rfl

theorem mixS1_d : mixS1.d = add (add (add (cC 1) yA) (smul 2 zU)) y1 := by
  unfold mixS1
  with_reducible rfl

theorem mixS1_v : mixS1.v = add (sub (cC 1) (smul (1 / 2) zTh)) y2 := by
  unfold mixS1
  with_reducible rfl

theorem mixS1_c1 : mixS1.c1 = cC 1 := by
  unfold mixS1
  with_reducible rfl

theorem mixS1_rho : mixS1.rho = add (smul (1 / 12) (mul zTh zTh)) zE3 := by
  unfold mixS1
  with_reducible rfl

theorem mixP1_X : mixP1.X = yT := by
  unfold mixP1
  with_reducible rfl

theorem mixP1_Yc : mixP1.Yc = yW := by
  unfold mixP1
  with_reducible rfl

theorem mixP1_b : mixP1.b = add (add (cC 1) (mul yA zU)) y1 := by
  unfold mixP1
  with_reducible rfl

theorem mixP1_d : mixP1.d = add (mul yA (mul zU zU)) y2 := by
  unfold mixP1
  with_reducible rfl

theorem mixP1_v : mixP1.v = add zTh zU := by
  unfold mixP1
  with_reducible rfl

theorem mixP1_c1 : mixP1.c1 = smul 2 yA := by
  unfold mixP1
  with_reducible rfl

theorem mixP1_rho : mixP1.rho = add (add (cC 1) (smul (1 / 12) (mul yA (mul zTh zTh)))) zE3 := by
  unfold mixP1
  with_reducible rfl

theorem mixP2_X : mixP2.X = yT := by
  unfold mixP2
  with_reducible rfl

theorem mixP2_Yc : mixP2.Yc = yW := by
  unfold mixP2
  with_reducible rfl

theorem mixP2_b : mixP2.b = add (add (sub (cC 1) yA) (mul yA zU)) y1 := by
  unfold mixP2
  with_reducible rfl

theorem mixP2_d : mixP2.d = add (mul yA (mul (sub zU (cC 1)) (sub zU (cC 1)))) y2 := by
  unfold mixP2
  with_reducible rfl

theorem mixP2_v : mixP2.v = sub zU (cC 1) := by
  unfold mixP2
  with_reducible rfl

theorem mixP2_c1 : mixP2.c1 = smul 2 yA := by
  unfold mixP2
  with_reducible rfl

theorem mixP2_rho : mixP2.rho = add (add (cC 1) (smul (1 / 12) (mul yA (mul zTh zTh)))) zE3 := by
  unfold mixP2
  with_reducible rfl

section Coords

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 : C7)

theorem ev_zU : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) zU = f := by
  rw [zU, xC, eval_var, wN31]

theorem ev_zTh : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) zTh = n3 := by
  rw [zTh, xC, eval_var, wN35]

theorem ev_zE3 : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) zE3 = th := by
  rw [zE3, xC, eval_var, wN29]

end Coords

theorem am12 : algebraMap ℚ C7 12 = 12 := map_ofNat (algebraMap ℚ C7) 12

theorem am_half : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by
  rw [map_div₀, map_one, am2]

theorem am_twelfth : algebraMap ℚ C7 (1 / 12) = 1 / 12 := by
  rw [map_div₀, map_one, am12]

/-! ## The point of the chart represents the place -/

theorem rep_S1 (X Y W sc z1 z2 z3 z4 a b d v ρ θ : C7) :
    ChartRep mixS1 (wN X W sc z1 z2 z3 z4 (ρ - θ ^ 2 / 12) a (b - a) (Y + 1 + X)
      (d - (1 + a + 2 * (b - a))) (v - 1 + θ / 2) θ) a b d v ρ X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mixS1_X, ev_yT]
  · rw [famY, mixS1_Yc, eval_add, eval_sub, eval_neg, eval_cC, ev_yT, ev_yO, Nat.cast_one]
    ring
  · rw [mixS1_b, eval_add, ev_yA, ev_zU]
    ring
  · rw [mixS1_d, eval_add, eval_add, eval_add, eval_cC, ev_yA, eval_smul, am2, ev_zU, ev_y1,
      Nat.cast_one]
    ring
  · rw [mixS1_v, eval_add, eval_sub, eval_cC, eval_smul, am_half, ev_zTh, ev_y2, Nat.cast_one]
    ring
  · rw [wN30]
  · rw [mixS1_rho, mixS1_c1, eval_add, eval_smul, am_twelfth, eval_mul, ev_zTh, ev_zE3, eval_cC,
      Nat.cast_one]
    ring

theorem rep_P1 (X Y W sc z1 z2 z3 z4 a b d v ρ θ : C7) :
    ChartRep mixP1 (wN X W sc z1 z2 z3 z4 (2 * a * ρ - 1 - a * θ ^ 2 / 12) a (v - θ) (Y - W)
      (b - (1 + a * (v - θ))) (d - a * ((v - θ) * (v - θ))) θ) a b d v ρ X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mixP1_X, ev_yT]
  · rw [famY, mixP1_Yc, eval_add, ev_yW, ev_yO]
    ring
  · rw [mixP1_b, eval_add, eval_add, eval_cC, eval_mul, ev_yA, ev_zU, ev_y1, Nat.cast_one]
    ring
  · rw [mixP1_d, eval_add, eval_mul, eval_mul, ev_yA, ev_zU, ev_y2]
    ring
  · rw [mixP1_v, eval_add, ev_zTh, ev_zU]
    ring
  · rw [wN30]
  · rw [mixP1_rho, mixP1_c1, eval_add, eval_add, eval_cC, eval_smul, am_twelfth, eval_mul,
      eval_mul, ev_yA, ev_zTh, ev_zE3, eval_smul, am2, ev_yA, Nat.cast_one]
    ring

theorem rep_P2 (X Y W sc z1 z2 z3 z4 a b d v ρ θ : C7) :
    ChartRep mixP2 (wN X W sc z1 z2 z3 z4 (2 * a * ρ - 1 - a * θ ^ 2 / 12) a (v + 1) (Y - W)
      (b - (1 - a + a * (v + 1))) (d - a * ((v + 1 - 1) * (v + 1 - 1))) θ) a b d v ρ X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mixP2_X, ev_yT]
  · rw [famY, mixP2_Yc, eval_add, ev_yW, ev_yO]
    ring
  · rw [mixP2_b, eval_add, eval_add, eval_sub, eval_cC, eval_mul, ev_yA, ev_zU, ev_y1,
      Nat.cast_one]
    ring
  · rw [mixP2_d, eval_add, eval_mul, eval_mul, eval_sub, eval_cC, ev_yA, ev_zU, ev_y2,
      Nat.cast_one]
    ring
  · rw [mixP2_v, eval_sub, eval_cC, ev_zU, Nat.cast_one]
    ring
  · rw [wN30]
  · rw [mixP2_rho, mixP2_c1, eval_add, eval_add, eval_cC, eval_smul, am_twelfth, eval_mul,
      eval_mul, ev_yA, ev_zTh, ev_zE3, eval_smul, am2, ev_yA, Nat.cast_one]
    ring

/-! ## The coefficient conditions -/

/-- `‖θ‖ ≤ 1/7` from `‖θ‖ β = 1`, `β ≥ 7`. -/
theorem mix_theta7 {θ : C7} {β : ℝ} (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) : ‖θ‖ ≤ 1 / 7 := by
  have h7 : ‖θ‖ * 7 ≤ ‖θ‖ * β := mul_le_mul_of_nonneg_left hβ (norm_nonneg θ)
  rw [hθ] at h7
  linarith

/-- The coefficient conditions `λ₁ = r`, `λ₂ = … = λ₅ = 0` as equations of the universal `Ψⱼ`. -/
theorem psi_hypsM {a b d B C X Y r θ : C7} (hD : hessDet a b d X Y ≠ 0)
    (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) (h4 : lam a b d B C X Y 4 = 0)
    (h5 : lam a b d B C X Y 5 = 0) :
    (∀ j ∈ [2, 3, 4, 5], eval (uval5 a b d B C X Y) (get Psi5s j) = 0) ∧
      θ ^ 2 * eval (uval5 a b d B C X Y) (get Psi5s 1) = θ ^ 2 * r * hessDet a b d X Y ^ 3 := by
  obtain ⟨hdeg, -, -, -⟩ := univ5_split
  have ev : ∀ j, 1 ≤ j → j ≤ 5 →
      eval (uval5 a b d B C X Y) (get Psi5s j) = Psi a b d B C X Y j :=
    fun j hj1 hj5 => eval_Psi5 _ (uval5_UVal a b d B C X Y) hD hdeg hj1 hj5
  refine ⟨?_, ?_⟩
  · intro j hj
    have hj2 : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      simp at hj
      exact hj
    rcases hj2 with rfl | rfl | rfl | rfl
    · rw [ev 2 (by norm_num) (by norm_num), Psi, h2, mul_zero]
    · rw [ev 3 (by norm_num) (by norm_num), Psi, h3, mul_zero]
    · rw [ev 4 (by norm_num) (by norm_num), Psi, h4, mul_zero]
    · rw [ev 5 (by norm_num) (by norm_num), Psi, h5, mul_zero]
  · rw [ev 1 le_rfl (by norm_num), Psi, h1]
    ring

/-! ## The three families at a place -/

/-- **A direction of the family `S₁` (`T = X`, `u = b - a`)**: `Mix23.normalM_dir` in the variables of the
place. -/
theorem S1_dir
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsS1)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖b - a‖ ≤ 1 / 7)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y + 1 + X) (r1 : sc * z1 = d - (1 + a + 2 * (b - a)))
    (r2 : sc * z2 = θ * C - 1 + θ / 2) (r3 : sc * z3 = θ ^ 2 * r - θ ^ 2 / 12)
    (r4 : sc * z4 = θ * (b - a)) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (mixG mixS1) a0 0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 0 (famDc mixS1))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hE, hE1⟩ := psi_hypsM (θ := θ) hD0 h1 h2 h3 h4 h5
  have hθ7 := mix_theta7 hβ hθ
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact absurd hX zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact normalM_dir mixAll_s1 hfib
    (rep_S1 X Y X⁻¹ sc z1 z2 z3 z4 a b d (θ * C) (θ ^ 2 * r) θ) hTW hX hU ia hθB rfl hθ7 hu7
    hsc0 hsc hom rO r1 r2 r3 r4 ca k1 k2 k3 k4 hD hE hE1 hdir

/-- **The phase for the family `S₁` (`T = X`, `u = b - a`)**: the transverse coordinate cannot be larger than
`e₁, e₂, e₃, θu`. -/
theorem S1_phase
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsS1)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖b - a‖ ≤ 1 / 7)
    (hO0 : Y + 1 + X ≠ 0) (hO : ‖Y + 1 + X‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y + 1 + X) * z1 = d - (1 + a + 2 * (b - a)))
    (r2 : (Y + 1 + X) * z2 = θ * C - 1 + θ / 2)
    (r3 : (Y + 1 + X) * z3 = θ ^ 2 * r - θ ^ 2 / 12)
    (r4 : (Y + 1 + X) * z4 = θ * (b - a)) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hE, hE1⟩ := psi_hypsM (θ := θ) hD0 h1 h2 h3 h4 h5
  have hθ7 := mix_theta7 hβ hθ
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact absurd hX zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact phaseM mixAll_s1 hfib
    (rep_S1 X Y X⁻¹ (Y + 1 + X) z1 z2 z3 z4 a b d (θ * C) (θ ^ 2 * r) θ) hTW hX hU ia hθB rfl hθ7 hu7
    hO0 hO rfl r1 r2 r3 r4 ca k1 k2 k3 k4 hD hE hE1

/-- **The mixed census for the family `S₁` (`T = X`, `u = b - a`).** Let `s` be a scale with
`‖e₁‖, ‖e₂‖, ‖e₃‖, ‖θu‖ ≤ ‖s‖ < 1`, let the residues `(c₁, …, c₄)` of the quotients by `s` be a
normalized direction, and let `Ω` be small. Then the checked derivation of this direction ends
with `T - t₀`, and `T ≡ t₀`. -/
theorem S1_point
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsS1)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖b - a‖ ≤ 1 / 7)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y + 1 + X‖ < 1)
    (b1 : ‖d - (1 + a + 2 * (b - a))‖ ≤ ‖s‖) (b2 : ‖θ * C - 1 + θ / 2‖ ≤ ‖s‖)
    (b3 : ‖θ ^ 2 * r - θ ^ 2 / 12‖ ≤ ‖s‖) (b4 : ‖θ * (b - a)‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(d - (1 + a + 2 * (b - a))) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(θ * C - 1 + θ / 2) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(θ ^ 2 * r - θ ^ 2 / 12) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ * (b - a) / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (mixG mixS1) a0 0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 0 (famDc mixS1))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y + 1 + X‖ ≤ ‖s‖
  · have hom : ‖(Y + 1 + X) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact S1_dir hfib ia hX hX1 hD hβ hθ hθB h1 h2 h3 h4 h5 ca hu7 hs0 hs hom
      (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0) k1 k2 k3 k4 hdir
  · exfalso
    have hlt : ‖s‖ < ‖Y + 1 + X‖ := not_le.mp hle
    have hO0 : Y + 1 + X ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have q : ∀ x : C7, ‖x‖ ≤ ‖s‖ → ‖x / (Y + 1 + X)‖ < 1 := by
      intro x hx
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hO0)]
      exact lt_of_le_of_lt hx hlt
    exact S1_phase hfib ia hX hX1 hD hβ hθ hθB h1 h2 h3 h4 h5 ca hu7 hO0 hΩ
      (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0) (q _ b1) (q _ b2) (q _ b3) (q _ b4)

/-- **A direction of the family `P₁` (`T = X`, `u = v - θ`)**: `Mix23.normalM_dir` in the variables of the
place. -/
theorem P1_dir
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖θ * C - θ‖ ≤ 1 / 7)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y - X⁻¹) (r1 : sc * z1 = b - (1 + a * (θ * C - θ)))
    (r2 : sc * z2 = d - a * ((θ * C - θ) * (θ * C - θ))) (r3 : sc * z3 = 2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12)
    (r4 : sc * z4 = θ * (θ * C - θ)) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (mixG mixP1) a0 0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 0 (famDc mixP1))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hE, hE1⟩ := psi_hypsM (θ := θ) hD0 h1 h2 h3 h4 h5
  have hθ7 := mix_theta7 hβ hθ
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact absurd hX zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact normalM_dir mixAll_p1 hfib
    (rep_P1 X Y X⁻¹ sc z1 z2 z3 z4 a b d (θ * C) (θ ^ 2 * r) θ) hTW hX hU ia hθB rfl hθ7 hu7
    hsc0 hsc hom rO r1 r2 r3 r4 ca k1 k2 k3 k4 hD hE hE1 hdir

/-- **The phase for the family `P₁` (`T = X`, `u = v - θ`)**: the transverse coordinate cannot be larger than
`e₁, e₂, e₃, θu`. -/
theorem P1_phase
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖θ * C - θ‖ ≤ 1 / 7)
    (hO0 : Y - X⁻¹ ≠ 0) (hO : ‖Y - X⁻¹‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y - X⁻¹) * z1 = b - (1 + a * (θ * C - θ)))
    (r2 : (Y - X⁻¹) * z2 = d - a * ((θ * C - θ) * (θ * C - θ)))
    (r3 : (Y - X⁻¹) * z3 = 2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12)
    (r4 : (Y - X⁻¹) * z4 = θ * (θ * C - θ)) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hE, hE1⟩ := psi_hypsM (θ := θ) hD0 h1 h2 h3 h4 h5
  have hθ7 := mix_theta7 hβ hθ
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact absurd hX zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact phaseM mixAll_p1 hfib
    (rep_P1 X Y X⁻¹ (Y - X⁻¹) z1 z2 z3 z4 a b d (θ * C) (θ ^ 2 * r) θ) hTW hX hU ia hθB rfl hθ7 hu7
    hO0 hO rfl r1 r2 r3 r4 ca k1 k2 k3 k4 hD hE hE1

/-- **The mixed census for the family `P₁` (`T = X`, `u = v - θ`).** Let `s` be a scale with
`‖e₁‖, ‖e₂‖, ‖e₃‖, ‖θu‖ ≤ ‖s‖ < 1`, let the residues `(c₁, …, c₄)` of the quotients by `s` be a
normalized direction, and let `Ω` be small. Then the checked derivation of this direction ends
with `T - t₀`, and `T ≡ t₀`. -/
theorem P1_point
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖θ * C - θ‖ ≤ 1 / 7)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y - X⁻¹‖ < 1)
    (b1 : ‖b - (1 + a * (θ * C - θ))‖ ≤ ‖s‖) (b2 : ‖d - a * ((θ * C - θ) * (θ * C - θ))‖ ≤ ‖s‖)
    (b3 : ‖2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12‖ ≤ ‖s‖) (b4 : ‖θ * (θ * C - θ)‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b - (1 + a * (θ * C - θ))) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(d - a * ((θ * C - θ) * (θ * C - θ))) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ * (θ * C - θ) / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (mixG mixP1) a0 0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 0 (famDc mixP1))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y - X⁻¹‖ ≤ ‖s‖
  · have hom : ‖(Y - X⁻¹) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact P1_dir hfib ia hX hX1 hD hβ hθ hθB h1 h2 h3 h4 h5 ca hu7 hs0 hs hom
      (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0) k1 k2 k3 k4 hdir
  · exfalso
    have hlt : ‖s‖ < ‖Y - X⁻¹‖ := not_le.mp hle
    have hO0 : Y - X⁻¹ ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have q : ∀ x : C7, ‖x‖ ≤ ‖s‖ → ‖x / (Y - X⁻¹)‖ < 1 := by
      intro x hx
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hO0)]
      exact lt_of_le_of_lt hx hlt
    exact P1_phase hfib ia hX hX1 hD hβ hθ hθB h1 h2 h3 h4 h5 ca hu7 hO0 hΩ
      (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0) (q _ b1) (q _ b2) (q _ b3) (q _ b4)

/-- **A direction of the family `P₂` (`T = X`, `u = v + 1`)**: `Mix23.normalM_dir` in the variables of the
place. -/
theorem P2_dir
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖θ * C + 1‖ ≤ 1 / 7)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y - X⁻¹) (r1 : sc * z1 = b - (1 - a + a * (θ * C + 1)))
    (r2 : sc * z2 = d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1))) (r3 : sc * z3 = 2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12)
    (r4 : sc * z4 = θ * (θ * C + 1)) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (mixG mixP2) a0 0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 0 (famDc mixP2))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hE, hE1⟩ := psi_hypsM (θ := θ) hD0 h1 h2 h3 h4 h5
  have hθ7 := mix_theta7 hβ hθ
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact absurd hX zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact normalM_dir mixAll_p2 hfib
    (rep_P2 X Y X⁻¹ sc z1 z2 z3 z4 a b d (θ * C) (θ ^ 2 * r) θ) hTW hX hU ia hθB rfl hθ7 hu7
    hsc0 hsc hom rO r1 r2 r3 r4 ca k1 k2 k3 k4 hD hE hE1 hdir

/-- **The phase for the family `P₂` (`T = X`, `u = v + 1`)**: the transverse coordinate cannot be larger than
`e₁, e₂, e₃, θu`. -/
theorem P2_phase
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖θ * C + 1‖ ≤ 1 / 7)
    (hO0 : Y - X⁻¹ ≠ 0) (hO : ‖Y - X⁻¹‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y - X⁻¹) * z1 = b - (1 - a + a * (θ * C + 1)))
    (r2 : (Y - X⁻¹) * z2 = d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1)))
    (r3 : (Y - X⁻¹) * z3 = 2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12)
    (r4 : (Y - X⁻¹) * z4 = θ * (θ * C + 1)) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hE, hE1⟩ := psi_hypsM (θ := θ) hD0 h1 h2 h3 h4 h5
  have hθ7 := mix_theta7 hβ hθ
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact absurd hX zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact phaseM mixAll_p2 hfib
    (rep_P2 X Y X⁻¹ (Y - X⁻¹) z1 z2 z3 z4 a b d (θ * C) (θ ^ 2 * r) θ) hTW hX hU ia hθB rfl hθ7 hu7
    hO0 hO rfl r1 r2 r3 r4 ca k1 k2 k3 k4 hD hE hE1

/-- **The mixed census for the family `P₂` (`T = X`, `u = v + 1`).** Let `s` be a scale with
`‖e₁‖, ‖e₂‖, ‖e₃‖, ‖θu‖ ≤ ‖s‖ < 1`, let the residues `(c₁, …, c₄)` of the quotients by `s` be a
normalized direction, and let `Ω` be small. Then the checked derivation of this direction ends
with `T - t₀`, and `T ≡ t₀`. -/
theorem P2_point
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (ia : ‖a‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (hu7 : ‖θ * C + 1‖ ≤ 1 / 7)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y - X⁻¹‖ < 1)
    (b1 : ‖b - (1 - a + a * (θ * C + 1))‖ ≤ ‖s‖) (b2 : ‖d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1))‖ ≤ ‖s‖)
    (b3 : ‖2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12‖ ≤ ‖s‖) (b4 : ‖θ * (θ * C + 1)‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b - (1 - a + a * (θ * C + 1))) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1))) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ * (θ * C + 1) / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (mixG mixP2) a0 0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 0 (famDc mixP2))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y - X⁻¹‖ ≤ ‖s‖
  · have hom : ‖(Y - X⁻¹) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact P2_dir hfib ia hX hX1 hD hβ hθ hθB h1 h2 h3 h4 h5 ca hu7 hs0 hs hom
      (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0) k1 k2 k3 k4 hdir
  · exfalso
    have hlt : ‖s‖ < ‖Y - X⁻¹‖ := not_le.mp hle
    have hO0 : Y - X⁻¹ ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have q : ∀ x : C7, ‖x‖ ≤ ‖s‖ → ‖x / (Y - X⁻¹)‖ < 1 := by
      intro x hx
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hO0)]
      exact lt_of_le_of_lt hx hlt
    exact P2_phase hfib ia hX hX1 hD hβ hθ hθB h1 h2 h3 h4 h5 ca hu7 hO0 hΩ
      (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0) (q _ b1) (q _ b2) (q _ b3) (q _ b4)

end NahmDR.Mix23
