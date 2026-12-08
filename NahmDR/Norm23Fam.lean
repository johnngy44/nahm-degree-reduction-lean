import NahmDR.Norm23Data
import NahmDR.Norm22Fam

/-!
# The normal census of Lemma 23.8 at a place: the non-flat curve fibres

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
The statements of `Norm22Fam.lean` (`sum_point`, `prod_point`, `dual_point` and their parts) for
any list of fibres whose normal census is checked; `Norm23Data.lean` checks the census of the 31
non-flat curve fibres of Lemma 23.8. The proofs are those of `Norm22Fam.lean`, with the checked
census as a hypothesis.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Norm22

namespace NahmDR.Norm23

/-! ## The three families at a place -/

/-- **A direction of the sum family** (`T = X`, `f = b`): `Norm22.normal_dir` in the variables of
    the place. -/
theorem sum_dir_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam false famSum fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖b - (f0 : C7)‖ < 1)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y + 1 + X) (r1 : sc * z1 = d - (1 + 2 * b - a))
    (r2 : sc * z2 = θ * C - 1) (r3 : sc * z3 = θ ^ 2 * r)
    (r4 : sc * z4 = θ) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famSum) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famSum))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact normal_dir famChk_sum (census_fib hcen hfib)
    (rep_sum X Y X⁻¹ sc z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia (ib) hsc0 hsc
    hom rO r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj hdir

/-- **Phase A for the sum family**: the transverse coordinate cannot be larger than all normal
coordinates. -/
theorem sum_phase_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam false famSum fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖b - (f0 : C7)‖ < 1)
    (hO0 : Y + 1 + X ≠ 0) (hO : ‖Y + 1 + X‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y + 1 + X) * z1 = d - (1 + 2 * b - a))
    (r2 : (Y + 1 + X) * z2 = θ * C - 1)
    (r3 : (Y + 1 + X) * z3 = θ ^ 2 * r)
    (r4 : (Y + 1 + X) * z4 = θ) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact phaseA famChk_sum (census_fib hcen hfib)
    (rep_sum X Y X⁻¹ (Y + 1 + X) z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia (ib) hO0 hO
    rfl r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj

/-- **The normal census for the sum family.** Let `s` be a scale with `‖nᵢ‖ ≤ ‖s‖ < 1`, let the
residues `(c₁, …, c₄)` of `nᵢ / s` be a normalized direction, and let `Ω` be small. Then the
checked derivation of this direction ends with `T - t₀`, and `T ≡ t₀`. -/
theorem sum_point_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam false famSum fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖b - (f0 : C7)‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y + 1 + X‖ < 1)
    (b1 : ‖d - (1 + 2 * b - a)‖ ≤ ‖s‖) (b2 : ‖θ * C - 1‖ ≤ ‖s‖)
    (b3 : ‖θ ^ 2 * r‖ ≤ ‖s‖) (b4 : ‖θ‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(d - (1 + 2 * b - a)) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(θ * C - 1) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(θ ^ 2 * r) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famSum) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famSum))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y + 1 + X‖ ≤ ‖s‖
  · have hom : ‖(Y + 1 + X) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact sum_dir_of hcen hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hs0 hs hom
        (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0)
      (sc_div hs0) k1 k2 k3 k4 hdir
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
    exact sum_phase_of hcen hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hO0 hΩ
        (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0)
      (q _ b1) (q _ b2) (q _ b3) (q _ b4)

/-- **A direction of the product family** (`T = X`, `f = v`): `Norm22.normal_dir` in the
    variables of the place. -/
theorem prod_dir_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam false famProd fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y - X⁻¹) (r1 : sc * z1 = b - (1 + a * (θ * C)))
    (r2 : sc * z2 = d - a * (θ * C * (θ * C))) (r3 : sc * z3 = 2 * a * (θ ^ 2 * r) - 1)
    (r4 : sc * z4 = θ) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famProd) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famProd))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact normal_dir famChk_prod (census_fib hcen hfib)
    (rep_prod X Y X⁻¹ sc z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia (int_of_cong cf)
        hsc0 hsc
    hom rO r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj hdir

/-- **Phase A for the product family**: the transverse coordinate cannot be larger than all normal
coordinates. -/
theorem prod_phase_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam false famProd fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    (hO0 : Y - X⁻¹ ≠ 0) (hO : ‖Y - X⁻¹‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y - X⁻¹) * z1 = b - (1 + a * (θ * C)))
    (r2 : (Y - X⁻¹) * z2 = d - a * (θ * C * (θ * C)))
    (r3 : (Y - X⁻¹) * z3 = 2 * a * (θ ^ 2 * r) - 1)
    (r4 : (Y - X⁻¹) * z4 = θ) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact phaseA famChk_prod (census_fib hcen hfib)
    (rep_prod X Y X⁻¹ (Y - X⁻¹) z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia
        (int_of_cong cf) hO0 hO
    rfl r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj

/-- **The normal census for the product family.** Let `s` be a scale with `‖nᵢ‖ ≤ ‖s‖ < 1`, let the
residues `(c₁, …, c₄)` of `nᵢ / s` be a normalized direction, and let `Ω` be small. Then the
checked derivation of this direction ends with `T - t₀`, and `T ≡ t₀`. -/
theorem prod_point_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam false famProd fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y - X⁻¹‖ < 1)
    (b1 : ‖b - (1 + a * (θ * C))‖ ≤ ‖s‖) (b2 : ‖d - a * (θ * C * (θ * C))‖ ≤ ‖s‖)
    (b3 : ‖2 * a * (θ ^ 2 * r) - 1‖ ≤ ‖s‖) (b4 : ‖θ‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b - (1 + a * (θ * C))) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(d - a * (θ * C * (θ * C))) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(2 * a * (θ ^ 2 * r) - 1) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famProd) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famProd))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y - X⁻¹‖ ≤ ‖s‖
  · have hom : ‖(Y - X⁻¹) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact prod_dir_of hcen hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hs0 hs hom
        (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0)
      (sc_div hs0) k1 k2 k3 k4 hdir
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
    exact prod_phase_of hcen hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hO0 hΩ
        (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0)
      (q _ b1) (q _ b2) (q _ b3) (q _ b4)

/-- **A direction of the dual-sum family** (`T = X + 1`, `f = v`): `Norm22.normal_dir` in the
    variables of the place. -/
theorem dual_dir_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam true famDual fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y - ((X + 1)⁻¹ - 1)) (r1 : sc * z1 = b - (θ * C * (a - 1) - 1))
    (r2 : sc * z2 = d - (1 + θ * C * (θ * C) * (a - 1))) (r3 : sc * z3 = 2 * (a - 1) * (θ ^ 2 *
        r) - 1)
    (r4 : sc * z4 = θ) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD true ((dirG (fibG (famG famDual) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famDual))))).pt = some t0 ∧ ‖X + 1 - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖(X + 1)‖ = 1 := hT1
  have hT0 : (X + 1) ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : (X + 1) * (X + 1)⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = (X + 1) → ‖eval w (unit1 true)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_true, hw]
      have e : X + 1 - 1 = X := by ring
      rw [e]
      exact hX
  exact normal_dir famChk_dual (census_fib hcen hfib)
    (rep_dual X Y (X + 1)⁻¹ sc z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia
        (int_of_cong cf) hsc0 hsc
    hom rO r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj hdir

/-- **Phase A for the dual-sum family**: the transverse coordinate cannot be larger than all normal
coordinates. -/
theorem dual_phase_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam true famDual fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    (hO0 : Y - ((X + 1)⁻¹ - 1) ≠ 0) (hO : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y - ((X + 1)⁻¹ - 1)) * z1 = b - (θ * C * (a - 1) - 1))
    (r2 : (Y - ((X + 1)⁻¹ - 1)) * z2 = d - (1 + θ * C * (θ * C) * (a - 1)))
    (r3 : (Y - ((X + 1)⁻¹ - 1)) * z3 = 2 * (a - 1) * (θ ^ 2 * r) - 1)
    (r4 : (Y - ((X + 1)⁻¹ - 1)) * z4 = θ) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖(X + 1)‖ = 1 := hT1
  have hT0 : (X + 1) ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : (X + 1) * (X + 1)⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = (X + 1) → ‖eval w (unit1 true)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_true, hw]
      have e : X + 1 - 1 = X := by ring
      rw [e]
      exact hX
  exact phaseA famChk_dual (census_fib hcen hfib)
    (rep_dual X Y (X + 1)⁻¹ (Y - ((X + 1)⁻¹ - 1)) z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW
        hTn hU ia (int_of_cong cf) hO0 hO
    rfl r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj

/-- **The normal census for the dual-sum family.** Let `s` be a scale with `‖nᵢ‖ ≤ ‖s‖ < 1`, let the
residues `(c₁, …, c₄)` of `nᵢ / s` be a normalized direction, and let `Ω` be small. Then the
checked derivation of this direction ends with `T - t₀`, and `T ≡ t₀`. -/
theorem dual_point_of
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} {fibs : List (ℕ × ℕ)} (hcen : censusFam true famDual fibs = true) (hfib : (a0, f0) ∈ fibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1)
    (b1 : ‖b - (θ * C * (a - 1) - 1)‖ ≤ ‖s‖) (b2 : ‖d - (1 + θ * C * (θ * C) * (a - 1))‖ ≤ ‖s‖)
    (b3 : ‖2 * (a - 1) * (θ ^ 2 * r) - 1‖ ≤ ‖s‖) (b4 : ‖θ‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b - (θ * C * (a - 1) - 1)) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(d - (1 + θ * C * (θ * C) * (a - 1))) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(2 * (a - 1) * (θ ^ 2 * r) - 1) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD true ((dirG (fibG (famG famDual) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famDual))))).pt = some t0 ∧ ‖X + 1 - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y - ((X + 1)⁻¹ - 1)‖ ≤ ‖s‖
  · have hom : ‖(Y - ((X + 1)⁻¹ - 1)) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact dual_dir_of hcen hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hs0 hs hom
        (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0)
      (sc_div hs0) k1 k2 k3 k4 hdir
  · exfalso
    have hlt : ‖s‖ < ‖Y - ((X + 1)⁻¹ - 1)‖ := not_le.mp hle
    have hO0 : Y - ((X + 1)⁻¹ - 1) ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have q : ∀ x : C7, ‖x‖ ≤ ‖s‖ → ‖x / (Y - ((X + 1)⁻¹ - 1))‖ < 1 := by
      intro x hx
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hO0)]
      exact lt_of_le_of_lt hx hlt
    exact dual_phase_of hcen hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hO0 hΩ
        (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0)
      (q _ b1) (q _ b2) (q _ b3) (q _ b4)


end NahmDR.Norm23
