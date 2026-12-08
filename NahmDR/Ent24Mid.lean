import NahmDR.BP24Ent
import NahmDR.Ent24MidData

/-!
# The entry table for a shift pole: the rows `0 < v(D) ≤ k`, all directions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3,
steps 1 and 2 (the leading equations `Rⱼ`).

The matrix is `(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ < 1` and `p, q, g` integral, `τ = 1/C` is
small and `τB` is integral, `X` and `Y` are units and `D` is the determinant. At a point with
`‖t‖ ≤ ‖D‖ < 1` put `T = t/D` and `S = (XY − 1)/D`. Then (`mid_forms`)

* `S X + T (p − 2qX + gX²) ≡ X` modulo the open unit disc (the determinant, divided by `D`), and
* `Rⱼ(pT, qT, gT, S; X, τB) ≡ 0` for every `j ∈ {2, 3, 4}` with `Ψⱼ = 0`,

where `Rⱼ` is the quotient of `Ent24MidData.lean`: the form `KA j` at the point scaled by `D`
is at most `‖D‖` (`BP.ka_scaled`), it is `X · G₀^{j+1} · Rⱼ` modulo `7` at `τ = 0`
(`midChk_ok`), and `G₀ ≡ X` is a unit. No hypothesis on the directions of the matrix and of
the shift is used; the rest of the entry calculation is algebra over `𝔽₇`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

/-- The facts from the compiled checks, for `j = 2, 3, 4`. -/
theorem mid_facts {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    (KA j).2 = true ∧ (∀ m ∈ (KA j).1, wdegA m.1 = 2 * j ∧ m.1.getD 4 0 = 0) ∧
      intOK (KA j).1 = true ∧
      smallOK (normalize (sub (specT (KA j).1)
        (mul (mul (pow nvA (xA 6) (xe j)) (pow nvA g0 (j + 1))) (Rg j)))) = true := by
  have hd : (KA j).2 = true ∧ ordOK j (KA j).1 = true := by
    rcases hj with rfl | rfl | rfl
    · obtain ⟨a1, a2, -⟩ := data_of (z := 0) (i := 1) (by norm_num) (Or.inl rfl)
      exact ⟨a1, a2⟩
    · obtain ⟨a1, a2, -⟩ := data_of (z := 0) (i := 2) (by norm_num) (Or.inl rfl)
      exact ⟨a1, a2⟩
    · obtain ⟨a1, a2, -⟩ := data_of (z := 0) (i := 3) (by norm_num) (Or.inl rfl)
      exact ⟨a1, a2⟩
  have hord : ∀ m ∈ (KA j).1, wdegA m.1 = 2 * j ∧ m.1.getD 4 0 = 0 := by
    intro m hm
    have h := List.all_eq_true.mp hd.2 m hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2⟩
  have hmem : j ∈ [1, 2, 3, 4] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have h0 : midChk = true := midChk_ok
  unfold midChk at h0
  have he : midOne j = true := List.all_eq_true.mp h0 j hmem
  simp only [midOne, Bool.and_eq_true] at he
  exact ⟨hd.1, hord, he.1.1, he.2⟩

theorem eval_g0 (w : ℕ → C7) :
    eval w g0 = w 3 * w 6 + w 0 + w 2 * w 6 ^ 2 - 2 * (w 1 * w 6) := by
  unfold g0
  rw [eval_sub, eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_mul, eval_pow, eval_xA,
    eval_xA, eval_xA, eval_xA, eval_xA, eval_cA, map_ofNat]

set_option maxHeartbeats 1000000 in
/-- **The leading equations at a place with `‖t‖ ≤ ‖D‖ < 1`**, for all directions. -/
theorem mid_forms {t p q g B C X Y τ : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ip : ‖p‖ ≤ 1)
    (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1) (iB : ‖τ * B‖ ≤ 1)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖)
    (hup : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < 1) :
    ∃ T S : C7, T * hessDet (t * p) (1 + t * q) (t * g) X Y = t ∧
      S * hessDet (t * p) (1 + t * q) (t * g) X Y = X * Y - 1 ∧ ‖T‖ ≤ 1 ∧ ‖S‖ ≤ 1 ∧
      ‖S * X + T * (p - 2 * q * X + g * X ^ 2) - X‖ < 1 ∧
      ∀ j : ℕ, j = 2 ∨ j = 3 ∨ j = 4 → Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0 →
        ‖eval (ptK (p * T) (q * T) (g * T) S (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X
          (τ * B) 0 X⁻¹) (Rg j)‖ < 1 := by
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * p) (1 + t * q) (t * g) X Y := ⟨_, rfl⟩
  have hD0' : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlow
    exact absurd (le_antisymm hlow (norm_nonneg t)) (norm_ne_zero_iff.mpr ht0)
  have h4' : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ ≤ ‖D‖ := le_of_eq (by rw [hDd])
  rw [← hDd] at hlow hup ⊢
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le htpos hlow
  have hD0 : D ≠ 0 := norm_pos_iff.mp hDpos
  -- the determinant
  have hdet : D = (X * Y - 1) + t * (p * Y + g * X - 2 * q) + t ^ 2 * (p * g - q ^ 2) := by
    rw [hDd]
    unfold hessDet
    ring
  have nc : ‖p * g - q ^ 2‖ ≤ 1 := Frob24.le_sub (Cubic22.i_mul ip ig) (Cubic22.i_pow iq 2)
  have nL : ‖p * Y + g * X - 2 * q‖ ≤ 1 :=
    Frob24.le_sub (Cubic22.i_add (Cubic22.i_mul ip hY.le) (Cubic22.i_mul ig hX.le))
      (Cubic22.i_mul Cubic22.n2 iq)
  have nt2 : ∀ c : C7, ‖c‖ ≤ 1 → ‖t ^ 2 * c‖ < ‖t‖ := by
    intro c hc
    refine lt_of_le_of_lt (Frob24.mul_small le_rfl hc) ?_
    rw [norm_pow, pow_two]
    calc ‖t‖ * ‖t‖ < 1 * ‖t‖ := mul_lt_mul_of_pos_right ht htpos
      _ = ‖t‖ := one_mul _
  have ntL : ‖t * (p * Y + g * X - 2 * q)‖ ≤ ‖t‖ := Frob24.mul_small le_rfl nL
  have i3 : ‖X * Y - 1‖ ≤ ‖D‖ := by
    have e : X * Y - 1 = D - t * (p * Y + g * X - 2 * q) - t ^ 2 * (p * g - q ^ 2) := by
      linear_combination -hdet
    rw [e]
    exact Frob24.le_sub (Frob24.le_sub le_rfl (ntL.trans hlow)) ((nt2 _ nc).le.trans hlow)
  have hXY1 : ‖X * Y - 1‖ < 1 := lt_of_le_of_lt i3 hup
  -- the scaled variables
  obtain ⟨T, hT⟩ : ∃ T : C7, T = t / D := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : C7, S = (X * Y - 1) / D := ⟨_, rfl⟩
  have hTD : T * D = t := by
    rw [hT]
    exact div_mul_cancel₀ t hD0
  have hSD : S * D = X * Y - 1 := by
    rw [hS]
    exact div_mul_cancel₀ _ hD0
  have iT : ‖T‖ ≤ 1 := by
    rw [hT, norm_div]
    exact (div_le_one hDpos).mpr hlow
  have iS : ‖S‖ ≤ 1 := by
    rw [hS, norm_div]
    exact (div_le_one hDpos).mpr i3
  -- the determinant form is `X` modulo the open unit disc
  have hGX : ‖(S * X + p * T + g * T * X ^ 2 - 2 * (q * T * X)) - X‖ < 1 := by
    have e : ((S * X + p * T + g * T * X ^ 2 - 2 * (q * T * X)) - X) * D =
        -(t * (p * (X * Y - 1))) - t ^ 2 * (X * (p * g - q ^ 2)) := by
      linear_combination X * hSD + (p + g * X ^ 2 - 2 * q * X) * hTD - X * hdet
    have s1 : ‖p * (X * Y - 1)‖ < 1 := lt_of_le_of_lt (Frob24.small_mul ip le_rfl) hXY1
    have hlt : ‖((S * X + p * T + g * T * X ^ 2 - 2 * (q * T * X)) - X) * D‖ < ‖D‖ := by
      rw [e]
      refine Frob24.lt_sub ?_ (lt_of_lt_of_le (nt2 _ (Cubic22.i_mul hX.le nc)) hlow)
      rw [norm_neg]
      exact lt_of_lt_of_le (t_small ht0 s1) hlow
    exact lt_one_of_mul hDpos hlt
  have uG : ‖S * X + p * T + g * T * X ^ 2 - 2 * (q * T * X)‖ = 1 := Cen22.unit_of_cong hX hGX
  refine ⟨T, S, hTD, hSD, iT, iS, ?_, ?_⟩
  · have e : S * X + T * (p - 2 * q * X + g * X ^ 2) - X =
        (S * X + p * T + g * T * X ^ 2 - 2 * (q * T * X)) - X := by ring
    rw [e]
    exact hGX
  intro j hj hΨ
  obtain ⟨hK, hord, hint, hsm⟩ := mid_facts hj
  have hj4 : j ∈ [1, 2, 3, 4] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have e0 : t * p / D = p * T := by
    rw [hT]
    ring
  have e1 : (1 + t * q - 1) / D = q * T := by
    rw [hT]
    ring
  have e2 : t * g / D = g * T := by
    rw [hT]
    ring
  have h0' : ‖t * p‖ ≤ ‖D‖ := (Frob24.mul_small le_rfl ip).trans hlow
  have h1' : ‖1 + t * q - 1‖ ≤ ‖D‖ := by
    have e : 1 + t * q - 1 = t * q := by ring
    rw [e]
    exact (Frob24.mul_small le_rfl iq).trans hlow
  have h2' : ‖t * g‖ ≤ ‖D‖ := (Frob24.mul_small le_rfl ig).trans hlow
  have k := ka_scaled (j := j) hj4 hK hord (B := B) (x := 0) hX hC hD0' hD0 hup.le h0' h1' h2' i3
    h4' hY.le iB hτ.le (by rw [hΨ, mul_zero, mul_zero])
  rw [e0, e1, e2, ← hS, ← hDd, zero_sub, norm_neg] at k
  -- the point with `τ = 0`
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have z1 : ∀ x : C7, ‖x - x‖ < 1 := fun x => by
    rw [sub_self, norm_zero]
    exact zero_lt_one
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have c8 : ‖τ - 0‖ < 1 := by
    rw [sub_zero]
    exact hτ
  have hv := ptK_int (Cubic22.i_mul ip iT) (Cubic22.i_mul iq iT) (Cubic22.i_mul ig iT) iS hup.le
    hY.le hX.le iB hτ.le hXi
  have hw' := ptK_int (Cubic22.i_mul ip iT) (Cubic22.i_mul iq iT) (Cubic22.i_mul ig iT) iS
    hup.le hY.le hX.le iB i0 hXi
  have hd := ptK_cong (z1 (p * T)) (z1 (q * T)) (z1 (g * T)) (z1 S) (z1 D) (z1 Y) (z1 X)
    (z1 (τ * B)) c8 (z1 X⁻¹)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7,
      w = ptK (p * T) (q * T) (g * T) S D Y X (τ * B) 0 X⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hw' hd ⊢
  have a1 : ‖eval (ptK (p * T) (q * T) (g * T) S D Y X (τ * B) τ X⁻¹) (KA j).1 -
      eval w (KA j).1‖ < 1 := UCensus.norm_eval_sub_lt hv hw' hd (KA j).1 hint
  have kw : ‖eval w (KA j).1‖ < 1 := small_of_sub (lt_of_le_of_lt k hup) a1
  have w0 : w 0 = p * T := congrFun hw 0
  have w1 : w 1 = q * T := congrFun hw 1
  have w2 : w 2 = g * T := congrFun hw 2
  have w3 : w 3 = S := congrFun hw 3
  have w6 : w 6 = X := congrFun hw 6
  have w8 : w 8 = 0 := congrFun hw 8
  have en : eval w ([] : QPoly) = 0 := rfl
  have hspec : eval w (specT (KA j).1) = eval w (KA j).1 := by
    unfold specT
    exact eval_substVar_self (en.trans w8.symm) _
  have a2 := Deriv7.norm_eval_small hw' _ hsm
  rw [eval_normalize, eval_sub, eval_mul, eval_mul, eval_pow, eval_pow, eval_xA, hspec] at a2
  have a3 : ‖w 6 ^ xe j * eval w g0 ^ (j + 1) * eval w (Rg j)‖ < 1 := small_of_sub kw a2
  have u6 : ‖w 6‖ = 1 := by
    rw [w6]
    exact hX
  have uG' : ‖eval w g0‖ = 1 := by
    rw [eval_g0, w3, w6, w0, w2, w1]
    exact uG
  have hU : ‖w 6 ^ xe j * eval w g0 ^ (j + 1)‖ = 1 := by
    rw [norm_mul, norm_pow, norm_pow, u6, uG', one_pow, one_pow, one_mul]
  rw [norm_mul, hU, one_mul] at a3
  exact a3

end NahmDR.Ent24
