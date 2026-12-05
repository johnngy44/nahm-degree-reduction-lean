
/-! ## Theorem 24.1 -/

/-- **Theorem 24.1 (soft-point reduction).** Let `0 < u < 1` with `‖a‖, ‖b - 1‖, ‖d‖ ≤ u`, let
`h, 1 + h, V` be units, `0 < ‖D‖ < 1`, `0 < ‖π‖ < 1`, `‖Z‖ < 1`, and put
`X = h - a`, `Y = (b² + D)/h - d`, `bπB = Z + hV`, `πC = V`. If `Ψ₂ = Ψ₃ = Ψ₄ = 0`, then
`‖D‖ < u` and `‖F‖ < u`. -/
theorem soft_point_reduction {a b d h V D Z pz B C X Y : C7} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ha : ‖a‖ ≤ u) (hb : ‖b - 1‖ ≤ u) (hd : ‖d‖ ≤ u) (hh : ‖h‖ = 1) (hh1 : ‖1 + h‖ = 1)
    (hV : ‖V‖ = 1) (hD0 : D ≠ 0) (hD1 : ‖D‖ < 1) (hp0 : pz ≠ 0) (hp1 : ‖pz‖ < 1)
    (hZ1 : ‖Z‖ < 1) (hX : X = h - a) (hY : Y = (b ^ 2 + D) * h⁻¹ - d)
    (hB : B * (b * pz) = Z + h * V) (hC : C * pz = V)
    (hpsi : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0) :
    ‖D‖ < u ∧ ‖Fv a b d h‖ < u := by
  have hh0 : h ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hh
    exact zero_ne_one hh
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hppos : 0 < ‖pz‖ := norm_pos_iff.mpr hp0
  obtain ⟨K, hKdef⟩ : ∃ K, K = -Real.log u := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = -Real.log ‖D‖ := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = -Real.log ‖pz‖ := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; linarith [Real.log_neg hu0 hu1]
  have hM : 0 < M := by rw [hMdef]; linarith [Real.log_neg hDpos hD1]
  have hP : 0 < P := by rw [hPdef]; linarith [Real.log_neg hppos hp1]
  have eK : Real.exp (-K) = u := by rw [hKdef, neg_neg, Real.exp_log hu0]
  have eM : Real.exp (-M) = ‖D‖ := by rw [hMdef, neg_neg, Real.exp_log hDpos]
  have eP : Real.exp (-P) = ‖pz‖ := by rw [hPdef, neg_neg, Real.exp_log hppos]
  obtain ⟨S, hS, hZS⟩ : ∃ S : ℝ, 0 < S ∧ (‖Z‖ = Real.exp (-S) ∨ (Z = 0 ∧ M < S)) := by
    by_cases hZ0 : Z = 0
    · exact ⟨M + 1, by linarith, Or.inr ⟨hZ0, by linarith⟩⟩
    · have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
      refine ⟨-Real.log ‖Z‖, by linarith [Real.log_neg hZpos hZ1], Or.inl ?_⟩
      rw [neg_neg, Real.exp_log hZpos]
  have nZ : ‖Z‖ ≤ Real.exp (-S) := by
    rcases hZS with h1 | ⟨h1, -⟩
    · exact h1.le
    · rw [h1, norm_zero]
      exact (Real.exp_pos _).le
  have hZx : ‖Z‖ = Real.exp (-S) ∨ M < S := hZS.imp id fun h => h.2
  have nF : ‖Fv a b d h‖ ≤ u := norm_Fv_le ha hb hd hh
  have Cx : WtCtx (Fv a b d h) D Z pz h V K M S P :=
    ⟨hK, hM, hS, hP, by rw [eK]; exact nF, eM.symm, nZ, eP.symm, hh, hh1, hV⟩
  have H : Chart (wpt a b d h V D Z pz X Y) a b d B C X Y :=
    { ha := wpt_30
      hb := wpt_31
      hd := wpt_32
      hξ := wpt_39
      hη := wpt_40
      hX := by rw [wpt_33]; exact hX
      hY := by rw [wpt_35, wpt_34]; exact hY
      hD := by
        rw [wpt_35]
        unfold hessDet
        rw [hX, hY]
        linear_combination (b ^ 2 + D) * mul_inv_cancel₀ hh0
      hB := by rw [wpt_36, wpt_33, wpt_37, wpt_38]; exact hB
      hC := by rw [wpt_37, wpt_38]; exact hC }
  have hbn : ‖b‖ ≤ 1 := by
    have e : b = 1 + (b - 1) := by ring
    rw [e]
    exact FlatExtra.nle_add norm_one.le (hb.trans hu1.le)
  have hX1 : ‖X‖ ≤ 1 := by
    rw [hX, sub_eq_add_neg]
    exact FlatExtra.nle_add hh.le (by rw [norm_neg]; exact ha.trans hu1.le)
  have hY1 : ‖Y‖ ≤ 1 := by
    rw [hY, sub_eq_add_neg]
    refine FlatExtra.nle_add ?_ (by rw [norm_neg]; exact hd.trans hu1.le)
    rw [norm_mul, norm_inv, hh, inv_one, mul_one]
    exact FlatExtra.nle_add (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hbn) hD1.le
  have ha' : ‖a‖ ≤ Real.exp (-K) := by rw [eK]; exact ha
  have hb' : ‖b - 1‖ ≤ Real.exp (-K) := by rw [eK]; exact hb
  have hd' : ‖d‖ ≤ Real.exp (-K) := by rw [eK]; exact hd
  have hs : ∀ j ∈ [2, 3, 4], ∀ w0 : ℝ,
      (∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) →
        ‖((bdFull j).map (bdVal (Fv a b d h) D Z pz h V)).sum‖ < Real.exp (-w0) := by
    intro j hj w0 h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hs_of Cx ha' hb' hd' hX1 hY1 H (by simp) softChk_two genOK_two bdOK_two
        (hpsi 2 (by simp)) w0 h0
    · exact hs_of Cx ha' hb' hd' hX1 hY1 H (by simp) softChk_three genOK_three bdOK_three
        (hpsi 3 (by simp)) w0 h0
    · exact hs_of Cx ha' hb' hd' hX1 hY1 H (by simp) softChk_four genOK_four bdOK_four
        (hpsi 4 (by simp)) w0 h0
  have hbd : ∀ j ∈ [2, 3, 4], bdOK j = true ∧ bdIntOK j = true := by
    intro j hj
    refine ⟨?_, List.all_eq_true.mp bdIntOK_all j hj⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact bdOK_two
    · exact bdOK_three
    · exact bdOK_four
  by_contra hcon
  have hFx : ‖Fv a b d h‖ = Real.exp (-K) ∨ M ≤ K := by
    rw [eK]
    by_cases h1 : ‖Fv a b d h‖ < u
    · right
      have h2 : u ≤ ‖D‖ := by
        by_contra h3
        exact hcon ⟨not_le.mp h3, h1⟩
      rw [← eK, ← eM] at h2
      have := Real.exp_le_exp.mp h2
      linarith
    · left
      exact le_antisymm nF (not_lt.mp h1)
  exact cases_false Cx hbd hs hFx hZx

end NahmDR.Soft24
