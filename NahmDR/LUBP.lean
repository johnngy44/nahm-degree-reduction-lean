import NahmDR.BP24Fin

/-!
# Boundary pairs with local units (row `R3.pole`)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.38–11.39
and 24.15–24.19. Row `R3.pole` reflects to a boundary pair of Section 24 with `a = 0` exactly,
but it has only two global units, so the norm step of Section 24.19 (`bp_core`) is not
available; the paper bounds the degree by two there (Section 11.39). This file proves that
bound from the local lifting statements of the boundary-pair files:

* `BPDeep.deep_embL`, `chart_embL`: `deep_emb` and `chart_emb` with the local units
  `‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1` at every embedding `σ` and the integrality of
  `x` in place of the four global units; the proofs are those of the originals;
* `bp_countL`, `bp_places_countL`: the residues of `X` at the places are distinct roots of the
  support of the transverse direction, a nonzero constant, linear or quadratic, so there are at
  most two places;
* `bp_field_count0`, `bp_closed_count0`: for the pair `z = 0` with `b ≠ 1` (which excludes the
  zero transverse vector), `[K : ℚ] ≤ 2`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.BPDeep

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7
  NahmDR.Val7 NahmDR.Ram24 NahmDR.Frob24 NahmDR.Ncap NahmDR.Thm221
open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 1000000 in
/-- Local-unit version of `deep_emb` (`BP24Deep.lean`): the four global units are replaced by
`‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1` at every embedding `σ` into `ℚ̄₇`, and
the integrality of `x`. The proof is that of the original. -/
theorem deep_embL (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq tq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : tq * m = δ) (ht0 : tq ≠ 0)
    {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (ht : ‖(tq : C7)‖ < 1)
    (hdir : (‖(aq : C7) / (tq : C7)‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7)‖ < 1) ∨
      (‖(aq : C7) / (tq : C7) - 1‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7) + 1‖ < 1)) :
    ‖(tq : C7)‖ ≤
      ‖((aq : C7) + emb σ (x / (1 - x))) * ((tq : C7) + emb σ (y / (1 - y))) -
        (bq : C7) ^ 2‖ := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := gY1 σ
  have n1x : ‖emb σ (1 - x)‖ = 1 := by
    have e : emb σ (1 + x / (1 - x)) * emb σ (1 - x) = 1 := by
      rw [← RingHom.map_mul (emb σ), h1X1, RingHom.map_one (emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, aX1, one_mul, norm_one] at e2
    exact e2
  have nx : ‖emb σ x‖ = 1 := by
    have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
      rw [← RingHom.map_mul (emb σ), hXx]
    have e2 := congrArg norm e
    rw [norm_mul, aX, n1x, mul_one] at e2
    exact e2.symm
  have n1y : ‖emb σ (1 - y)‖ = 1 := by
    have e : emb σ (1 + y / (1 - y)) * emb σ (1 - y) = 1 := by
      rw [← RingHom.map_mul (emb σ), h1Y1, RingHom.map_one (emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, aY1, one_mul, norm_one] at e2
    exact e2
  have ny : ‖emb σ y‖ = 1 := by
    have e : emb σ (y / (1 - y)) * emb σ (1 - y) = emb σ y := by
      rw [← RingHom.map_mul (emb σ), hYy]
    have e2 := congrArg norm e
    rw [norm_mul, aY, n1y, mul_one] at e2
    exact e2.symm
  have s1x : emb σ (1 - x) = 1 - emb σ x := by rw [map_sub (emb σ), map_one (emb σ)]
  have s1y : emb σ (1 - y) = 1 - emb σ y := by rw [map_sub (emb σ), map_one (emb σ)]
  rw [s1x] at n1x
  rw [s1y] at n1y
  have sX : emb σ (x / (1 - x)) = emb σ x / (1 - emb σ x) := by
    rw [map_div₀ (emb σ), s1x]
  have sY : emb σ (y / (1 - y)) = emb σ y / (1 - emb σ y) := by
    rw [map_div₀ (emb σ), s1y]
  -- the rational data
  have htC : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr ht0
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun r : ℚ => (r : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun r : ℚ => (r : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (tq : C7) * m = δ := by
    have h := congrArg (fun r : ℚ => (r : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  obtain ⟨p, hp⟩ : ∃ p : C7, p = (aq : C7) / (tq : C7) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : C7, q = ((bq : C7) - 1) / (tq : C7) := ⟨_, rfl⟩
  rw [← hp, ← hq] at hdir
  have htp : (tq : C7) * p = (aq : C7) := by
    rw [hp, mul_comm]
    exact div_mul_cancel₀ _ htC
  have htq : 1 + (tq : C7) * q = (bq : C7) := by
    have e : (tq : C7) * q = (bq : C7) - 1 := by
      rw [hq, mul_comm]
      exact div_mul_cancel₀ _ htC
    rw [e]
    ring
  have hpq : ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 := by
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.le, h2.le⟩
    · refine ⟨?_, ?_⟩
      · have e : p = (p - 1) + 1 := by ring
        rw [e]
        exact i_add h1.le i_one
      · have e : q = (q + 1) - 1 := by ring
        rw [e]
        exact i_sub h2.le i_one
  -- the point
  have S : BDeep (tq : C7) p q m α β δ (emb σ x) (emb σ y) := by
    refine ⟨hm, ?_, ?_, hdC, ht, htC, hpq.1, hpq.2, nx, n1x, ny, n1y, ?_, ?_⟩
    · rw [htp]
      exact haC
    · rw [htq]
      exact hbC
    · have e := congrArg (emb σ) E1
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    · have e := congrArg (emb σ) E2
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  -- denominators of valuations
  have hden : ∀ N1 N2 : ℤ, emb σ x ^ N1 * emb σ y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * val (emb σ x ^ N1 * emb σ y ^ N2 - 1) = (N : ℝ) := by
    intro N1 N2 h0
    have e : emb σ (x ^ N1 * y ^ N2 - 1) = emb σ x ^ N1 * emb σ y ^ N2 - 1 := by
      simp only [map_sub, map_mul, map_one, map_zpow₀]
    have hw : x ^ N1 * y ^ N2 - 1 ≠ 0 := by
      intro h
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := val_denom_emb σ hw
    rw [e] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  -- the period of the residue of `x`
  obtain ⟨f, hper⟩ := Per24.period_emb σ hxi
  have h := S.not_deep hdir hden hper
  rw [htp, htq, ← sX, ← sY] at h
  exact h

end Field

end NahmDR.BPDeep

namespace NahmDR.BP

section Count

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22

set_option maxHeartbeats 1000000 in
/-- **The supports bound the places** (Section 24.19, without norms): the places over seven
are indexed by `ι`, all in the controlled chart, with the four equations, and different
places have different `(X, Q)`. If `p ≠ 0`, there are at most two places: the residues of `X`
are distinct roots of the support `S_η` (`residue_root`, `lift_unique`), a nonzero constant,
linear, or quadratic (`simpleChk_ok`). This is `bp_core` without its norm hypotheses. -/
theorem bp_countL {ι : Type*} [Fintype ι] {z : ℕ} (hz : z = 0 ∨ z = 1) {t u τ ea eb eR : C7}
    (ra : Lemma223.IsRat ea) (rb : Lemma223.IsRat eb) (rR : Lemma223.IsRat eR)
    (rρ : Lemma223.IsRat (u * τ)) (hp : ea ≠ 0 ∨ eb ≠ 0 ∨ eR ≠ 0 ∨ u * τ ≠ 0)
    (Xc Qc : ι → C7) (hC : ∀ i, Chart z t u τ (Xc i) (Qc i) ea eb eR)
    (hE : ∀ i k, k ≤ 3 → Eqn z k t u τ (Xc i) (Qc i) ea eb eR = 0)
    (hinj : ∀ i j, Xc i = Xc j → Qc i = Qc j → i = j) : Fintype.card ι ≤ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hne
  · have h0 := Fintype.card_eq_zero_iff.mpr hι
    omega
  obtain ⟨i0⟩ := hne
  -- the size of the direction
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max (max ‖ea‖ ‖eb‖) (max ‖eR‖ ‖u * τ‖) := ⟨_, rfl⟩
  have la : ‖ea‖ ≤ s := by
    rw [hs]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have lb : ‖eb‖ ≤ s := by
    rw [hs]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have lR : ‖eR‖ ≤ s := by
    rw [hs]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have lρ : ‖u * τ‖ ≤ s := by
    rw [hs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hmax : ‖ea‖ = s ∨ ‖eb‖ = s ∨ ‖eR‖ = s ∨ ‖u * τ‖ = s := by
    rcases max_choice (max ‖ea‖ ‖eb‖) (max ‖eR‖ ‖u * τ‖) with h | h
    · rcases max_choice ‖ea‖ ‖eb‖ with h' | h'
      · exact Or.inl (by rw [hs, h, h'])
      · exact Or.inr (Or.inl (by rw [hs, h, h']))
    · rcases max_choice ‖eR‖ ‖u * τ‖ with h' | h'
      · exact Or.inr (Or.inr (Or.inl (by rw [hs, h, h'])))
      · exact Or.inr (Or.inr (Or.inr (by rw [hs, h, h'])))
  have hs0 : 0 < s := by
    rcases hp with h | h | h | h
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) la
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) lb
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) lR
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) lρ
  have hs1 : s < 1 := by
    rw [hs]
    exact max_lt (max_lt (hC i0).hea (hC i0).heb) (max_lt (hC i0).heR (hC i0).huτ)
  -- the places, of the size of the direction
  have hQ : ∀ i, ‖Qc i‖ ≤ s := fun i => (hC i).Q_le hz (hE i 0 (by norm_num)) la lb lR lρ
  have hP : ∀ i, Place z t u τ (Xc i) (Qc i) ea eb eR (max (max ‖t‖ ‖u‖) (max ‖τ‖ s)) s :=
    fun i => (hC i).place hz hs0.le hs1 (hQ i) la lb lR lρ
  -- the direction
  obtain ⟨c, η0, η1, η2, η3, hc, hη, ha, hb, hR, hρ⟩ :=
    exists_dir ra rb rR rρ hs0 la lb lR lρ hmax
  -- the residues of `X` are distinct roots of the support
  have hX1 : ∀ i, ‖Xc i‖ ≤ 1 := fun i => le_of_eq (hC i).hX
  have h1X1 : ∀ i, ‖1 + Xc i‖ ≤ 1 := fun i => le_of_eq (hC i).h1X
  obtain ⟨rr, hrr⟩ : ∃ rr : ι → k7, ∀ i, rr i = res (oc (Xc i) (hX1 i)) := ⟨_, fun _ => rfl⟩
  have hroot : ∀ i, fev (suppOf z [η0, η1, η2, η3]).1.2.2 (rr i) = 0 := fun i => by
    rw [hrr]
    exact residue_root (hP i) hz (hE i) hs0 hc hη ha hb hR hρ (hC i).h1X rfl
  have hrinj : ∀ i j, rr i = rr j → i = j := fun i j h => by
    rw [hrr, hrr, res_eq] at h
    obtain ⟨e1, e2⟩ := lift_unique (hP j) (hP i) hz (hE j) (hE i) hs0 hc hη ha hb hR hρ
      (hC j).h1X h
    exact hinj i j e1 e2
  -- the supports
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp simpleChk_ok z
    (by rcases hz with rfl | rfl <;> simp)) [η0, η1, η2, η3] hη
  dsimp only at hchk
  generalize (suppOf z [η0, η1, η2, η3]).1.2.2 = S at hchk hroot
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hchk
  rcases hchk with (⟨e, h0⟩ | ⟨e, h1⟩) | ⟨⟨e, hd⟩, hq⟩
  · -- a nonzero constant has no root
    generalize S.getD 0 0 = s0 at e h0
    subst e
    have h := hroot i0
    rw [fev1] at h
    exact (cast_ne_zero_of h0 h).elim
  · -- linear: one place
    generalize S.getD 0 0 = s0 at e
    generalize S.getD 1 0 = s1 at e h1
    subst e
    have hall : ∀ i, i = i0 := fun i => hrinj i i0 (lin_root_unique h1 (hroot i) (hroot i0))
    have h1c : Fintype.card ι ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
    omega
  · -- quadratic: one or two places
    generalize S.getD 0 0 = s0 at e hd hq
    generalize S.getD 1 0 = s1 at e hd hq
    generalize S.getD 2 0 = s2 at e hd hq
    subst e
    by_cases hsub : ∀ i, i = i0
    · have h1c : Fintype.card ι ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b => (hsub a).trans (hsub b).symm
      omega
    · obtain ⟨j, hj⟩ := not_forall.mp hsub
      have r0j : rr i0 ≠ rr j := fun h => hj (hrinj i0 j h).symm
      have hall : ∀ k, k = i0 ∨ k = j := by
        intro k
        by_contra hk
        have hk1 : k ≠ i0 := fun h => hk (Or.inl h)
        have hk2 : k ≠ j := fun h => hk (Or.inr h)
        exact quad_three hd (hroot i0) (hroot j) (hroot k) r0j
          (fun h => hk1 (hrinj i0 k h).symm) (fun h => hk2 (hrinj j k h).symm)
      have hsubset : (Finset.univ : Finset ι) ⊆ {i0, j} := by
        intro k _
        rcases hall k with h | h
        · rw [h]
          exact Finset.mem_insert_self _ _
        · rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
        _ ≤ ({i0, j} : Finset ι).card := Finset.card_le_card hsubset
        _ ≤ ({j} : Finset ι).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by rw [Finset.card_singleton]

end Count

section Places

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223
  NahmDR.Thm221

set_option maxHeartbeats 1000000 in
/-- **The places of a boundary pair in the controlled chart**, without norms: at most two
places, or `p = 0` (so `εa = εb = 0`, `u = 0`) and `XY = 1` at every place. -/
theorem bp_places_countL {ι : Type*} [Fintype ι] {z : ℕ} (hz : z = 0 ∨ z = 1) {a b t B C r : C7}
    (qa : IsRat a) (qb : IsRat b) (qt : IsRat t) (qB : IsRat B) (qC : IsRat C) (qr : IsRat r)
    (ht0 : t ≠ 0) (hC0 : C ≠ 0) (Xc Yc : ι → C7) (h1 : ∀ i, lam a b t B C (Xc i) (Yc i) 1 = r)
    (hl : ∀ i, ∀ j ∈ [2, 3, 4], lam a b t B C (Xc i) (Yc i) j = 0)
    (hC : ∀ i, Chart z t (uB z B C) C⁻¹ (Xc i) ((Xc i * Yc i - 1) / t)
      (a / t - ell z (uB z B C) ^ 2) ((b - 1) / t - ell z (uB z B C))
      (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)))
    (hinj : ∀ i j, Xc i = Xc j → Yc i = Yc j → i = j) :
    Fintype.card ι ≤ 2 ∨ ((a / t - ell z (uB z B C) ^ 2 = 0 ∧ (b - 1) / t - ell z (uB z B C) = 0 ∧
      uB z B C = 0) ∧ ∀ i, Xc i * Yc i = 1) := by
  have hX0 : ∀ i, Xc i ≠ 0 := fun i h => by
    have := (hC i).hX
    rw [h, norm_zero] at this
    norm_num at this
  have hi : C⁻¹ ≠ 0 := inv_ne_zero hC0
  have hE : ∀ i k, k ≤ 3 → Eqn z k t (uB z B C) C⁻¹ (Xc i) ((Xc i * Yc i - 1) / t)
      (a / t - ell z (uB z B C) ^ 2) ((b - 1) / t - ell z (uB z B C))
      (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)) = 0 := fun i k hk =>
    eqn_of_lam hz ht0 hC0 (hX0 i) (h1 i) (hl i) hk
  -- the rational parameters
  have qu : IsRat (uB z B C) := isRat_uB z qB qC
  have ql : IsRat (ell z (uB z B C)) := isRat_ell z qu
  have ra : IsRat (a / t - ell z (uB z B C) ^ 2) := by
    rw [div_eq_mul_inv]
    exact (qa.mul qt.inv).sub (ql.pow 2)
  have rb : IsRat ((b - 1) / t - ell z (uB z B C)) := by
    rw [div_eq_mul_inv]
    exact ((qb.sub isRat_one).mul qt.inv).sub ql
  have q24 : IsRat (24 : C7) := by
    refine ⟨24, ?_⟩
    simp
  have rR : IsRat (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)) := by
    have e : t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24) =
        t * C⁻¹ ^ 2 * r - (1 * (2 : C7)⁻¹ + t * C⁻¹ ^ 2 * (24 : C7)⁻¹) := by ring
    rw [e]
    exact ((qt.mul (qC.inv.pow 2)).mul qr).sub
      ((isRat_one.mul isRat_two.inv).add ((qt.mul (qC.inv.pow 2)).mul q24.inv))
  have rρ : IsRat (uB z B C * C⁻¹) := qu.mul qC.inv
  by_cases hp : a / t - ell z (uB z B C) ^ 2 ≠ 0 ∨ (b - 1) / t - ell z (uB z B C) ≠ 0 ∨
      t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24) ≠ 0 ∨ uB z B C * C⁻¹ ≠ 0
  · left
    refine bp_countL hz ra rb rR rρ hp Xc (fun i => (Xc i * Yc i - 1) / t) hC hE
      (fun i j hx hq => hinj i j hx ?_)
    -- `Y` from `X` and `Q`
    have hq' : (Xc i * Yc i - 1) / t = (Xc j * Yc j - 1) / t := hq
    have e1 : Xc i * Yc i - 1 = Xc j * Yc j - 1 := eq_of_div_eq ht0 hq'
    have e2 : Xc i * (Yc i - Yc j) = 0 := by
      rw [← hx] at e1
      linear_combination e1
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h (hX0 i)
    · exact sub_eq_zero.mp h
  · right
    have ha0 : a / t - ell z (uB z B C) ^ 2 = 0 := by
      by_contra h
      exact hp (Or.inl h)
    have hb0 : (b - 1) / t - ell z (uB z B C) = 0 := by
      by_contra h
      exact hp (Or.inr (Or.inl h))
    have hR0 : t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24) = 0 := by
      by_contra h
      exact hp (Or.inr (Or.inr (Or.inl h)))
    have hρ0 : uB z B C * C⁻¹ = 0 := by
      by_contra h
      exact hp (Or.inr (Or.inr (Or.inr h)))
    have hu0 : uB z B C = 0 := (mul_eq_zero.mp hρ0).resolve_right hi
    refine ⟨⟨ha0, hb0, hu0⟩, fun i => ?_⟩
    have hQ := (hC i).Q_zero hz (hE i 0 (by norm_num)) ha0 hb0 hR0 hρ0
    have h := mul_of_div_eq ht0 hQ
    rw [zero_mul] at h
    exact sub_eq_zero.mp h


section Field

variable {K : Type*} [Field K] [CharZero K]

variable [FiniteDimensional ℚ K]

set_option maxHeartbeats 1000000 in
/-- Local-unit version of `chart_emb` (`BP24Fin.lean`): the four global units are replaced by
`‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1` at every embedding `σ` into `ℚ̄₇`, and
the integrality of `x`. The proof is that of the original. -/
theorem chart_embL {z : ℕ} (hz : z = 0 ∨ z = 1) (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ}
    {α β δ : ℤ} (hm : Nat.Coprime 7 m) (aq bq tq Bq Cq rq : ℚ) (haq : aq * m = α)
    (hbq : bq * m = β) (hdq : tq * m = δ) (ht0 : tq ≠ 0) (hC0 : Cq ≠ 0) {x y : K}
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x)
    (ht : ‖(tq : C7)‖ < 1) (hu : ‖uB z (Bq : C7) (Cq : C7)‖ < 1) (hτ : ‖(Cq : C7)⁻¹‖ < 1)
    (hea : ‖(aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2‖ < 1)
    (heb : ‖((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7))‖ < 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    Chart z (tq : C7) (uB z (Bq : C7) (Cq : C7)) (Cq : C7)⁻¹ (emb σ (x / (1 - x)))
      ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (tq : C7))
      ((aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2)
      (((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)))
      ((tq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) -
        (1 / 2 + (tq : C7) * (Cq : C7)⁻¹ ^ 2 / 24)) := by
  have htC : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr ht0
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := gX σ
  have aX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    have h := gX1 σ
    rw [map_add (emb σ), map_one (emb σ)] at h
    exact h
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := gY σ
  have aY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    have h := gY1 σ
    rw [map_add (emb σ), map_one (emb σ)] at h
    exact h
  -- the equations at the embedding
  have L : ∀ j : ℕ,
      emb σ (lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j) =
        lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
          (emb σ (y / (1 - y))) j := by
    intro j
    rw [map_lam (emb σ)]
    rw [map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have h1 : lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))) 1 = (rq : C7) := by
    rw [← L, hl1, map_ratCast (emb σ)]
  have h2 : lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))) 2 = 0 := by
    rw [← L, hl 2 (by simp), map_zero (emb σ)]
  have h3 : lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))) 3 = 0 := by
    rw [← L, hl 3 (by simp), map_zero (emb σ)]
  -- the pole
  have h7 : ‖(Cq : C7)⁻¹‖ ≤ 7⁻¹ := by
    have e : (Cq : C7)⁻¹ = ((Cq⁻¹ : ℚ) : C7) := (Rat.cast_inv Cq).symm
    have hτ' : ‖((Cq⁻¹ : ℚ) : C7)‖ < 1 := by
      rw [← e]
      exact hτ
    rw [e]
    exact Val7.rat_small hτ'
  have hβ : 7 ≤ ‖(Cq : C7)‖ := seven_le_of_inv hCC h7
  have qρ : IsRat ((Cq : C7)⁻¹ ^ 2 * (rq : C7)) :=
    (((isRat_rat Cq).inv).pow 2).mul (isRat_rat rq)
  -- no deep place
  obtain ⟨hp, hq⟩ := dir_of hz hu hea heb
  have hdir : (‖(aq : C7) / (tq : C7)‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7)‖ < 1) ∨
      (‖(aq : C7) / (tq : C7) - 1‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7) + 1‖ < 1) := by
    rcases hz with rfl | rfl
    · left
      rw [Nat.cast_zero, sub_zero] at hp
      rw [Nat.cast_zero, add_zero] at hq
      exact ⟨hp, hq⟩
    · right
      rw [Nat.cast_one] at hp hq
      exact ⟨hp, hq⟩
  have hdeep : ‖(tq : C7)‖ ≤ ‖hessDet (aq : C7) (bq : C7) (tq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y)))‖ :=
    BPDeep.deep_embL hdeg hm aq bq tq haq hbq hdq ht0 hx1 hy1 E1 E2 gX gX1 gY gY1 hxi σ ht hdir
  exact chart_pt hz htC hCC ht hu hτ hβ hea heb qρ aX aX1 aY aY1 h1 h2 h3 hdeep

set_option maxHeartbeats 2000000 in
/-- **At most two embeddings for the boundary pair `z = 0` in the controlled chart**, with
local units only (Sections 24.18–24.19 without the norms; row `R3.pole`). As `bp_field`, with
`b ≠ 1`, which excludes `p = 0`. -/
theorem bp_field_count0 {z : ℕ} (hz : z = 0 ∨ z = 1) {m : ℕ} {α β δ : ℤ} (hm : m ≠ 0)
    (aq bq tq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : tq * m = δ)
    (ht0 : tq ≠ 0) (hC0 : Cq ≠ 0) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (ρ : K →+* ℝ)
    (hzero : z = 0) (hbne : bq ≠ 1) (hchart : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Chart z (tq : C7) (uB z (Bq : C7) (Cq : C7)) (Cq : C7)⁻¹ (emb σ (x / (1 - x)))
        ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (tq : C7))
        ((aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2)
        (((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)))
        ((tq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) -
          (1 / 2 + (tq : C7) * (Cq : C7)⁻¹ ^ 2 / 24))) :
    Module.finrank ℚ K ≤ 2 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  obtain ⟨X, hXd⟩ : ∃ X : K, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : K, Y = y / (1 - y) := ⟨_, rfl⟩
  have hl0 : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) X Y j = 0 := by
    intro j hj
    rw [hXd, hYd]
    exact hl j hj
  have hch : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Chart z (tq : C7) (uB z (Bq : C7) (Cq : C7)) (Cq : C7)⁻¹ (emb σ X)
        ((emb σ X * emb σ Y - 1) / (tq : C7))
        ((aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2)
        (((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)))
        ((tq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) -
          (1 / 2 + (tq : C7) * (Cq : C7)⁻¹ ^ 2 / 24)) := by
    intro σ
    rw [hXd, hYd]
    exact hchart σ
  rw [← hXd, ← hYd] at hl1
  rw [← hXd] at gX gX1
  rw [← hYd] at gY gY1
  have hXx : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hYy : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  -- there is an embedding
  have hpos : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
    rw [card_embeddings]
    exact Module.finrank_pos
  obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hpos
  have hX0' : X ≠ 0 := fun h => by
    have h' := gX σ0
    rw [h, map_zero (emb σ0), norm_zero] at h'
    exact zero_ne_one h'
  have hY0' : Y ≠ 0 := fun h => by
    have h' := gY σ0
    rw [h, map_zero (emb σ0), norm_zero] at h'
    exact zero_ne_one h'
  have hx0 : x ≠ 0 := fun h => hX0' (by rw [hXd, h, zero_div])
  have hy0 : y ≠ 0 := fun h => hY0' (by rw [hYd, h, zero_div])
  have htC : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr ht0
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  -- the equations at the embeddings
  have L : ∀ (σ : K →ₐ[ℚ] PadicAlgCl 7) (j : ℕ),
      emb σ (lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) X Y j) =
        lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) j := by
    intro σ j
    rw [map_lam (emb σ)]
    rw [map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have h1' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) 1 =
        (rq : C7) := fun σ => by rw [← L, hl1, map_ratCast (emb σ)]
  have hl' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ∀ j ∈ [2, 3, 4],
      lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) j = 0 :=
    fun σ j hj => by rw [← L, hl0 j hj, map_zero (emb σ)]
  -- an embedding is determined by `X` and `Y`
  have hx_of : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ x * (1 + emb σ X) = emb σ X := by
    intro σ
    have e : x * (1 + X) = X := by linear_combination -hXx
    have e' := congrArg (emb σ) e
    rwa [map_mul (emb σ), map_add (emb σ), map_one (emb σ)] at e'
  have hy_of : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ y * (1 + emb σ Y) = emb σ Y := by
    intro σ
    have e : y * (1 + Y) = Y := by linear_combination -hYy
    have e' := congrArg (emb σ) e
    rwa [map_mul (emb σ), map_add (emb σ), map_one (emb σ)] at e'
  have h1X0 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ X ≠ 0 := fun σ h => by
    have := (hch σ).h1X
    rw [h, norm_zero] at this
    norm_num at this
  have h1Y0 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ Y ≠ 0 := fun σ h => by
    have := gY1 σ
    rw [map_add (emb σ), map_one (emb σ), h, norm_zero] at this
    norm_num at this
  have hinj : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7, emb σ X = emb σ' X → emb σ Y = emb σ' Y →
      σ = σ' := by
    intro σ σ' hX hY
    have ex : emb σ x = emb σ' x := by
      have h := (hx_of σ).trans (hX.trans (hx_of σ').symm)
      rw [hX] at h
      exact mul_right_cancel₀ (h1X0 σ') h
    have ey : emb σ y = emb σ' y := by
      have h := (hy_of σ).trans (hY.trans (hy_of σ').symm)
      rw [hY] at h
      exact mul_right_cancel₀ (h1Y0 σ') h
    exact embedding_ext hgen ex ey
  -- the places
  rcases bp_places_countL hz (isRat_rat aq) (isRat_rat bq) (isRat_rat tq) (isRat_rat Bq)
    (isRat_rat Cq) (isRat_rat rq) htC hCC (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ X)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ Y) h1' hl' hch hinj with hcard | ⟨hp0, -⟩
  · rw [← card_embeddings]
    exact hcard
  -- `p = 0` would give `b = 1`
  obtain ⟨-, hb0, hu0⟩ := hp0
  subst hzero
  rw [ell_zero, hu0] at hb0
  have hb1 : bq = 1 := by
    have h : ((bq : C7) - 1) / (tq : C7) = 0 := by linear_combination hb0
    rcases div_eq_zero_iff.mp h with h' | h'
    · have h'' : (bq : C7) = ((1 : ℚ) : C7) := by
        rw [Rat.cast_one]
        exact sub_eq_zero.mp h'
      exact Rat.cast_injective h''
    · exact absurd h' htC
  exact absurd hb1 hbne

/-- **At most two embeddings for the boundary pair `z = 0`**, with local units only:
`bp_field_count0` with the chart hypothesis supplied by `chart_embL`. -/
theorem bp_closed_count0 {z : ℕ} (hz : z = 0 ∨ z = 1) (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ}
    {α β δ : ℤ} (hm : Nat.Coprime 7 m) (aq bq tq Bq Cq rq : ℚ) (haq : aq * m = α)
    (hbq : bq * m = β) (hdq : tq * m = δ) (ht0 : tq ≠ 0) (hC0 : Cq ≠ 0) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x) (ρ : K →+* ℝ)
    (hzero : z = 0) (hbne : bq ≠ 1) (ht : ‖(tq : C7)‖ < 1) (hu : ‖uB z (Bq : C7) (Cq : C7)‖ < 1) (hτ : ‖(Cq : C7)⁻¹‖ < 1)
    (hea : ‖(aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2‖ < 1)
    (heb : ‖((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7))‖ < 1) :
    Module.finrank ℚ K ≤ 2 := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  exact bp_field_count0 hz hm0 aq bq tq Bq Cq rq haq hbq hdq ht0 hC0 hgen hx1 hy1 E1 E2 hl1 hl
    gX gX1 gY gY1 ρ hzero hbne fun σ => chart_embL hz hdeg hm aq bq tq Bq Cq rq haq hbq hdq ht0
      hC0 hx1 hy1 E1 E2 hl1 hl gX gX1 gY gY1 hxi ht hu hτ hea heb σ


end Field

end Places

end NahmDR.BP
