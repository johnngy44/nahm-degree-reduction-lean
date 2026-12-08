import NahmDR.BP24Uniq
import NahmDR.Asm22

/-!
# The boundary pairs: the whole-field norms

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.19: "The
rational vector `p` has one common reduced projective direction for all those places. Thus the
supports in Lemma 24.7 bound the entire decomposition of `K` at seven … Both `X` and `X + 1` are
global units; consequently their rational norms belong to `{1, −1}`."

* `Chart`: the facts at a place of the controlled chart, without sizes; `Chart.Q_le`: the normal
  variable is at most the direction (`normal_dominant`), so the place is a `Place` of the size
  of `p` (`Chart.place`); `Chart.Q_zero`: `p = 0` forces `Q = 0`.
* `bp_core`: **no field for `p ≠ 0`.** The places are indexed by `ι`; different places have
  different `(X, Q)`; the products of `X` and `1 + X` over the places (the norms) are `±1`. Then
  there is no place: by `residue_root` and `lift_unique` the residues of `X` are distinct roots
  of the support `S_η`, which is a nonzero constant, linear, or one of the two quadratics
  (`simpleChk_ok`), and
  - one place: `X = ±1` and `1 + X = ±1`, impossible;
  - two places (`S_η` quadratic): the residues `r, r'` have `r r' = ±1` and
    `(1 + r)(1 + r') = ±1`, excluded by `quadOK`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22

namespace NahmDR.BP

/-! ## Roots of the supports -/

section Roots

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

theorem cast_mod_zero {n : ℕ} (h : (n : R) = 0) : n % 7 = 0 :=
  Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff R 7 n).mp h)

theorem fev1 (s0 : ℕ) (x : R) : fev [s0] x = (s0 : R) := by
  rw [fev_cons, fev_nil, mul_zero, add_zero]

theorem fev2 (s0 s1 : ℕ) (x : R) : fev [s0, s1] x = (s0 : R) + x * (s1 : R) := by
  rw [fev_cons, fev1]

theorem fev3 (s0 s1 s2 : ℕ) (x : R) :
    fev [s0, s1, s2] x = (s0 : R) + x * ((s1 : R) + x * (s2 : R)) := by
  rw [fev_cons, fev2]

/-- A linear support has one root. -/
theorem lin_root_unique {s0 s1 : ℕ} (h1 : ¬ s1 % 7 = 0) {x y : R} (hx : fev [s0, s1] x = 0)
    (hy : fev [s0, s1] y = 0) : x = y := by
  rw [fev2] at hx hy
  have h : (x - y) * (s1 : R) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.mp h with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' (cast_ne_zero_of h1)

/-- Two distinct roots of a quadratic support. -/
theorem quad_vieta {s0 s1 s2 : ℕ} {x y : R} (hx : fev [s0, s1, s2] x = 0)
    (hy : fev [s0, s1, s2] y = 0) (hxy : x ≠ y) :
    (s1 : R) + (s2 : R) * (x + y) = 0 ∧ (s0 : R) = (s2 : R) * (x * y) := by
  rw [fev3] at hx hy
  have h : (x - y) * ((s1 : R) + (s2 : R) * (x + y)) = 0 := by linear_combination hx - hy
  have v1 : (s1 : R) + (s2 : R) * (x + y) = 0 :=
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)
  refine ⟨v1, ?_⟩
  linear_combination hx - x * v1

/-- A quadratic support with nonzero discriminant has at most two roots. -/
theorem quad_three {s0 s1 s2 : ℕ} (hd : ¬ (s1 * s1 + 3 * (s0 * s2)) % 7 = 0) {x y w : R}
    (hx : fev [s0, s1, s2] x = 0) (hy : fev [s0, s1, s2] y = 0) (hw : fev [s0, s1, s2] w = 0)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) : False := by
  obtain ⟨v1, -⟩ := quad_vieta hx hy hxy
  obtain ⟨v2, -⟩ := quad_vieta hx hw hxw
  have h : (s2 : R) * (y - w) = 0 := by linear_combination v1 - v2
  have h2 : (s2 : R) = 0 := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hyw)
  have h1 : (s1 : R) = 0 := by
    rw [h2, zero_mul, add_zero] at v1
    exact v1
  refine cast_ne_zero_of (R := R) hd ?_
  push_cast
  rw [h1, h2]
  ring

/-- **The norm obstruction.** Two distinct roots `r, r'` of a quadratic support do not have both
`r r' = ±1` and `(1 + r)(1 + r') = ±1`. -/
theorem quad_norms {s0 s1 s2 : ℕ} (hq : quadOK s0 s1 s2 = true) {x y : R}
    (hx : fev [s0, s1, s2] x = 0) (hy : fev [s0, s1, s2] y = 0) (hxy : x ≠ y)
    (h1 : x * y = 1 ∨ x * y = -1) (h2 : (1 + x) * (1 + y) = 1 ∨ (1 + x) * (1 + y) = -1) :
    False := by
  obtain ⟨v1, v2⟩ := quad_vieta hx hy hxy
  have h7 : (7 : R) = 0 := seven_eq_zero
  have c1 : (s0 + 6 * s2) % 7 = 0 ∨ (s0 + s2) % 7 = 0 := by
    rcases h1 with h | h
    · left
      refine cast_mod_zero (R := R) ?_
      push_cast
      linear_combination v2 + (s2 : R) * h + (s2 : R) * h7
    · right
      refine cast_mod_zero (R := R) ?_
      push_cast
      linear_combination v2 + (s2 : R) * h
  have c2 : (s0 + 6 * s1) % 7 = 0 ∨ (s0 + 6 * s1 + 2 * s2) % 7 = 0 := by
    rcases h2 with h | h
    · left
      refine cast_mod_zero (R := R) ?_
      push_cast
      linear_combination v2 - v1 + (s2 : R) * h + (s1 : R) * h7
    · right
      refine cast_mod_zero (R := R) ?_
      push_cast
      linear_combination v2 - v1 + (s2 : R) * h + (s1 : R) * h7
  have hA : ((s0 + 6 * s2) % 7 == 0 || (s0 + s2) % 7 == 0) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact c1
  have hB : ((s0 + 6 * s1) % 7 == 0 || (s0 + 6 * s1 + 2 * s2) % 7 == 0) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact c2
  unfold quadOK at hq
  rw [hA, hB] at hq
  exact absurd hq (by decide)

end Roots

/-! ## The controlled chart -/

/-- **A place of the controlled chart** of a boundary pair: `X`, `1 + X` are units, the
parameters `t, u, τ`, the first-order variables and `Q = (XY − 1)/t` are in the open unit
disc. -/
structure Chart (z : ℕ) (t u τ X Q ea eb eR : C7) : Prop where
  hX : ‖X‖ = 1
  h1X : ‖1 + X‖ = 1
  ht0 : t ≠ 0
  hτ0 : τ ≠ 0
  ht : ‖t‖ < 1
  hu : ‖u‖ < 1
  hτ : ‖τ‖ < 1
  hQ : ‖Q‖ < 1
  hea : ‖ea‖ < 1
  heb : ‖eb‖ < 1
  heR : ‖eR‖ < 1

namespace Chart

variable {z : ℕ} {t u τ X Q ea eb eR : C7} (C : Chart z t u τ X Q ea eb eR)
include C

theorem hXl (hz : z = 0 ∨ z = 1) : ‖X - ell z u‖ = 1 := by
  rcases hz with rfl | rfl
  · have e0 : ell 0 u = u := by simp [ell]
    have e : X - u - X = -u := by ring
    have h : ‖X - u - X‖ < ‖X‖ := by
      rw [e, norm_neg, C.hX]
      exact C.hu
    rw [e0, UCensus.norm_eq_of_sub_lt h]
    exact C.hX
  · have e1 : ell 1 u = u - 1 := by simp [ell]
    have e : X - (u - 1) - (1 + X) = -u := by ring
    have h : ‖X - (u - 1) - (1 + X)‖ < ‖1 + X‖ := by
      rw [e, norm_neg, C.h1X]
      exact C.hu
    rw [e1, UCensus.norm_eq_of_sub_lt h]
    exact C.h1X

theorem huτ : ‖u * τ‖ < 1 := by
  rw [norm_mul]
  calc ‖u‖ * ‖τ‖ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left C.hτ.le (norm_nonneg _)
    _ = ‖u‖ := mul_one _
    _ < 1 := C.hu

/-- A place of the chart is a `Place` of every size `s < 1` bounding `Q` and `p`. -/
theorem place (hz : z = 0 ∨ z = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hQ : ‖Q‖ ≤ s)
    (ha : ‖ea‖ ≤ s) (hb : ‖eb‖ ≤ s) (hR : ‖eR‖ ≤ s) (hρ : ‖u * τ‖ ≤ s) :
    Place z t u τ X Q ea eb eR (max (max ‖t‖ ‖u‖) (max ‖τ‖ s)) s where
  hX := C.hX
  hXl := C.hXl hz
  ht0 := C.ht0
  hτ0 := C.hτ0
  ht := (le_max_left _ _).trans (le_max_left _ _)
  hu := (le_max_right _ _).trans (le_max_left _ _)
  hτ := (le_max_left _ _).trans (le_max_right _ _)
  hQ := hQ
  hea := ha
  heb := hb
  heR := hR
  huτ := hρ
  hs0 := hs0
  hsμ := (le_max_right _ _).trans (le_max_right _ _)
  hμ1 := max_lt (max_lt C.ht C.hu) (max_lt C.hτ hs1)

/-- **The normal variable is at most the direction** (Lemma 24.7: "a unit normal derivative
forces `v(q) ≥ ν`"). -/
theorem Q_le (hz : z = 0 ∨ z = 1) (hE : Eqn z 0 t u τ X Q ea eb eR = 0) {s : ℝ}
    (ha : ‖ea‖ ≤ s) (hb : ‖eb‖ ≤ s) (hR : ‖eR‖ ≤ s) (hρ : ‖u * τ‖ ≤ s) : ‖Q‖ ≤ s := by
  by_contra hcon
  have hlt : s < ‖Q‖ := not_le.mp hcon
  have hs0 : 0 ≤ s := (norm_nonneg _).trans ha
  have P := C.place hz (s := ‖Q‖) (norm_nonneg _) C.hQ le_rfl (ha.trans hlt.le)
    (hb.trans hlt.le) (hR.trans hlt.le) (hρ.trans hlt.le)
  exact normal_dominant P hz hE (lt_of_le_of_lt hs0 hlt) rfl (lt_of_le_of_lt ha hlt)
    (lt_of_le_of_lt hb hlt) (lt_of_le_of_lt hR hlt) (lt_of_le_of_lt hρ hlt) C.h1X

/-- `p = 0` forces `Q = 0`, i.e. `XY = 1`. -/
theorem Q_zero (hz : z = 0 ∨ z = 1) (hE : Eqn z 0 t u τ X Q ea eb eR = 0) (ha : ea = 0)
    (hb : eb = 0) (hR : eR = 0) (hρ : u * τ = 0) : Q = 0 := by
  have h0 : ∀ w : C7, w = 0 → ‖w‖ ≤ (0 : ℝ) := fun w hw => le_of_eq (by rw [hw, norm_zero])
  exact norm_le_zero_iff.mp (C.Q_le hz hE (h0 _ ha) (h0 _ hb) (h0 _ hR) (h0 _ hρ))

end Chart

/-! ## Residues of products -/

theorem res_one_add {X : C7} (hX : ‖X‖ ≤ 1) (h1 : ‖1 + X‖ ≤ 1) :
    res (oc (1 + X) h1) = 1 + res (oc X hX) := by
  have e : oc (1 + X) h1 = 1 + oc X hX := oc_ext rfl
  rw [e, RingHom.map_add res, RingHom.map_one res]

theorem res_mul_pm {a b : O7} (h : (a : C7) * (b : C7) = 1 ∨ (a : C7) * (b : C7) = -1) :
    res a * res b = 1 ∨ res a * res b = -1 := by
  rcases h with h | h
  · left
    have e2 : ((a * b : O7) : C7) = ((1 : O7) : C7) := h
    have e : a * b = 1 := oc_ext e2
    rw [← RingHom.map_mul res, e, RingHom.map_one res]
  · right
    have e2 : ((a * b : O7) : C7) = ((-1 : O7) : C7) := h
    have e : a * b = -1 := oc_ext e2
    rw [← RingHom.map_mul res, e, RingHom.map_neg res, RingHom.map_one res]

/-- One place: `X = ±1` and `1 + X = ±1` is impossible. -/
theorem single_false {ι : Type*} [Fintype ι] (Xc : ι → C7) (i0 : ι) (hall : ∀ i, i = i0)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1) : False := by
  have e1 : ∏ i, Xc i = Xc i0 :=
    Finset.prod_eq_single i0 (fun i _ hi => absurd (hall i) hi)
      (fun h => absurd (Finset.mem_univ i0) h)
  have e2 : ∏ i, (1 + Xc i) = 1 + Xc i0 :=
    Finset.prod_eq_single i0 (fun i _ hi => absurd (hall i) hi)
      (fun h => absurd (Finset.mem_univ i0) h)
  rw [e1] at nX
  rw [e2] at nX1
  have h3 : (3 : C7) ≠ 0 := by norm_num
  rcases nX with h | h
  · rw [h] at nX1
    rcases nX1 with h' | h'
    · have : (1 : C7) = 0 := by linear_combination h'
      exact one_ne_zero this
    · have : (3 : C7) = 0 := by linear_combination h'
      exact h3 this
  · rw [h] at nX1
    rcases nX1 with h' | h'
    · have : (1 : C7) = 0 := by linear_combination -h'
      exact one_ne_zero this
    · have : (1 : C7) = 0 := by linear_combination h'
      exact one_ne_zero this

/-! ## No field for `p ≠ 0` -/

set_option maxHeartbeats 1000000 in
/-- **The whole-field norms exclude the supports** (Section 24.19, `p ≠ 0`). The places over
seven are indexed by `ι`, all in the controlled chart, with the four equations; different places
have different `(X, Q)`; the products of `X` and of `1 + X` over the places are `±1`. Then there
is no place. -/
theorem bp_core {ι : Type*} [Fintype ι] {z : ℕ} (hz : z = 0 ∨ z = 1) {t u τ ea eb eR : C7}
    (ra : Lemma223.IsRat ea) (rb : Lemma223.IsRat eb) (rR : Lemma223.IsRat eR)
    (rρ : Lemma223.IsRat (u * τ)) (hp : ea ≠ 0 ∨ eb ≠ 0 ∨ eR ≠ 0 ∨ u * τ ≠ 0)
    (Xc Qc : ι → C7) (hC : ∀ i, Chart z t u τ (Xc i) (Qc i) ea eb eR)
    (hE : ∀ i k, k ≤ 3 → Eqn z k t u τ (Xc i) (Qc i) ea eb eR = 0)
    (hinj : ∀ i j, Xc i = Xc j → Qc i = Qc j → i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1) : IsEmpty ι := by
  classical
  refine ⟨fun i0 => ?_⟩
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
    exact cast_ne_zero_of h0 h
  · -- linear: one place
    generalize S.getD 0 0 = s0 at e
    generalize S.getD 1 0 = s1 at e h1
    subst e
    exact single_false Xc i0 (fun i => hrinj i i0 (lin_root_unique h1 (hroot i) (hroot i0)))
      nX nX1
  · -- quadratic: one or two places
    generalize S.getD 0 0 = s0 at e hd hq
    generalize S.getD 1 0 = s1 at e hd hq
    generalize S.getD 2 0 = s2 at e hd hq
    subst e
    by_cases hsub : ∀ i, i = i0
    · exact single_false Xc i0 hsub nX nX1
    · obtain ⟨j, hj⟩ := not_forall.mp hsub
      have r0j : rr i0 ≠ rr j := fun h => hj (hrinj i0 j h).symm
      have hall : ∀ k, k = i0 ∨ k = j := by
        intro k
        by_contra hk
        have hk1 : k ≠ i0 := fun h => hk (Or.inl h)
        have hk2 : k ≠ j := fun h => hk (Or.inr h)
        exact quad_three hd (hroot i0) (hroot j) (hroot k) r0j
          (fun h => hk1 (hrinj i0 k h).symm) (fun h => hk2 (hrinj j k h).symm)
      have hne : i0 ≠ j := fun h => hj h.symm
      have e1 : ∏ i, Xc i = Xc i0 * Xc j :=
        Finset.prod_eq_mul i0 j hne
          (fun k _ hk => absurd (hall k) (not_or.mpr hk))
          (fun h => absurd (Finset.mem_univ i0) h) (fun h => absurd (Finset.mem_univ j) h)
      have e2 : ∏ i, (1 + Xc i) = (1 + Xc i0) * (1 + Xc j) :=
        Finset.prod_eq_mul i0 j hne
          (fun k _ hk => absurd (hall k) (not_or.mpr hk))
          (fun h => absurd (Finset.mem_univ i0) h) (fun h => absurd (Finset.mem_univ j) h)
      rw [e1] at nX
      rw [e2] at nX1
      have p1 : rr i0 * rr j = 1 ∨ rr i0 * rr j = -1 := by
        rw [hrr, hrr]
        exact res_mul_pm (a := oc (Xc i0) (hX1 i0)) (b := oc (Xc j) (hX1 j)) nX
      have p2 : (1 + rr i0) * (1 + rr j) = 1 ∨ (1 + rr i0) * (1 + rr j) = -1 := by
        rw [hrr, hrr, ← res_one_add (hX1 i0) (h1X1 i0), ← res_one_add (hX1 j) (h1X1 j)]
        exact res_mul_pm (a := oc (1 + Xc i0) (h1X1 i0)) (b := oc (1 + Xc j) (h1X1 j)) nX1
      exact quad_norms hq (hroot i0) (hroot j) r0j p1 p2

end NahmDR.BP
