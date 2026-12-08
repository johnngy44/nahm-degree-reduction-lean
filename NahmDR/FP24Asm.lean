import NahmDR.FP24Uniq
import NahmDR.FP24Root

/-!
# The five flat pairs: the places over `ℂ₇`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 24.5 and
Section 24.20, at the level of the places (points of `ℂ₇`), for a flat pair `z̄ = c ∈ {1, …, 5}`.

* `Chart`: a place of the controlled chart: `X`, `1 + X` and `X − ℓ` are units (`ℓ = u + c`; the
  last condition excludes the deep endpoint), and `t, u, τ`, `Q = (XY − 1)/t`, `εa`, `εb` are in
  the open unit disc. Nothing is assumed on `εR = tτ²r − 1/2`.
* `Chart.eR_le`: the first equation forces `‖εR‖ ≤ max(‖Q‖, ‖εa‖, ‖εb‖, ‖τ‖)` ("the first
  coefficient forces `R = 1/2`"): the equation is affine in `εR` with the unit coefficient
  `X³ δ³`, and at `εR = 0` it is at most the first-order variables (`Place.local_approx`,
  `Place.main_le`).
* `Chart.Q_le`: the normal variable is at most the direction (`normal_dominant`).
* `Frame`: the size `s` and the direction `η` of the rational vector `p = (εa, εb, εR, τ) ≠ 0`
  (`exists_frame`, from `BP.exists_dir`). For a frame and places of the chart where the four
  equations vanish:
  - `Frame.residue`: the residue of `X` is in `𝔽₇` (`residue_root`, `root_nat`);
  - `Frame.unique`: two places with the same residue of `X` coincide (`lift_unique`);
  - `Frame.kernel`: if `‖Q‖ < s` (the extra Nahm order), then `(c, X̄) = (2, 4)` or `(4, 2)`
    (`row_zero` with `w = 0`, `ker_cases`);
  - `Frame.kernel_unique`: so two places with the extra order coincide.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.BP

namespace NahmDR.FP

/-! ## Small tools -/

theorem le_one_of_congr {a b : C7} (h : ‖a - b‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact nle_add' h.le hb

theorem nle_of_sub {a b : C7} {r : ℝ} (h1 : ‖a - b‖ ≤ r) (h2 : ‖b‖ ≤ r) : ‖a‖ ≤ r := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact nle_add' h1 h2

theorem nle_mul_r {a b : C7} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ r := by
  rw [mul_comm]
  exact nle_mul1 hb ha

theorem one_add_six {R : Type*} [CommRing R] [CharP R 7] : (1 : R) + ((6 : ℕ) : R) = 0 := by
  have h7 : ((7 : ℕ) : R) = 0 := CharP.cast_eq_zero R 7
  have e : (1 : R) + ((6 : ℕ) : R) = ((7 : ℕ) : R) := by norm_num
  rw [e, h7]

/-- The residue of `X` at the two kernels of Section 24.20: `4` for `c = 2`, `2` for `c = 4`. -/
def kerRes (z : ℕ) : ℕ := if z = 2 then 4 else 2

/-! ## The size of an equation at a place -/

section PlaceFacts

variable {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}

/-- `δ = 𝔇/t` is a unit at a place. -/
theorem Place.dl_norm (P : Place z t u τ X Q ea eb eR μ s) : ‖dl z t u X Q ea eb‖ = 1 := by
  have e : dl z t u X Q ea eb = dl z t u X 0 0 0 + (dl z t u X Q ea eb - dl z t u X 0 0 0) := by
    ring
  have hlt : ‖dl z t u X Q ea eb - dl z t u X 0 0 0‖ < ‖dl z t u X 0 0 0‖ := by
    rw [P.dl_base_norm]
    exact lt_of_le_of_lt P.dl_sub_le (lt_of_le_of_lt P.hsμ P.hμ1)
  rw [e, FlatExtra.nadd_of_lt hlt, P.dl_base_norm]

/-- **The main part of an equation at a place is at most `s`.** -/
theorem Place.main_le (P : Place z t u τ X Q ea eb eR μ s) {i : ℕ} (hi : i ≤ 3)
    (hz : z ∈ [1, 2, 3, 4, 5]) :
    ‖τ * (X ^ (4 * (i + 1)))⁻¹ * eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) +
      eval (wL z t u τ X Q ea eb eR) (linEF z i (KA (i + 1))).1‖ ≤ s := by
  obtain ⟨r5, r6, r7, r8, rK⟩ := res_of (z := z) hi hz
  have hwL : ∀ k, ‖wL z t u τ X Q ea eb eR k‖ ≤ 1 := fun k =>
    (P.wL_le k).trans (sigL_le_one P.hsμ P.hμ1.le k)
  have hXi : wL z t u τ X Q ea eb eR 0 * wL z t u τ X Q ea eb eR 1 = 1 := mul_inv_cancel₀ P.hX0
  have c5 := res_lin_congr hwL hXi z 5 _ _ r5
  have c6 := res_lin_congr hwL hXi z 6 _ _ r6
  have c7 := res_lin_congr hwL hXi z 7 _ _ r7
  have c8 := res_lin_congr hwL hXi z 8 _ _ r8
  have cK := res_K_congr (w := wB z t u τ X) P.wB_le z i _ rK
  have e3 : wB z t u τ X 3 = X := rfl
  rw [wL0] at c5 c6 c7 c8
  rw [e3] at cK
  have hX1 : ‖X‖ ≤ 1 := le_of_eq P.hX
  have hA : ∀ (n : ℕ) (l : List ℤ), ‖X ^ n * hornerVal X l‖ ≤ 1 := fun n l =>
    nle_mul1 (le_of_eq (by rw [norm_pow, P.hX, one_pow])) (UFlat.hornerVal_le hX1 l)
  have k5 := le_one_of_congr c5 (hA _ _)
  have k6 := le_one_of_congr c6 (hA _ _)
  have k7 := le_one_of_congr c7 (hA _ _)
  have k8 := le_one_of_congr c8 (hA _ _)
  have kK := le_one_of_congr cK (hA _ _)
  have hedeg : ∀ m ∈ (linEF z i (KA (i + 1))).1, edeg m.1 = 1 := by
    intro m hm
    rw [linE_fst] at hm
    simpa using (List.mem_filter.mp hm).2
  rw [eval_split4 (wL z t u τ X Q ea eb eR) _ hedeg, wL5, wL6, wL7, wL8]
  have hX4 : ‖(X ^ (4 * (i + 1)))⁻¹‖ ≤ 1 :=
    le_of_eq (by rw [norm_inv, norm_pow, P.hX, one_pow, inv_one])
  refine nle_add' (nle_mul_r (nle_mul_r P.hτs hX4) kK) ?_
  exact nle_add' (nle_add' (nle_add' (nle_mul_r P.hQ k5) (nle_mul_r P.hea k6))
    (nle_mul_r P.heb k7)) (nle_mul_r P.heR k8)

/-- The first equation is affine in `εR`. -/
theorem eqn_eR (z : ℕ) (t u τ X Q ea eb eR : C7) :
    Eqn z 0 t u τ X Q ea eb eR =
      Eqn z 0 t u τ X Q ea eb 0 - eR * (X ^ 3 * (hP z t u X Q ea eb / t) ^ 3) := by
  unfold Eqn
  rw [if_pos rfl, if_pos rfl]
  ring

end PlaceFacts

/-! ## The controlled chart -/

/-- **A place of the controlled chart** of a flat pair: `X`, `1 + X`, `X − ℓ` are units, and the
parameters `t, u, τ`, the first-order variables `εa`, `εb` and `Q = (XY − 1)/t` are in the open
unit disc. -/
structure Chart (z : ℕ) (t u τ X Q ea eb : C7) : Prop where
  hX : ‖X‖ = 1
  h1X : ‖1 + X‖ = 1
  hXl : ‖X - ell z u‖ = 1
  ht0 : t ≠ 0
  hτ0 : τ ≠ 0
  ht : ‖t‖ < 1
  hu : ‖u‖ < 1
  hτ : ‖τ‖ < 1
  hQ : ‖Q‖ < 1
  hea : ‖ea‖ < 1
  heb : ‖eb‖ < 1

namespace Chart

variable {z : ℕ} {t u τ X Q ea eb : C7} (C : Chart z t u τ X Q ea eb)
include C

/-- A place of the chart is a `Place` of every size `s < 1` bounding `Q` and `p`. -/
theorem place {eR : C7} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hQ : ‖Q‖ ≤ s) (ha : ‖ea‖ ≤ s)
    (hb : ‖eb‖ ≤ s) (hR : ‖eR‖ ≤ s) (hρ : ‖τ‖ ≤ s) :
    Place z t u τ X Q ea eb eR (max (max ‖t‖ ‖u‖) (max ‖τ‖ s)) s where
  hX := C.hX
  hXl := C.hXl
  ht0 := C.ht0
  hτ0 := C.hτ0
  ht := (le_max_left _ _).trans (le_max_left _ _)
  hu := (le_max_right _ _).trans (le_max_left _ _)
  hτ := (le_max_left _ _).trans (le_max_right _ _)
  hQ := hQ
  hea := ha
  heb := hb
  heR := hR
  hτs := hρ
  hs0 := hs0
  hsμ := (le_max_right _ _).trans (le_max_right _ _)
  hμ1 := max_lt (max_lt C.ht C.hu) (max_lt C.hτ hs1)

/-- **The first coefficient forces `R = 1/2`**: `εR` is at most the other first-order
variables. -/
theorem eR_le (hz : z ∈ [1, 2, 3, 4, 5]) {eR : C7} (hE : Eqn z 0 t u τ X Q ea eb eR = 0)
    {s : ℝ} (hs1 : s < 1) (hQ : ‖Q‖ ≤ s) (ha : ‖ea‖ ≤ s) (hb : ‖eb‖ ≤ s) (hρ : ‖τ‖ ≤ s) :
    ‖eR‖ ≤ s := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hQ
  have P := C.place (eR := 0) hs0 hs1 hQ ha hb (by rw [norm_zero]; exact hs0) hρ
  have hloc := P.local_approx (i := 0) (by norm_num) hz
  have hmain := P.main_le (i := 0) (by norm_num) hz
  have h0 : ‖Eqn z 0 t u τ X Q ea eb 0‖ ≤ s :=
    nle_of_sub (hloc.trans (mul_le_of_le_one_left hs0 P.hμ1.le)) hmain
  have hU : ‖X ^ 3 * (hP z t u X Q ea eb / t) ^ 3‖ = 1 := by
    rw [hP_eq P.hX0, mul_div_cancel_left₀ _ P.ht0, norm_mul, norm_pow, norm_pow, P.hX, P.dl_norm]
    norm_num
  have e := eqn_eR z t u τ X Q ea eb eR
  rw [hE] at e
  have e2 : eR * (X ^ 3 * (hP z t u X Q ea eb / t) ^ 3) = Eqn z 0 t u τ X Q ea eb 0 := by
    linear_combination e
  have e3 := congrArg norm e2
  rw [norm_mul, hU, mul_one] at e3
  rw [e3]
  exact h0

/-- **The normal variable is at most the direction** ("a unit normal derivative forces
`v(δ − g) ≥ ν`"). -/
theorem Q_le (hz : z ∈ [1, 2, 3, 4, 5]) {eR : C7} (hE : Eqn z 0 t u τ X Q ea eb eR = 0)
    {s : ℝ} (ha : ‖ea‖ ≤ s) (hb : ‖eb‖ ≤ s) (hR : ‖eR‖ ≤ s) (hρ : ‖τ‖ ≤ s) : ‖Q‖ ≤ s := by
  by_contra hcon
  have hlt : s < ‖Q‖ := not_le.mp hcon
  have hs0 : 0 ≤ s := (norm_nonneg _).trans ha
  have P := C.place (eR := eR) (s := ‖Q‖) (norm_nonneg _) C.hQ le_rfl (ha.trans hlt.le)
    (hb.trans hlt.le) (hR.trans hlt.le) (hρ.trans hlt.le)
  exact normal_dominant P hz hE (lt_of_le_of_lt hs0 hlt) rfl (lt_of_le_of_lt ha hlt)
    (lt_of_le_of_lt hb hlt) (lt_of_le_of_lt hR hlt) (lt_of_le_of_lt hρ hlt)

/-- `εR` is in the open unit disc. -/
theorem eR_lt (hz : z ∈ [1, 2, 3, 4, 5]) {eR : C7} (hE : Eqn z 0 t u τ X Q ea eb eR = 0) :
    ‖eR‖ < 1 := by
  have h := C.eR_le hz hE (s := max (max ‖Q‖ ‖ea‖) (max ‖eb‖ ‖τ‖))
    (max_lt (max_lt C.hQ C.hea) (max_lt C.heb C.hτ))
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  exact lt_of_le_of_lt h (max_lt (max_lt C.hQ C.hea) (max_lt C.heb C.hτ))

end Chart

/-! ## The direction of the transverse vector -/

/-- The size `s` and the direction `c · η` of the transverse vector `p = (εa, εb, εR, τ)`. -/
structure Frame (ea eb eR τ : C7) (s : ℝ) (c : C7) (η0 η1 η2 η3 : ℕ) : Prop where
  hs0 : 0 < s
  hs1 : s < 1
  la : ‖ea‖ ≤ s
  lb : ‖eb‖ ≤ s
  lR : ‖eR‖ ≤ s
  lρ : ‖τ‖ ≤ s
  hc : ‖c‖ = s
  hη : [η0, η1, η2, η3] ∈ dirsB
  ha : ‖ea - c * (η0 : C7)‖ < s
  hb : ‖eb - c * (η1 : C7)‖ < s
  hR : ‖eR - c * (η2 : C7)‖ < s
  hρ : ‖τ - c * (η3 : C7)‖ < s

/-- **The frame of a rational transverse vector** (`τ ≠ 0`, so `p ≠ 0`). -/
theorem exists_frame {ea eb eR τ : C7} (ra : Lemma223.IsRat ea) (rb : Lemma223.IsRat eb)
    (rR : Lemma223.IsRat eR) (rρ : Lemma223.IsRat τ) (hτ0 : τ ≠ 0) (na : ‖ea‖ < 1)
    (nb : ‖eb‖ < 1) (nR : ‖eR‖ < 1) (nρ : ‖τ‖ < 1) :
    ∃ (s : ℝ) (c : C7) (η0 η1 η2 η3 : ℕ), Frame ea eb eR τ s c η0 η1 η2 η3 := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max (max ‖ea‖ ‖eb‖) (max ‖eR‖ ‖τ‖) := ⟨_, rfl⟩
  have la : ‖ea‖ ≤ s := by
    rw [hs]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have lb : ‖eb‖ ≤ s := by
    rw [hs]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have lR : ‖eR‖ ≤ s := by
    rw [hs]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have lρ : ‖τ‖ ≤ s := by
    rw [hs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hmax : ‖ea‖ = s ∨ ‖eb‖ = s ∨ ‖eR‖ = s ∨ ‖τ‖ = s := by
    rcases max_choice (max ‖ea‖ ‖eb‖) (max ‖eR‖ ‖τ‖) with h | h
    · rcases max_choice ‖ea‖ ‖eb‖ with h' | h'
      · exact Or.inl (by rw [hs, h, h'])
      · exact Or.inr (Or.inl (by rw [hs, h, h']))
    · rcases max_choice ‖eR‖ ‖τ‖ with h' | h'
      · exact Or.inr (Or.inr (Or.inl (by rw [hs, h, h'])))
      · exact Or.inr (Or.inr (Or.inr (by rw [hs, h, h'])))
  have hs0 : 0 < s := lt_of_lt_of_le (norm_pos_iff.mpr hτ0) lρ
  have hs1 : s < 1 := by
    rw [hs]
    exact max_lt (max_lt na nb) (max_lt nR nρ)
  obtain ⟨c, η0, η1, η2, η3, hc, hη, ha, hb, hR, hρ⟩ :=
    exists_dir ra rb rR rρ hs0 la lb lR lρ hmax
  exact ⟨s, c, η0, η1, η2, η3, ⟨hs0, hs1, la, lb, lR, lρ, hc, hη, ha, hb, hR, hρ⟩⟩

/-- An element of the unit disc whose residue is a natural number. The coercions are rewritten
explicitly (`coe_oc`, `coe_natCast`), so that no unification has to unfold a cast in `C7`. -/
theorem norm_sub_nat {X : C7} (hX1 : ‖X‖ ≤ 1) {n : ℕ} (e : res (oc X hX1) = (n : k7)) :
    ‖X - (n : C7)‖ < 1 := by
  have e1 : res ((n : ℕ) : O7) = (n : k7) := map_natCast res n
  have e2 : res (oc X hX1) = res ((n : ℕ) : O7) := e.trans e1.symm
  have h : ‖((oc X hX1 : O7) : C7) - (((n : ℕ) : O7) : C7)‖ < 1 := res_eq.mp e2
  rw [coe_oc, coe_natCast] at h
  exact h

namespace Frame

variable {z : ℕ} {t u τ ea eb eR : C7} {s : ℝ} {c : C7} {η0 η1 η2 η3 : ℕ}
  (F : Frame ea eb eR τ s c η0 η1 η2 η3)
include F

/-- The place of the size of the direction. -/
theorem place {X Q : C7} (hz : z ∈ [1, 2, 3, 4, 5]) (C : Chart z t u τ X Q ea eb)
    (hE : Eqn z 0 t u τ X Q ea eb eR = 0) :
    Place z t u τ X Q ea eb eR (max (max ‖t‖ ‖u‖) (max ‖τ‖ s)) s :=
  C.place F.hs0.le F.hs1 (C.Q_le hz hE F.la F.lb F.lR F.lρ) F.la F.lb F.lR F.lρ

set_option maxHeartbeats 400000 in
/-- **The residue of `X` is in `𝔽₇`** (Theorem 24.5: "those points are rational over `𝔽₇`"). -/
theorem residue {X Q : C7} (hz : z ∈ [1, 2, 3, 4, 5]) (C : Chart z t u τ X Q ea eb)
    (hE : ∀ i, i ≤ 3 → Eqn z i t u τ X Q ea eb eR = 0) :
    ∃ n : ℕ, n < 7 ∧ ‖X - (n : C7)‖ < 1 := by
  have P := F.place hz C (hE 0 (by norm_num))
  have hX1 : ‖X‖ ≤ 1 := le_of_eq C.hX
  have hroot : fev (suppOfF z [η0, η1, η2, η3]).1.2.2.2 (res (oc X hX1)) = 0 :=
    residue_root P hz hE F.hs0 F.hc F.hη F.ha F.hb F.hR F.hρ C.h1X rfl
  obtain ⟨n, hn, e⟩ := root_nat hz F.hη hroot
  exact ⟨n, hn, norm_sub_nat hX1 e⟩

/-- **Uniqueness of the place over a residue** (Theorem 24.5: "a unique unramified lift at each
residue point"). -/
theorem unique {X Q X' Q' : C7} (hz : z ∈ [1, 2, 3, 4, 5]) (C : Chart z t u τ X Q ea eb)
    (C' : Chart z t u τ X' Q' ea eb) (hE : ∀ i, i ≤ 3 → Eqn z i t u τ X Q ea eb eR = 0)
    (hE' : ∀ i, i ≤ 3 → Eqn z i t u τ X' Q' ea eb eR = 0) (hXX : ‖X' - X‖ < 1) :
    X' = X ∧ Q' = Q :=
  lift_unique (F.place hz C (hE 0 (by norm_num))) (F.place hz C' (hE' 0 (by norm_num))) hz hE
    hE' F.hs0 F.hc F.hη F.ha F.hb F.hR F.hρ C.h1X hXX

/-- **The extra Nahm order leaves only the two kernels** (Section 24.20): if `‖Q‖ < s`, the
reduced rows are `L̄ᵢ(η)(X̄) = 0`, so `(c, X̄) = (2, 4)` or `(4, 2)`. -/
theorem kernel {X Q : C7} (hz : z ∈ [1, 2, 3, 4, 5]) (C : Chart z t u τ X Q ea eb)
    (hE : ∀ i, i ≤ 3 → Eqn z i t u τ X Q ea eb eR = 0) (hQ : ‖Q‖ < s) :
    ‖X - (kerRes z : C7)‖ < 1 := by
  have P := F.place hz C (hE 0 (by norm_num))
  have hX1 : ‖X‖ ≤ 1 := le_of_eq C.hX
  have hq : ‖Q / c‖ ≤ 1 := by
    rw [norm_div, F.hc]
    exact (div_le_one F.hs0).mpr hQ.le
  have hq0 : res (oc (Q / c) hq) = 0 := by
    refine res_eq_zero.mpr ?_
    show ‖Q / c‖ < 1
    rw [norm_div, F.hc]
    exact (div_lt_one F.hs0).mpr hQ
  obtain ⟨n, hn, hXn⟩ := F.residue hz C hE
  have hres0 : res (oc X hX1) = res ((n : ℕ) : O7) := res_eq.mpr hXn
  have hres : res (oc X hX1) = (n : k7) := hres0.trans (map_natCast res n)
  have hrow : ∀ i, i < 4 → fev (rowLF z i [η0, η1, η2, η3]) ((n : ℕ) : k7) = 0 := by
    intro i hi
    have h := row_zero P (i := i) (by omega) hz (hE i (by omega)) F.hs0 F.hc F.ha F.hb F.hR
      F.hρ (XO := oc X hX1) (qO := oc (Q / c) hq) rfl rfl
    rw [hq0, mul_zero, zero_add, hres] at h
    exact h
  have hk := kerAt_of_rows (R := k7) hrow
  -- the residue is not `0`, `−1`, `c`
  have hx0 : res (oc X hX1) ≠ 0 := res_unit (z := oc X hX1) C.hX
  have hx1 : 1 + res (oc X hX1) ≠ 0 := one_add_res_ne (XO := oc X hX1) rfl C.h1X
  have hxz : res (oc X hX1) - (z : k7) ≠ 0 := res_sub_ne P (XO := oc X hX1) rfl
  rw [hres] at hx0 hx1 hxz
  have h0 : n ≠ 0 := fun h => hx0 (by rw [h, Nat.cast_zero])
  have h6 : n ≠ 6 := fun h => hx1 (by rw [h]; exact one_add_six)
  have hnz : n ≠ z := fun h => hxz (by rw [h, sub_self])
  rcases ker_cases hz F.hη hn h0 h6 hnz hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2] at hXn
    unfold kerRes
    rw [if_pos e1]
    exact hXn
  · have hz2 : ¬ z = 2 := by omega
    rw [e2] at hXn
    unfold kerRes
    rw [if_neg hz2]
    exact hXn

/-- **Two places with the extra order coincide.** -/
theorem kernel_unique {X Q X' Q' : C7} (hz : z ∈ [1, 2, 3, 4, 5])
    (C : Chart z t u τ X Q ea eb) (C' : Chart z t u τ X' Q' ea eb)
    (hE : ∀ i, i ≤ 3 → Eqn z i t u τ X Q ea eb eR = 0)
    (hE' : ∀ i, i ≤ 3 → Eqn z i t u τ X' Q' ea eb eR = 0) (hQ : ‖Q‖ < s) (hQ' : ‖Q'‖ < s) :
    X' = X ∧ Q' = Q := by
  have h1 := F.kernel hz C hE hQ
  have h2 := F.kernel hz C' hE' hQ'
  refine F.unique hz C C' hE hE' ?_
  have e : X' - X = (X' - (kerRes z : C7)) - (X - (kerRes z : C7)) := by ring
  rw [e]
  exact slt_sub h2 h1

end Frame

end NahmDR.FP
