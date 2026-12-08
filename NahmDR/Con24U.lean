import NahmDR.Con24UData
import NahmDR.Con24
import NahmDR.Ent24Two

/-!
# The conic chart: unique places over a residue point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. In the
chart `a = tα`, `b = 1 + tβ`, `d = tγ`, `D = tδ`:

* `fEx_val`: `t^{2j} Fⱼ(h, δ) = h^{3j} Ψⱼ` exactly (`j = 1, 2`);
* `conic_unique`: two points with `Ψ₁ = r D³`, `Ψ₂ = 0`, `h, h′ ≠ 0`, `δ, δ′ ≠ 0`, at which the
  minor `Q^h₁ Q^δ₂ − Q^h₂ Q^δ₁` of the divided differences does not vanish, coincide. Both
  equations vanish at both points and their differences are `(h − h′) Q^hⱼ + (δ − δ′) Q^δⱼ`,
  so Cramer's rule gives `h = h′` and `δ = δ′`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.Cusp24

namespace NahmDR.Con24

/-! ## Facts of the check -/

theorem u_facts :
    fChk 1 (Wt22.chartN 1) = true ∧ fChk 2 (Wt22.chartN 2) = true ∧ ddG gOne = true ∧
      ddG gTwo = true := by
  have h := uChk_ok
  unfold uChk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## Lowering an exponent -/

theorem eval_lowerV {R : Type*} [Field R] [CharZero R] (w : ℕ → R) (i n : ℕ) :
    ∀ p : QPoly, (∀ t ∈ p, n ≤ t.1.getD i 0 ∧ i < t.1.length) →
      eval w p = w i ^ n * eval w (lowerV i n p)
  | [], _ => by
    have e : lowerV i n ([] : QPoly) = [] := rfl
    rw [e, eval_nil, mul_zero]
  | (m, c) :: p, h => by
    have ih := eval_lowerV w i n p fun t ht => h t (List.mem_cons_of_mem _ ht)
    have h0 : n ≤ m.getD i 0 ∧ i < m.length := h (m, c) (by simp)
    have e : lowerV i n ((m, c) :: p) = (m.set i (m.getD i 0 - n), c) :: lowerV i n p := rfl
    have k1 := Univ.evalMon_extract w m i
    have k2 := Univ.evalMon_extract w (m.set i (m.getD i 0 - n)) i
    rw [Wt22.getD_set_eq m i _ h0.2, Wt22.set_set0 m i _] at k2
    have hp : w i ^ m.getD i 0 = w i ^ n * w i ^ (m.getD i 0 - n) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e, eval_cons, eval_cons, ih, k1, k2, hp]
    ring

theorem hasV_mem {i n : ℕ} {p : QPoly} (h : hasV i n p = true) :
    ∀ t ∈ p, n ≤ t.1.getD i 0 ∧ i < t.1.length := by
  intro t ht
  have h1 := List.all_eq_true.mp h t ht
  simpa using h1

theorem eval_fSum {R : Type*} [Field R] [CharZero R] (v : ℕ → R) (j : ℕ) (p : QPoly) :
    ∀ M : ℕ, eval v (fSum j p M) = ∑ m ∈ Finset.range M, eval v (fTerm j m p)
  | 0 => by
    rw [Finset.sum_range_zero]
    rfl
  | M + 1 => by
    rw [Finset.sum_range_succ, ← eval_fSum v j p M]
    exact eval_add v (fSum j p M) (fTerm j M p)

/-! ## The point -/

/-- `0: h`, `3: α`, `4: β`, `5: γ`, `6: B`, `7: C`, `16: t`, `18: δ`, `19: ρ`, `20: h′`,
`21: δ′`, `26: 1/h`. -/
def ptF (h hi α β γ B C t δ ρ h' δ' : C7) (i : ℕ) : C7 :=
  if i = 0 then h else if i = 3 then α else if i = 4 then β else if i = 5 then γ else
    if i = 6 then B else if i = 7 then C else if i = 16 then t else if i = 18 then δ else
      if i = 19 then ρ else if i = 20 then h' else if i = 21 then δ' else
        if i = 26 then hi else 0

section F

variable (h hi α β γ B C t δ ρ h' δ' : C7)

theorem pf0 : ptF h hi α β γ B C t δ ρ h' δ' 0 = h := by simp [ptF]
theorem pf3 : ptF h hi α β γ B C t δ ρ h' δ' 3 = α := by simp [ptF]
theorem pf4 : ptF h hi α β γ B C t δ ρ h' δ' 4 = β := by simp [ptF]
theorem pf5 : ptF h hi α β γ B C t δ ρ h' δ' 5 = γ := by simp [ptF]
theorem pf6 : ptF h hi α β γ B C t δ ρ h' δ' 6 = B := by simp [ptF]
theorem pf7 : ptF h hi α β γ B C t δ ρ h' δ' 7 = C := by simp [ptF]
theorem pf16 : ptF h hi α β γ B C t δ ρ h' δ' 16 = t := by simp [ptF]
theorem pf18 : ptF h hi α β γ B C t δ ρ h' δ' 18 = δ := by simp [ptF]
theorem pf19 : ptF h hi α β γ B C t δ ρ h' δ' 19 = ρ := by simp [ptF]
theorem pf20 : ptF h hi α β γ B C t δ ρ h' δ' 20 = h' := by simp [ptF]
theorem pf21 : ptF h hi α β γ B C t δ ρ h' δ' 21 = δ' := by simp [ptF]
theorem pf26 : ptF h hi α β γ B C t δ ρ h' δ' 26 = hi := by simp [ptF]

theorem eval_sPt :
    eval (ptF h hi α β γ B C t δ ρ h' δ') sPt = γ * (t * γ - 1) * h ^ 3 -
      (1 + t * β) * (1 + t * β) * (β + 2 * γ) * h ^ 2 + (1 + t * β) ^ 3 * (2 * α + β) * h -
      (1 + t * β) ^ 3 * (α * (t * α - 1)) := by
  simp only [sPt, zbt, zh, za, zbe, zd, zt, eval_add, eval_sub, eval_mul, eval_pow, eval_smul,
    eval_xC', eval_cC', algebraMap_F, pf0, pf3, pf4, pf5, pf16]
  push_cast
  ring

end F

/-! ## The exact first two equations -/

set_option maxHeartbeats 4000000 in
/-- **`t^{2j} Fⱼ = h^{3j} Ψⱼ`** in the conic chart (`j = 1, 2`). -/
theorem fEx_val {j : ℕ} (hj : j = 1 ∨ j = 2) {t α β γ B C X Y δ ρ h' δ' : C7}
    (hh0 : t * α + X ≠ 0) (hD : hessDet (t * α) (1 + t * β) (t * γ) X Y = t * δ)
    (hD0 : t * δ ≠ 0) :
    t ^ (2 * j) * eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ ρ h' δ')
      (fEx j (Wt22.chartN j)) =
      (t * α + X) ^ (3 * j) * Psi (t * α) (1 + t * β) (t * γ) B C X Y j := by
  obtain ⟨h, hhd⟩ : ∃ h : C7, h = t * α + X := ⟨_, rfl⟩
  rw [← hhd] at hh0 ⊢
  obtain ⟨hi, hhid⟩ : ∃ hi : C7, hi = h⁻¹ := ⟨_, rfl⟩
  rw [← hhid]
  have hhi : h * hi = 1 := by
    rw [hhid]
    exact mul_inv_cancel₀ hh0
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * α) (1 + t * β) (t * γ) X Y := ⟨_, rfl⟩
  rw [← hDd] at hD
  have hD0' : D ≠ 0 := by
    rw [hD]
    exact hD0
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : C7, Y0 = Y - D * hi := ⟨_, rfl⟩
  obtain ⟨Qv, hQd⟩ : ∃ Qv : C7, Qv = Wt22.qW (1 + t * β) h X Y0 := ⟨_, rfl⟩
  have hYY : Y0 + D * hi = Y := by
    rw [hY0]
    ring
  have hh' : h = t * α + X := hhd
  have P : Wt22.WPt (t * α) (1 + t * β) (t * γ) B C X Y h hi Y0 D (D * B) (D * C) Qv :=
    ⟨hh', hhi, hDd, hD0', hYY, rfl, rfl, hQd⟩
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  obtain ⟨S, hS⟩ : ∃ S : C7, S = γ * (t * γ - 1) * h ^ 3 -
      (1 + t * β) * (1 + t * β) * (β + 2 * γ) * h ^ 2 + (1 + t * β) ^ 3 * (2 * α + β) * h -
      (1 + t * β) ^ 3 * (α * (t * α - 1)) := ⟨_, rfl⟩
  have hQ : Qv = t * S := by
    have gg := f2
    rw [pk2, eval_qP, pk5, pk0, pk4, pk3] at gg
    rw [gg, hS]
    ring
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = ptK h hi Qv (t * α) (1 + t * β) (t * γ) B C X Y0 D :=
    ⟨_, rfl⟩
  rw [← hw] at f0 f2 f31 f32 f30 f34 f35
  have w2 : w 2 = t * S := by rw [hw, pk2, hQ]
  have w33 : w 33 = t * δ := by rw [hw, pk33, hD]
  obtain ⟨v, hv⟩ : ∃ v : ℕ → C7, v = ptF h hi α β γ B C t δ ρ h' δ' := ⟨_, rfl⟩
  rw [← hv]
  have hc : fChk j (Wt22.chartN j) = true := by
    rcases hj with rfl | rfl
    · exact u_facts.1
    · exact u_facts.2.1
  unfold fChk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hall⟩, hhas⟩ := hc
  have hr' : restD (3 * j + 1) (Wt22.chartN j) = [] := of_decide_eq_true hr
  -- the terms
  have hterm : ∀ m ∈ Finset.range (3 * j + 1), eval w (grpD m (Wt22.chartN j)) =
      eval v (fTerm j m (Wt22.chartN j)) := by
    intro m hm
    have hm' := List.all_eq_true.mp hall m (List.mem_range.mpr (Finset.mem_range.mp hm))
    rw [Bool.and_eq_true] at hm'
    obtain ⟨hpre, hvars⟩ := hm'
    rw [eval_grp w f0 f2 f31 f32 f30 f34 f35 j m _ hpre, w2, w33]
    have es : eval v (scaleT (kTil j m (Wt22.chartN j))) = eval w (kTil j m (Wt22.chartN j)) := by
      unfold scaleT
      rw [Wt22.eval_substVarB, Wt22.eval_substVarB, Wt22.eval_substVarB]
      refine Norm22.eval_congr_vars varsH _ hvars fun k hk => ?_
      simp only [varsH, List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [eval_mul, eval_xC', zt, za, zbe, zd, hv, hw, ptF, ptK]
    have e1 : eval v (fTerm j m (Wt22.chartN j)) = δ ^ m * (t ^ (m + qExp j m) *
        (S ^ qExp j m * eval w (kTil j m (Wt22.chartN j)))) := by
      rw [fTerm, eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, eval_pow, es, hv, eval_sPt,
        ← hS]
      simp only [zdel, zt, eval_xC', pf18, pf16]
    rw [e1, pow_add]
    ring
  -- the sum
  have hN := eval_chartN P (j := j) (by rcases hj with h1 | h1 <;> simp [h1])
  rw [← hw] at hN
  have hsp := eval_splitD w (Wt22.chartN j) (3 * j + 1)
  rw [hr', eval_nil, add_zero, Finset.sum_congr rfl hterm, ← eval_fSum] at hsp
  have hv0 : v 0 * v 26 = 1 := by rw [hv, pf0, pf26]; exact hhi
  have hlow := eval_lowerV v 16 (2 * j) (fRaw j (Wt22.chartN j)) (hasV_mem hhas)
  have hraw : eval v (fRaw j (Wt22.chartN j)) = eval v (fSum j (Wt22.chartN j) (3 * j + 1)) :=
    UProd.eval_cancelXW v hv0 _
  have hv16 : v 16 = t := by rw [hv, pf16]
  rw [hv16] at hlow
  rw [← hN, hsp, ← hraw, hlow]
  rfl


/-! ## Two points -/

/-- The point of two places. -/
def ptW (h h' δ δ' α β γ B C t ρ : C7) : ℕ → C7 := ptF h 0 α β γ B C t δ ρ h' δ'

theorem eval_ptW_one {g : QPoly} (hg : Ent24.freeL [20, 21, 26] g = true)
    (h h' δ δ' α β γ B C t ρ hi : C7) :
    eval (ptW h h' δ δ' α β γ B C t ρ) g = eval (ptF h hi α β γ B C t δ ρ h' δ') g := by
  refine Ent24.eval_free hg fun k hk => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hk
  obtain ⟨k20, k21, k26⟩ := hk
  simp [ptW, ptF, k26]

theorem eval_ptW_two {g : QPoly} (hg : Ent24.freeL [20, 21, 26] g = true)
    (h h' δ δ' α β γ B C t ρ hi' : C7) :
    eval (ptW h h' δ δ' α β γ B C t ρ) (gS g) = eval (ptF h' hi' α β γ B C t δ' ρ h' δ') g := by
  unfold gS
  rw [Wt22.eval_substVarB, Wt22.eval_substVarB]
  refine Ent24.eval_free hg fun k hk => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hk
  obtain ⟨k20, k21, k26⟩ := hk
  by_cases k0 : k = 0
  · subst k0
    simp [ptW, ptF, eval_xC']
  · by_cases k18 : k = 18
    · subst k18
      simp [ptW, ptF, eval_xC']
    · simp [ptW, ptF, k0, k18, k26]

/-- The identity of divided differences at the point of two places. -/
theorem dd_val {g : QPoly} (hd : ddG g = true) (h h' δ δ' α β γ B C t ρ : C7) :
    eval (ptW h h' δ δ' α β γ B C t ρ) g - eval (ptW h h' δ δ' α β γ B C t ρ) (gS g) =
      (h - h') * eval (ptW h h' δ δ' α β γ B C t ρ) (qH g) +
        (δ - δ') * eval (ptW h h' δ δ' α β γ B C t ρ) (qD g) := by
  unfold ddG at hd
  simp only [Bool.and_eq_true] at hd
  have hz := Ent24.eval_zeroP (ptW h h' δ δ' α β γ B C t ρ) _ hd.1
  rw [eval_normalize, eval_sub, eval_sub, eval_add, eval_mul, eval_mul, eval_sub, eval_sub,
    eval_xC', eval_xC', eval_xC', eval_xC'] at hz
  have e0 : ptW h h' δ δ' α β γ B C t ρ 0 = h := by simp [ptW, ptF]
  have e20 : ptW h h' δ δ' α β γ B C t ρ 20 = h' := by simp [ptW, ptF]
  have e18 : ptW h h' δ δ' α β γ B C t ρ 18 = δ := by simp [ptW, ptF]
  have e21 : ptW h h' δ δ' α β γ B C t ρ 21 = δ' := by simp [ptW, ptF]
  rw [e0, e20, e18, e21] at hz
  linear_combination hz

/-- `G₁ = 0` and `G₂ = 0` at a conic place with `Ψ₁ = r D³`, `Ψ₂ = 0`. -/
theorem g_zero {t α β γ B C X Y δ r : C7} (ht0 : t ≠ 0) (hh0 : t * α + X ≠ 0)
    (hD : hessDet (t * α) (1 + t * β) (t * γ) X Y = t * δ) (hD0 : t * δ ≠ 0)
    (h1 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 1 =
      r * hessDet (t * α) (1 + t * β) (t * γ) X Y ^ 3)
    (h2 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 2 = 0) (h' δ' : C7) :
    eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * r) h' δ') gOne = 0 ∧
      eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * r) h' δ') gTwo = 0 := by
  have v1 := fEx_val (j := 1) (Or.inl rfl) (B := B) (C := C) (ρ := t * r) (h' := h') (δ' := δ')
    hh0 hD hD0
  have v2 := fEx_val (j := 2) (Or.inr rfl) (B := B) (C := C) (ρ := t * r) (h' := h') (δ' := δ')
    hh0 hD hD0
  rw [h1, hD] at v1
  rw [h2, mul_zero] at v2
  constructor
  · have e : eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * r) h' δ') gOne =
        eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * r) h' δ') (fEx 1 (Wt22.chartN 1)) -
          t * r * ((t * α + X) ^ 3 * δ ^ 3) := by
      simp only [gOne, eval_sub, eval_mul, eval_pow, eval_xC', zh, zdel, pf0, pf18, pf19]
    rw [e]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    refine mul_left_cancel₀ ht2 ?_
    rw [mul_zero, mul_sub]
    have v1' : t ^ 2 * eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * r) h' δ')
        (fEx 1 (Wt22.chartN 1)) = (t * α + X) ^ 3 * (r * (t * δ) ^ 3) := v1
    rw [v1']
    ring
  · have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht0
    refine mul_left_cancel₀ ht4 ?_
    rw [mul_zero]
    exact v2

/-- **Unique conic places**: two places of one datum in the conic chart with `Ψ₁ = r D³`,
`Ψ₂ = 0` at which the minor of the divided differences does not vanish coincide. -/
theorem conic_unique {t α β γ B C X Y X' Y' δ δ' r : C7} (ht0 : t ≠ 0)
    (hh0 : t * α + X ≠ 0) (hh0' : t * α + X' ≠ 0)
    (hD : hessDet (t * α) (1 + t * β) (t * γ) X Y = t * δ)
    (hD' : hessDet (t * α) (1 + t * β) (t * γ) X' Y' = t * δ')
    (hD0 : t * δ ≠ 0) (hD0' : t * δ' ≠ 0)
    (h1 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 1 =
      r * hessDet (t * α) (1 + t * β) (t * γ) X Y ^ 3)
    (h1' : Psi (t * α) (1 + t * β) (t * γ) B C X' Y' 1 =
      r * hessDet (t * α) (1 + t * β) (t * γ) X' Y' ^ 3)
    (h2 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 2 = 0)
    (h2' : Psi (t * α) (1 + t * β) (t * γ) B C X' Y' 2 = 0)
    (hJ : eval (ptW (t * α + X) (t * α + X') δ δ' α β γ B C t (t * r)) jmP ≠ 0) :
    X = X' ∧ Y = Y' := by
  obtain ⟨-, -, d1, d2⟩ := u_facts
  have f1 : Ent24.freeL [20, 21, 26] gOne = true := by
    unfold ddG at d1
    simp only [Bool.and_eq_true] at d1
    exact d1.2.2.2.2
  have f2 : Ent24.freeL [20, 21, 26] gTwo = true := by
    unfold ddG at d2
    simp only [Bool.and_eq_true] at d2
    exact d2.2.2.2.2
  obtain ⟨z1, z2⟩ := g_zero ht0 hh0 hD hD0 h1 h2 (t * α + X') δ'
  obtain ⟨z1', z2'⟩ := g_zero ht0 hh0' hD' hD0' h1' h2' (t * α + X') δ'
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = ptW (t * α + X) (t * α + X') δ δ' α β γ B C t (t * r) :=
    ⟨_, rfl⟩
  have a1 : eval W gOne = 0 := by
    rw [hW, eval_ptW_one f1 _ _ _ _ _ _ _ _ _ _ _ (t * α + X)⁻¹]
    exact z1
  have a2 : eval W gTwo = 0 := by
    rw [hW, eval_ptW_one f2 _ _ _ _ _ _ _ _ _ _ _ (t * α + X)⁻¹]
    exact z2
  have b1 : eval W (gS gOne) = 0 := by
    rw [hW, eval_ptW_two f1 _ _ _ _ _ _ _ _ _ _ _ (t * α + X')⁻¹]
    exact z1'
  have b2 : eval W (gS gTwo) = 0 := by
    rw [hW, eval_ptW_two f2 _ _ _ _ _ _ _ _ _ _ _ (t * α + X')⁻¹]
    exact z2'
  have q1 := dd_val d1 (t * α + X) (t * α + X') δ δ' α β γ B C t (t * r)
  have q2 := dd_val d2 (t * α + X) (t * α + X') δ δ' α β γ B C t (t * r)
  rw [← hW, a1, b1, sub_zero] at q1
  rw [← hW, a2, b2, sub_zero] at q2
  have hJ' : eval W (qH gOne) * eval W (qD gTwo) - eval W (qH gTwo) * eval W (qD gOne) ≠ 0 := by
    have e : eval W jmP = eval W (qH gOne) * eval W (qD gTwo) -
        eval W (qH gTwo) * eval W (qD gOne) := by
      simp only [jmP, eval_sub, eval_mul]
    rw [← e, hW]
    exact hJ
  -- Cramer
  have ch : ((t * α + X) - (t * α + X')) * (eval W (qH gOne) * eval W (qD gTwo) -
      eval W (qH gTwo) * eval W (qD gOne)) = 0 := by
    linear_combination (-(eval W (qD gTwo))) * q1 + (eval W (qD gOne)) * q2
  have cd : (δ - δ') * (eval W (qH gOne) * eval W (qD gTwo) -
      eval W (qH gTwo) * eval W (qD gOne)) = 0 := by
    linear_combination (eval W (qH gTwo)) * q1 - (eval W (qH gOne)) * q2
  have hh : t * α + X = t * α + X' := sub_eq_zero.mp ((mul_eq_zero.mp ch).resolve_right hJ')
  have hd : δ = δ' := sub_eq_zero.mp ((mul_eq_zero.mp cd).resolve_right hJ')
  have hX : X = X' := add_left_cancel hh
  refine ⟨hX, ?_⟩
  have e1 : (t * α + X) * (t * γ + Y) = (t * α + X) * (t * γ + Y') := by
    have g1 := hD
    have g2 := hD'
    unfold hessDet at g1 g2
    rw [← hX, ← hd] at g2
    linear_combination g1 - g2
  have e2 := mul_left_cancel₀ hh0 e1
  exact add_left_cancel e2

end NahmDR.Con24
