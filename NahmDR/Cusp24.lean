import NahmDR.Cusp24Cls

/-!
# The rank-one cusp of the zero-cubic rows: no deep place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 20.1 (row
`R1.int`). In the chart `a = tα`, `b = 1 + tz`, `d = t` of a deep place over the rank-one cusp,
with `h = a + X` in the class `H` (`‖h - H‖² ≤ 1/7`), integral shifts in the classes `B̄, C̄`,
`0 < ‖D‖ < ‖t‖` and `‖t r‖ ≤ 1`, the equations `Ψ₁ = r D³` and `Ψ₃ = 0` cannot both hold
(`cusp_false`).

Write `q = t S` and `D = t S² u`. The first equation is

  `t² S² (5/24 + u K₁₁) + (smaller terms) = 0`

and `K₁₁` is a unit (`cls_K`), so `‖D‖ = ‖t‖ ‖S‖²`, `u` is a unit and `5/24 + u K₁₁` is at most
`1/7` (`first_eq`). Then `Γ₃ = 1105/1152 + u K₃₁ + u² K₃₂ + u³ K₃₃ + u⁴ S² K₃₄` differs from
`385/864` by at most `ρ³` (`cls_core`), so `‖Γ₃‖ = 1/7`. The third equation is

  `t⁶ S⁶ Γ₃ + (terms at most ‖t‖⁶ ‖S‖⁶ / 49) = 0`,

which is impossible (`third_eq`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22

namespace NahmDR.Cusp24

/-! ## Small tools -/

theorem ite_le {P : Prop} [Decidable P] {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖if P then x else y‖ ≤ r := by
  by_cases hP : P
  · rw [if_pos hP]
    exact hx
  · rw [if_neg hP]
    exact hy

theorem n_one : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one

theorem n_zero : ‖(0 : C7)‖ ≤ 1 := by
  rw [norm_zero]
  exact zero_le_one

theorem nmul {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem nmul_r {x y : C7} (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ‖x‖ := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = ‖x‖ := mul_one _

/-- A `7`-integral polynomial at an integral point. -/
theorem int_le {v : ℕ → C7} (hv : ∀ i, ‖v i‖ ≤ 1) {p : QPoly} (hp : intOK p = true) :
    ‖eval v p‖ ≤ 1 :=
  UFlat.norm_eval_le_one' hv p fun s hs => of_decide_eq_true (List.all_eq_true.mp hp s hs)

theorem norm_385 : ‖(385 / 864 : C7)‖ = 7⁻¹ := by
  have a55 : ‖(55 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 55) (by decide)
  have a864 : ‖(864 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 864) (by decide)
  have e : (385 / 864 : C7) = 7 * (55 / 864) := by norm_num
  rw [e, norm_mul, C7.norm_seven, norm_div, a55, a864, div_one, mul_one]

/-- A number within `ρ³` of `385/864` has norm `1/7`. -/
theorem norm_gam {g : C7} {ρ : ℝ} (hρ2 : ρ ^ 2 = 7⁻¹) (hρlt : ρ < 1)
    (hy : ‖g - 385 / 864‖ ≤ ρ ^ 3) : ‖g‖ = 7⁻¹ := by
  have h3 : ρ ^ 3 < 7⁻¹ := by
    calc ρ ^ 3 = ρ ^ 2 * ρ := by ring
      _ < ρ ^ 2 * 1 := mul_lt_mul_of_pos_left hρlt (by rw [hρ2]; norm_num)
      _ = 7⁻¹ := by rw [mul_one, hρ2]
  have hlt : ‖g - 385 / 864‖ < ‖(385 / 864 : C7)‖ := by
    rw [norm_385]
    exact lt_of_le_of_lt hy h3
  rw [UCensus.norm_eq_of_sub_lt hlt, norm_385]

theorem n3_aux {t k h r : C7} (nt : ‖t‖ ≤ 1) (nk : ‖k‖ ≤ 1) (nh : ‖h‖ = 1) (hr : ‖t * r‖ ≤ 1) :
    ‖t * (k - h ^ 3 * r)‖ ≤ 1 := by
  have e : t * (k - h ^ 3 * r) = t * k - h ^ 3 * (t * r) := by ring
  have nh3 : ‖h ^ 3‖ ≤ 1 := le_of_eq (by rw [norm_pow, nh, one_pow])
  rw [e]
  exact nsub (nmul nt nk) (nmul nh3 hr)

/-! ## The points -/

theorem ptK_le {h hi q a b d B C X Y0 D : C7} (nh : ‖h‖ ≤ 1) (nq : ‖q‖ ≤ 1) (na : ‖a‖ ≤ 1)
    (nβ : ‖b - 1‖ ≤ 1) (nd : ‖d‖ ≤ 1) (nB : ‖B‖ ≤ 1) (nC : ‖C‖ ≤ 1) (nhi : ‖hi‖ ≤ 1)
    (nb : ‖b‖ ≤ 1) (nX : ‖X‖ ≤ 1) (nY0 : ‖Y0‖ ≤ 1) (nD : ‖D‖ ≤ 1) (nDB : ‖D * B‖ ≤ 1)
    (nDC : ‖D * C‖ ≤ 1) (i : ℕ) : ‖ptK h hi q a b d B C X Y0 D i‖ ≤ 1 := by
  unfold ptK
  exact ite_le nh (ite_le nq (ite_le na (ite_le nβ (ite_le nd (ite_le nB (ite_le nC (ite_le nhi
    (ite_le nb (ite_le nX (ite_le nY0 (ite_le nD (ite_le nDB (ite_le nDC n_zero)))))))))))))

/-- The point of a class: `h, α, z, 1, B, C, S, u` at `0, 3, 4, 5, 6, 7, 8, 9`, the increments
`η, π_α, π_z, π_B, π_C` at `10, …, 14`, `t` at `16` and `ς` at `17`. -/
def ptC (h α z B C S u η pa pz pB pC t sv : C7) (i : ℕ) : C7 :=
  if i = 0 then h else if i = 3 then α else if i = 4 then z else if i = 5 then 1 else
    if i = 6 then B else if i = 7 then C else if i = 8 then S else if i = 9 then u else
      if i = 10 then η else if i = 11 then pa else if i = 12 then pz else if i = 13 then pB else
        if i = 14 then pC else if i = 16 then t else if i = 17 then sv else 0

theorem pc0 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 0 = h := by simp [ptC]

theorem pc3 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 3 = α := by simp [ptC]

theorem pc4 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 4 = z := by simp [ptC]

theorem pc5 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 5 = 1 := by simp [ptC]

theorem pc6 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 6 = B := by simp [ptC]

theorem pc7 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 7 = C := by simp [ptC]

theorem pc8 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 8 = S := by simp [ptC]

theorem pc9 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 9 = u := by simp [ptC]

theorem pc10 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 10 = η := by simp [ptC]

theorem pc11 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 11 = pa := by simp [ptC]

theorem pc12 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 12 = pz := by simp [ptC]

theorem pc13 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 13 = pB := by simp [ptC]

theorem pc14 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 14 = pC := by simp [ptC]

theorem pc15 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 15 = 0 := by simp [ptC]

theorem pc16 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 16 = t := by simp [ptC]

theorem pc17 (h α z B C S u η pa pz pB pC t sv : C7) :
    ptC h α z B C S u η pa pz pB pC t sv 17 = sv := by simp [ptC]

theorem ptC_le {h α z B C S u η pa pz pB pC t sv : C7} (nh : ‖h‖ ≤ 1) (nα : ‖α‖ ≤ 1)
    (nz : ‖z‖ ≤ 1) (nB : ‖B‖ ≤ 1) (nC : ‖C‖ ≤ 1) (nS : ‖S‖ ≤ 1) (nu : ‖u‖ ≤ 1) (nη : ‖η‖ ≤ 1)
    (npa : ‖pa‖ ≤ 1) (npz : ‖pz‖ ≤ 1) (npB : ‖pB‖ ≤ 1) (npC : ‖pC‖ ≤ 1) (nt : ‖t‖ ≤ 1)
    (nsv : ‖sv‖ ≤ 1) (i : ℕ) : ‖ptC h α z B C S u η pa pz pB pC t sv i‖ ≤ 1 := by
  unfold ptC
  exact ite_le nh (ite_le nα (ite_le nz (ite_le n_one (ite_le nB (ite_le nC (ite_le nS (ite_le nu
    (ite_le nη (ite_le npa (ite_le npz (ite_le npB (ite_le npC (ite_le nt
      (ite_le nsv n_zero))))))))))))))

theorem small_ptC {h α z B C S u η pa pz pB pC t sv : C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (n1 : ∀ i, ‖ptC h α z B C S u η pa pz pB pC t sv i‖ ≤ 1) (nη : ‖η‖ ≤ ρ)
    (npa : ‖pa‖ ≤ ρ ^ 2) (npz : ‖pz‖ ≤ ρ ^ 2) (npB : ‖pB‖ ≤ ρ ^ 2) (npC : ‖pC‖ ≤ ρ ^ 2)
    (nt : ‖t‖ ≤ ρ ^ 2) (nsv : ‖sv‖ ≤ ρ ^ 2) :
    Small (ptC h α z B C S u η pa pz pB pC t sv) ρ := by
  refine ⟨n1, ?_, fun i hi => ?_⟩
  · rw [pc10]
    exact nη
  · have hi' : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by
      simpa using hi
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [pc11]
      exact npa
    · rw [pc12]
      exact npz
    · rw [pc13]
      exact npB
    · rw [pc14]
      exact npC
    · rw [pc15, norm_zero]
      exact pow_nonneg hρ0 _
    · rw [pc16]
      exact nt
    · rw [pc17]
      exact nsv

theorem clsPt_ptC {h α z B C S u η pa pz pB pC t sv : C7} {ρ : ℝ} {H Bb Cb : ℕ}
    (n1 : ∀ i, ‖ptC h α z B C S u η pa pz pB pC t sv i‖ ≤ 1) (nη : ‖η‖ ≤ ρ)
    (npa : ‖pa‖ ≤ ρ ^ 2) (npz : ‖pz‖ ≤ ρ ^ 2) (npB : ‖pB‖ ≤ ρ ^ 2) (npC : ‖pC‖ ≤ ρ ^ 2)
    (nt : ‖t‖ ≤ ρ ^ 2) (nsv : ‖sv‖ ≤ ρ ^ 2) (e0 : h = (H : C7) + η)
    (e3 : α = ((H * H : ℕ) : C7) + pa) (e4 : z = (H : C7) + pz) (e6 : B = (Bb : C7) + pB)
    (e7 : C = (Cb : C7) + pC) (e8 : S = ((sig H : ℚ) : C7) * η + sv) :
    ClsPt (ptC h α z B C S u η pa pz pB pC t sv) ρ H Bb Cb := by
  refine ⟨n1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc10]
    exact nη
  · rw [pc11]
    exact npa
  · rw [pc12]
    exact npz
  · rw [pc13]
    exact npB
  · rw [pc14]
    exact npC
  · rw [pc16]
    exact nt
  · rw [pc17]
    exact nsv
  · rw [pc0, pc10]
    exact e0
  · rw [pc3, pc11]
    exact e3
  · rw [pc4, pc12]
    exact e4
  · rw [pc6, pc13]
    exact e6
  · rw [pc7, pc14]
    exact e7
  · rw [pc8, pc10, pc17]
    exact e8

/-! ## Values -/

theorem eval_sQP (w : ℕ → C7) :
    eval w sQP = (w 16 - 1) * w 0 ^ 3 -
      (1 + w 16 * w 4) * (1 + w 16 * w 4) * (w 4 + 2) * w 0 ^ 2 +
      (1 + w 16 * w 4) ^ 3 * (2 * w 3 + w 4) * w 0 -
      (1 + w 16 * w 4) ^ 3 * (w 3 * (w 16 * w 3 - 1)) := by
  simp only [sQP, zt, zh, za, zbe, eval_sub, eval_add, eval_mul, eval_pow, eval_smul,
    eval_xC', eval_cC', Nat.cast_one, algebraMap_F]
  try push_cast
  try ring

theorem eval_gamP (w : ℕ → C7) (K1 K2 K3 K4 : QPoly) :
    eval w (gamP K1 K2 K3 K4) = 1105 / 1152 + w 9 * eval w K1 + w 9 ^ 2 * eval w K2 +
      w 9 ^ 3 * eval w K3 + w 9 ^ 4 * w 8 ^ 2 * eval w K4 := by
  simp only [gamP, zu, zS, eval_add, eval_mul, eval_pow, eval_const, eval_xC', algebraMap_F]
  try push_cast
  try ring

theorem eval_G3s (w : ℕ → C7) :
    eval w G3s = 1105 / 1152 + w 9 * eval w (kSc 1 (kTil 3 1 (Wt22.chartN 3))) +
      w 9 ^ 2 * eval w (kSc 2 (kTil 3 2 (Wt22.chartN 3))) +
      w 9 ^ 3 * eval w (kSc 3 (kTil 3 3 (Wt22.chartN 3))) +
      w 9 ^ 4 * w 8 ^ 2 * eval w (kSc 2 (kTil 3 4 (Wt22.chartN 3))) :=
  eval_gamP w (kSc 1 (kTil 3 1 (Wt22.chartN 3))) (kSc 2 (kTil 3 2 (Wt22.chartN 3)))
    (kSc 3 (kTil 3 3 (Wt22.chartN 3))) (kSc 2 (kTil 3 4 (Wt22.chartN 3)))

/-- **`s = σ₁ η + ς`**: at a point with `h = H + η`, `α = H² + π_α`, `z = H + π_z` the value of
`sQP` differs from `σ₁ η` by at most `ρ²`. -/
theorem s_lin {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (S : Small w ρ) {H : ℕ}
    (hs : sOK H = true) (e0 : w 0 = (H : C7) + w 10) (e3 : w 3 = ((H * H : ℕ) : C7) + w 11)
    (e4 : w 4 = (H : C7) + w 12) :
    ‖eval w sQP - ((sig H : ℚ) : C7) * w 10‖ ≤ ρ ^ 2 := by
  have hs' : (intOK (sHP H) &&
      decide (normalize (keepJ 1 (sHP H)) = normalize (smul (sig H) zeta))) = true := hs
  rw [Bool.and_eq_true] at hs'
  obtain ⟨hint, hk⟩ := hs'
  have hk' : normalize (keepJ 1 (sHP H)) = normalize (smul (sig H) zeta) := of_decide_eq_true hk
  have h4 : w 4 = eval w (shiftP H 12) := by
    rw [eval_shiftP]
    exact e4
  have h3 : w 3 = eval w (shiftP (H * H) 11) := by
    rw [eval_shiftP]
    exact e3
  have h0 : w 0 = eval w (shiftP H 10) := by
    rw [eval_shiftP]
    exact e0
  have eS : eval w (sHP H) = eval w sQP := by
    unfold sHP
    rw [eval_subst_self w 4 (shiftP H 12) _ h4, eval_subst_self w 3 (shiftP (H * H) 11) _ h3,
      eval_subst_self w 0 (shiftP H 10) _ h0]
  have ek : eval w (keepJ 1 (sHP H)) = ((sig H : ℚ) : C7) * w 10 := by
    have e1 := Univ.eval_normalize w (keepJ 1 (sHP H))
    rw [hk', Univ.eval_normalize, eval_smul, zeta, eval_xC', algebraMap_F] at e1
    exact e1.symm
  have e2 : eval w (sHP H) = eval w (keepJ 1 (sHP H)) +
      eval w ((sHP H).filter fun t => !decide (wtJ t.1 ≤ 1)) :=
    BP.eval_filter_add w (fun t => decide (wtJ t.1 ≤ 1)) (sHP H)
  have hdrop : ‖eval w ((sHP H).filter fun t => !decide (wtJ t.1 ≤ 1))‖ ≤ ρ ^ 2 := by
    refine BP.norm_eval_le (pow_nonneg hρ0 _) _ fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
    have hti : ¬ 7 ∣ t.2.den := of_decide_eq_true (List.all_eq_true.mp hint t ht1)
    have hwt : 2 ≤ wtJ t.1 := by
      have hlt : ¬ wtJ t.1 ≤ 1 := by simpa using ht2
      omega
    exact ⟨hti, (norm_evalMon_wt hρ0 S t.1).trans (pow_le_pow_of_le_one hρ0 hρ1 hwt)⟩
  have e4' : eval w sQP - ((sig H : ℚ) : C7) * w 10 =
      eval w ((sHP H).filter fun t => !decide (wtJ t.1 ≤ 1)) := by
    rw [← eS, e2, ek]
    ring
  rw [e4']
  exact hdrop

/-! ## The chart point -/

/-- The scaling at the chart point and the point of the class. -/
theorem scK_pt (h hi q α z t B C X Y0 D S u η pa pz pB pC sv y : C7) (o : ℕ) {K : QPoly}
    (hv : Norm22.varsOK varsK K = true) :
    eval (ptK h hi q (t * α) (1 + t * z) t B C X Y0 D) K =
      t ^ o * eval (Function.update (ptC h α z B C S u η pa pz pB pC t sv) 15 y) (kSc o K) +
        eval (ptK h hi q (t * α) (1 + t * z) t B C X Y0 D) (kRest o K) := by
  refine eval_scK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o hv
  · rw [pk3, Function.update_of_ne (by norm_num : (3 : ℕ) ≠ 15), pc3]
  · rw [pk4, Function.update_of_ne (by norm_num : (4 : ℕ) ≠ 15), pc4]
    ring
  · rw [pk5]
  · rw [pk0, Function.update_of_ne (by norm_num : (0 : ℕ) ≠ 15), pc0]
  · rw [pk6, Function.update_of_ne (by norm_num : (6 : ℕ) ≠ 15), pc6]
  · rw [pk7, Function.update_of_ne (by norm_num : (7 : ℕ) ≠ 15), pc7]
  · rw [Function.update_of_ne (by norm_num : (5 : ℕ) ≠ 15), pc5]
  · rw [Function.update_of_ne (by norm_num : (16 : ℕ) ≠ 15), pc16]

/-- `a, b - 1, d` are at most `‖t‖` at the chart point. -/
theorem ptK_small {h hi q α z t B C X Y0 D : C7} (nα : ‖α‖ ≤ 1) (nz : ‖z‖ ≤ 1) :
    ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 3‖ ≤ ‖t‖ ∧
      ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 4‖ ≤ ‖t‖ ∧
      ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 5‖ ≤ ‖t‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pk3]
    exact nmul_r nα
  · have e : (1 + t * z - 1 : C7) = t * z := by ring
    rw [pk4, e]
    exact nmul_r nz
  · exact le_of_eq (by rw [pk5])

/-- The chart point is within `‖t‖` of the base point `X = h`, `b = 1`, `Y₀ = 1/h`. -/
theorem ptK_base {h hi q α z t B C X Y0 D : C7} (nα : ‖α‖ ≤ 1) (nz : ‖z‖ ≤ 1) (nt : ‖t‖ ≤ 1)
    (nhi : ‖hi‖ ≤ 1) (hX : X = h - t * α) (hY0 : Y0 = (1 + t * z) * (1 + t * z) * hi - t) :
    ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 31 -
        ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 0‖ ≤ ‖t‖ ∧
      ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 30 - 1‖ ≤ ‖t‖ ∧
      ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 32 -
        ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 26‖ ≤ ‖t‖ := by
  refine ⟨?_, ?_, ?_⟩
  · have e : h - t * α - h = t * (-α) := by ring
    rw [pk31, pk0, hX, e]
    exact nmul_r (by rw [norm_neg]; exact nα)
  · have e : (1 + t * z - 1 : C7) = t * z := by ring
    rw [pk30, e]
    exact nmul_r nz
  · have n2 : ‖(2 : C7)‖ ≤ 1 := le_of_eq C7.norm_two
    have nW : ‖(2 * z + t * (z * z)) * hi - 1‖ ≤ 1 :=
      nsub (nmul (FlatExtra.nle_add (nmul n2 nz) (nmul nt (nmul nz nz))) nhi) n_one
    have e : (1 + t * z) * (1 + t * z) * hi - t - hi = t * ((2 * z + t * (z * z)) * hi - 1) := by
      ring
    rw [pk32, pk26, hY0, e]
    exact nmul_r nW

/-- The terms of degree at least `o + 2` at the chart point. -/
theorem kRest_pt {h hi q α z t B C X Y0 D : C7}
    (hw : ∀ i, ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D i‖ ≤ 1) (nt : ‖t‖ ≤ 1)
    (nα : ‖α‖ ≤ 1) (nz : ‖z‖ ≤ 1) {o : ℕ} {K : QPoly} (hint : intOK K = true)
    (hr : kRestOK o K = true) :
    ‖eval (ptK h hi q (t * α) (1 + t * z) t B C X Y0 D) (kRest o K)‖ ≤ ‖t‖ ^ (o + 2) := by
  obtain ⟨g3, g4, g5⟩ := ptK_small (h := h) (hi := hi) (q := q) (t := t) (B := B) (C := C)
    (X := X) (Y0 := Y0) (D := D) nα nz
  exact norm_kRest hw (norm_nonneg t) nt g3 g4 g5 hint hr

/-- The terms of degree five in `D` without `Q` at the chart point. -/
theorem c5_pt {h hi q α z t B C X Y0 D S : C7}
    (hw : ∀ i, ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D i‖ ≤ 1) (hhi : h * hi = 1)
    (nα : ‖α‖ ≤ 1) (nz : ‖z‖ ≤ 1) (nt : ‖t‖ ≤ 1) (nhi : ‖hi‖ ≤ 1) (hX : X = h - t * α)
    (hY0 : Y0 = (1 + t * z) * (1 + t * z) * hi - t) (xeq : ‖D‖ = ‖t‖ * ‖S‖ ^ 2) {p : QPoly}
    (hb : c5Base p = []) (hint : intOK (unD (c5 p)) = true) :
    ‖eval (ptK h hi q (t * α) (1 + t * z) t B C X Y0 D) (c5 p)‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 10 := by
  obtain ⟨d31, d30, d32⟩ := ptK_base (q := q) (B := B) (C := C) (D := D) nα nz nt nhi hX hY0
  have f0 : ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 0 *
      ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 26 = 1 := by
    rw [pk0, pk26]
    exact hhi
  have f34 : ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 34 =
      ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 33 *
        ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 6 := by
    rw [pk34, pk33, pk6]
  have f35 : ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 35 =
      ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 33 *
        ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 7 := by
    rw [pk35, pk33, pk7]
  have key := norm_c5 hw f0 f34 f35 (norm_nonneg t) d31 d30 d32 hb hint
  rw [pk33, xeq] at key
  refine key.trans (le_of_eq ?_)
  ring

/-- The other terms of degree at least five in `D` at the chart point. -/
theorem c5Rest_pt {h hi q α z t B C X Y0 D S : C7}
    (hw : ∀ i, ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D i‖ ≤ 1) (nt : ‖t‖ ≤ 1)
    (nS : ‖S‖ ≤ 1) (hq : q = t * S) (xeq : ‖D‖ = ‖t‖ * ‖S‖ ^ 2) {p : QPoly}
    (hint : intOK p = true) (hr : c5RestOK p = true) :
    ‖eval (ptK h hi q (t * α) (1 + t * z) t B C X Y0 D) (c5Rest p)‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 10 := by
  have f34 : ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 34 =
      ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 33 *
        ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 6 := by
    rw [pk34, pk33, pk6]
  have f35 : ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 35 =
      ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 33 *
        ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 7 := by
    rw [pk35, pk33, pk7]
  have hD : ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 33‖ ≤ ‖t‖ * ‖S‖ ^ 2 := by
    rw [pk33]
    exact le_of_eq xeq
  have hq' : ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D 2‖ ≤ ‖t‖ * ‖S‖ :=
    le_of_eq (by rw [pk2, hq, norm_mul])
  exact norm_c5Rest hw f34 f35 (norm_nonneg t) nt (norm_nonneg S) nS hD hq' hint hr

/-! ## The two equations -/

/-- The first equation in the letters `q = t S`, `K̃₁₁ = t K₁₁ + R₁₁`. -/
theorem first_alg {t S q D h r W K R k1 k2 k3 : C7} (hq : q = t * S)
    (e1 : k1 = t ^ 1 * K + R) (hW : W = r * D ^ 3)
    (p : h ^ 3 * W = 5 / 24 * q ^ 2 + D * k1 + D ^ 2 * k2 + D ^ 3 * k3) :
    5 / 24 * (t * S) ^ 2 + D * (t * K + R) + D ^ 2 * k2 + D ^ 3 * (k3 - h ^ 3 * r) = 0 := by
  subst hq e1 hW
  linear_combination (-1 : C7) * p

/-- The third equation in the letters `q = t S`, `D = t S² u`, `K̃₃ₘ = tᵒ K₃ₘ + R₃ₘ`. -/
theorem third_alg {t S u q D K1 K2 K3 K4 R1 R2 R3 R4 k1 k2 k3 k4 c G : C7} (hq : q = t * S)
    (hu : u * (t * S ^ 2) = D) (e1 : k1 = t ^ 1 * K1 + R1) (e2 : k2 = t ^ 2 * K2 + R2)
    (e3 : k3 = t ^ 3 * K3 + R3) (e4 : k4 = t ^ 2 * K4 + R4)
    (eG : G = 1105 / 1152 + u * K1 + u ^ 2 * K2 + u ^ 3 * K3 + u ^ 4 * S ^ 2 * K4)
    (p : 0 = 1105 / 1152 * q ^ 6 + D * (q ^ 4 * k1) + D ^ 2 * (q ^ 2 * k2) + D ^ 3 * k3 +
      D ^ 4 * k4 + c) :
    t ^ 6 * S ^ 6 * G + (t ^ 5 * S ^ 6 * u * R1 + t ^ 4 * S ^ 6 * u ^ 2 * R2 +
      t ^ 3 * S ^ 6 * u ^ 3 * R3 + t ^ 4 * S ^ 8 * u ^ 4 * R4 + c) = 0 := by
  subst hq hu e1 e2 e3 e4 eG
  linear_combination (-1 : C7) * p

/-- **The first equation.** `K₁₁` is a unit, so `‖D‖ = ‖t‖ ‖S‖²`, and with `D = t S² u` the
number `u` is a unit and `5/24 + u K₁₁` is at most `1/7`. -/
theorem first_eq {t S D K R k2 k3 : C7} (ht0 : t ≠ 0) (ht : ‖t‖ ≤ 7⁻¹) (hD0 : D ≠ 0)
    (hDt : ‖D‖ < ‖t‖) (hS : ‖S‖ ^ 2 ≤ 7⁻¹) (nK : ‖K‖ = 1) (nR : ‖R‖ ≤ ‖t‖ ^ 3)
    (n2 : ‖k2‖ ≤ 1) (n3 : ‖t * k3‖ ≤ 1)
    (e : 5 / 24 * (t * S) ^ 2 + D * (t * K + R) + D ^ 2 * k2 + D ^ 3 * k3 = 0) :
    S ≠ 0 ∧ ‖D‖ = ‖t‖ * ‖S‖ ^ 2 ∧
      ∃ u : C7, u * (t * S ^ 2) = D ∧ ‖u‖ = 1 ∧ ‖5 / 24 + u * K‖ ≤ 7⁻¹ := by
  have τ0 : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have x0 : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have τ1 : ‖t‖ < 1 := lt_of_le_of_lt ht (by norm_num)
  have n3' : ‖t‖ * ‖k3‖ ≤ 1 := by
    rw [← norm_mul]
    exact n3
  -- the three small terms are below `‖D‖ ‖t‖`
  have τ3 : ‖t‖ ^ 3 < ‖t‖ := by
    have h2 : ‖t‖ ^ 2 < 1 := pow_lt_one₀ τ0.le τ1 (by norm_num)
    calc ‖t‖ ^ 3 = ‖t‖ * ‖t‖ ^ 2 := by ring
      _ < ‖t‖ * 1 := mul_lt_mul_of_pos_left h2 τ0
      _ = ‖t‖ := mul_one _
  have b1 : ‖D * R‖ < ‖D‖ * ‖t‖ := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left nR x0.le) (mul_lt_mul_of_pos_left τ3 x0)
  have b2 : ‖D ^ 2 * k2‖ < ‖D‖ * ‖t‖ := by
    rw [norm_mul, norm_pow]
    calc ‖D‖ ^ 2 * ‖k2‖ ≤ ‖D‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left n2 (pow_nonneg x0.le _)
      _ = ‖D‖ * ‖D‖ := by ring
      _ < ‖D‖ * ‖t‖ := mul_lt_mul_of_pos_left hDt x0
  have b3 : ‖D ^ 3 * k3‖ < ‖D‖ * ‖t‖ := by
    rw [norm_mul, norm_pow]
    have hsq : ‖D‖ ^ 2 < ‖t‖ ^ 2 := pow_lt_pow_left₀ hDt x0.le (by norm_num)
    have h1 : ‖D‖ ^ 3 * ‖k3‖ * ‖t‖ < ‖D‖ * ‖t‖ * ‖t‖ := by
      calc ‖D‖ ^ 3 * ‖k3‖ * ‖t‖ = ‖D‖ ^ 3 * (‖t‖ * ‖k3‖) := by ring
        _ ≤ ‖D‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left n3' (pow_nonneg x0.le _)
        _ = ‖D‖ * ‖D‖ ^ 2 := by ring
        _ < ‖D‖ * ‖t‖ ^ 2 := mul_lt_mul_of_pos_left hsq x0
        _ = ‖D‖ * ‖t‖ * ‖t‖ := by ring
    exact lt_of_mul_lt_mul_right h1 τ0.le
  have hrest : ‖D * R + D ^ 2 * k2 + D ^ 3 * k3‖ < ‖D‖ * ‖t‖ :=
    FlatExtra.nlt_add (FlatExtra.nlt_add b1 b2) b3
  -- so the first two terms have the same size
  have nA : ‖D * (t * K)‖ = ‖D‖ * ‖t‖ := by rw [norm_mul, norm_mul, nK, mul_one]
  have eE : -(5 / 24 * (t * S) ^ 2) - D * (t * K) = D * R + D ^ 2 * k2 + D ^ 3 * k3 := by
    linear_combination (-1 : C7) * e
  have hlt : ‖-(5 / 24 * (t * S) ^ 2) - D * (t * K)‖ < ‖D * (t * K)‖ := by
    rw [eE, nA]
    exact hrest
  have nE : ‖-(5 / 24 * (t * S) ^ 2)‖ = ‖D * (t * K)‖ := UCensus.norm_eq_of_sub_lt hlt
  have nEl : ‖-(5 / 24 * (t * S) ^ 2)‖ = (‖t‖ * ‖S‖) ^ 2 := by
    rw [norm_neg, norm_mul, norm_524, one_mul, norm_pow, norm_mul]
  have key : (‖t‖ * ‖S‖) ^ 2 = ‖D‖ * ‖t‖ := nEl.symm.trans (nE.trans nA)
  have xeq : ‖D‖ = ‖t‖ * ‖S‖ ^ 2 := by
    have h1 : ‖D‖ * ‖t‖ = ‖t‖ * ‖S‖ ^ 2 * ‖t‖ := by
      rw [← key]
      ring
    exact mul_right_cancel₀ τ0.ne' h1
  have hS0 : S ≠ 0 := by
    intro h0
    have h1 : ‖D‖ = 0 := by
      rw [xeq, h0, norm_zero]
      ring
    exact x0.ne' h1
  have σ0 : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  have hne : t * S ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hS0)
  obtain ⟨u, hu⟩ : ∃ u : C7, u * (t * S ^ 2) = D := ⟨D / (t * S ^ 2), div_mul_cancel₀ D hne⟩
  have nts : ‖t * S ^ 2‖ = ‖t‖ * ‖S‖ ^ 2 := by rw [norm_mul, norm_pow]
  have nu : ‖u‖ = 1 := by
    have h2 : ‖u * (t * S ^ 2)‖ = ‖D‖ := by rw [hu]
    rw [norm_mul, nts, xeq] at h2
    have h1 : ‖u‖ * (‖t‖ * ‖S‖ ^ 2) = 1 * (‖t‖ * ‖S‖ ^ 2) := by
      rw [one_mul]
      exact h2
    exact mul_right_cancel₀ (mul_pos τ0 (pow_pos σ0 2)).ne' h1
  -- the equation divided by `t² S²`
  have e2 : t ^ 2 * S ^ 2 * (5 / 24 + u * K) = -(D * R + D ^ 2 * k2 + D ^ 3 * k3) := by
    linear_combination e + (t * K) * hu
  have τsq : ‖t‖ ^ 2 ≤ 7⁻¹ := by
    calc ‖t‖ ^ 2 = ‖t‖ * ‖t‖ := sq _
      _ ≤ 1 * 7⁻¹ := mul_le_mul τ1.le ht τ0.le zero_le_one
      _ = 7⁻¹ := one_mul _
  have S1 : ‖S‖ ^ 2 ≤ 1 := hS.trans (by norm_num)
  have S4 : ‖S‖ ^ 4 ≤ 7⁻¹ := by
    calc ‖S‖ ^ 4 = ‖S‖ ^ 2 * ‖S‖ ^ 2 := by ring
      _ ≤ 1 * 7⁻¹ := mul_le_mul S1 hS (sq_nonneg _) zero_le_one
      _ = 7⁻¹ := one_mul _
  have A0 : 0 ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have c1 : ‖D * R‖ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 * 7⁻¹ := by
    rw [norm_mul, xeq]
    calc ‖t‖ * ‖S‖ ^ 2 * ‖R‖ ≤ ‖t‖ * ‖S‖ ^ 2 * ‖t‖ ^ 3 :=
          mul_le_mul_of_nonneg_left nR (mul_nonneg τ0.le (sq_nonneg _))
      _ = ‖t‖ ^ 2 * ‖S‖ ^ 2 * ‖t‖ ^ 2 := by ring
      _ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 * 7⁻¹ := mul_le_mul_of_nonneg_left τsq A0
  have c2 : ‖D ^ 2 * k2‖ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 * 7⁻¹ := by
    rw [norm_mul, norm_pow, xeq]
    calc (‖t‖ * ‖S‖ ^ 2) ^ 2 * ‖k2‖ ≤ (‖t‖ * ‖S‖ ^ 2) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left n2 (sq_nonneg _)
      _ = ‖t‖ ^ 2 * ‖S‖ ^ 2 * ‖S‖ ^ 2 := by ring
      _ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 * 7⁻¹ := mul_le_mul_of_nonneg_left hS A0
  have c3 : ‖D ^ 3 * k3‖ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 * 7⁻¹ := by
    rw [norm_mul, norm_pow, xeq]
    calc (‖t‖ * ‖S‖ ^ 2) ^ 3 * ‖k3‖ = ‖t‖ ^ 2 * ‖S‖ ^ 6 * (‖t‖ * ‖k3‖) := by ring
      _ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left n3' (mul_nonneg (sq_nonneg _) (pow_nonneg σ0.le _))
      _ = ‖t‖ ^ 2 * ‖S‖ ^ 2 * ‖S‖ ^ 4 := by ring
      _ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 * 7⁻¹ := mul_le_mul_of_nonneg_left S4 A0
  have c : ‖t ^ 2 * S ^ 2 * (5 / 24 + u * K)‖ ≤ ‖t‖ ^ 2 * ‖S‖ ^ 2 * 7⁻¹ := by
    rw [e2, norm_neg]
    exact FlatExtra.nle_add (FlatExtra.nle_add c1 c2) c3
  have nl : ‖t ^ 2 * S ^ 2 * (5 / 24 + u * K)‖ = ‖t‖ ^ 2 * ‖S‖ ^ 2 * ‖5 / 24 + u * K‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
  rw [nl] at c
  have hfin : ‖5 / 24 + u * K‖ ≤ 7⁻¹ :=
    le_of_mul_le_mul_left c (mul_pos (pow_pos τ0 2) (pow_pos σ0 2))
  exact ⟨hS0, xeq, u, hu, nu, hfin⟩

/-- **The third equation.** `‖Γ₃‖ = 1/7` and the other terms are at most `‖t‖⁶ ‖S‖⁶ / 49`. -/
theorem third_eq {t S u G R1 R2 R3 R4 c : C7} (ht0 : t ≠ 0) (hS0 : S ≠ 0) (ht : ‖t‖ ≤ 7⁻¹)
    (hS : ‖S‖ ^ 2 ≤ 7⁻¹) (nu : ‖u‖ = 1) (nG : ‖G‖ = 7⁻¹) (n1 : ‖R1‖ ≤ ‖t‖ ^ 3)
    (n2 : ‖R2‖ ≤ ‖t‖ ^ 4) (n3 : ‖R3‖ ≤ ‖t‖ ^ 5) (n4 : ‖R4‖ ≤ ‖t‖ ^ 4)
    (nc : ‖c‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 10)
    (e : t ^ 6 * S ^ 6 * G + (t ^ 5 * S ^ 6 * u * R1 + t ^ 4 * S ^ 6 * u ^ 2 * R2 +
      t ^ 3 * S ^ 6 * u ^ 3 * R3 + t ^ 4 * S ^ 8 * u ^ 4 * R4 + c) = 0) : False := by
  have τ0 : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have σ0 : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  have A0 : 0 < ‖t‖ ^ 6 * ‖S‖ ^ 6 := mul_pos (pow_pos τ0 6) (pow_pos σ0 6)
  have M0 : 0 ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 := A0.le
  have τsq : ‖t‖ ^ 2 ≤ (7⁻¹ : ℝ) ^ 2 := pow_le_pow_left₀ τ0.le ht 2
  have S1 : ‖S‖ ^ 2 ≤ 1 := hS.trans (by norm_num)
  have S4 : ‖S‖ ^ 4 ≤ (7⁻¹ : ℝ) ^ 2 := by
    calc ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 := by ring
      _ ≤ (7⁻¹ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hS 2
  have P0 : 0 ≤ ‖t‖ ^ 5 * ‖S‖ ^ 6 := mul_nonneg (pow_nonneg τ0.le _) (pow_nonneg σ0.le _)
  have b1 : ‖t ^ 5 * S ^ 6 * u * R1‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := by
    have nl : ‖t ^ 5 * S ^ 6 * u * R1‖ = ‖t‖ ^ 5 * ‖S‖ ^ 6 * ‖R1‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, nu, mul_one]
    rw [nl]
    calc ‖t‖ ^ 5 * ‖S‖ ^ 6 * ‖R1‖ ≤ ‖t‖ ^ 5 * ‖S‖ ^ 6 * ‖t‖ ^ 3 :=
          mul_le_mul_of_nonneg_left n1 P0
      _ = ‖t‖ ^ 6 * ‖S‖ ^ 6 * ‖t‖ ^ 2 := by ring
      _ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left τsq M0
  have b2 : ‖t ^ 4 * S ^ 6 * u ^ 2 * R2‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := by
    have nl : ‖t ^ 4 * S ^ 6 * u ^ 2 * R2‖ = ‖t‖ ^ 4 * ‖S‖ ^ 6 * ‖R2‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, nu, one_pow, mul_one]
    rw [nl]
    calc ‖t‖ ^ 4 * ‖S‖ ^ 6 * ‖R2‖ ≤ ‖t‖ ^ 4 * ‖S‖ ^ 6 * ‖t‖ ^ 4 :=
          mul_le_mul_of_nonneg_left n2 (mul_nonneg (pow_nonneg τ0.le _) (pow_nonneg σ0.le _))
      _ = ‖t‖ ^ 6 * ‖S‖ ^ 6 * ‖t‖ ^ 2 := by ring
      _ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left τsq M0
  have b3 : ‖t ^ 3 * S ^ 6 * u ^ 3 * R3‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := by
    have nl : ‖t ^ 3 * S ^ 6 * u ^ 3 * R3‖ = ‖t‖ ^ 3 * ‖S‖ ^ 6 * ‖R3‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, nu, one_pow, mul_one]
    rw [nl]
    calc ‖t‖ ^ 3 * ‖S‖ ^ 6 * ‖R3‖ ≤ ‖t‖ ^ 3 * ‖S‖ ^ 6 * ‖t‖ ^ 5 :=
          mul_le_mul_of_nonneg_left n3 (mul_nonneg (pow_nonneg τ0.le _) (pow_nonneg σ0.le _))
      _ = ‖t‖ ^ 6 * ‖S‖ ^ 6 * ‖t‖ ^ 2 := by ring
      _ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left τsq M0
  have b4 : ‖t ^ 4 * S ^ 8 * u ^ 4 * R4‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := by
    have nl : ‖t ^ 4 * S ^ 8 * u ^ 4 * R4‖ = ‖t‖ ^ 4 * ‖S‖ ^ 8 * ‖R4‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, nu, one_pow, mul_one]
    rw [nl]
    calc ‖t‖ ^ 4 * ‖S‖ ^ 8 * ‖R4‖ ≤ ‖t‖ ^ 4 * ‖S‖ ^ 8 * ‖t‖ ^ 4 :=
          mul_le_mul_of_nonneg_left n4 (mul_nonneg (pow_nonneg τ0.le _) (pow_nonneg σ0.le _))
      _ = ‖t‖ ^ 6 * ‖S‖ ^ 6 * ‖t‖ ^ 2 * ‖S‖ ^ 2 := by ring
      _ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * ‖t‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left S1 (mul_nonneg M0 (sq_nonneg _))
      _ = ‖t‖ ^ 6 * ‖S‖ ^ 6 * ‖t‖ ^ 2 := mul_one _
      _ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left τsq M0
  have bc : ‖c‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := by
    refine nc.trans ?_
    calc ‖t‖ ^ 6 * ‖S‖ ^ 10 = ‖t‖ ^ 6 * ‖S‖ ^ 6 * ‖S‖ ^ 4 := by ring
      _ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left S4 M0
  have nE : ‖t ^ 5 * S ^ 6 * u * R1 + t ^ 4 * S ^ 6 * u ^ 2 * R2 + t ^ 3 * S ^ 6 * u ^ 3 * R3 +
      t ^ 4 * S ^ 8 * u ^ 4 * R4 + c‖ ≤ ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 :=
    FlatExtra.nle_add (FlatExtra.nle_add (FlatExtra.nle_add (FlatExtra.nle_add b1 b2) b3) b4) bc
  have nA : ‖t ^ 6 * S ^ 6 * G‖ = ‖t‖ ^ 6 * ‖S‖ ^ 6 * 7⁻¹ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, nG]
  have h49 : ‖t‖ ^ 6 * ‖S‖ ^ 6 * (7⁻¹ : ℝ) ^ 2 < ‖t‖ ^ 6 * ‖S‖ ^ 6 * 7⁻¹ :=
    mul_lt_mul_of_pos_left (by norm_num) A0
  have hlt : ‖t ^ 5 * S ^ 6 * u * R1 + t ^ 4 * S ^ 6 * u ^ 2 * R2 + t ^ 3 * S ^ 6 * u ^ 3 * R3 +
      t ^ 4 * S ^ 8 * u ^ 4 * R4 + c‖ < ‖t ^ 6 * S ^ 6 * G‖ := by
    rw [nA]
    exact lt_of_le_of_lt nE h49
  exact Deep22.no_dom e hlt

/-! ## No deep place -/

/-- **No deep place over the rank-one cusp** (Section 20.1). In the chart `a = tα`,
`b = 1 + tz`, `d = t` with `h = a + X` in the class `H`, shifts in the classes `B̄, C̄`,
`0 < ‖D‖ < ‖t‖` and `‖t r‖ ≤ 1`: the equations `Ψ₁ = r D³` and `Ψ₃ = 0` cannot both hold. -/
theorem cusp_false {B C X Y t α z r : C7} {H Bb Cb : ℕ} (hH : H ∈ [1, 2, 3, 4, 5])
    (hBb : Bb < 7) (hCb : Cb < 7) (ht0 : t ≠ 0) (ht : ‖t‖ ≤ 7⁻¹)
    (hz : ‖z - (H : C7)‖ ≤ 7⁻¹) (hα : ‖α - ((H * H : ℕ) : C7)‖ ≤ 7⁻¹)
    (hB : ‖B - (Bb : C7)‖ ≤ 7⁻¹) (hC : ‖C - (Cb : C7)‖ ≤ 7⁻¹)
    (hη : ‖t * α + X - (H : C7)‖ ^ 2 ≤ 7⁻¹)
    (hD0 : hessDet (t * α) (1 + t * z) t X Y ≠ 0)
    (hDt : ‖hessDet (t * α) (1 + t * z) t X Y‖ < ‖t‖) (hr : ‖t * r‖ ≤ 1)
    (h1 : Psi (t * α) (1 + t * z) t B C X Y 1 = r * hessDet (t * α) (1 + t * z) t X Y ^ 3)
    (h3 : Psi (t * α) (1 + t * z) t B C X Y 3 = 0) : False := by
  -- `ρ² = 1/7`
  obtain ⟨ρ, hρ0, hρ2⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = 7⁻¹ :=
    ⟨Real.sqrt 7⁻¹, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
  have hρ1 : ρ ≤ 1 := by
    by_contra hc1
    push_neg at hc1
    have h2 : 1 < ρ ^ 2 := by nlinarith
    rw [hρ2] at h2
    norm_num at h2
  have hρlt : ρ < 1 := by
    refine lt_of_le_of_ne hρ1 fun e => ?_
    rw [e] at hρ2
    norm_num at hρ2
  have hρ21 : ρ ^ 2 ≤ 1 := by
    rw [hρ2]
    norm_num
  have hρ2ρ : ρ ^ 2 ≤ ρ := by
    calc ρ ^ 2 = ρ * ρ := sq ρ
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ1 hρ0
      _ = ρ := mul_one ρ
  have nt1 : ‖t‖ ≤ 1 := ht.trans (by norm_num)
  have ntρ : ‖t‖ ≤ ρ ^ 2 := by
    rw [hρ2]
    exact ht
  -- the letters
  obtain ⟨D, hD⟩ : ∃ D : C7, D = hessDet (t * α) (1 + t * z) t X Y := ⟨_, rfl⟩
  rw [← hD] at hD0 hDt h1
  obtain ⟨h, hh⟩ : ∃ h : C7, h = t * α + X := ⟨_, rfl⟩
  rw [← hh] at hη
  obtain ⟨η, hηd⟩ : ∃ η : C7, η = h - (H : C7) := ⟨_, rfl⟩
  rw [← hηd] at hη
  have nη : ‖η‖ ≤ ρ := by
    by_contra hc
    have hc' : ρ < ‖η‖ := not_le.mp hc
    have h2 : ρ ^ 2 < ‖η‖ ^ 2 := pow_lt_pow_left₀ hc' hρ0 (by norm_num)
    rw [hρ2] at h2
    exact absurd hη (not_le.mpr h2)
  have nη1 : ‖η‖ ≤ 1 := nη.trans hρ1
  have uH : ‖(H : C7)‖ = 1 := by
    have hc : Nat.Coprime 7 H := by
      have hH' : H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5 := by simpa using hH
      rcases hH' with rfl | rfl | rfl | rfl | rfl <;> decide
    exact C7.norm_natCast_eq_one hc
  have nh : ‖h‖ = 1 := by
    have e : ‖h - (H : C7)‖ < ‖(H : C7)‖ := by
      rw [uH, ← hηd]
      exact lt_of_le_of_lt nη hρlt
    rw [UCensus.norm_eq_of_sub_lt e, uH]
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at nh
    exact zero_ne_one nh
  obtain ⟨hi, hhid⟩ : ∃ hi : C7, hi = h⁻¹ := ⟨_, rfl⟩
  have hhi : h * hi = 1 := by
    rw [hhid]
    exact mul_inv_cancel₀ h0
  have nhi : ‖hi‖ = 1 := by rw [hhid, norm_inv, nh, inv_one]
  -- the increments of the class
  obtain ⟨pa, hpa⟩ : ∃ pa : C7, pa = α - ((H * H : ℕ) : C7) := ⟨_, rfl⟩
  obtain ⟨pz, hpz⟩ : ∃ pz : C7, pz = z - (H : C7) := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ pB : C7, pB = B - (Bb : C7) := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ pC : C7, pC = C - (Cb : C7) := ⟨_, rfl⟩
  rw [← hpa] at hα
  rw [← hpz] at hz
  rw [← hpB] at hB
  rw [← hpC] at hC
  have e0 : h = (H : C7) + η := by
    rw [hηd]
    ring
  have e3 : α = ((H * H : ℕ) : C7) + pa := by
    rw [hpa]
    ring
  have e4 : z = (H : C7) + pz := by
    rw [hpz]
    ring
  have e6 : B = (Bb : C7) + pB := by
    rw [hpB]
    ring
  have e7 : C = (Cb : C7) + pC := by
    rw [hpC]
    ring
  have npa : ‖pa‖ ≤ ρ ^ 2 := by
    rw [hρ2]
    exact hα
  have npz : ‖pz‖ ≤ ρ ^ 2 := by
    rw [hρ2]
    exact hz
  have npB : ‖pB‖ ≤ ρ ^ 2 := by
    rw [hρ2]
    exact hB
  have npC : ‖pC‖ ≤ ρ ^ 2 := by
    rw [hρ2]
    exact hC
  have nα1 : ‖α‖ ≤ 1 := by
    rw [e3]
    exact FlatExtra.nle_add (FlatExtra.norm_nat_le _) (npa.trans hρ21)
  have nz1 : ‖z‖ ≤ 1 := by
    rw [e4]
    exact FlatExtra.nle_add (FlatExtra.norm_nat_le _) (npz.trans hρ21)
  have nB1 : ‖B‖ ≤ 1 := by
    rw [e6]
    exact FlatExtra.nle_add (FlatExtra.norm_nat_le _) (npB.trans hρ21)
  have nC1 : ‖C‖ ≤ 1 := by
    rw [e7]
    exact FlatExtra.nle_add (FlatExtra.norm_nat_le _) (npC.trans hρ21)
  have nσ : ‖((sig H : ℚ) : C7)‖ ≤ 1 := by
    have e : ((sig H : ℚ) : C7) = -((3 * H * (H + 1) : ℕ) : C7) := by
      unfold sig
      push_cast
      try ring
    rw [e, norm_neg]
    exact FlatExtra.norm_nat_le _
  -- `S = q/t` and `S = σ₁ η + ς`
  obtain ⟨S, hS⟩ : ∃ S : C7, S = (t - 1) * h ^ 3 -
      (1 + t * z) * (1 + t * z) * (z + 2) * h ^ 2 + (1 + t * z) ^ 3 * (2 * α + z) * h -
      (1 + t * z) ^ 3 * (α * (t * α - 1)) := ⟨_, rfl⟩
  have hsl : ‖S - ((sig H : ℚ) : C7) * η‖ ≤ ρ ^ 2 := by
    have SA : Small (ptC h α z B C 0 0 η pa pz pB pC t 0) ρ :=
      small_ptC hρ0 (ptC_le nh.le nα1 nz1 nB1 nC1 n_zero n_zero nη1 (npa.trans hρ21)
        (npz.trans hρ21) (npB.trans hρ21) (npC.trans hρ21) nt1 n_zero) nη npa npz npB npC ntρ
        (by
          rw [norm_zero]
          exact pow_nonneg hρ0 _)
    have a0 : ptC h α z B C 0 0 η pa pz pB pC t 0 0 =
        (H : C7) + ptC h α z B C 0 0 η pa pz pB pC t 0 10 := by
      rw [pc0, pc10]
      exact e0
    have a3 : ptC h α z B C 0 0 η pa pz pB pC t 0 3 =
        ((H * H : ℕ) : C7) + ptC h α z B C 0 0 η pa pz pB pC t 0 11 := by
      rw [pc3, pc11]
      exact e3
    have a4 : ptC h α z B C 0 0 η pa pz pB pC t 0 4 =
        (H : C7) + ptC h α z B C 0 0 η pa pz pB pC t 0 12 := by
      rw [pc4, pc12]
      exact e4
    have hs := s_lin hρ0 hρ1 SA (cls_facts hH).1 a0 a3 a4
    rw [eval_sQP, pc16, pc0, pc4, pc3, pc10] at hs
    rw [hS]
    exact hs
  obtain ⟨sv, hsv⟩ : ∃ sv : C7, sv = S - ((sig H : ℚ) : C7) * η := ⟨_, rfl⟩
  have nsv : ‖sv‖ ≤ ρ ^ 2 := by
    rw [hsv]
    exact hsl
  have nsv1 : ‖sv‖ ≤ 1 := nsv.trans hρ21
  have e8 : S = ((sig H : ℚ) : C7) * η + sv := by
    rw [hsv]
    ring
  have nS : ‖S‖ ≤ ρ := by
    have hση : ‖((sig H : ℚ) : C7) * η‖ ≤ ρ := by
      rw [norm_mul]
      calc ‖((sig H : ℚ) : C7)‖ * ‖η‖ ≤ 1 * ρ := mul_le_mul nσ nη (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
    rw [e8]
    exact FlatExtra.nle_add hση (nsv.trans hρ2ρ)
  have nS1 : ‖S‖ ≤ 1 := nS.trans hρ1
  have hS2 : ‖S‖ ^ 2 ≤ 7⁻¹ := by
    rw [← hρ2]
    exact pow_le_pow_left₀ (norm_nonneg _) nS 2
  -- the chart
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : C7, Y0 = Y - D * hi := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : C7, q = Wt22.qW (1 + t * z) h X Y0 := ⟨_, rfl⟩
  have hYY : Y0 + D * hi = Y := by
    rw [hY0]
    ring
  have P : Wt22.WPt (t * α) (1 + t * z) t B C X Y h hi Y0 D (D * B) (D * C) q :=
    ⟨hh, hhi, hD, hD0, hYY, rfl, rfl, hqd⟩
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  have hX : X = h - t * α := by
    rw [hh]
    ring
  have hY0b : Y0 = (1 + t * z) * (1 + t * z) * hi - t := by
    have g := f32
    rw [pk32, eval_sY0, pk4, pk26, pk5] at g
    rw [g]
    ring
  have hq : q = t * S := by
    have g := f2
    rw [pk2, eval_qP, pk5, pk0, pk4, pk3] at g
    rw [g, hS]
    ring
  -- the chart point is integral
  have nq : ‖q‖ ≤ 1 := by
    rw [hq]
    exact nmul nt1 nS1
  have nta : ‖t * α‖ ≤ 1 := nmul nt1 nα1
  have nb : ‖1 + t * z‖ ≤ 1 := FlatExtra.nle_add n_one (nmul nt1 nz1)
  have nβ : ‖1 + t * z - 1‖ ≤ 1 := nsub nb n_one
  have nX : ‖X‖ ≤ 1 := by
    rw [hX]
    exact nsub nh.le nta
  have nY0 : ‖Y0‖ ≤ 1 := by
    rw [hY0b]
    exact nsub (nmul (nmul nb nb) nhi.le) nt1
  have nD : ‖D‖ ≤ 1 := hDt.le.trans nt1
  have hwK : ∀ i, ‖ptK h hi q (t * α) (1 + t * z) t B C X Y0 D i‖ ≤ 1 :=
    ptK_le nh.le nq nta nβ nt1 nB1 nC1 nhi.le nb nX nY0 nD (nmul nD nB1) (nmul nD nC1)
  -- the checks
  obtain ⟨-, -, -, ⟨i11, v11, r11⟩, ⟨i12, -⟩, ⟨i13, -⟩⟩ := chk1_facts
  obtain ⟨-, -, ⟨i31, v31, r31⟩, ⟨i32, v32, r32⟩, ⟨i33, v33, r33⟩, ⟨i34, v34, r34⟩,
    ⟨ci, cr, cb, cu⟩⟩ := chk3_facts
  have hcl : clsOne (stageH 1 H K11s) (stageH 2 H G3s) Bb Cb = true := by
    have hc0 : ((List.range 7).all fun B' => (List.range 7).all fun C' =>
        clsOne (stageH 1 H K11s) (stageH 2 H G3s) B' C') = true := (cls_facts hH).2
    have hc1 := List.all_eq_true.mp hc0 Bb (List.mem_range.mpr hBb)
    exact List.all_eq_true.mp hc1 Cb (List.mem_range.mpr hCb)
  -- `K₁₁`
  have e11 : ∀ u' y : C7,
      eval (ptK h hi q (t * α) (1 + t * z) t B C X Y0 D) (kTil 1 1 (Wt22.chartN 1)) =
        t ^ 1 * eval (Function.update (ptC h α z B C S u' η pa pz pB pC t sv) 15 y) K11s +
          eval (ptK h hi q (t * α) (1 + t * z) t B C X Y0 D)
            (kRest 1 (kTil 1 1 (Wt22.chartN 1))) :=
    fun u' y => scK_pt h hi q α z t B C X Y0 D S u' η pa pz pB pC sv y 1 v11
  obtain ⟨k11, hk11⟩ : ∃ k11 : C7,
      k11 = eval (Function.update (ptC h α z B C S 0 η pa pz pB pC t sv) 15 0) K11s := ⟨_, rfl⟩
  have ek := e11 0 0
  rw [← hk11] at ek
  have hK : ∀ u' y : C7,
      eval (Function.update (ptC h α z B C S u' η pa pz pB pC t sv) 15 y) K11s = k11 := by
    intro u' y
    have a1 := e11 u' y
    exact mul_left_cancel₀ (pow_ne_zero 1 ht0) (by linear_combination ek - a1)
  have P0 : ClsPt (ptC h α z B C S 0 η pa pz pB pC t sv) ρ H Bb Cb :=
    clsPt_ptC (ptC_le nh.le nα1 nz1 nB1 nC1 nS1 n_zero nη1 (npa.trans hρ21) (npz.trans hρ21)
      (npB.trans hρ21) (npC.trans hρ21) nt1 nsv1) nη npa npz npB npC ntρ nsv e0 e3 e4 e6 e7 e8
  have nK : ‖k11‖ = 1 := cls_K hρ0 hρ2 P0 hcl fun y => hK 0 y
  -- the first equation
  have nR11 := kRest_pt (o := 1) hwK nt1 nα1 nz1 i11 r11
  have nk12 := int_le hwK i12
  have nk13 := int_le hwK i13
  have n3 := n3_aux nt1 nk13 nh hr
  have E1 := first_alg hq ek h1 (psi1_id P)
  obtain ⟨hS0, xeq, u, hu, nu, h524⟩ := first_eq ht0 ht hD0 hDt hS2 nK nR11 nk12 n3 E1
  -- the class
  have P1 : ClsPt (ptC h α z B C S u η pa pz pB pC t sv) ρ H Bb Cb :=
    clsPt_ptC (ptC_le nh.le nα1 nz1 nB1 nC1 nS1 nu.le nη1 (npa.trans hρ21) (npz.trans hρ21)
      (npB.trans hρ21) (npC.trans hρ21) nt1 nsv1) nη npa npz npB npC ntρ nsv e0 e3 e4 e6 e7 e8
  have h9 : ‖5 / 24 + ptC h α z B C S u η pa pz pB pC t sv 9 * k11‖ ≤ ρ ^ 2 := by
    rw [pc9, hρ2]
    exact h524
  obtain ⟨y, hy⟩ := cls_core hρ0 hρ2 P1 hcl (fun y => hK u y) h9
  have nG := norm_gam hρ2 hρlt hy
  -- the third equation
  have e31 := scK_pt h hi q α z t B C X Y0 D S u η pa pz pB pC sv y 1 v31
  have e32 := scK_pt h hi q α z t B C X Y0 D S u η pa pz pB pC sv y 2 v32
  have e33 := scK_pt h hi q α z t B C X Y0 D S u η pa pz pB pC sv y 3 v33
  have e34 := scK_pt h hi q α z t B C X Y0 D S u η pa pz pB pC sv y 2 v34
  have eG := eval_G3s (Function.update (ptC h α z B C S u η pa pz pB pC t sv) 15 y)
  rw [Function.update_of_ne (by norm_num : (9 : ℕ) ≠ 15),
    Function.update_of_ne (by norm_num : (8 : ℕ) ≠ 15), pc9, pc8] at eG
  have p3 := psi3_id P
  rw [h3, mul_zero] at p3
  have E3 := third_alg hq hu e31 e32 e33 e34 eG p3
  have nR31 := kRest_pt (o := 1) hwK nt1 nα1 nz1 i31 r31
  have nR32 := kRest_pt (o := 2) hwK nt1 nα1 nz1 i32 r32
  have nR33 := kRest_pt (o := 3) hwK nt1 nα1 nz1 i33 r33
  have nR34 := kRest_pt (o := 2) hwK nt1 nα1 nz1 i34 r34
  have n5 := c5_pt hwK hhi nα1 nz1 nt1 nhi.le hX hY0b xeq cb cu
  have n6 := c5Rest_pt hwK nt1 nS1 hq xeq ci cr
  exact third_eq ht0 hS0 ht hS2 nu nG nR31 nR32 nR33 nR34 (FlatExtra.nle_add n5 n6) E3

end NahmDR.Cusp24
