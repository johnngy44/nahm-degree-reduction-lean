import NahmDR.FP24Asm
import NahmDR.FP24Log
import NahmDR.Ent24Rank
import NahmDR.Ent24Unit
import NahmDR.BP24Fin

/-!
# The five flat pairs: at most one place outside the deep row

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 24.5 and
Section 24.20, for a number field. The matrix is `(tp, 1 + tq; 1 + tq, tg)` with
`‖t‖ = 7^{-(k+1)}` and `(p, q, g) ≡ (α, β, γ)` one of the five rank-one directions; the shift has
a pole (`τ = 1/C` small) and `B/C ≡ c ≡ q/g` modulo `7` (the flat pair `z̄ = c`). Put

  `t′ = tg`,  `z = q/g`,  `ε = p/g − z²`,  `ℓ = B/C`,  `u = ℓ − c`,
  `εa = z² + ε − ℓ²`,  `εb = z − ℓ`,  `εR = t′τ²r − 1/2`,  `Q = (XY − 1)/t′`.

* `eqn_of_lam`: in these coordinates `λ₁ = r`, `λ₂ = λ₃ = λ₄ = 0` are the four normalized
  equations `Eᵢ = 0` of `FP24Loc`.
* `chart_of`, `chart_pt`: a point with `‖D‖ = ‖t′‖` and `‖XY − 1‖ < ‖t′‖` is in the controlled
  chart; in particular `X̄ ≠ c`, because `D/t′ ≡ (X − ℓ)²/X`.
* `flat_card_le_one`: **at most one embedding `K → ℚ̄₇` has `‖t‖ ≤ ‖D‖`**, for `K = ℚ(x, y)`,
  `x + y ≠ 1`, with the Nahm equations, the four global units, `λ₁ = r ∈ ℚ` and
  `λ₂ = λ₃ = λ₄ = 0`. At such an embedding:
  - the rows `v(D) = 0` and `0 < v(D) ≤ v(t)` of the entry table (`Ent24.unit_row`,
    `Ent24.mid_row`, the pair is flat) give `‖D‖ = ‖t‖` and `‖XY − 1‖ < ‖t‖`: the chart;
  - the residue of `X` is in `𝔽₇` (`Frame.residue`), so a second embedding with the same norms
    (`Conj24.two_conj_isom`) is the same place (`Frame.unique`): `x ∈ ℚ₇` ("every such completion
    is `ℚ₇`");
  - Fermat and the second Nahm identity give the extra order `‖Q‖ < s` (`End24.log_step`);
  - only the two kernels remain, and the place is unique (`Frame.kernel_unique`).
  With the deep count (`Ent24.deep_card_le_three`) this bounds the degree by four.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP

namespace NahmDR.FP

/-! ## The coordinates -/

theorem eq_one_of_sq {a : ℝ} (h0 : 0 ≤ a) (h : a ^ 2 = 1) : a = 1 := by
  have h1 : (a - 1) * (a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · linarith

theorem aP_eq (c : ℕ) (t pe ℓ : C7) : aP c t (ℓ - (c : C7)) (pe - ℓ ^ 2) = t * pe := by
  unfold aP ell
  ring

theorem bP_eq (c : ℕ) (t zm ℓ : C7) : bP c t (ℓ - (c : C7)) (zm - ℓ) = 1 + t * zm := by
  unfold bP ell
  ring

theorem yP_eq {t X : C7} (ht0 : t ≠ 0) (hX0 : X ≠ 0) (Y : C7) :
    yP t X ((X * Y - 1) / t) = Y := by
  unfold yP
  have e : t * ((X * Y - 1) / t) = X * Y - 1 := by rw [mul_comm, div_mul_cancel₀ _ ht0]
  rw [e]
  have h := inv_mul_cancel₀ hX0
  linear_combination Y * h

theorem hP_eq_hess (c : ℕ) {t X : C7} (ht0 : t ≠ 0) (hX0 : X ≠ 0) (pe zm ℓ Y : C7) :
    hP c t (ℓ - (c : C7)) X ((X * Y - 1) / t) (pe - ℓ ^ 2) (zm - ℓ) =
      hessDet (t * pe) (1 + t * zm) t X Y := by
  unfold hP
  rw [aP_eq, bP_eq, yP_eq ht0 hX0]

/-- **The four normalized equations** are `λ₁ = r`, `λ₂ = λ₃ = λ₄ = 0`. -/
theorem eqn_of_lam {c : ℕ} {t pe zm B C r X Y u τ ea eb eR : C7}
    (hu : u = B * C⁻¹ - (c : C7)) (hτd : τ = C⁻¹) (head : ea = pe - (B * C⁻¹) ^ 2)
    (hebd : eb = zm - B * C⁻¹) (hRd : eR = t * C⁻¹ ^ 2 * r - 1 / 2) (ht0 : t ≠ 0)
    (hC0 : C ≠ 0) (hX0 : X ≠ 0) (h1 : lam (t * pe) (1 + t * zm) t B C X Y 1 = r)
    (hl : ∀ j ∈ [2, 3, 4], lam (t * pe) (1 + t * zm) t B C X Y j = 0) {i : ℕ} (hi : i ≤ 3) :
    Eqn c i t u τ X ((X * Y - 1) / t) ea eb eR = 0 := by
  subst hu hτd head hebd hRd
  have hi' : C⁻¹ ≠ 0 := inv_ne_zero hC0
  have eB : tauB c (B * C⁻¹ - (c : C7)) C⁻¹ / C⁻¹ = B := by
    unfold tauB
    have e : B * C⁻¹ - (c : C7) + (c : C7) = B * C⁻¹ := by ring
    rw [e, mul_div_assoc, div_self hi', mul_one]
  have eC : (C⁻¹)⁻¹ = C := inv_inv C
  unfold Eqn
  rw [aP_eq, bP_eq, eB, eC, yP_eq ht0 hX0, hP_eq_hess c ht0 hX0]
  by_cases h0 : i = 0
  · subst h0
    have hP1 : Psi (t * pe) (1 + t * zm) t B C X Y (0 + 1) =
        hessDet (t * pe) (1 + t * zm) t X Y ^ 3 * r := Asm22.Psi_one h1
    have ht1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    rw [if_pos rfl, hP1]
    generalize hessDet (t * pe) (1 + t * zm) t X Y = D
    linear_combination (-(C⁻¹ ^ 2 * X ^ 3 * D ^ 3 * r * t⁻¹ ^ 2)) * ht1
  · have hmem : i + 1 ∈ [2, 3, 4] := by
      simp
      omega
    rw [if_neg h0, Asm22.Psi_zero (hl (i + 1) hmem), mul_zero, zero_div, sub_zero]

/-! ## The chart at a point -/

/-- A point with `‖𝔇‖ = ‖t‖` and small first-order variables is in the controlled chart:
`𝔇/t ≡ (X − ℓ)²/X`, so `X − ℓ` is a unit. -/
theorem chart_of {c : ℕ} {t u τ X Q ea eb : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hτ0 : τ ≠ 0)
    (hτ : ‖τ‖ < 1) (hu : ‖u‖ < 1) (hea : ‖ea‖ < 1) (heb : ‖eb‖ < 1) (hQ : ‖Q‖ < 1)
    (hX : ‖X‖ = 1) (h1X : ‖1 + X‖ = 1) (hD : ‖hP c t u X Q ea eb‖ = ‖t‖) :
    Chart c t u τ X Q ea eb := by
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hX0 : X ≠ 0 := fun h => by
    rw [h, norm_zero] at hX
    exact zero_ne_one hX
  have hXi : ‖X⁻¹‖ = 1 := by rw [norm_inv, hX, inv_one]
  have hXi1 : ‖X⁻¹‖ ≤ 1 := le_of_eq hXi
  -- `δ = 𝔇/t` is a unit
  have hdl : ‖dl c t u X Q ea eb‖ = 1 := by
    rw [hP_eq hX0, norm_mul] at hD
    have h2 : ‖t‖ * ‖dl c t u X Q ea eb‖ = ‖t‖ * 1 := by
      rw [mul_one]
      exact hD
    exact mul_left_cancel₀ htp.ne' h2
  -- `δ − δ_base` is small
  have hl1 : ‖ell c u‖ ≤ 1 := by
    unfold ell
    exact nle_add' hu.le (FlatExtra.norm_nat_le c)
  have hl2 : ‖ell c u ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hl1
  have ha1 : ‖ell c u ^ 2 + ea‖ ≤ 1 := nle_add' hl2 hea.le
  have hc : ‖(ell c u ^ 2 + ea) * X⁻¹‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ ha1 (norm_nonneg _) hXi1
  have h2l : ‖-2 * ell c u‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ norm_neg_two_le (norm_nonneg _) hl1
  have hneb : ‖-eb‖ ≤ 1 := by
    rw [norm_neg]
    exact heb.le
  have i1 : ‖ea + (ell c u ^ 2 + ea) * X⁻¹ * Q + (-2 * ell c u) * eb + (-eb) * eb‖ ≤ 1 :=
    nle_add' (nle_add' (nle_add' hea.le (nle_mul1 hc hQ.le)) (nle_mul1 h2l heb.le))
      (nle_mul1 hneb heb.le)
  have hΔ : ‖dl c t u X Q ea eb - dl c t u X 0 0 0‖ < 1 := by
    rw [dl_sub]
    refine slt_add (slt_add (slt_add ?_ hQ) ?_) (slt_mul_right ht i1)
    · rw [mul_comm]
      exact slt_mul_right hea hXi1
    · rw [mul_comm]
      exact slt_mul_right heb norm_neg_two_le
  have hbase : ‖dl c t u X 0 0 0‖ = 1 := by
    have e : dl c t u X 0 0 0 = dl c t u X Q ea eb +
        -(dl c t u X Q ea eb - dl c t u X 0 0 0) := by ring
    have hlt : ‖-(dl c t u X Q ea eb - dl c t u X 0 0 0)‖ < ‖dl c t u X Q ea eb‖ := by
      rw [norm_neg, hdl]
      exact hΔ
    rw [e, FlatExtra.nadd_of_lt hlt, hdl]
  rw [dl_base hX0, norm_mul, norm_pow, hXi, mul_one] at hbase
  exact ⟨hX, h1X, eq_one_of_sq (norm_nonneg _) hbase, ht0, hτ0, ht, hu, hτ, hQ, hea, heb⟩

/-- **The chart at a point** in the coordinates of a flat pair. -/
theorem chart_pt {c : ℕ} {t pe zm B C X Y u τ ea eb : C7} (hu : u = B * C⁻¹ - (c : C7))
    (hτd : τ = C⁻¹) (head : ea = pe - (B * C⁻¹) ^ 2) (hebd : eb = zm - B * C⁻¹) (ht0 : t ≠ 0)
    (ht : ‖t‖ < 1) (hC0 : C ≠ 0) (hτ : ‖C⁻¹‖ < 1) (hℓ : ‖B * C⁻¹ - (c : C7)‖ < 1)
    (hz : ‖zm - (c : C7)‖ < 1) (hε : ‖pe - zm ^ 2‖ < 1) (hX : ‖X‖ = 1) (h1X : ‖1 + X‖ = 1)
    (hD : ‖hessDet (t * pe) (1 + t * zm) t X Y‖ = ‖t‖) (hS : ‖X * Y - 1‖ < ‖t‖) :
    Chart c t u τ X ((X * Y - 1) / t) ea eb := by
  subst hu hτd head hebd
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hX0 : X ≠ 0 := fun h => by
    rw [h, norm_zero] at hX
    exact zero_ne_one hX
  have hQ : ‖(X * Y - 1) / t‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one htp).mpr hS
  have heb : ‖zm - B * C⁻¹‖ < 1 := by
    have e : zm - B * C⁻¹ = (zm - (c : C7)) - (B * C⁻¹ - (c : C7)) := by ring
    rw [e]
    exact slt_sub hz hℓ
  have ic : ‖(c : C7)‖ ≤ 1 := FlatExtra.norm_nat_le c
  have izm : ‖zm‖ ≤ 1 := by
    have e : zm = (zm - (c : C7)) + (c : C7) := by ring
    rw [e]
    exact nle_add' hz.le ic
  have il : ‖B * C⁻¹‖ ≤ 1 := by
    have e : B * C⁻¹ = (B * C⁻¹ - (c : C7)) + (c : C7) := by ring
    rw [e]
    exact nle_add' hℓ.le ic
  have hea : ‖pe - (B * C⁻¹) ^ 2‖ < 1 := by
    have e : pe - (B * C⁻¹) ^ 2 = (pe - zm ^ 2) + (zm - B * C⁻¹) * (zm + B * C⁻¹) := by ring
    rw [e]
    exact slt_add hε (slt_mul_right heb (nle_add' izm il))
  refine chart_of ht0 ht (inv_ne_zero hC0) hτ hℓ hea heb hQ hX h1X ?_
  rw [hP_eq_hess c ht0 hX0]
  exact hD

/-! ## Two identities at a point -/

/-- `XY − 1 = (x + y − 1)/((1 − x)(1 − y))`. -/
theorem xy_sigma {x y : C7} (h1x : ‖1 - x‖ = 1) (h1y : ‖1 - y‖ = 1) :
    ‖x / (1 - x) * (y / (1 - y)) - 1‖ = ‖x + y - 1‖ := by
  have hx0 : 1 - x ≠ 0 := Val7.ne_zero_of_unit h1x
  have hy0 : 1 - y ≠ 0 := Val7.ne_zero_of_unit h1y
  have hx' : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x hx0
  have hy' : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y hy0
  have e : (x / (1 - x) * (y / (1 - y)) - 1) * ((1 - x) * (1 - y)) = x + y - 1 := by
    linear_combination (y / (1 - y) * (1 - y)) * hx' + x * hy'
  have h := congrArg norm e
  rw [norm_mul, norm_mul, h1x, h1y, mul_one, mul_one] at h
  exact h

/-- The extra order in the coordinate `Q`. -/
theorem Q_lt_of_log {t zm ε ℓ X Y x y ea eb : C7} {s : ℝ} (hs : 0 < s) (ht0 : t ≠ 0)
    (hea : ea = zm ^ 2 + ε - ℓ ^ 2) (heb : eb = zm - ℓ) (la : ‖ea‖ ≤ s) (lb : ‖eb‖ ≤ s)
    (izl : ‖zm + ℓ‖ ≤ 1) (hXY : ‖X * Y - 1‖ = ‖x + y - 1‖)
    (hlog : ‖x + y - 1‖ ≤ 7⁻¹ * (‖t‖ * ‖ε‖)) : ‖(X * Y - 1) / t‖ < s := by
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hε : ‖ε‖ ≤ s := by
    have e : ε = ea - eb * (zm + ℓ) := by
      rw [hea, heb]
      ring
    rw [e]
    exact nle_sub' la (nle_mul_r lb izl)
  rw [norm_div, hXY, div_lt_iff₀ htp]
  have h2 : (7⁻¹ : ℝ) * (‖t‖ * ‖ε‖) ≤ 7⁻¹ * (‖t‖ * s) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε htp.le) (by norm_num)
  have h3 : (0 : ℝ) < s * ‖t‖ := mul_pos hs htp
  nlinarith [hlog, h2, h3]

/-! ## The number field -/

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 4000000 in
/-- **At most one embedding outside the deep row** (Theorem 24.5 and Section 24.20). Let
`K = ℚ(x, y)`, where `(x, y)` is a solution of the Nahm equations of the matrix
`(tp, 1 + tq; 1 + tq, tg)` with `x + y ≠ 1`, `X, 1 + X, Y, 1 + Y` global units, `λ₁ = r ∈ ℚ`
and `λ₂ = λ₃ = λ₄ = 0`; `t, p, q, g, B, C` are rational with `‖t‖ = 7^{-(k+1)}`,
`(p, q, g) ≡ (α, β, γ)` a rank-one direction, a pole of `C`, and `B/C ≡ c ≡ q/g` with
`c ∈ {1, …, 5}` (the flat pair, whose outcome in the entry table is `1`). Then at most one
embedding `K → ℚ̄₇` has `‖t‖ ≤ ‖D‖`. -/
theorem flat_card_le_one {α β γ c : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57)
    (hr : (α, β, γ) ∈ Ent24.rk5) (hc : c ∈ [1, 2, 3, 4, 5])
    (hflat : (Ent24.pairOut α β γ c).1 = 1) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) (hC0 : Cq ≠ 0) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x + y - 1 ≠ 0)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (hcz : ‖(qq : C7) - (c : C7) * (gq : C7)‖ < 1) (hτ : ‖(Cq : C7)⁻¹‖ < 1)
    (hB : ‖(Cq : C7)⁻¹ * (Bq : C7) - (c : C7)‖ < 1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
      ‖(tq : C7)‖ ≤ ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
        ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖).card ≤ 1 := by
  obtain ⟨ug, uq, us, nε⟩ := Ent24.rank_norms hr hα hβ hγ
  -- the rational data
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htq0 : tq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos.ne
  have hg0 : gq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ug
    exact zero_ne_one ug
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  have hC : (Cq : C7)⁻¹ * (Cq : C7) = 1 := inv_mul_cancel₀ hCC
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  have hedC : (tq : C7) * (gq : C7) * (m : C7) = (ed : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- `t′ = tg`, `z = q/g`, `ε = p/g − z²`
  obtain ⟨zq, hz⟩ : ∃ zq : ℚ, zq = qq / gq := ⟨_, rfl⟩
  obtain ⟨εq, hεd⟩ : ∃ εq : ℚ, εq = pq / gq - zq ^ 2 := ⟨_, rfl⟩
  obtain ⟨sq, hs⟩ : ∃ sq : ℚ, sq = tq * gq := ⟨_, rfl⟩
  have hpg : pq / gq * gq = pq := div_mul_cancel₀ pq hg0
  have hqg : zq * gq = qq := by
    rw [hz]
    exact div_mul_cancel₀ qq hg0
  have q1 : sq * (zq ^ 2 + εq) = tq * pq := by
    rw [hs, hεd]
    linear_combination tq * hpg
  have q2 : sq * zq = tq * qq := by
    rw [hs]
    linear_combination tq * hqg
  have q3 : εq * gq ^ 2 = pq * gq - qq ^ 2 := by
    rw [hεd, ← hqg]
    linear_combination gq * hpg
  have c1 : (sq : C7) * ((zq : C7) ^ 2 + (εq : C7)) = (tq : C7) * (pq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) q1
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow] at h
    exact h
  have c2 : (sq : C7) * (zq : C7) = (tq : C7) * (qq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) q2
    simp only [Rat.cast_mul] at h
    exact h
  have c3 : (sq : C7) = (tq : C7) * (gq : C7) := by
    rw [hs, Rat.cast_mul]
  have c4 : (zq : C7) * (gq : C7) = (qq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hqg
    simp only [Rat.cast_mul] at h
    exact h
  have c5 : (εq : C7) * (gq : C7) ^ 2 = (pq : C7) * (gq : C7) - (qq : C7) ^ 2 := by
    have h := congrArg (fun r : ℚ => (r : C7)) q3
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub] at h
    exact h
  -- the norms
  have nt : ‖(sq : C7)‖ = ‖(tq : C7)‖ := by rw [c3, norm_mul, ug, mul_one]
  have uz : ‖(zq : C7)‖ = 1 := by
    have h := congrArg norm c4
    rw [norm_mul, ug, mul_one, uq] at h
    exact h
  have uz1 : ‖1 + (zq : C7)‖ = 1 := by
    have e : (1 + (zq : C7)) * (gq : C7) = (gq : C7) + (qq : C7) := by linear_combination c4
    have h := congrArg norm e
    rw [norm_mul, ug, mul_one, us] at h
    exact h
  have hε : ‖(εq : C7)‖ < 1 := by
    have h := congrArg norm c5
    rw [norm_mul, norm_pow, ug, one_pow, mul_one] at h
    rw [h]
    exact nε
  have hs0 : sq ≠ 0 := by
    rw [hs]
    exact mul_ne_zero htq0 hg0
  have hsC0 : (sq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hs0
  have hslt : ‖(sq : C7)‖ < 1 := by
    rw [nt, ht]
    exact hlt1
  have dα : (sq : C7) * ((zq : C7) ^ 2 + (εq : C7)) * (m : C7) = (ea : C7) := by
    rw [c1]
    exact heaC
  have dβ : (1 + (sq : C7) * (zq : C7)) * (m : C7) = (eb : C7) := by
    rw [c2]
    exact hebC
  have dδ : (sq : C7) * (m : C7) = (ed : C7) := by
    rw [c3]
    exact hedC
  -- the pole
  have hCn : 1 < ‖(Cq : C7)‖ := by
    have h1 : ‖(Cq : C7)⁻¹‖ * ‖(Cq : C7)‖ = 1 := by rw [← norm_mul, hC, norm_one]
    by_contra hcon
    have hle : ‖(Cq : C7)‖ ≤ 1 := not_lt.mp hcon
    have h2 : ‖(Cq : C7)⁻¹‖ * ‖(Cq : C7)‖ ≤ ‖(Cq : C7)⁻¹‖ * 1 :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    rw [h1, mul_one] at h2
    exact absurd hτ (not_lt.mpr h2)
  have hpole : 1 < max ‖(Bq : C7)‖ ‖(Cq : C7)‖ := lt_of_lt_of_le hCn (le_max_right _ _)
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hB0x : (1 : K) + x / (1 - x) ≠ 0 := fun h => by
    rw [h, zero_mul] at h1X1
    exact zero_ne_one h1X1
  have hB0y : (1 : K) + y / (1 - y) ≠ 0 := fun h => by
    rw [h, zero_mul] at h1Y1
    exact zero_ne_one h1Y1
  have hxK : x = x / (1 - x) / (1 + x / (1 - x)) := by
    rw [eq_div_iff hB0x]
    linear_combination (-1 : K) * hXx
  have hyK : y = y / (1 - y) / (1 + y / (1 - y)) := by
    rw [eq_div_iff hB0y]
    linear_combination (-1 : K) * hYy
  -- the parameters of the flat pair
  have htq1 : ‖(tq : C7)‖ < 1 := by
    rw [ht]
    exact hlt1
  have htqC0 : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr htq0
  have hc7 : c < 7 := by
    rcases mem_five hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hCi0 : (Cq : C7)⁻¹ ≠ 0 := inv_ne_zero hCC
  have hC7 : 7 ≤ ‖(Cq : C7)‖ := by
    have h1 : ‖((Cq⁻¹ : ℚ) : C7)‖ < 1 := by
      rw [Rat.cast_inv]
      exact hτ
    have h2 := Val7.rat_small h1
    rw [Rat.cast_inv] at h2
    exact seven_le_of_inv hCC h2
  have hpole7 : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖ := hC7.trans (le_max_right _ _)
  have hzc : ‖(zq : C7) - (c : C7)‖ < 1 := by
    have e : ((zq : C7) - (c : C7)) * (gq : C7) = (qq : C7) - (c : C7) * (gq : C7) := by
      linear_combination c4
    have h := congrArg norm e
    rw [norm_mul, ug, mul_one] at h
    rw [h]
    exact hcz
  have hℓ : ‖(Bq : C7) * (Cq : C7)⁻¹ - (c : C7)‖ < 1 := by
    rw [mul_comm]
    exact hB
  have hεC : ‖(zq : C7) ^ 2 + (εq : C7) - (zq : C7) ^ 2‖ < 1 := by
    have e : (zq : C7) ^ 2 + (εq : C7) - (zq : C7) ^ 2 = (εq : C7) := by ring
    rw [e]
    exact hε
  have ic : ‖(c : C7)‖ ≤ 1 := FlatExtra.norm_nat_le c
  have izl : ‖(zq : C7) + (Bq : C7) * (Cq : C7)⁻¹‖ ≤ 1 := by
    have e : (zq : C7) + (Bq : C7) * (Cq : C7)⁻¹ =
        ((zq : C7) - (c : C7)) + ((Bq : C7) * (Cq : C7)⁻¹ - (c : C7)) + ((c : C7) + (c : C7)) := by
      ring
    rw [e]
    exact nle_add' (nle_add' hzc.le hℓ.le) (nle_add' ic ic)
  obtain ⟨uu, huu⟩ : ∃ uu : C7, uu = (Bq : C7) * (Cq : C7)⁻¹ - (c : C7) := ⟨_, rfl⟩
  obtain ⟨τc, hτc⟩ : ∃ τc : C7, τc = (Cq : C7)⁻¹ := ⟨_, rfl⟩
  obtain ⟨pa, hpa⟩ : ∃ pa : C7,
      pa = (zq : C7) ^ 2 + (εq : C7) - ((Bq : C7) * (Cq : C7)⁻¹) ^ 2 := ⟨_, rfl⟩
  obtain ⟨pb, hpb⟩ : ∃ pb : C7, pb = (zq : C7) - (Bq : C7) * (Cq : C7)⁻¹ := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ pR : C7,
      pR = (sq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) - 1 / 2 := ⟨_, rfl⟩
  have ra : Lemma223.IsRat pa := by
    rw [hpa]
    exact (((Lemma223.isRat_rat zq).pow 2).add (Lemma223.isRat_rat εq)).sub
      (((Lemma223.isRat_rat Bq).mul (Lemma223.isRat_rat Cq).inv).pow 2)
  have rb : Lemma223.IsRat pb := by
    rw [hpb]
    exact (Lemma223.isRat_rat zq).sub ((Lemma223.isRat_rat Bq).mul (Lemma223.isRat_rat Cq).inv)
  have rR : Lemma223.IsRat pR := by
    have e : (sq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) - 1 / 2 =
        (sq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) - 1 * (2 : C7)⁻¹ := by ring
    rw [hpR, e]
    exact (((Lemma223.isRat_rat sq).mul ((Lemma223.isRat_rat Cq).inv.pow 2)).mul
      (Lemma223.isRat_rat rq)).sub (Lemma223.isRat_one.mul Lemma223.isRat_two.inv)
  have rρ : Lemma223.IsRat τc := by
    rw [hτc]
    exact (Lemma223.isRat_rat Cq).inv
  have hτc0 : τc ≠ 0 := by
    rw [hτc]
    exact hCi0
  -- **the facts at an embedding outside the deep row**
  have fact : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖(tq : C7)‖ ≤ ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
        ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ →
      Chart c (sq : C7) uu τc (emb σ (x / (1 - x)))
          ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (sq : C7)) pa pb ∧
        (∀ i, i ≤ 3 → Eqn c i (sq : C7) uu τc (emb σ (x / (1 - x)))
          ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (sq : C7)) pa pb pR = 0) ∧
        End24.Deep sq zq εq m ea eb ed (emb σ x) (emb σ y) ∧
        ‖emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1‖ = ‖emb σ x + emb σ y - 1‖ ∧
        ‖emb σ x / (1 - emb σ x) - (zq : C7)‖ = 1 ∧
        emb σ x = emb σ (x / (1 - x)) / (1 + emb σ (x / (1 - x))) ∧
        emb σ y = emb σ (y / (1 - y)) / (1 + emb σ (y / (1 - y))) := by
    intro σ hP
    -- units at the embedding
    have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
    have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
    have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
    have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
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
    have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
      have e := congrArg (emb σ) E1
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    have E2c : (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed := by
      have e := congrArg (emb σ) E2
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    have eX1 : emb σ (1 + x / (1 - x)) = 1 + emb σ (x / (1 - x)) := by
      rw [map_add (emb σ), map_one (emb σ)]
    have eY1 : emb σ (1 + y / (1 - y)) = 1 + emb σ (y / (1 - y)) := by
      rw [map_add (emb σ), map_one (emb σ)]
    rw [eX1] at aX1
    rw [eY1] at aY1
    have hX0c : emb σ (x / (1 - x)) ≠ 0 := Val7.ne_zero_of_unit aX
    -- the determinant and the coefficients in `ℂ₇`
    have eDet : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
        ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y))) =
        hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
          (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
      rw [map_hessDet (emb σ)]
      simp only [map_mul, map_add, map_one, map_ratCast]
    have hl1c : lam ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (Bq : C7) (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) 1 = (rq : C7) := by
      have h := congrArg (emb σ) hl1
      rw [map_lam (emb σ)] at h
      simp only [map_mul, map_add, map_one, map_ratCast] at h
      exact h
    have hlc : ∀ j ∈ [2, 3, 4], lam ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
        ((tq : C7) * (gq : C7)) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
        (emb σ (y / (1 - y))) j = 0 := by
      intro j hj
      have h := congrArg (emb σ) (hl j hj)
      rw [map_lam (emb σ), RingHom.map_zero (emb σ)] at h
      simp only [map_mul, map_add, map_one, map_ratCast] at h
      exact h
    -- the rows `v(D) = 0` and `0 < v(D) ≤ v(t)` of the entry table
    have ip : ‖(pq : C7)‖ ≤ 1 := Cen22.int_of_cong hα
    have iq : ‖(qq : C7)‖ ≤ 1 := Cen22.int_of_cong hβ
    have na : ‖(tq : C7) * (pq : C7)‖ < 1 := slt_mul_right htq1 ip
    have nb : ‖1 + (tq : C7) * (qq : C7) - 1‖ < 1 := by
      have e : 1 + (tq : C7) * (qq : C7) - 1 = (tq : C7) * (qq : C7) := by ring
      rw [e]
      exact slt_mul_right htq1 iq
    have nd : ‖(tq : C7) * (gq : C7)‖ < 1 := slt_mul_right htq1 ug.le
    have hup : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
        ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ < 1 :=
      Ent24.unit_row na nb nd (Lemma223.isRat_rat Bq) (Lemma223.isRat_rat Cq)
        (Lemma223.isRat_rat rq) hpole7 aX aX1 aY aY1 hl1c (hlc 2 (by simp)) (hlc 3 (by simp))
    have hlow : ‖(tq : C7)‖ ≤ ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
        ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ := by
      rw [← eDet]
      exact hP
    obtain ⟨T, S, hTD, hSD, uT, iS, hneed⟩ := Ent24.mid_row hd hc7 htqC0 htq1 hα hβ hγ hC hτ hB
      aX aX1 aY (fun j hj => Asm22.Psi_zero (hlc j hj)) hlow hup
    have hS0 := Ent24.need_flat hflat hneed
    have hS1 : ‖S‖ < 1 := hS0
    have nD : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
        ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ = ‖(tq : C7)‖ := by
      have h := congrArg norm hTD
      rw [norm_mul, uT, one_mul] at h
      exact h
    have nS : ‖emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1‖ < ‖(tq : C7)‖ := by
      have h := congrArg norm hSD
      rw [norm_mul, nD] at h
      rw [← h]
      have htp : 0 < ‖(tq : C7)‖ := norm_pos_iff.mpr htqC0
      calc ‖S‖ * ‖(tq : C7)‖ < 1 * ‖(tq : C7)‖ := mul_lt_mul_of_pos_right hS1 htp
        _ = ‖(tq : C7)‖ := one_mul _
    -- in the coordinates `t′ = tg`, `z = q/g`, `ε = p/g − z²`
    rw [← c1, ← c2, ← c3, ← nt] at nD
    rw [← nt] at nS
    rw [← c1, ← c2, ← c3] at hl1c
    have hlc' : ∀ j ∈ [2, 3, 4], lam ((sq : C7) * ((zq : C7) ^ 2 + (εq : C7)))
        (1 + (sq : C7) * (zq : C7)) (sq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
        (emb σ (y / (1 - y))) j = 0 := by
      intro j hj
      have h := hlc j hj
      rw [← c1, ← c2, ← c3] at h
      exact h
    have C0 : Chart c (sq : C7) uu τc (emb σ (x / (1 - x)))
        ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (sq : C7)) pa pb :=
      chart_pt huu hτc hpa hpb hsC0 hslt hCC hτ hℓ hzc hεC aX aX1 nD nS
    have hEq : ∀ i, i ≤ 3 → Eqn c i (sq : C7) uu τc (emb σ (x / (1 - x)))
        ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (sq : C7)) pa pb pR = 0 :=
      fun i hi => eqn_of_lam huu hτc hpa hpb hpR hsC0 hCC hX0c hl1c hlc' hi
    -- the Nahm point
    have hXYn : ‖emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1‖ = ‖emb σ x + emb σ y - 1‖ := by
      rw [sX, sY]
      exact xy_sigma n1x n1y
    have hσ0 : emb σ x + emb σ y - 1 ≠ 0 := by
      have e : emb σ (x + y - 1) = emb σ x + emb σ y - 1 := by
        rw [map_sub (emb σ), map_add (emb σ), map_one (emb σ)]
      rw [← e]
      exact (map_ne_zero (emb σ)).mpr hxy
    have hσ' : ‖emb σ x + emb σ y - 1‖ < ‖(sq : C7)‖ := by
      rw [← hXYn]
      exact nS
    have DD : End24.Deep sq zq εq m ea eb ed (emb σ x) (emb σ y) :=
      ⟨hm, dα, dβ, dδ, hslt, hs0, uz, uz1, nx, n1x, ny, n1y, E1c, E2c, hσ0, hσ'⟩
    -- `X − z` is a unit
    have hw : ‖emb σ x / (1 - emb σ x) - (zq : C7)‖ = 1 := by
      rw [← sX]
      have e : emb σ (x / (1 - x)) - (zq : C7) = (emb σ (x / (1 - x)) - ell c uu) + -pb := by
        rw [hpb, huu]
        unfold ell
        ring
      have hlt : ‖-pb‖ < ‖emb σ (x / (1 - x)) - ell c uu‖ := by
        rw [norm_neg, C0.hXl]
        exact C0.heb
      rw [e, FlatExtra.nadd_of_lt hlt, C0.hXl]
    -- `x` from `X`, `y` from `Y`
    have ex : emb σ x = emb σ (x / (1 - x)) / (1 + emb σ (x / (1 - x))) := by
      have h := congrArg (emb σ) hxK
      rw [map_div₀ (emb σ), eX1] at h
      exact h
    have ey : emb σ y = emb σ (y / (1 - y)) / (1 + emb σ (y / (1 - y))) := by
      have h := congrArg (emb σ) hyK
      rw [map_div₀ (emb σ), eY1] at h
      exact h
    exact ⟨C0, hEq, DD, hXYn, hw, ex, ey⟩
  -- **the count**
  classical
  refine Finset.card_le_one.mpr fun σ hσ σ' hσ' => ?_
  have hP := (Finset.mem_filter.mp hσ).2
  have hP' := (Finset.mem_filter.mp hσ').2
  obtain ⟨C1, hE1, D1, hXY1, hw1, ex1, ey1⟩ := fact σ hP
  obtain ⟨C2, hE2, D2, hXY2, hw2, ex2, ey2⟩ := fact σ' hP'
  -- the frame of the transverse vector
  have nR : ‖pR‖ < 1 := C1.eR_lt hc (hE1 0 (by norm_num))
  obtain ⟨s, c0, η0, η1, η2, η3, F⟩ := exists_frame ra rb rR rρ hτc0 C1.hea C1.heb nR C1.hτ
  -- the extra order at every embedding outside the deep row
  have extra : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖(tq : C7)‖ ≤ ‖emb ρ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
        ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ →
      ‖(emb ρ (x / (1 - x)) * emb ρ (y / (1 - y)) - 1) / (sq : C7)‖ < s := by
    intro ρ hPρ
    obtain ⟨Cρ, hEρ, Dρ, hXYρ, hwρ, exρ, eyρ⟩ := fact ρ hPρ
    -- the completion is `ℚ₇`
    have hrat : ρ x ∈ (algebraMap ℚ_[7] (PadicAlgCl 7)).range := by
      by_contra hnot
      obtain ⟨ρ₁, hne, hnorm⟩ := Conj24.two_conj_isom ρ x hnot
      have nρ₁ : ∀ w : K, ‖emb ρ₁ w‖ = ‖emb ρ w‖ := fun w => by
        rw [emb_apply, emb_apply, norm_ιA, norm_ιA]
        exact hnorm w
      have hP₁ : ‖(tq : C7)‖ ≤ ‖emb ρ₁ (hessDet ((tq : K) * (pq : K))
          (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ := by
        rw [nρ₁]
        exact hPρ
      obtain ⟨C₁, hE₁, D₁, hXY₁, hw₁, ex₁, ey₁⟩ := fact ρ₁ hP₁
      obtain ⟨n, hn, hXn⟩ := F.residue hc Cρ hEρ
      have hXn₁ : ‖emb ρ₁ (x / (1 - x)) - (n : C7)‖ < 1 := by
        have e1 : emb ρ₁ (x / (1 - x)) - (n : C7) = emb ρ₁ (x / (1 - x) - (n : K)) := by
          rw [map_sub (emb ρ₁), map_natCast (emb ρ₁)]
        have e2 : emb ρ (x / (1 - x)) - (n : C7) = emb ρ (x / (1 - x) - (n : K)) := by
          rw [map_sub (emb ρ), map_natCast (emb ρ)]
        rw [e1, nρ₁, ← e2]
        exact hXn
      have hXX : ‖emb ρ₁ (x / (1 - x)) - emb ρ (x / (1 - x))‖ < 1 := by
        have e : emb ρ₁ (x / (1 - x)) - emb ρ (x / (1 - x)) =
            (emb ρ₁ (x / (1 - x)) - (n : C7)) - (emb ρ (x / (1 - x)) - (n : C7)) := by ring
        rw [e]
        exact slt_sub hXn₁ hXn
      obtain ⟨eX, -⟩ := F.unique hc Cρ C₁ hEρ hE₁ hXX
      have hx : emb ρ₁ x = emb ρ x := by rw [ex₁, exρ, eX]
      rw [emb_apply, emb_apply] at hx
      exact hne (ιA_injective hx)
    -- Fermat, and the second Nahm identity
    have hux : ‖ιA (ρ x)‖ = 1 := by
      rw [← emb_apply]
      exact Dρ.ux
    have hx6 : ‖emb ρ x ^ 6 - 1‖ ≤ 7⁻¹ := by
      rw [emb_apply]
      exact End24.norm_pow_six_of_padic hrat hux
    have hlog := End24.log_step Dρ hwρ hx6
    exact Q_lt_of_log F.hs0 hsC0 hpa hpb F.la F.lb izl hXYρ hlog
  -- the two places coincide
  obtain ⟨eX, eQ⟩ := F.kernel_unique hc C1 C2 hE1 hE2 (extra σ hP) (extra σ' hP')
  have e1 := eq_of_div_eq hsC0 eQ
  have hX0 : emb σ (x / (1 - x)) ≠ 0 := Val7.ne_zero_of_unit C1.hX
  have eY : emb σ' (y / (1 - y)) = emb σ (y / (1 - y)) := by
    rw [eX] at e1
    have e2 : emb σ (x / (1 - x)) * (emb σ' (y / (1 - y)) - emb σ (y / (1 - y))) = 0 := by
      linear_combination e1
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h hX0
    · exact sub_eq_zero.mp h
  have hx : emb σ x = emb σ' x := by rw [ex1, ex2, eX]
  have hy : emb σ y = emb σ' y := by rw [ey1, ey2, eY]
  exact embedding_ext hgen hx hy

end Field

end NahmDR.FP
