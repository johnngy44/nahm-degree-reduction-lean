import NahmDR.Flat24B
import NahmDR.Lemma223

/-!
# The flat fibres: the transverse coordinates

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 15.3. Let the
datum `(t, α, β, γ, B, C, r̃)` of a conic place lie in one of the flat fibres with `γ ≡ 1`
(directions `(0,0,1)` and `(1,6,1)`). In the normalised chart (`t′ = tγ`, `α′ = α/γ`, `β′ = β/γ`,
`ρ = t′ r̃`) the family `f = famOf a B₀ C₀` has the base point
`p* = (aS f, bS f, lBs f C, lCs f t′ C, lR f t′ C)` of the same residues, so the transverse
coordinates `τ = (α′, β′, B, C, ρ) − p*` are small (`flat_small`). If the datum is rational and
`τ ≠ 0`, then `τ = w η` with `w` the coordinate of largest norm (`w ≠ 0`, `‖w‖ < 1`) and `η`
integral with residues `e`, not all zero (`flat_transverse`); for the families `1, 3` the
`C`-coordinate of `τ` is `0`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Calc NahmDR.QPoly NahmDR.Cen22 NahmDR.Cusp24 NahmDR.FPoly
  NahmDR.Res22 NahmDR.Lemma223

namespace NahmDR.Con24

namespace Flat

/-- The family of a flat entry with `γ ≡ 1`. -/
def famOf (a B0 C0 : ℕ) : ℕ :=
  if a = 0 then (if B0 = 1 then 1 else 2) else (if B0 = 3 ∧ C0 = 3 then 4 else 3)

/-- The residues of a flat entry with `γ ≡ 1` are those of the base point of its family. -/
def famChk (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let f := famOf e.1 e.2.2.2.1 e.2.2.2.2.1
  let base := famBase f (e.2.2.2.2.1 : ZMod 7)
  decide (f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) &&
    (decide ((e.1 : ZMod 7) = base.getD 0 0) && (decide ((e.2.1 : ZMod 7) = base.getD 1 0) &&
      (decide ((e.2.2.2.1 : ZMod 7) = base.getD 3 0) &&
        (decide ((e.2.2.2.2.2 : ZMod 7) = base.getD 5 0) &&
          decide (base.getD 2 0 = 1)))))

theorem famChk_all : ∀ e ∈ flat24, e.2.2.1 = 1 → famChk e = true := by decide

theorem flat_fam {a b g B0 C0 r : ℕ} (h : (a, b, g, B0, C0, r) ∈ flat24) (hg : g = 1) :
    (famOf a B0 C0 = 1 ∨ famOf a B0 C0 = 2 ∨ famOf a B0 C0 = 3 ∨ famOf a B0 C0 = 4) ∧
    (a : ZMod 7) = (famBase (famOf a B0 C0) (C0 : ZMod 7)).getD 0 0 ∧
    (b : ZMod 7) = (famBase (famOf a B0 C0) (C0 : ZMod 7)).getD 1 0 ∧
    (B0 : ZMod 7) = (famBase (famOf a B0 C0) (C0 : ZMod 7)).getD 3 0 ∧
    (r : ZMod 7) = (famBase (famOf a B0 C0) (C0 : ZMod 7)).getD 5 0 := by
  have hc := famChk_all _ h hg
  unfold famChk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hc
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The `C`-coordinate of the base point is `C` itself for the families `1, 3`. -/
theorem lCs_13 {f : ℕ} (hf : f = 1 ∨ f = 3) (t C : C7) : lCs f t C = C := by
  unfold lCs
  rw [if_pos hf]

/-- `C ≡ c` with `c = C₀` is the fourth base residue. -/
theorem famBase_four (f : ℕ) (c : ZMod 7) (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4)
    (h24 : (f = 2 ∨ f = 4) → c = 3) : (famBase f c).getD 4 0 = c := by
  rcases hf with rfl | rfl | rfl | rfl
  · rfl
  · rw [h24 (Or.inl rfl)]
    rfl
  · rfl
  · rw [h24 (Or.inr rfl)]
    rfl

/-! ## Rationality of the base point -/

theorem isRat_aS (f : ℕ) : IsRat (aS f) := by
  unfold aS
  split_ifs
  · exact ⟨0, Rat.cast_zero⟩
  · exact isRat_one

theorem isRat_bS (f : ℕ) : IsRat (bS f) := by
  unfold bS
  split_ifs
  · exact ⟨0, Rat.cast_zero⟩
  · exact ⟨-1, by push_cast; ring⟩

theorem isRat_half : IsRat (2⁻¹ : C7) := isRat_two.inv

theorem isRat_lBs (f : ℕ) {C : C7} (hC : IsRat C) : IsRat (lBs f C) := by
  unfold lBs
  split_ifs
  · exact isRat_one
  · exact isRat_two
  · obtain ⟨q, hq⟩ := hC
    exact ⟨-q, by rw [Rat.cast_neg, hq]⟩
  · obtain ⟨q, hq⟩ := isRat_half
    exact ⟨-q, by rw [Rat.cast_neg, hq]⟩

theorem isRat_lCs (f : ℕ) {t C : C7} (ht : IsRat t) (hC : IsRat C) : IsRat (lCs f t C) := by
  unfold lCs
  split_ifs
  · exact hC
  · exact ht.sub isRat_half
  · obtain ⟨q, hq⟩ := isRat_half
    exact ⟨-q, by rw [Rat.cast_neg, hq]⟩

theorem isRat_lR (f : ℕ) {t C : C7} (ht : IsRat t) (hC : IsRat C) : IsRat (lR f t C) := by
  unfold lR
  have h24 : IsRat (24⁻¹ : C7) := ⟨24⁻¹, by push_cast; ring⟩
  exact (ht.mul h24).add (((isRat_lCs f ht hC).pow 2).mul isRat_half)

/-! ## The transverse coordinates are small -/

theorem near_one_inv {γ : C7} (h : ‖γ - ((1 : ℕ) : C7)‖ < 1) : ‖γ⁻¹ - 1‖ < 1 ∧ ‖γ‖ = 1 := by
  rw [Nat.cast_one] at h
  have hγ : ‖γ‖ = 1 := by
    have e : γ = 1 + (γ - 1) := by ring
    have hne : ‖(1 : C7)‖ ≠ ‖γ - 1‖ := by
      rw [norm_one]
      exact h.ne'
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one]
    exact max_eq_left h.le
  have hγ0 : γ ≠ 0 := by
    intro e
    rw [e, norm_zero] at hγ
    exact zero_ne_one hγ
  refine ⟨?_, hγ⟩
  have e : γ⁻¹ - 1 = -(γ⁻¹ * (γ - 1)) := by
    linear_combination inv_mul_cancel₀ hγ0
  rw [e, norm_neg, norm_mul, norm_inv, hγ, inv_one, one_mul]
  exact h

/-- **The transverse coordinates of a flat datum are small.** -/
theorem flat_small {a b g B0 C0 r : ℕ} (hfl : (a, b, g, B0, C0, r) ∈ flat24) (hg : g = 1)
    {t α β γ B C rr : C7} (ht : ‖t‖ < 1) (cα : ‖α - (a : C7)‖ < 1) (cβ : ‖β - (b : C7)‖ < 1)
    (cγ : ‖γ - (g : C7)‖ < 1) (cB : ‖B - (B0 : C7)‖ < 1) (cC : ‖C - (C0 : C7)‖ < 1)
    (cρ : ‖t * rr - (r : C7)‖ < 1) (h24 : (famOf a B0 C0 = 2 ∨ famOf a B0 C0 = 4) → C0 = 3) :
    ‖α * γ⁻¹ - aS (famOf a B0 C0)‖ < 1 ∧ ‖β * γ⁻¹ - bS (famOf a B0 C0)‖ < 1 ∧
      ‖B - lBs (famOf a B0 C0) C‖ < 1 ∧ ‖C - lCs (famOf a B0 C0) (t * γ) C‖ < 1 ∧
      ‖t * γ * rr - lR (famOf a B0 C0) (t * γ) C‖ < 1 := by
  subst hg
  obtain ⟨hf, ha, hb, hB, hr⟩ := flat_fam hfl rfl
  set f := famOf a B0 C0 with hfd
  obtain ⟨hgi, nγ⟩ := near_one_inv cγ
  have iα : ‖α‖ ≤ 1 := int_of_cong cα
  have iβ : ‖β‖ ≤ 1 := int_of_cong cβ
  have iB : ‖B‖ ≤ 1 := int_of_cong cB
  have iC : ‖C‖ ≤ 1 := int_of_cong cC
  have iρ : ‖t * rr‖ ≤ 1 := int_of_cong cρ
  have igi : ‖γ⁻¹‖ ≤ 1 := by rw [norm_inv, nγ, inv_one]
  have rgi : resC γ⁻¹ = 1 := by
    rw [← resC_one]
    exact resC_cong igi (le_of_eq norm_one) hgi
  have rγ : resC γ = 1 := by
    rw [resC_nat cγ, Nat.cast_one, map_one]
  have ntγ : ‖t * γ‖ < 1 := by
    rw [norm_mul, nγ, mul_one]
    exact ht
  have cC' : (f = 1 ∨ f = 3) → ‖C - (C0 : C7)‖ < 1 := fun _ => cC
  obtain ⟨i1, i2, i3, i4, i5, r1, r2, -, r4, r5, r6⟩ := base_res (c := C0) hf ntγ iC cC'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine sub_lt_of_resC (nmul iα igi) i1 ?_
    rw [resC_mul iα igi, rgi, mul_one, resC_nat cα, r1, ha]
  · refine sub_lt_of_resC (nmul iβ igi) i2 ?_
    rw [resC_mul iβ igi, rgi, mul_one, resC_nat cβ, r2, hb]
  · refine sub_lt_of_resC iB i3 ?_
    rw [resC_nat cB, r4, hB]
  · refine sub_lt_of_resC iC i4 ?_
    rw [resC_nat cC, r5]
    congr 1
    exact (famBase_four f (C0 : ZMod 7) hf fun h => by rw [h24 h] <;> decide).symm
  · have e : t * γ * rr = (t * rr) * γ := by ring
    have iγ : ‖γ‖ ≤ 1 := nγ.le
    refine sub_lt_of_resC (by rw [e]; exact nmul iρ iγ) i5 ?_
    rw [e, resC_mul iρ iγ, rγ, mul_one, resC_nat cρ, r6, hr]

/-! ## The normalisation by the largest coordinate -/

/-- **Normalisation.** Five rational numbers, not all zero: one of them has the largest norm, and
the quotients by it are rational and integral. -/
theorem max_coord (v : Fin 5 → C7) (hne : ∃ k, v k ≠ 0) :
    ∃ i : Fin 5, v i ≠ 0 ∧ ∀ k, ‖v k‖ ≤ ‖v i‖ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun k => ‖v k‖
  refine ⟨i, fun h0 => ?_, hi⟩
  obtain ⟨k, hk⟩ := hne
  have h1 := hi k
  rw [h0, norm_zero] at h1
  exact hk (norm_le_zero_iff.mp h1)

theorem natCast_zmod_eq_zero {n : ℕ} (h : ‖(n : C7)‖ < 1) : (n : ZMod 7) = 0 := by
  have h' : ‖(0 : C7) - (n : C7)‖ < 1 := by
    rw [zero_sub, norm_neg]
    exact h
  have e := resC_nat h'
  rw [resC_zero] at e
  exact φ7_injective (e.symm.trans (map_zero φ7).symm)

theorem natCast_zmod_eq_one {n : ℕ} (h : ‖(1 : C7) - (n : C7)‖ < 1) : (n : ZMod 7) = 1 := by
  have e := resC_nat h
  rw [resC_one] at e
  exact φ7_injective (e.symm.trans (map_one φ7).symm)

/-! ## At a flat conic place the reduction lies on the curve -/

set_option maxHeartbeats 1000000 in
/-- **`δ′ ≡ g(h)` at a flat conic place** (`XY ≡ 1` to order `t`): with `t′ = tγ`, `α′ = α/γ`,
`β′ = β/γ`, `δ′ = δ/γ` and `h = tα + X`, `t′ (δ′ − h) = (XY − 1) + t′ (α′Y − 2β′ − t′β′²)`
(families `1, 2`), and `X t′ (q δ′ − (q + 1)²) = h q (XY − 1) + t′ h (α′ − 1) − t′ X q (…)`
with `q = h − t′` (families `3, 4`). -/
theorem flat_dg {a b g B0 C0 r : ℕ} {t α β γ B C rr X Y δ : C7}
    (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) (nγ : ‖γ‖ = 1) {f : ℕ}
    (cα : ‖α * γ⁻¹ - aS f‖ < 1) (cβ : ‖β * γ⁻¹ - bS f‖ < 1) :
    ‖δ * γ⁻¹ - gOf f (t * γ) (t * α + X)‖ < 1 := by
  have hγ0 : γ ≠ 0 := by
    intro e
    rw [e, norm_zero] at nγ
    exact zero_ne_one nγ
  have hgi : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ0
  have nt : 0 < ‖t‖ := norm_pos_iff.mpr P.ht0
  have hD := P.hD
  unfold hessDet at hD
  have nY : ‖Y‖ = 1 := by
    have h1 : ‖X * Y - 1‖ < ‖(1 : C7)‖ := by
      rw [norm_one]
      exact P.hσ.trans P.ht
    have h2 := UCensus.norm_eq_of_sub_lt h1
    rw [norm_one, norm_mul, P.hX, one_mul] at h2
    exact h2
  have nγi : ‖γ⁻¹‖ = 1 := by rw [norm_inv, nγ, inv_one]
  have ntγ : ‖t * γ‖ = ‖t‖ := by rw [norm_mul, nγ, mul_one]
  have ntγ1 : ‖t * γ‖ < 1 := by
    rw [ntγ]
    exact P.ht
  have iβ' : ‖β * γ⁻¹‖ ≤ 1 := nle_mul P.iβ nγi.le
  unfold aS at cα
  unfold bS at cβ
  unfold gOf
  by_cases hf : f ≤ 2
  · rw [if_pos hf] at cα cβ ⊢
    rw [sub_zero] at cα cβ
    have key : t * γ * (δ * γ⁻¹ - (t * α + X)) = (X * Y - 1) +
        t * γ * (α * γ⁻¹ * Y - 2 * (β * γ⁻¹) - t * γ * (β * γ⁻¹) ^ 2) := by
      linear_combination (-γ * γ⁻¹) * hD +
        (X * Y + X * γ * t + α * γ * t ^ 2 + β ^ 2 * γ * γ⁻¹ * t ^ 2 - 1) * hgi
    have hlt : ‖t * γ * (δ * γ⁻¹ - (t * α + X))‖ < ‖t‖ := by
      rw [key]
      refine Gauss7.ultra_add_lt P.hσ ?_
      rw [norm_mul, ntγ]
      refine mul_lt_of_lt_one_right nt ?_
      refine nlt_sub (nlt_sub (BP.slt_mul_right cα nY.le) (nlt_mul n_two cβ)) ?_
      exact BP.slt_mul_right ntγ1 (by rw [sq]; exact nle_mul iβ' iβ')
    rw [norm_mul, ntγ] at hlt
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact hlt) nt.le
  · rw [if_neg hf] at cα cβ ⊢
    rw [sub_neg_eq_add] at cβ
    have nq : ‖t * α + X - t * γ‖ = 1 := nhs ntγ1 P.hh
    have hq0 : t * α + X - t * γ ≠ 0 := by
      intro e
      rw [e, norm_zero] at nq
      exact zero_ne_one nq
    have hqi : (t * α + X - t * γ) * (t * α + X - t * γ)⁻¹ = 1 := mul_inv_cancel₀ hq0
    have e1 : δ * γ⁻¹ - (t * α + X - t * γ + 1) ^ 2 * (t * α + X - t * γ)⁻¹ =
        ((t * α + X - t * γ) * (δ * γ⁻¹) - (t * α + X - t * γ + 1) ^ 2) *
          (t * α + X - t * γ)⁻¹ := by
      linear_combination (-(δ * γ⁻¹)) * hqi
    rw [e1, norm_mul, norm_inv, nq, inv_one, mul_one]
    have i1 : ‖(1 : C7) - t * γ‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact FlatExtra.nle_add (le_of_eq norm_one) (by rw [norm_neg]; exact ntγ1.le)
    have tri : ∀ {A1 A2 A3 : C7}, ‖A1‖ < ‖t‖ → ‖A2‖ < ‖t‖ → ‖A3‖ < ‖t‖ →
        ‖A1 + A2 - A3‖ < ‖t‖ := by
      intro A1 A2 A3 h1 h2 h3
      rw [sub_eq_add_neg]
      exact Gauss7.ultra_add_lt (Gauss7.ultra_add_lt h1 h2) (by rwa [norm_neg])
    have key : X * (t * γ) * ((t * α + X - t * γ) * (δ * γ⁻¹) - (t * α + X - t * γ + 1) ^ 2) =
        (t * α + X) * (t * α + X - t * γ) * (X * Y - 1) +
          t * γ * (t * α + X) * (α * γ⁻¹ - 1) -
          t * γ * X * (t * α + X - t * γ) *
            (2 * (1 - t * γ) * (β * γ⁻¹ + 1) + t * γ * (β * γ⁻¹ + 1) ^ 2) := by
      linear_combination (-(X * γ * γ⁻¹ * (X + α * t - γ * t))) * hD +
        (X ^ 3 * Y + X ^ 3 * γ * t + 2 * X ^ 2 * Y * α * t - X ^ 2 * Y * γ * t +
          2 * X ^ 2 * α * γ * t ^ 2 + X ^ 2 * β ^ 2 * γ * γ⁻¹ * t ^ 2 - X ^ 2 * γ ^ 2 * t ^ 2 -
          X ^ 2 + X * Y * α ^ 2 * t ^ 2 - X * Y * α * γ * t ^ 2 + X * α ^ 2 * γ * t ^ 3 +
          X * α * β ^ 2 * γ * γ⁻¹ * t ^ 3 - X * α * γ ^ 2 * t ^ 3 - 2 * X * α * t -
          X * β ^ 2 * γ ^ 2 * γ⁻¹ * t ^ 3 + X * γ * t - α ^ 2 * t ^ 2) * hgi
    have hlt : ‖X * (t * γ) * ((t * α + X - t * γ) * (δ * γ⁻¹) -
        (t * α + X - t * γ + 1) ^ 2)‖ < ‖t‖ := by
      rw [key]
      refine tri ?_ ?_ ?_
      · rw [norm_mul, norm_mul, P.hh, nq, one_mul, one_mul]
        exact P.hσ
      · rw [norm_mul, norm_mul, ntγ, P.hh, mul_one]
        exact mul_lt_of_lt_one_right nt cα
      · rw [norm_mul, norm_mul, norm_mul, ntγ, P.hX, nq, mul_one, mul_one]
        refine mul_lt_of_lt_one_right nt ?_
        refine Gauss7.ultra_add_lt (nlt_mul (nle_mul n_two i1) cβ) ?_
        exact BP.slt_mul_right ntγ1 (by rw [sq]; exact nle_mul cβ.le cβ.le)
    rw [norm_mul, norm_mul, P.hX, ntγ, one_mul] at hlt
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact hlt) nt.le

/-! ## Normalisation of a rational vector -/

/-- Of two elements, one has the larger norm. -/
theorem max2 (x y : C7) : ∃ w, (w = x ∨ w = y) ∧ ‖x‖ ≤ ‖w‖ ∧ ‖y‖ ≤ ‖w‖ := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact ⟨y, Or.inr rfl, h, le_rfl⟩
  · exact ⟨x, Or.inl rfl, le_rfl, h⟩

/-- Of five elements, one has the largest norm. -/
theorem max5 (x0 x1 x2 x3 x4 : C7) : ∃ w, (w = x0 ∨ w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4) ∧
    ‖x0‖ ≤ ‖w‖ ∧ ‖x1‖ ≤ ‖w‖ ∧ ‖x2‖ ≤ ‖w‖ ∧ ‖x3‖ ≤ ‖w‖ ∧ ‖x4‖ ≤ ‖w‖ := by
  obtain ⟨w1, h1, a0, a1⟩ := max2 x0 x1
  obtain ⟨w2, h2, b1, b2⟩ := max2 w1 x2
  obtain ⟨w3, h3, c2, c3⟩ := max2 w2 x3
  obtain ⟨w4, h4, d3, d4⟩ := max2 w3 x4
  refine ⟨w4, ?_, ((a0.trans b1).trans c2).trans d3, ((a1.trans b1).trans c2).trans d3,
    (b2.trans c2).trans d3, c3.trans d3, d4⟩
  rcases h4 with e4 | e4
  · rcases h3 with e3 | e3
    · rcases h2 with e2 | e2
      · rcases h1 with e1 | e1
        · exact Or.inl (e4.trans (e3.trans (e2.trans e1)))
        · exact Or.inr (Or.inl (e4.trans (e3.trans (e2.trans e1))))
      · exact Or.inr (Or.inr (Or.inl (e4.trans (e3.trans e2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e4.trans e3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr e4)))

/-- **Normalisation.** Five small rational numbers, not all zero, are `w` times integral rational
numbers with residues `e`, not all zero (`w` the one of largest norm). -/
theorem normalize5 {x0 x1 x2 x3 x4 : C7} (r0 : IsRat x0) (r1 : IsRat x1) (r2 : IsRat x2)
    (r3 : IsRat x3) (r4 : IsRat x4) (n0 : ‖x0‖ < 1) (n1 : ‖x1‖ < 1) (n2 : ‖x2‖ < 1)
    (n3 : ‖x3‖ < 1) (n4 : ‖x4‖ < 1) (hne : ¬ (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0)) :
    ∃ (w : C7) (e0 e1 e2 e3 e4 : ℕ), w ≠ 0 ∧ ‖w‖ < 1 ∧
      ‖x0 * w⁻¹ - (e0 : C7)‖ < 1 ∧ ‖x1 * w⁻¹ - (e1 : C7)‖ < 1 ∧ ‖x2 * w⁻¹ - (e2 : C7)‖ < 1 ∧
      ‖x3 * w⁻¹ - (e3 : C7)‖ < 1 ∧ ‖x4 * w⁻¹ - (e4 : C7)‖ < 1 ∧
      ((e0 : ZMod 7) ≠ 0 ∨ (e1 : ZMod 7) ≠ 0 ∨ (e2 : ZMod 7) ≠ 0 ∨ (e3 : ZMod 7) ≠ 0 ∨
        (e4 : ZMod 7) ≠ 0) := by
  obtain ⟨w, hw, b0, b1, b2, b3, b4⟩ := max5 x0 x1 x2 x3 x4
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at b0 b1 b2 b3 b4
    exact hne ⟨norm_le_zero_iff.mp b0, norm_le_zero_iff.mp b1, norm_le_zero_iff.mp b2,
      norm_le_zero_iff.mp b3, norm_le_zero_iff.mp b4⟩
  have hrw : IsRat w := by
    rcases hw with e | e | e | e | e <;> rw [e] <;> assumption
  have nw : ‖w‖ < 1 := by
    rcases hw with e | e | e | e | e <;> rw [e] <;> assumption
  have nwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have resq : ∀ {x : C7}, IsRat x → ‖x‖ ≤ ‖w‖ → ∃ e : ℕ, ‖x * w⁻¹ - (e : C7)‖ < 1 := by
    intro x hx hle
    have i : ‖x * w⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv]
      calc ‖x‖ * ‖w‖⁻¹ ≤ ‖w‖ * ‖w‖⁻¹ :=
            mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (norm_nonneg _))
        _ = 1 := mul_inv_cancel₀ nwp.ne'
    obtain ⟨e, -, he⟩ := res_rat (hx.mul hrw.inv) i
    exact ⟨e, he⟩
  obtain ⟨e0, h0⟩ := resq r0 b0
  obtain ⟨e1, h1⟩ := resq r1 b1
  obtain ⟨e2, h2⟩ := resq r2 b2
  obtain ⟨e3, h3⟩ := resq r3 b3
  obtain ⟨e4, h4⟩ := resq r4 b4
  refine ⟨w, e0, e1, e2, e3, e4, hw0, nw, h0, h1, h2, h3, h4, ?_⟩
  have one : ∀ {x : C7} {e : ℕ}, w = x → ‖x * w⁻¹ - (e : C7)‖ < 1 → (e : ZMod 7) ≠ 0 := by
    intro x e hx he
    rw [← hx, mul_inv_cancel₀ hw0] at he
    rw [natCast_zmod_eq_one he]
    decide
  rcases hw with e | e | e | e | e
  · exact Or.inl (one e h0)
  · exact Or.inr (Or.inl (one e h1))
  · exact Or.inr (Or.inr (Or.inl (one e h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (one e h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (one e h4))))

/-! ## The transverse direction -/

theorem h24_all : ∀ e ∈ flat24, e.2.2.1 = 1 →
    (famOf e.1 e.2.2.2.1 e.2.2.2.2.1 = 2 ∨ famOf e.1 e.2.2.2.1 e.2.2.2.2.1 = 4) →
      e.2.2.2.2.1 = 3 := by decide

theorem h24_of {a b g B0 C0 r : ℕ} (hfl : (a, b, g, B0, C0, r) ∈ flat24) (hg : g = 1) :
    (famOf a B0 C0 = 2 ∨ famOf a B0 C0 = 4) → C0 = 3 :=
  h24_all _ hfl hg

set_option maxHeartbeats 1000000 in
/-- **The transverse direction of a rational flat datum** (Lemma 15.14): if `τ ≠ 0` then
`τ = w η` with `w ≠ 0` small and `η` integral with residues `e`, not all zero, and `e₄ = 0` for the
families `1, 3`. -/
theorem flat_transverse {a b g B0 C0 r : ℕ} (hfl : (a, b, g, B0, C0, r) ∈ flat24) (hg : g = 1)
    {t α β γ B C rr : C7} (rt : IsRat t) (rα : IsRat α) (rβ : IsRat β) (rγ : IsRat γ)
    (rB : IsRat B) (rC : IsRat C) (rr' : IsRat rr) (ht : ‖t‖ < 1) (cα : ‖α - (a : C7)‖ < 1)
    (cβ : ‖β - (b : C7)‖ < 1) (cγ : ‖γ - (g : C7)‖ < 1) (cB : ‖B - (B0 : C7)‖ < 1)
    (cC : ‖C - (C0 : C7)‖ < 1) (cρ : ‖t * rr - (r : C7)‖ < 1)
    (hne : ¬ (α * γ⁻¹ - aS (famOf a B0 C0) = 0 ∧ β * γ⁻¹ - bS (famOf a B0 C0) = 0 ∧
      B - lBs (famOf a B0 C0) C = 0 ∧ C - lCs (famOf a B0 C0) (t * γ) C = 0 ∧
      t * γ * rr - lR (famOf a B0 C0) (t * γ) C = 0)) :
    ∃ (w : C7) (e0 e1 e3 e4 e5 : ℕ), w ≠ 0 ∧ ‖w‖ < 1 ∧
      ‖(α * γ⁻¹ - aS (famOf a B0 C0)) * w⁻¹ - (e0 : C7)‖ < 1 ∧
      ‖(β * γ⁻¹ - bS (famOf a B0 C0)) * w⁻¹ - (e1 : C7)‖ < 1 ∧
      ‖(B - lBs (famOf a B0 C0) C) * w⁻¹ - (e3 : C7)‖ < 1 ∧
      ‖(C - lCs (famOf a B0 C0) (t * γ) C) * w⁻¹ - (e4 : C7)‖ < 1 ∧
      ‖(t * γ * rr - lR (famOf a B0 C0) (t * γ) C) * w⁻¹ - (e5 : C7)‖ < 1 ∧
      ((famOf a B0 C0 = 1 ∨ famOf a B0 C0 = 3) → (e4 : ZMod 7) = 0) ∧
      ((e0 : ZMod 7) ≠ 0 ∨ (e1 : ZMod 7) ≠ 0 ∨ (e3 : ZMod 7) ≠ 0 ∨ (e4 : ZMod 7) ≠ 0 ∨
        (e5 : ZMod 7) ≠ 0) := by
  have h24 := h24_of hfl hg
  obtain ⟨n0, n1, n3, n4, n5⟩ := flat_small hfl hg ht cα cβ cγ cB cC cρ h24
  have rtγ : IsRat (t * γ) := rt.mul rγ
  obtain ⟨w, e0, e1, e3, e4, e5, hw0, nw, h0, h1, h3, h4, h5, hne'⟩ :=
    normalize5 ((rα.mul rγ.inv).sub (isRat_aS _)) ((rβ.mul rγ.inv).sub (isRat_bS _))
      (rB.sub (isRat_lBs _ rC)) (rC.sub (isRat_lCs _ rtγ rC))
      ((rtγ.mul rr').sub (isRat_lR _ rtγ rC)) n0 n1 n3 n4 n5 hne
  refine ⟨w, e0, e1, e3, e4, e5, hw0, nw, h0, h1, h3, h4, h5, ?_, hne'⟩
  intro hf13
  rw [lCs_13 hf13, sub_self, zero_mul, zero_sub, norm_neg] at h4
  exact natCast_zmod_eq_zero h4

/-! ## The fibre checks -/

theorem flatFib_of {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ZMod 7}
    (h24 : (f = 2 ∨ f = 4) → c = 3) : flatFib f c = true := by
  have h := flatOK_ok
  unfold flatOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h13, h2, h4⟩ := h
  have hc : (flatFib 1 ((c.val : ℕ) : ZMod 7) && flatFib 3 ((c.val : ℕ) : ZMod 7)) = true :=
    List.all_eq_true.mp h13 c.val (List.mem_range.mpr (ZMod.val_lt c))
  rw [ZMod.natCast_zmod_val] at hc
  simp only [Bool.and_eq_true] at hc
  rcases hf with rfl | rfl | rfl | rfl
  · exact hc.1
  · rw [h24 (Or.inl rfl)]
    exact h2
  · exact hc.2
  · rw [h24 (Or.inr rfl)]
    exact h4

theorem jacFib_ofZ {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ZMod 7}
    (h24 : (f = 2 ∨ f = 4) → c = 3) : jacFib f c = true := by
  have h := jacOK_ok
  unfold jacOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h13, h2, h4⟩ := h
  have hc : (jacFib 1 ((c.val : ℕ) : ZMod 7) && jacFib 3 ((c.val : ℕ) : ZMod 7)) = true :=
    List.all_eq_true.mp h13 c.val (List.mem_range.mpr (ZMod.val_lt c))
  rw [ZMod.natCast_zmod_val] at hc
  simp only [Bool.and_eq_true] at hc
  rcases hf with rfl | rfl | rfl | rfl
  · exact hc.1
  · rw [h24 (Or.inl rfl)]
    exact h2
  · exact hc.2
  · rw [h24 (Or.inr rfl)]
    exact h4

end Flat

end NahmDR.Con24
