import NahmDR.FamilyHCert
import NahmDR.FamilyHRel
import NahmDR.FamilyHPole

/-!
# Family H: the charts

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868). Matrix `(1, -1; -1, τ)`, `τ > 1`, rational shifts `B, C`, `λ₁ = r` rational,
`λ₂ = λ₃ = 0`. By `FamilyOne.famH_finrank_le_six`, `[K : ℚ] ≤ 6`; this file excludes the degrees
`5` and `6`, except on the two orbit classes, whose treatment (the analogue of Proposition 6.1)
is the hypothesis `OrbFalse` (proved in `FamilyHOrb.lean`).

* `pencil_red`: `24 l² F_H = GH24l(τ, l B, l C, l) - 24 r l² D_N³`, so `μ̄` divides a member of
  the pencil of reductions (`ψ = 24 r l²` integral, or not).
* `HDat.hcube`: `μ̄` has no cube factor (`cube_dvd_L` and `not_sq_dvd_dN`).
* `HDat.intChart`: `τ, B, C` integral: `int_tab` gives `deg μ̄ ≤ 4`.
* `HDat.caseI`: `τ` integral, `B` or `C` not: `caseI_tab`, with `candOK_false` and the orbits.
* `famH_finrank_le_four_of`: with `FamilyHPole.famH_tpole` for `7 ∣ den τ`.
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace FamilyH

open Polynomial FPoly Residue7 QPoly QuintT FamilyHPole

/-! ## Seven-coefficient polynomials -/

/-- `∑_{i ≤ 6} cᵢ Xⁱ`. -/
noncomputable def poly7 {R : Type*} [CommRing R] (c : ℕ → R) : R[X] :=
  C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3 + C (c 4) * X ^ 4 +
    C (c 5) * X ^ 5 + C (c 6) * X ^ 6

theorem map_poly7 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : ℕ → R) :
    (poly7 c).map f = poly7 (fun i => f (c i)) := by
  simp only [poly7, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X]

theorem poly7_congr {R : Type*} [CommRing R] {c d : ℕ → R} (h : ∀ i ≤ 6, c i = d i) :
    poly7 c = poly7 d := by
  simp only [poly7]
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num)]

theorem poly7_smul {R : Type*} [CommRing R] (a : R) (c : ℕ → R) :
    poly7 (fun i => a * c i) = C a * poly7 c := by
  simp only [poly7, C_mul]
  ring

theorem poly7_sub_mul {R : Type*} [CommRing R] (g d : ℕ → R) (ρ : R) :
    poly7 (fun i => g i - ρ * d i) = poly7 g - C ρ * poly7 d := by
  simp only [poly7, C_sub, C_mul]
  ring

theorem poly7_neg {R : Type*} [CommRing R] (d : ℕ → R) :
    poly7 (fun i => -d i) = -poly7 d := by
  simp only [poly7, C_neg]
  ring

theorem toPoly_poly7 (c : ℕ → ZMod 7) :
    toPoly [c 0, c 1, c 2, c 3, c 4, c 5, c 6] = poly7 c := by
  simp only [toPoly_cons, toPoly_nil, poly7, mul_zero, add_zero]
  ring

theorem toPoly_topL (t b c l : ZMod 7) : toPoly (topL t b c l) = poly7 (GH24l t b c l) :=
  toPoly_poly7 (GH24l t b c l)

theorem toPoly_d3L (t : ZMod 7) : toPoly (d3L t) = poly7 (D3f t) :=
  toPoly_poly7 (D3f t)

theorem FHpoly_eq (τ B C r : ℚ) : FamilyOne.FHpoly τ B C r = poly7 (cHf τ B C r) := by
  simp only [FamilyOne.FHpoly, poly7, cHf]

/-! ## The coefficients -/

/-- `24 l² F_H = GH24l(τ, l B, l C, l) - 24 r l² D_N³`, coefficientwise. -/
theorem cH_scale (τ B C r l : ℚ) {i : ℕ} (hi : i ≤ 6) :
    24 * l ^ 2 * cHf τ B C r i = GH24l τ (l * B) (l * C) l i - 24 * r * l ^ 2 * D3f τ i := by
  interval_cases i <;>
    simp only [cHf, GH24l, D3f, FamilyOne.cH0, FamilyOne.cH1, FamilyOne.cH2, FamilyOne.cH3,
      FamilyOne.cH4, FamilyOne.cH5, FamilyOne.cH6] <;> ring

theorem map_GH24l {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (τ B C l : R) {i : ℕ}
    (hi : i ≤ 6) : f (GH24l τ B C l i) = GH24l (f τ) (f B) (f C) (f l) i := by
  interval_cases i <;> simp [GH24l, map_ofNat]

theorem map_D3f {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (τ : R) {i : ℕ}
    (hi : i ≤ 6) : f (D3f τ i) = D3f (f τ) i := by
  interval_cases i <;> simp [D3f, map_ofNat]

/-! ## The pencil -/

theorem res7_of_val {s : S7} {q : ℚ} (hs : S7.subtype s = q) (h7 : ¬ 7 ∣ q.den) :
    res7 s = red q := by
  have e : s = ⟨q, mem_S7_of_den h7⟩ := Subtype.ext hs
  rw [e]
  exact res7_mk q _ h7

theorem pencil_dvd {Xv : ℝ} (hint : IsIntegral ℤ Xv) (c : ℕ → S7)
    (hroot : Polynomial.aeval Xv (poly7 fun i => S7.subtype (c i)) = 0) :
    (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ poly7 fun i => res7 (c i) := by
  have h := minpoly_dvd_red hint (poly7 c) (by rw [map_poly7]; exact hroot)
  rwa [map_poly7] at h

/-- **The pencil.** `μ̄` divides a member of the pencil of reductions of `GH24l` and `D_N³`. -/
theorem pencil_red {Xv : ℝ} (hint : IsIntegral ℤ Xv) {τ B C r : ℚ}
    (hroot : Polynomial.aeval Xv (FamilyOne.FHpoly τ B C r) = 0) (l : ℚ)
    (hτ7 : ¬ 7 ∣ τ.den) (hB7 : ¬ 7 ∣ (l * B).den) (hC7 : ¬ 7 ∣ (l * C).den)
    (hl7 : ¬ 7 ∣ l.den) :
    ∃ o ∈ pencilIdx, (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣
      toPoly (pencilL (topL (red τ) (red (l * B)) (red (l * C)) (red l)) (d3L (red τ)) o) := by
  obtain ⟨τS, hτS⟩ : ∃ s : S7, S7.subtype s = τ := ⟨⟨τ, mem_S7_of_den hτ7⟩, rfl⟩
  obtain ⟨BS, hBS⟩ : ∃ s : S7, S7.subtype s = l * B := ⟨⟨l * B, mem_S7_of_den hB7⟩, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ s : S7, S7.subtype s = l * C := ⟨⟨l * C, mem_S7_of_den hC7⟩, rfl⟩
  obtain ⟨lS, hlS⟩ : ∃ s : S7, S7.subtype s = l := ⟨⟨l, mem_S7_of_den hl7⟩, rfl⟩
  have rτ : res7 τS = red τ := res7_of_val hτS hτ7
  have rB : res7 BS = red (l * B) := res7_of_val hBS hB7
  have rC : res7 CS = red (l * C) := res7_of_val hCS hC7
  have rl : res7 lS = red l := res7_of_val hlS hl7
  have hG : ∀ i ≤ 6, S7.subtype (GH24l τS BS CS lS i) = GH24l τ (l * B) (l * C) l i := by
    intro i hi
    rw [map_GH24l _ _ _ _ _ hi, hτS, hBS, hCS, hlS]
  have hD : ∀ i ≤ 6, S7.subtype (D3f τS i) = D3f τ i := by
    intro i hi
    rw [map_D3f _ _ hi, hτS]
  have hFH0 : ∀ a : ℚ, Polynomial.aeval Xv (poly7 fun i => a * cHf τ B C r i) = 0 := by
    intro a
    rw [poly7_smul, map_mul, ← FHpoly_eq, hroot, mul_zero]
  by_cases hψ : ‖((24 * r * l ^ 2 : ℚ) : ℚ_[7])‖ ≤ 1
  · obtain ⟨ψS, hψS⟩ : ∃ s : S7, S7.subtype s = 24 * r * l ^ 2 :=
      ⟨⟨24 * r * l ^ 2, mem_S7.mpr hψ⟩, rfl⟩
    refine ⟨some (res7 ψS), mem_pencilIdx _, ?_⟩
    have hr : Polynomial.aeval Xv
        (poly7 fun i => S7.subtype (GH24l τS BS CS lS i - ψS * D3f τS i)) = 0 := by
      have e : (poly7 fun i => S7.subtype (GH24l τS BS CS lS i - ψS * D3f τS i)) =
          poly7 fun i => (24 * l ^ 2) * cHf τ B C r i := by
        apply poly7_congr
        intro i hi
        show S7.subtype (GH24l τS BS CS lS i - ψS * D3f τS i) = 24 * l ^ 2 * cHf τ B C r i
        rw [map_sub, map_mul, hG i hi, hD i hi, hψS, cH_scale τ B C r l hi]
      rw [e]
      exact hFH0 _
    have hdvd := pencil_dvd hint (fun i => GH24l τS BS CS lS i - ψS * D3f τS i) hr
    have e : (poly7 fun i => res7 (GH24l τS BS CS lS i - ψS * D3f τS i)) =
        toPoly (pencilL (topL (red τ) (red (l * B)) (red (l * C)) (red l)) (d3L (red τ))
          (some (res7 ψS))) := by
      simp only [pencilL]
      rw [toPoly_fsub, toPoly_fsmul, toPoly_topL, toPoly_d3L, ← poly7_sub_mul]
      apply poly7_congr
      intro i hi
      show res7 (GH24l τS BS CS lS i - ψS * D3f τS i) =
        GH24l (red τ) (red (l * B)) (red (l * C)) (red l) i - res7 ψS * D3f (red τ) i
      rw [map_sub, map_mul, map_GH24l _ _ _ _ _ hi, map_D3f _ _ hi, rτ, rB, rC, rl]
    rw [← e]
    exact hdvd
  · push_neg at hψ
    have hψ0 : (24 * r * l ^ 2 : ℚ) ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hψ
      linarith
    have hinv : ‖(((24 * r * l ^ 2)⁻¹ : ℚ) : ℚ_[7])‖ < 1 := by
      rw [Rat.cast_inv, norm_inv]
      exact inv_lt_one_of_one_lt₀ hψ
    obtain ⟨ιS, hιS⟩ : ∃ s : S7, S7.subtype s = (24 * r * l ^ 2)⁻¹ :=
      ⟨⟨(24 * r * l ^ 2)⁻¹, mem_S7.mpr hinv.le⟩, rfl⟩
    have rι : res7 ιS = 0 := res7_eq_zero_of_norm_lt (by
      rw [show ((ιS : S7) : ℚ) = (24 * r * l ^ 2)⁻¹ from hιS]
      exact hinv)
    refine ⟨none, none_mem_pencilIdx, ?_⟩
    have hr : Polynomial.aeval Xv
        (poly7 fun i => S7.subtype (ιS * GH24l τS BS CS lS i - D3f τS i)) = 0 := by
      have e : (poly7 fun i => S7.subtype (ιS * GH24l τS BS CS lS i - D3f τS i)) =
          poly7 fun i => ((24 * r * l ^ 2)⁻¹ * (24 * l ^ 2)) * cHf τ B C r i := by
        apply poly7_congr
        intro i hi
        show S7.subtype (ιS * GH24l τS BS CS lS i - D3f τS i) =
          (24 * r * l ^ 2)⁻¹ * (24 * l ^ 2) * cHf τ B C r i
        rw [map_sub, map_mul, hG i hi, hD i hi, hιS]
        linear_combination (-(24 * r * l ^ 2)⁻¹) * cH_scale τ B C r l hi +
          D3f τ i * inv_mul_cancel₀ hψ0
      rw [e]
      exact hFH0 _
    have hdvd := pencil_dvd hint (fun i => ιS * GH24l τS BS CS lS i - D3f τS i) hr
    have e : toPoly (pencilL (topL (red τ) (red (l * B)) (red (l * C)) (red l)) (d3L (red τ))
        none) = -poly7 fun i => res7 (ιS * GH24l τS BS CS lS i - D3f τS i) := by
      simp only [pencilL]
      rw [toPoly_d3L, ← poly7_neg]
      apply poly7_congr
      intro i hi
      show D3f (red τ) i = -res7 (ιS * GH24l τS BS CS lS i - D3f τS i)
      rw [map_sub, map_mul, rι, zero_mul, zero_sub, map_D3f _ _ hi, rτ, neg_neg]
    rw [e]
    exact dvd_neg.mpr hdvd

/-! ## The data of the charts -/

/-- The data of a point of family H with `deg μ ≥ 5`. -/
structure HDat (τ B C r : ℚ) (Xv : ℝ) : Prop where
  hτ : 1 < τ
  hint : IsIntegral ℤ Xv
  hrel : (1 - Xv) ^ (τ - 1).den = Xv ^ (τ - 1).num.toNat * (1 + Xv) ^ (τ - 1).den
  hm : 1 ≤ (τ - 1).num.toNat
  hFH : Polynomial.aeval Xv (FamilyOne.FHpoly τ B C r) = 0
  hQ2 : Polynomial.aeval Xv (spec id (ptT τ B C) Q2Hlit) = 0
  hQ3 : Polynomial.aeval Xv (spec id (ptT τ B C) Q3Hlit) = 0
  h5 : 5 ≤ (minpoly ℤ Xv).natDegree

/-- The orbit statement (the analogue of Proposition 6.1), proved in `FamilyHOrb.lean`. -/
def OrbFalse : Prop :=
  ∀ (τ B C : ℚ) (Xv : ℝ) (i : ℕ), 1 < τ → IsIntegral ℤ Xv →
    (1 - Xv) ^ (τ - 1).den = Xv ^ (τ - 1).num.toNat * (1 + Xv) ^ (τ - 1).den →
    Polynomial.aeval Xv (spec id (ptT τ B C) Q2Hlit) = 0 →
    Polynomial.aeval Xv (spec id (ptT τ B C) Q3Hlit) = 0 →
    ¬ 7 ∣ τ.den → 7 ∣ C.den → ¬ 7 ∣ (B / C).den →
    ((i = 1 ∧ red τ = 5 ∧ red (B / C) = 1) ∨ (i = 2 ∧ red τ = 4 ∧ red (B / C) = 3)) →
    (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) = toPoly (orbTarget i) → False

section Charts

variable {τ B C r : ℚ} {Xv : ℝ}

theorem HDat.hn (_D : HDat τ B C r Xv) : 1 ≤ (τ - 1).den := by
  have := (τ - 1).den_pos
  omega

theorem HDat.mod7 (D : HDat τ B C r Xv) :
    (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣
        fH (ZMod 7) (τ - 1).num.toNat (τ - 1).den ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) X ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X - 1) ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X + 1) :=
  (famH_mod7 _ _ D.hm D.hn D.hrel).2

/-- `m̄ = n̄ (τ̄ - 1)` for `τ - 1 = m/n`. -/
theorem HDat.num_red (D : HDat τ B C r Xv) (hτ7 : ¬ 7 ∣ τ.den) :
    (((τ - 1).num.toNat : ℕ) : ZMod 7) = (red τ - 1) * (((τ - 1).den : ℕ) : ZMod 7) := by
  have hpos : 0 < (τ - 1).num := Rat.num_pos.mpr (by linarith [D.hτ])
  have hm' : (((τ - 1).num.toNat : ℕ) : ℚ) = ((τ - 1).num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  have hnum : ((τ - 1).num : ℚ) = (τ - 1) * ((τ - 1).den : ℚ) :=
    (Rat.mul_den_eq_num (τ - 1)).symm
  obtain ⟨τS, hτS⟩ : ∃ s : S7, S7.subtype s = τ := ⟨⟨τ, mem_S7_of_den hτ7⟩, rfl⟩
  have hmS : (((τ - 1).num.toNat : ℕ) : S7) = (τS - 1) * (((τ - 1).den : ℕ) : S7) := by
    apply Subtype.ext
    show S7.subtype (((τ - 1).num.toNat : ℕ) : S7) =
      S7.subtype ((τS - 1) * (((τ - 1).den : ℕ) : S7))
    rw [map_natCast, map_mul, map_sub, map_one, map_natCast, hτS, hm', hnum]
  have h := congrArg res7 hmS
  rw [map_natCast, map_mul, map_sub, map_one, map_natCast, res7_of_val hτS hτ7] at h
  exact h

/-- **No cube factor.** -/
theorem HDat.hcube (D : HDat τ B C r Xv) (hτ7 : ¬ 7 ∣ τ.den) :
    ∀ p : (ZMod 7)[X], 1 ≤ p.natDegree →
      ¬ p ^ 3 ∣ (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) := by
  intro p hp h3
  obtain ⟨hdvdf, -, hXm, -⟩ := D.mod7
  have hL := cube_dvd_L D.hm D.hn hdvdf hXm h3
  have hLeq : Polynomial.C ((τ - 1).num.toNat : ZMod 7) * (1 - X ^ 2) +
      Polynomial.C (2 * (τ - 1).den : ZMod 7) * X =
      Polynomial.C (((τ - 1).den : ℕ) : ZMod 7) * toPoly (dNL (red τ)) := by
    rw [D.num_red hτ7]
    simp only [dNL, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_mul, map_sub, map_one]
    ring
  rw [hLeq] at hL
  have hn0 : (((τ - 1).den : ℕ) : ZMod 7) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h7
    have hle : ‖((τ - 1 : ℚ) : ℚ_[7])‖ ≤ 1 := by
      rw [Rat.cast_sub, Rat.cast_one, sub_eq_add_neg]
      exact nadd_le (Padic.norm_rat_le_one hτ7) (by simp)
    exact not_dvd_den_of_norm hle h7
  have e : toPoly (dNL (red τ)) =
      Polynomial.C (((τ - 1).den : ℕ) : ZMod 7)⁻¹ *
        (Polynomial.C (((τ - 1).den : ℕ) : ZMod 7) * toPoly (dNL (red τ))) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn0, C_1, one_mul]
  apply not_sq_dvd_dN (red τ) hp
  rw [e]
  exact dvd_mul_of_dvd_right hL _

/-- **Integral chart.** -/
theorem HDat.intChart (D : HDat τ B C r Xv) (hτ7 : ¬ 7 ∣ τ.den) (hB7 : ¬ 7 ∣ B.den)
    (hC7 : ¬ 7 ∣ C.den) : False := by
  obtain ⟨-, hX, hXm, hX1⟩ := D.mod7
  have hB7' : ¬ 7 ∣ ((1 : ℚ) * B).den := by rwa [one_mul]
  have hC7' : ¬ 7 ∣ ((1 : ℚ) * C).den := by rwa [one_mul]
  have h17 : ¬ 7 ∣ (1 : ℚ).den := by norm_num
  obtain ⟨o, ho, hpen⟩ := pencil_red D.hint D.hFH 1 hτ7 hB7' hC7' h17
  have hr1 : red (1 : ℚ) = 1 := by simp [red]
  rw [one_mul, one_mul, hr1] at hpen
  have hQ := minpoly_map_dvd Xv D.hint Q2Hlit (FamilyT.int7_of_int7B QH_int7.1) τ B C hτ7 hB7
    hC7 D.hQ2
  obtain ⟨As, g, gp, a, b, c, hcert, hlen⟩ := intOK_sound (int_row (red τ) (red B) (red C) o ho)
  obtain ⟨hgp, hne⟩ := dvd_gp_of_certOKH hcert (by
      intro P hP
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl
      · exact hpen
      · exact hQ) hX hX1 hXm
  have h1 := Polynomial.natDegree_le_of_dvd hgp hne
  have h2 := natDegree_toPoly_le gp
  rw [(minpoly.monic D.hint).natDegree_map] at h1
  have := D.h5
  omega

/-- The ratio `B/C` at an orbit class. -/
theorem ratio_facts {kk : ℕ} (hk1 : 1 ≤ kk) (hB7 : ¬ 7 ∣ ((7 : ℚ) ^ kk * B).den)
    (hC7 : ¬ 7 ∣ ((7 : ℚ) ^ kk * C).den) (hc : red ((7 : ℚ) ^ kk * C) ≠ 0) :
    7 ∣ C.den ∧ ¬ 7 ∣ (B / C).den ∧
      red (B / C) * red ((7 : ℚ) ^ kk * C) = red ((7 : ℚ) ^ kk * B) := by
  have hc1 : ‖(((7 : ℚ) ^ kk * C : ℚ) : ℚ_[7])‖ = 1 := by
    apply le_antisymm (Padic.norm_rat_le_one hC7)
    by_contra hlt
    push_neg at hlt
    exact hc (red_eq_zero_of_norm_lt hlt)
  have hb1 : ‖(((7 : ℚ) ^ kk * B : ℚ) : ℚ_[7])‖ ≤ 1 := Padic.norm_rat_le_one hB7
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Rat.cast_zero, norm_zero] at hc1
    exact zero_ne_one hc1
  have h70 : ((7 : ℚ) ^ kk) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hratio : B / C = ((7 : ℚ) ^ kk * B) / ((7 : ℚ) ^ kk * C) := by
    rw [mul_div_mul_left B C h70]
  have hBC1 : ‖((B / C : ℚ) : ℚ_[7])‖ ≤ 1 := by
    rw [hratio, Rat.cast_div, norm_div, hc1, div_one]
    exact hb1
  have hBC7 : ¬ 7 ∣ (B / C).den := not_dvd_den_of_norm hBC1
  refine ⟨?_, hBC7, ?_⟩
  · by_contra h7
    have hCle := Padic.norm_rat_le_one h7
    have hlt := norm_sevenpow_lt hk1
    have e : ‖(((7 : ℚ) ^ kk * C : ℚ) : ℚ_[7])‖ =
        ‖(((7 : ℚ) ^ kk : ℚ) : ℚ_[7])‖ * ‖(C : ℚ_[7])‖ := by
      rw [Rat.cast_mul, norm_mul]
    rw [hc1] at e
    have : ‖(((7 : ℚ) ^ kk : ℚ) : ℚ_[7])‖ * ‖(C : ℚ_[7])‖ < 1 :=
      calc ‖(((7 : ℚ) ^ kk : ℚ) : ℚ_[7])‖ * ‖(C : ℚ_[7])‖
          ≤ ‖(((7 : ℚ) ^ kk : ℚ) : ℚ_[7])‖ * 1 :=
            mul_le_mul_of_nonneg_left hCle (norm_nonneg _)
        _ < 1 := by rwa [mul_one]
    linarith
  · obtain ⟨rS, hrS⟩ : ∃ s : S7, S7.subtype s = B / C := ⟨⟨B / C, mem_S7.mpr hBC1⟩, rfl⟩
    obtain ⟨cS, hcS⟩ : ∃ s : S7, S7.subtype s = (7 : ℚ) ^ kk * C :=
      ⟨⟨(7 : ℚ) ^ kk * C, mem_S7_of_den hC7⟩, rfl⟩
    obtain ⟨bS, hbS⟩ : ∃ s : S7, S7.subtype s = (7 : ℚ) ^ kk * B :=
      ⟨⟨(7 : ℚ) ^ kk * B, mem_S7_of_den hB7⟩, rfl⟩
    have hrel : rS * cS = bS := by
      apply Subtype.ext
      show S7.subtype (rS * cS) = S7.subtype bS
      rw [map_mul, hrS, hcS, hbS, div_mul_eq_mul_div, div_eq_iff hC0]
      ring
    have h := congrArg res7 hrel
    rw [map_mul, res7_of_val hrS hBC7, res7_of_val hcS hC7, res7_of_val hbS hB7] at h
    exact h

/-- **Shift-pole chart.** -/
theorem HDat.caseI (D : HDat τ B C r Xv) (hτ7 : ¬ 7 ∣ τ.den) (hBC : 7 ∣ B.den ∨ 7 ∣ C.den)
    (horb : OrbFalse) : False := by
  obtain ⟨-, hX, hXm, hX1⟩ := D.mod7
  have hBC' : ¬ (‖(B : ℚ_[7])‖ ≤ 1 ∧ ‖(C : ℚ_[7])‖ ≤ 1) := fun hc =>
    hBC.elim (not_dvd_den_of_norm hc.1) (not_dvd_den_of_norm hc.2)
  -- the least scale
  have hex : ∃ n : ℕ, ‖(((7 : ℚ) ^ n * B : ℚ) : ℚ_[7])‖ ≤ 1 ∧
      ‖(((7 : ℚ) ^ n * C : ℚ) : ℚ_[7])‖ ≤ 1 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max ‖(B : ℚ_[7])‖ ‖(C : ℚ_[7])‖)
      (by norm_num : (1 : ℝ) < 7)
    have h7n : ‖(((7 : ℚ) ^ n : ℚ) : ℚ_[7])‖ = ((7 : ℝ) ^ n)⁻¹ := by
      rw [Rat.cast_pow, Rat.cast_ofNat, norm_pow, norm_seven, inv_pow]
    have hpos : (0 : ℝ) < 7 ^ n := by positivity
    refine ⟨n, ?_, ?_⟩
    · rw [Rat.cast_mul, norm_mul, h7n, inv_mul_le_iff₀ hpos, mul_one]
      exact (le_max_left _ _).trans hn.le
    · rw [Rat.cast_mul, norm_mul, h7n, inv_mul_le_iff₀ hpos, mul_one]
      exact (le_max_right _ _).trans hn.le
  classical
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = Nat.find hex := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [← hkk] at hspec
  have hk0 : kk ≠ 0 := by
    intro h0
    apply hBC'
    rw [h0] at hspec
    simpa using hspec
  have hk1 : 1 ≤ kk := Nat.one_le_iff_ne_zero.mpr hk0
  have hmin : ¬ (‖(((7 : ℚ) ^ (kk - 1) * B : ℚ) : ℚ_[7])‖ ≤ 1 ∧
      ‖(((7 : ℚ) ^ (kk - 1) * C : ℚ) : ℚ_[7])‖ ≤ 1) :=
    Nat.find_min hex (show kk - 1 < Nat.find hex by omega)
  have hB7 : ¬ 7 ∣ ((7 : ℚ) ^ kk * B).den := not_dvd_den_of_norm hspec.1
  have hC7 : ¬ 7 ∣ ((7 : ℚ) ^ kk * C).den := not_dvd_den_of_norm hspec.2
  have hnorm : ∀ q : ℚ, ‖(((7 : ℚ) ^ (kk - 1) * q : ℚ) : ℚ_[7])‖ =
      7 * ‖(((7 : ℚ) ^ kk * q : ℚ) : ℚ_[7])‖ := by
    intro q
    rw [Rat.cast_mul, Rat.cast_mul, norm_mul, norm_mul, Rat.cast_pow, Rat.cast_pow,
      Rat.cast_ofNat, norm_pow, norm_pow, norm_seven]
    have e : (7⁻¹ : ℝ) ^ kk = 7⁻¹ ^ (kk - 1) * 7⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [e]
    ring
  have hbc : red ((7 : ℚ) ^ kk * B) ≠ 0 ∨ red ((7 : ℚ) ^ kk * C) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hmin
    have hsmall : ∀ q : ℚ, ¬ 7 ∣ ((7 : ℚ) ^ kk * q).den → red ((7 : ℚ) ^ kk * q) = 0 →
        ‖(((7 : ℚ) ^ (kk - 1) * q : ℚ) : ℚ_[7])‖ ≤ 1 := by
      intro q hq7 hq0
      rw [hnorm]
      have := norm_le_seventh (norm_lt_of_red hq7 hq0)
      linarith
    exact ⟨hsmall B hB7 hcon.1, hsmall C hC7 hcon.2⟩
  -- the pencil and the top forms
  have hlam7 : ¬ 7 ∣ ((7 : ℚ) ^ kk).den := den_sevenpow kk
  obtain ⟨o, ho, hpen⟩ := pencil_red D.hint D.hFH ((7 : ℚ) ^ kk) hτ7 hB7 hC7 hlam7
  have rl : red ((7 : ℚ) ^ kk) = 0 := red_eq_zero_of_norm_lt (norm_sevenpow_lt hk1)
  rw [rl] at hpen
  have hT2 := top_dvd D.hint Q2Hlit 3 (FamilyT.int7_of_int7B QH_int7.1) (topdeg_of topdegH.1)
    τ B C kk hk1 hτ7 hB7 hC7 D.hQ2
  have hT3 := top_dvd D.hint Q3Hlit 4 (FamilyT.int7_of_int7B QH_int7.2) (topdeg_of topdegH.2)
    τ B C kk hk1 hτ7 hB7 hC7 D.hQ3
  have hrow := caseI_row (red τ) (red ((7 : ℚ) ^ kk * B)) (red ((7 : ℚ) ^ kk * C)) hbc o ho
  obtain ⟨As, g, gp, a, b', c', hcert, hlen, hcase⟩ := caseIOK_sound hrow
  obtain ⟨hgp, hne⟩ := dvd_gp_of_certOKH hcert (by
      intro P hP
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl
      · exact hpen
      · exact hT2
      · exact hT3) hX hX1 hXm
  have hmon : ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))).Monic :=
    (minpoly.monic D.hint).map _
  have h5' : 5 ≤ ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))).natDegree := by
    rw [(minpoly.monic D.hint).natDegree_map]
    exact D.h5
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcase
  rcases hcase with (hc | hc) | hc
  · have h1 := Polynomial.natDegree_le_of_dvd hgp hne
    have h2 := natDegree_toPoly_le gp
    omega
  · exact candOK_false hmon h5' hgp hne hlen (D.hcube hτ7) hc
  · obtain ⟨hidx, hμ⟩ := orbOK_sound hmon h5' hgp hne hlen hc
    rcases orbIdx_cases hidx with ⟨hi, ht, hb, hc0⟩ | ⟨hi, ht, hb, hc0⟩
    · obtain ⟨hC7', hBC7, hr⟩ := ratio_facts hk1 hB7 hC7 hc0
      rw [hb] at hr
      have hr1 : red (B / C) = 1 := by
        have := mul_right_cancel₀ hc0 (hr.trans (one_mul _).symm)
        exact this
      rw [hi] at hμ
      exact horb τ B C Xv 1 D.hτ D.hint D.hrel D.hQ2 D.hQ3 hτ7 hC7' hBC7
        (Or.inl ⟨rfl, ht, hr1⟩) hμ
    · obtain ⟨hC7', hBC7, hr⟩ := ratio_facts hk1 hB7 hC7 hc0
      rw [hb] at hr
      have hr3 : red (B / C) = 3 := mul_right_cancel₀ hc0 hr
      rw [hi] at hμ
      exact horb τ B C Xv 2 D.hτ D.hint D.hrel D.hQ2 D.hQ3 hτ7 hC7' hBC7
        (Or.inr ⟨rfl, ht, hr3⟩) hμ

end Charts

/-! ## The theorem, given the orbits -/

open scoped IntermediateField in
/-- **Family H: `[K : ℚ] ≤ 4`, given the orbit statement.** Matrix `(1, -1; -1, τ)` with
`τ > 1`, rational shifts `B, C`, `λ₁ = r` rational, `λ₂ = λ₃ = 0`. -/
theorem famH_finrank_le_four_of (horb : OrbFalse) (τ B C r : ℚ) (hτ : 1 < τ)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ ((1 : ℚ) : ℝ) * y ^ ((-1 : ℚ) : ℝ))
    (hN₂ : 1 - y = x ^ ((-1 : ℚ) : ℝ) * y ^ ((τ : ℚ) : ℝ))
    (hlam₁ : lamAt 1 (-1) τ B C x y 1 = r)
    (hlam : ∀ j ∈ ({2, 3} : Finset ℕ), lamAt 1 (-1) τ B C x y j = 0) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 4 := by
  have h6 := FamilyOne.famH_finrank_le_six τ B C r hτ x y hx hy hN₁ hlam₁
  refine ⟨h6.1, ?_⟩
  obtain ⟨hyX, hm, hrel⟩ := famH_rel τ hτ x y hx hy hN₁ hN₂
  have hτ' : (1 : ℝ) < τ := by exact_mod_cast hτ
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hy0 : 0 < y := hy.1
  have hy1' : (1 : ℝ) - y ≠ 0 := hy1.ne'
  have hy0' : y ≠ 0 := hy0.ne'
  -- `F_H(y) = 0`
  have hlam' : lam (1 : ℝ) (-1) (τ : ℝ) (B : ℝ) (C : ℝ) y (y / (1 - y)) 1 = (r : ℝ) := by
    have e := hlam₁
    simp only [lamAt, Rat.cast_one, Rat.cast_neg] at e
    rw [← hyX] at e
    exact e
  have hYpos : 0 < y / (1 - y) := div_pos hy0 hy1
  have hDpos : 0 < hessDet (1 : ℝ) (-1) (τ : ℝ) y (y / (1 - y)) := by
    rw [hessDet]
    nlinarith [mul_pos hy0 hYpos, mul_pos hy0 (sub_pos.mpr hτ')]
  have hDN : (1 - y) * hessDet (1 : ℝ) (-1) (τ : ℝ) y (y / (1 - y)) =
      ((τ : ℝ) - 1) * (1 - y ^ 2) + 2 * y := by
    rw [hessDet]
    field_simp
    ring
  have hfirst := FamilyOne.famH_first y (τ : ℝ) B C r (ne_of_lt hy.2) hDpos.ne'
  rw [Psi, hlam', ← hDN] at hfirst
  have hFHv : FamilyOne.FH (τ : ℝ) B C r y = 0 := by
    rw [← hfirst]
    ring
  have hFH : Polynomial.aeval y (FamilyOne.FHpoly τ B C r) = 0 := by
    rw [FamilyOne.aeval_FHpoly]
    exact hFHv
  -- `Q₂(y) = Q₃(y) = 0`
  have hlamj : ∀ j ∈ ({2, 3} : Finset ℕ),
      lam (1 : ℝ) (-1) (τ : ℝ) (B : ℝ) (C : ℝ) y (y / (1 - y)) j = 0 := by
    intro j hj
    have e := hlam j hj
    simp only [lamAt, Rat.cast_one, Rat.cast_neg] at e
    rw [← hyX] at e
    exact e
  have hQ2 : Polynomial.aeval y (spec id (ptT τ B C) Q2Hlit) = 0 := by
    rw [FamilyT.aeval_spec_ptT]
    exact famH_Q_root y τ B C hy0 hy.2 hDpos.ne' Q2Hlit W2Hlit (j := 2) (Or.inl rfl)
      famH_Q_check.1 (hlamj 2 (by simp))
  have hQ3 : Polynomial.aeval y (spec id (ptT τ B C) Q3Hlit) = 0 := by
    rw [FamilyT.aeval_spec_ptT]
    exact famH_Q_root y τ B C hy0 hy.2 hDpos.ne' Q3Hlit W3Hlit (j := 3) (Or.inr rfl)
      famH_Q_check.2 (hlamj 3 (by simp))
  -- the field and its degree
  have hn1 : 1 ≤ (τ - 1).den := by
    have := (τ - 1).den_pos
    omega
  obtain ⟨hint, -, -, hcop1, hcop2⟩ := famH_mod7 _ _ hm hn1 hrel
  have hxY : x = y / (1 + y) := by
    rw [eq_div_iff (show (0 : ℝ) < 1 + y by linarith).ne', hyX]
    field_simp
    ring
  have hfield : jointField x y = ℚ⟮y⟯ := by
    refine FamilyOne.jointField_eq_adjoin ?_ (IntermediateField.mem_adjoin_simple_self ℚ y)
      (IntermediateField.subset_adjoin ℚ _ (by simp))
    rw [hxY]
    exact div_mem (IntermediateField.mem_adjoin_simple_self ℚ y)
      (add_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self ℚ y))
  have hdeg : Module.finrank ℚ ℚ⟮y⟯ = (minpoly ℤ y).natDegree := by
    rw [IntermediateField.adjoin.finrank hint.tower_top,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, (minpoly.monic hint).natDegree_map]
  rw [hfield, hdeg]
  by_contra hgt
  push_neg at hgt
  have h5 : 5 ≤ (minpoly ℤ y).natDegree := by omega
  by_cases hτ7 : 7 ∣ τ.den
  · exact famH_tpole τ B C r hτ7 hint hFH hcop1 hcop2 h5
  have D : HDat τ B C r y := ⟨hτ, hint, hrel, hm, hFH, hQ2, hQ3, h5⟩
  by_cases hBC : 7 ∣ B.den ∨ 7 ∣ C.den
  · exact D.caseI hτ7 hBC horb
  push_neg at hBC
  exact D.intChart hτ7 hBC.1 hBC.2

end FamilyH

end NahmDR
