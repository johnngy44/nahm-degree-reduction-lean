import NahmDR.EntryMain
import NahmDR.EntryBase
import NahmDR.RowE0
import NahmDR.RowE1
import NahmDR.QuintT
import NahmDR.FamilyH

/-!
# Theorem 2.2: reduction from degree twenty-four (proof)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 2.2 and
Section 25. This file proves `degree_reduction_proved`, whose statement is the frozen statement of
Theorem 2.2 word for word. `Statement.lean` imports this file and states the theorem under its
frozen name, `degree_reduction`.

The proof is the entry argument of Section 19 followed by the twenty-nine rows of Table 6:

1. `Entry.base_data`: the hypotheses give a datum over the number field `K = ℚ(x, y)` with its
   real embedding (`EntryBase.lean`);
2. `Entry.main_abs`: every datum of degree at most `24` enters a row, and every row gives degree
   at most `4` (`EntryMain.lean`; the routes are in `EntryExc.lean`, `EntryCan*.lean`,
   `EntryNorm.lean`, `EntryGen.lean`);
3. `Entry.realRows_joint`: the four rows stated in the real format of the frozen statement
   (`row_E0`, `row_E1a_E1`, `QuintT.famT_finrank_le_four`, `FamilyH.famH_finrank_le_four`), for
   the transformed point: its joint field is again `ℚ(x, y)` (`Entry.joint_datum`).

The four rows are stated for the subfield `ℚ(u, v)` of `ℝ` with the vector space structure of an
intermediate field; the entry argument uses the structure of a field of characteristic zero.
`Entry.joint_le_generic` passes from one to the other (`Entry.finrank_generic_le`); the lemmas
`realRow_E0`, `realRow_E1`, `realRow_T`, `realRow_H` are the four rows in the second form. Each
step is a separate lemma, so that the comparison of the two structures is made once.
-/

noncomputable section

namespace NahmDR

namespace Entry

/-! ## Three abbreviations

The entry argument is stated for an abstract field `K` with a real embedding `ρ`. The statements
below are about the field `K = ℚ(x, y) ⊆ ℝ` and its inclusion `ρ0 x y`. They are written with the
following abbreviations, which are defined for an abstract field, so that the hypotheses and
conclusions have exactly the form of the abstract statements (`RealRows`, `EData.rpow1`, …). -/

/-- `[K : ℚ] ≤ n`, with the `ℚ`-vector space structure of a field of characteristic zero (the
structure used by the entry argument). -/
abbrev GenLe (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop := Module.finrank ℚ K ≤ n

/-- `0 < ρ(z) < 1`. -/
abbrev In01 {K : Type*} [Field K] (ρ : K →+* ℝ) (z : K) : Prop := 0 < ρ z ∧ ρ z < 1

/-- The subfield `ℚ(ρ(u), ρ(v))` of `ℝ`. -/
abbrev jointOf {K : Type*} [Field K] (ρ : K →+* ℝ) (u v : K) : IntermediateField ℚ ℝ :=
  jointField (ρ u) (ρ v)

/-- `ρ(z) ∈ (0, 1)`. -/
theorem In01.mem {K : Type*} [Field K] {ρ : K →+* ℝ} {z : K} (h : In01 ρ z) :
    ρ z ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.1, h.2⟩

namespace EData

variable {K : Type*} [Field K] [CharZero K] {ρ : K →+* ℝ} {a b d B C r : ℚ} {x y : K}

/-- `λ₂ = λ₃ = λ₄ = 0` at the real point of a datum, in the format of row `E1a.T`. -/
theorem lamAt_zero_234 (E : EData ρ a b d B C r x y) :
    ∀ j ∈ ({2, 3, 4} : Finset ℕ), lamAt a b d B C (ρ x) (ρ y) j = 0 := by
  intro j hj
  have hj' : j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
  rcases hj' with rfl | rfl | rfl
  · exact E.lamAt_zero (by simp)
  · exact E.lamAt_zero (by simp)
  · exact E.lamAt_zero (by simp)

/-- `λ₂ = λ₃ = 0` at the real point of a datum, in the format of row `E1a.H`. -/
theorem lamAt_zero_23 (E : EData ρ a b d B C r x y) :
    ∀ j ∈ ({2, 3} : Finset ℕ), lamAt a b d B C (ρ x) (ρ y) j = 0 := by
  intro j hj
  have hj' : j = 2 ∨ j = 3 := by simpa using hj
  rcases hj' with rfl | rfl
  · exact E.lamAt_zero (by simp)
  · exact E.lamAt_zero (by simp)

end EData

/-! ## The four rows over `ℚ(x, y)` -/

/-- Equal subfields of `ℝ` have the same degree. -/
theorem finrank_of_joint_eq {S T : IntermediateField ℚ ℝ} (h : S = T) {n : ℕ}
    (hS : Module.finrank ℚ S ≤ n) : Module.finrank ℚ T ≤ n := by
  subst h
  exact hS

set_option maxHeartbeats 1000000 in
/-- The joint field of the point of a datum over `ℚ(x, y)` is `ℚ(x, y)`. -/
theorem joint_datum (x y : ℝ) [hNF : NumberField (jointField x y)] {a b d B C r : ℚ}
    {u v : jointField x y} (E : EData (ρ0 x y) a b d B C r u v) :
    jointOf (ρ0 x y) u v = jointField x y := by
  haveI hFD := hNF.to_finiteDimensional
  have hgen := gen_of_real (ρ0 x y) (gx x y) (gy x y) (fun k => k.2)
  exact joint_eq_of_gen (ρ0 x y) (x := gx x y) (y := gy x y) (u := u) (v := v) hgen E.hgen

set_option maxHeartbeats 1000000 in
/-- A bound for the degree of a subfield of `ℝ` equal to `ℚ(x, y)`, stated as the rows state it,
gives the bound for the number field `ℚ(x, y)` as the entry argument states it. -/
theorem joint_le_generic (x y : ℝ) [NumberField (jointField x y)] {u v : ℝ}
    (hJ : jointField u v = jointField x y) {n : ℕ}
    (h : Module.finrank ℚ (jointField u v) ≤ n) (hn : n ≤ 4) : GenLe (jointField x y) 4 :=
  finrank_generic_le _ (finrank_of_joint_eq hJ (le_trans h hn))

set_option maxHeartbeats 1000000 in
/-- **Row `E0`** at a datum over `ℚ(x, y)`. -/
theorem realRow_E0 (x y : ℝ) [NumberField (jointField x y)] {a b d B C r : ℚ}
    {u v : jointField x y} (E : EData (ρ0 x y) a b d B C r u v)
    (hu : In01 (ρ0 x y) u) (hv : In01 (ρ0 x y) v)
    (hΔ : 0 < a * d - b ^ 2) (ha1 : a = 1) (hb0 : b = 0) : GenLe (jointField x y) 4 := by
  have h3 := row_E0 a b d B C ha1 hb0 hΔ _ _ hu.mem hv.mem
    (E.rpow1 hu.1 hu.2 hv.1) (E.rpow2 hu.1 hv.1 hv.2) ⟨r, E.lamAt_one⟩
  exact joint_le_generic x y (joint_datum x y E) h3 (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **Row `E1a.E1`** at a datum over `ℚ(x, y)`. -/
theorem realRow_E1 (x y : ℝ) [NumberField (jointField x y)] {a b d B C r : ℚ}
    {u v : jointField x y} (E : EData (ρ0 x y) a b d B C r u v)
    (hu : In01 (ρ0 x y) u) (hv : In01 (ρ0 x y) v)
    (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (h1 : a + b = 1) (h2 : b + d = 1) :
    GenLe (jointField x y) 4 := by
  have h3 := row_E1a_E1 a b d ha hΔ h1 h2 _ _ hu.mem hv.mem
    (E.rpow1 hu.1 hu.2 hv.1) (E.rpow2 hu.1 hv.1 hv.2)
  exact joint_le_generic x y (joint_datum x y E) h3 (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **Row `E1a.T`** at a datum over `ℚ(x, y)`, with `h = -b`. -/
theorem realRow_T (x y : ℝ) [NumberField (jointField x y)] {b B C r : ℚ}
    {u v : jointField x y} (E : EData (ρ0 x y) 1 (-(-b)) 1 B C r u v)
    (hu : In01 (ρ0 x y) u) (hv : In01 (ρ0 x y) v) (hb1 : -1 < b) (hb2 : b < 0) :
    GenLe (jointField x y) 4 := by
  have hh0 : (0 : ℚ) < -b := by linarith
  have hh1 : -b < (1 : ℚ) := by linarith
  have h3 := (QuintT.famT_finrank_le_four (-b) B C r hh0 hh1 _ _ hu.mem hv.mem
    (E.rpow1 hu.1 hu.2 hv.1) (E.rpow2 hu.1 hv.1 hv.2) E.lamAt_one E.lamAt_zero_234).2
  exact joint_le_generic x y (joint_datum x y E) h3 (le_refl 4)

set_option maxHeartbeats 1000000 in
/-- **Row `E1a.H`** at a datum over `ℚ(x, y)`. -/
theorem realRow_H (x y : ℝ) [NumberField (jointField x y)] {d B C r : ℚ}
    {u v : jointField x y} (E : EData (ρ0 x y) 1 (-1) d B C r u v)
    (hu : In01 (ρ0 x y) u) (hv : In01 (ρ0 x y) v) (hd1 : 1 < d) : GenLe (jointField x y) 4 := by
  have h3 := (FamilyH.famH_finrank_le_four d B C r hd1 _ _ hu.mem hv.mem
    (E.rpow1 hu.1 hu.2 hv.1) (E.rpow2 hu.1 hv.1 hv.2) E.lamAt_one E.lamAt_zero_23).2
  exact joint_le_generic x y (joint_datum x y E) h3 (le_refl 4)

set_option maxHeartbeats 1000000 in
/-- **The rows `E0`, `E1a.E1`, `E1a.T`, `E1a.H` over `ℚ(x, y) ⊆ ℝ`**: the hypothesis `RealRows`
of the entry argument. -/
theorem realRows_joint (x y : ℝ) [NumberField (jointField x y)] : RealRows (ρ0 x y) := by
  intro a b d B C r u v E hu hv ha hΔ hrow
  rcases hrow with ⟨ha1, hb0⟩ | ⟨h1, h2⟩ | ⟨ha1, hd1, hb1, hb2⟩ | ⟨ha1, hbm, hd1⟩
  · -- row `E0`
    exact realRow_E0 x y E hu hv hΔ ha1 hb0
  · -- row `E1a.E1`
    exact realRow_E1 x y E hu hv ha hΔ h1 h2
  · -- row `E1a.T`
    exact realRow_T x y (E.cast ha1 (neg_neg b).symm hd1) hu hv hb1 hb2
  · -- row `E1a.H`
    exact realRow_H x y (E.cast ha1 hbm rfl) hu hv hd1

end Entry

/-- **Theorem 2.2** (Reduction from degree twenty-four), with the frozen statement word for word.
`NahmDR.degree_reduction` in `Statement.lean` is this theorem. -/
theorem degree_reduction_proved (a b d B C : ℚ) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ))
    (hN₂ : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ))
    (hfin : FiniteDimensional ℚ (jointField x y))
    (h24 : Module.finrank ℚ (jointField x y) ≤ 24)
    (hlam₁ : ∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ))
    (hlam : ∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C x y j = 0) :
    Module.finrank ℚ (jointField x y) ≤ 4 := by
  obtain ⟨r, hr⟩ := hlam₁
  haveI hC0 : CharZero (jointField x y) := Entry.charZero_joint x y
  haveI hNF : NumberField (jointField x y) := Entry.numberField_of_finite _ hfin
  haveI hFD := hNF.to_finiteDimensional
  have hgen := Entry.gen_of_real (Entry.ρ0 x y) (Entry.gx x y) (Entry.gy x y) (fun k => k.2)
  have E := Entry.base_data (Entry.ρ0 x y) ha hΔ hgen hx hy hN₁ hN₂ hr hlam
  have h24' := Entry.finrank_generic_le _ h24
  have HR : Entry.RealRows (Entry.ρ0 x y) := Entry.realRows_joint x y
  exact Entry.finrank_le_generic
    (Entry.main_abs (Entry.ρ0 x y) E ha hΔ ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩ HR h24') _

end NahmDR
