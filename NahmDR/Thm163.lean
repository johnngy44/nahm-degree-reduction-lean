import NahmDR.Thm163Move
import NahmDR.Thm163Chk
import NahmDR.Sec161L1
import NahmDR.Sec161L2
import NahmDR.Sec161L4
import NahmDR.Sec161ZC
import NahmDR.Sec161HS
import NahmDR.Sec165
import NahmDR.Sec16WL3
import NahmDR.Sec16XL2
import NahmDR.Sec16HS0
import NahmDR.Sec16HS4

/-!
# Theorem 16.3: the integral curve fibres of the determinant-unit census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 16.3.
Let `K = ℚ(x, y)` be a number field with a real embedding, `(x, y)` a solution of the Nahm
equations of a rational matrix with rational shifts `B, C`, `λ₁ = r`, `λ₂ = … = λ₅ = 0`,
`D ≠ 0`, the letters and the determinant units at every embedding into `ℚ̄₇` (`KFacts`), and
let the residues of `(a, b, d, B, C, r)` modulo `7` be one of the 428 curve fibres. Then
`[K : ℚ] ≤ 4` (`thm163`).

* `kfacts_places`: the places of `K` (embeddings into `ℚ̄₇`), with `Thm221.pt_of`.
* `ex_XY1`, `ex_G`, `ex_zero`: on the exact loci the point is `(2, -1)` or `(2, 2)` (a real
  embedding), so `K = ℚ` (`finrank_le_rat`).
* `fin_ZC`, `fin_L3`, `fin_L4`, `fin_L1`, `fin_L2`, `fin_HS0`, `fin_HS4`, `fin_HS3`, `fin_p0`:
  the representatives, from the card lemmas of `Sec161*.lean` and `Sec165.lean`
  (`card_p0'`: `card_p0` with the exact parameters kept).
* `rep_ok`: the 24 representatives; `thm163`: the move words of `Thm163Res.lean` and
  `kf_word`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Kap14

namespace NahmDR.Sec16.T163

/-- **The moves of the 428 fibres**, as propositions (`fibWords_ok`). -/
theorem fibWords_spec :
    ∀ e ∈ fibWords, applyWord e.2.1 e.1 = some e.2.2 ∧ e.2.2 ∈ reps24 := by
  first
  | intro e he
    have h := List.all_eq_true.mp fibWords_ok e he
    try beta_reduce at h
    rw [Bool.and_eq_true] at h
    exact ⟨beq_iff_eq.mp h.1, List.elem_iff.mp h.2⟩
  | intro e he
    have h := List.all_eq_true.mp fibWords_ok e he
    simpa using h
  | native_decide

/-! ## A rational point -/

variable {K : Type*} [Field K] [CharZero K]

open scoped IntermediateField in
/-- If `K = ℚ(x, y)` with `x, y` rational, then `[K : ℚ] ≤ 4` (it is `1`). -/
theorem finrank_le_rat [FiniteDimensional ℚ K] {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    {p q : ℚ} (hx : x = (p : K)) (hy : y = (q : K)) : Module.finrank ℚ K ≤ 4 := by
  have hxm : x ∈ ℚ⟮x⟯ := IntermediateField.mem_adjoin_simple_self ℚ x
  have hym : y ∈ ℚ⟮x⟯ := by
    rw [hy]
    exact SubfieldClass.ratCast_mem _ q
  have htop : ℚ⟮x⟯ = ⊤ := by
    refine eq_top_iff.mpr fun k _ => ?_
    have hk : k ∈ Algebra.adjoin ℚ ({x, y} : Set K) := by
      rw [hgen]
      exact Algebra.mem_top
    have hle : Algebra.adjoin ℚ ({x, y} : Set K) ≤ (ℚ⟮x⟯).toSubalgebra := by
      refine Algebra.adjoin_le fun u hu => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact hxm
      · exact hym
    exact hle hk
  have hp : (Polynomial.X - Polynomial.C p : Polynomial ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero p
  have hroot : Polynomial.aeval x (Polynomial.X - Polynomial.C p) = 0 := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast (algebraMap ℚ K) p, hx,
      sub_self]
  have hint : IsIntegral ℚ x := IsAlgebraic.isIntegral ⟨_, hp, hroot⟩
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint]
  have h1 := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ x hp hroot)
  rw [Polynomial.natDegree_X_sub_C] at h1
  omega

theorem m_ne_zero {m : ℕ} (hm : Nat.Coprime 7 m) : m ≠ 0 := by
  rintro rfl
  exact absurd hm (by decide)

/-! ## The exact loci -/

/-- **The first and second loci**: `a = 0`, `b = 1`, `XY = 1` and `d ≢ 0` give `y^δ = 1`, so
`(x, y) = (2, -1)` at the real embedding. -/
theorem ex_XY1 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr) (hvd : vd ≠ 0)
    (ha0 : a = 0) (hb1 : b = 1) (hXY : x / (1 - x) * (y / (1 - y)) = 1) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
  have hm0 := m_ne_zero hm
  have hd0 : d ≠ 0 := by
    intro h
    have hn := rk_norm_one F.rd (φκ_ne_zero hvd)
    rw [h, Rat.cast_zero, norm_zero] at hn
    exact zero_ne_one hn
  have hδ : δ ≠ 0 := by
    intro h
    have e : d * (m : ℚ) = 0 := by rw [hd, h, Int.cast_zero]
    rcases mul_eq_zero.mp e with h1 | h1
    · exact hd0 h1
    · exact hm0 (by exact_mod_cast h1)
  have hβ : β = (m : ℤ) := by
    have e : (β : ℚ) = (m : ℚ) := by rw [← hb, hb1, one_mul]
    exact_mod_cast e
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr F.hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr F.hy1.symm
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h1x h1y)] at hXY
  have hsum : 1 - y = x := by linear_combination -hXY
  rw [hsum, hβ, zpow_natCast] at E2
  have hyd : y ^ δ = 1 :=
    mul_left_cancel₀ (pow_ne_zero m F.hx0) (E2.symm.trans (mul_one _).symm)
  rcases BP.pm_one_of_zpow ρ hδ hyd with h | h
  · exact absurd h F.hy1
  · refine finrank_le_rat F.hgen (p := 2) (q := -1) ?_ ?_
    · rw [Rat.cast_ofNat, ← hsum, h]
      norm_num
    · rw [Rat.cast_neg, Rat.cast_one]
      exact h

/-- **The third and fourth loci, and `p₀`**: `b = -a`, `d = a`, `XY + X + Y = 0` and `a ≡ 0`
give `(1 - x)^{2(m - α)} = 1`, so `(x, y) = (2, 2)` at the real embedding. -/
theorem ex_G [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr) (hva : va = 0)
    (hba : b + a = 0) (hda : d - a = 0)
    (hG : x / (1 - x) * (y / (1 - y)) + x / (1 - x) + y / (1 - y) = 0) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
  have hm0 := m_ne_zero hm
  have hβ : β = -α := by
    have e : (β : ℚ) = -(α : ℚ) := by
      rw [← hb, ← ha]
      linear_combination (m : ℚ) * hba
    exact_mod_cast e
  have hmα : (m : ℤ) - α ≠ 0 := by
    intro h
    have h' : (m : ℚ) - (α : ℚ) = 0 := by exact_mod_cast h
    have ha1 : a = 1 := by
      have e2 : a * (m : ℚ) = 1 * (m : ℚ) := by
        rw [ha, one_mul]
        linear_combination -h'
      exact mul_right_cancel₀ (by exact_mod_cast hm0) e2
    have hs := rk_small F.ra hva
    rw [ha1, Rat.cast_one, norm_one] at hs
    exact lt_irrefl _ hs
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr F.hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr F.hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have hUP : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have hVQ : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hP : (1 - x) * (1 - y) = 1 := by
    linear_combination (-(1 - x) * (1 - y)) * hG + ((1 + y / (1 - y)) * (1 - y)) * hUP + hVQ
  have hy1' : 1 - y = (1 - x)⁻¹ := eq_inv_of_mul_eq_one_right hP
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  have hy' : y = -(x * (1 - x)⁻¹) := by linear_combination -hy1' - hpJ
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ F.hx0
  have hxy : x * y⁻¹ = -(1 - x) := by
    rw [hy', inv_neg, mul_inv, inv_inv]
    linear_combination (-(1 - x)) * hxx
  have E1' : (1 - x) ^ m = (-1 : K) ^ α * (1 - x) ^ α := by
    rw [E1, hβ, ← inv_zpow', ← mul_zpow, hxy, neg_eq_neg_one_mul, mul_zpow]
  have h3 : (1 - x) ^ ((m : ℤ) - α) = (-1 : K) ^ α := by
    rw [zpow_sub₀ h1x, zpow_natCast, E1', mul_div_assoc, div_self (zpow_ne_zero α h1x), mul_one]
  have h4 : (1 - x) ^ (2 * ((m : ℤ) - α)) = 1 := by
    rw [mul_comm, zpow_mul, h3, ← zpow_mul, mul_comm]
    first
      | exact (even_two_mul α).neg_one_zpow
      | (rw [zpow_mul]; norm_num)
      | simp
  rcases BP.pm_one_of_zpow ρ (mul_ne_zero (by norm_num) hmα) h4 with h | h
  · exact absurd (by linear_combination -h : x = 0) F.hx0
  · have hy2 : 1 - y = -1 := by rw [hy1', h, inv_neg, inv_one]
    refine finrank_le_rat F.hgen (p := 2) (q := 2) ?_ ?_
    · rw [Rat.cast_ofNat]
      linear_combination -h
    · rw [Rat.cast_ofNat]
      linear_combination -hy2

/-- **The zero centre**: `a = b = d = 0` give `(1 - x)^m = (1 - y)^m = 1`, so `x = y = 2`. -/
theorem ex_zero [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    (ha0 : a = 0) (hb0 : b = 0) (hd0 : d = 0) : Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast m_ne_zero hm
  have hα : α = 0 := by
    have e : (α : ℚ) = 0 := by rw [← ha, ha0, zero_mul]
    exact_mod_cast e
  have hβ : β = 0 := by
    have e : (β : ℚ) = 0 := by rw [← hb, hb0, zero_mul]
    exact_mod_cast e
  have hδ : δ = 0 := by
    have e : (δ : ℚ) = 0 := by rw [← hd, hd0, zero_mul]
    exact_mod_cast e
  rw [hα, hβ, zpow_zero, zpow_zero, mul_one] at E1
  rw [hβ, hδ, zpow_zero, zpow_zero, mul_one] at E2
  have p1 : (1 - x) ^ (m : ℤ) = 1 := by
    rw [zpow_natCast]
    exact E1
  have p2 : (1 - y) ^ (m : ℤ) = 1 := by
    rw [zpow_natCast]
    exact E2
  rcases BP.pm_one_of_zpow ρ hmZ p1 with h1 | h1
  · exact absurd (by linear_combination -h1 : x = 0) F.hx0
  rcases BP.pm_one_of_zpow ρ hmZ p2 with h2 | h2
  · exact absurd (by linear_combination -h2 : y = 0) F.hy0
  refine finrank_le_rat F.hgen (p := 2) (q := 2) ?_ ?_
  · rw [Rat.cast_ofNat]
    linear_combination -h1
  · rw [Rat.cast_ofNat]
    linear_combination -h2

/-! ## From places to the field -/

/-- **The places of `K`**: the embeddings into `ℚ̄₇` give points with the facts of a place. -/
theorem kfacts_places [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr) :
    ∃ (m : ℕ) (α β δ : ℤ), Nat.Coprime 7 m ∧ (a : C7) * m = α ∧ (b : C7) * m = β ∧
      (d : C7) * m = δ ∧
      (∀ σ : K →ₐ[ℚ] PadicAlgCl 7, Asm22.PtFacts (a : C7) (b : C7) (d : C7) (B : C7) (C : C7)
        (r : C7) m α β δ (emb σ x) (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))) ∧
      (∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
        ‖hessDet (a : C7) (b : C7) (d : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ = 1) := by
  obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
  refine ⟨m, α, β, δ, hm, ?_, ?_, ?_,
    fun σ => Thm221.pt_of a b d B C r F.hx1 F.hy1 E1 E2 F.hD0 F.hl1 F.hl σ (F.hU σ), ?_⟩
  · have h := congrArg (fun q : ℚ => (q : C7)) ha
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  · have h := congrArg (fun q : ℚ => (q : C7)) hb
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  · have h := congrArg (fun q : ℚ => (q : C7)) hd
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  · intro σ
    have h := F.hDu σ
    rw [map_hessDet (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)] at h
    exact h

theorem ex_XY1_emb [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr) (hvd : vd ≠ 0)
    (ha0 : (a : C7) = 0) (hb1 : (b : C7) = 1)
    (hXY : ∃ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) * emb σ (y / (1 - y)) = 1) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨σ, hσ⟩ := hXY
  have hXY' : x / (1 - x) * (y / (1 - y)) = 1 := by
    apply (emb σ).injective
    rw [map_mul, map_one]
    exact hσ
  have hb1' : b = 1 := by
    have e : ((b : ℚ) : C7) = ((1 : ℚ) : C7) := by
      rw [Rat.cast_one]
      exact hb1
    exact Rat.cast_injective e
  exact ex_XY1 ρ F hvd (Rat.cast_eq_zero.mp ha0) hb1' hXY'

theorem ex_G_emb [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr) (hva : va = 0)
    (hba : (b : C7) + (a : C7) = 0) (hda : (d : C7) - (a : C7) = 0)
    (hG : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) * emb σ (y / (1 - y)) +
      emb σ (x / (1 - x)) + emb σ (y / (1 - y)) = 0) : Module.finrank ℚ K ≤ 4 := by
  rcases isEmpty_or_nonempty (K →ₐ[ℚ] PadicAlgCl 7) with hE | hN
  · rw [← card_embeddings, Fintype.card_eq_zero]
    norm_num
  · obtain ⟨σ⟩ := hN
    have hba' : b + a = 0 := by
      have e : ((b + a : ℚ) : C7) = 0 := by
        rw [Rat.cast_add]
        exact hba
      exact Rat.cast_eq_zero.mp e
    have hda' : d - a = 0 := by
      have e : ((d - a : ℚ) : C7) = 0 := by
        rw [Rat.cast_sub]
        exact hda
      exact Rat.cast_eq_zero.mp e
    have hGK : x / (1 - x) * (y / (1 - y)) + x / (1 - x) + y / (1 - y) = 0 := by
      apply (emb σ).injective
      rw [map_add, map_add, map_mul, map_zero]
      exact hG σ
    exact ex_G ρ F hva hba' hda' hGK

/-- `card_p0` (`Sec165.lean`), keeping the exact parameters `b + a = 0`, `d - a = 0`. -/
theorem card_p0' {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b)
    (qd : Lemma223.IsRat d) (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C)
    (qr : Lemma223.IsRat r) (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - 4‖ < 1) (cC : ‖C - 4‖ < 1)
    (cr : ‖r - 1‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) (Ix : ∀ i, Lem162.IntRoot (x i))
    (Iy : ∀ i, Lem162.IntRoot (y i)) :
    Fintype.card ι ≤ 1 ∨ (b + a = 0 ∧ d - a = 0 ∧ ∀ i, X i * Y i + X i + Y i = 0) := by
  by_cases hne : b + a ≠ 0 ∨ d - a ≠ 0 ∨ B + C - 1 ≠ 0 ∨
      8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2 ≠ 0
  · left
    refine Fintype.card_le_one_iff.mpr fun i j => ?_
    have P := hpt i
    have Q := hpt j
    obtain ⟨nXX, nYY⟩ := p0_pair hm qa qb qd qB qC qr ha hb hd ca cb cd cB cC cr hne Q (hDu j)
      (Ix j) (Iy j) P (hDu i) (Ix i) (Iy i)
    have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
      linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
    have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
      linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
    have ndx : ‖x j - x i‖ < 1 := by
      rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
      exact nXX
    have ndy : ‖y j - y i‖ < 1 := by
      rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
      exact nYY
    obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1
      P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
    exact (hinj j i ex ey).symm
  · right
    push_neg at hne
    obtain ⟨h1, h2, -, -⟩ := hne
    refine ⟨h1, h2, fun i => ?_⟩
    have P := hpt i
    have hG := on_curve_p0 ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) P.h1 P.hl
    have hab : α + β = 0 := by
      have e : ((α + β : ℤ) : C7) = (m : C7) * (b + a) := by
        push_cast
        rw [← ha, ← hb]
        ring
      rw [h1, mul_zero] at e
      exact_mod_cast e
    have hbd : β + δ = 0 := by
      have e : ((β + δ : ℤ) : C7) = (m : C7) * ((b + a) + (d - a)) := by
        push_cast
        rw [← hb, ← hd]
        ring
      rw [h1, h2, add_zero, mul_zero] at e
      exact_mod_cast e
    exact Lem162.lemma162_zero hm P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1 P.E2 hG hab hbd

/-! ## The representatives -/

theorem fin_ZC [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    (h1 : va = 0) (h2 : vb = 0) (h3 : vd = 0) (h4 : vB = 0) (h5 : vC = 0) (h6 : vr = 0) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  obtain ⟨c, hc, hon⟩ := chk_onc_ZC
  have hcard := card_ZC (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (Lemma223.isRat_rat a)
    (Lemma223.isRat_rat b) (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C)
    (Lemma223.isRat_rat r) haC hbC hdC hc hon (rk_small F.ra h1) (rk_small F.rb h2)
    (rk_small F.rd h3) (rk_small F.rB h4) (rk_small F.rC h5) (rk_small F.rr h6)
    (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
    (fun σ => emb σ (y / (1 - y))) hpt (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rw [card_embeddings] at hcard
  rcases hcard with h | ⟨ha0, hb0, hd0⟩
  · exact h
  · exact ex_zero ρ F (Rat.cast_eq_zero.mp ha0) (Rat.cast_eq_zero.mp hb0)
      (Rat.cast_eq_zero.mp hd0)

theorem fin_L3 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    {s0 B0 r0 : ℕ} (h1 : va = 0) (h2 : vb = 0) (h3 : vd = 0) (h4 : vB = (B0 : ZMod 7))
    (h5 : vC = (s0 : ZMod 7)) (h6 : vr = (r0 : ZMod 7)) (hmem : (0, s0, 4) ∈ fibsL3W)
    (hB0 : (B0 : ZMod 7) + (s0 : ZMod 7) - 1 = 0)
    (hr0 : 8 * (0 - 1) * (r0 : ZMod 7) - (0 - 1) - (2 * (s0 : ZMod 7) - 1) ^ 2 = 0)
    {c : ZMod 7} (hc : c ≠ 0) (hon : onCurveChk B0 s0 r0 c gXYXY = true) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  have hcard := card_L3 (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (Lemma223.isRat_rat a)
    (Lemma223.isRat_rat b) (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C)
    (Lemma223.isRat_rat r) haC hbC hdC (fibChkW_of_allW famAllW_L3 hmem) hB0 hr0 hc hon
    (rk_small F.ra h1) (rk_small F.rb h2) (rk_small F.rd h3) (rk_close F.rB B0 h4)
    (rk_close F.rC s0 h5) (rk_close F.rr r0 h6)
    (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
    (fun σ => emb σ (y / (1 - y))) hpt (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rw [card_embeddings] at hcard
  rcases hcard with h | ⟨hba, hda, hG⟩
  · exact h
  · exact ex_G_emb ρ F h1 hba hda hG

theorem fin_L4 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    (h1 : va = 0) (h2 : vb = 0) (h3 : vd = 0) (h4 : vB = ((1 : ℕ) : ZMod 7))
    (h5 : vC = ((1 : ℕ) : ZMod 7)) (h6 : vr = 0) : Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  obtain ⟨c, hc, hon⟩ := chk_onc_L4
  have cB : ‖(B : C7) - 1‖ < 1 := by
    have h := rk_close F.rB 1 h4
    rwa [Nat.cast_one] at h
  have cC : ‖(C : C7) - 1‖ < 1 := by
    have h := rk_close F.rC 1 h5
    rwa [Nat.cast_one] at h
  have hcard := card_L4 (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (Lemma223.isRat_rat a)
    (Lemma223.isRat_rat b) (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C)
    (Lemma223.isRat_rat r) haC hbC hdC hc hon (rk_small F.ra h1) (rk_small F.rb h2)
    (rk_small F.rd h3) cB cC (rk_small F.rr h6)
    (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
    (fun σ => emb σ (y / (1 - y))) hpt (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rw [card_embeddings] at hcard
  rcases hcard with h | ⟨hba, hda, hG⟩
  · exact h
  · exact ex_G_emb ρ F h1 hba hda hG

theorem fin_L1 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    {t0 s0 r0 k n : ℕ} (h1 : va = 0) (h2 : vb = ((1 : ℕ) : ZMod 7)) (h3 : vd = (t0 : ZMod 7))
    (h4 : vB = ((1 : ℕ) : ZMod 7)) (h5 : vC = (s0 : ZMod 7)) (h6 : vr = (r0 : ZMod 7))
    (ht0 : (t0 : ZMod 7) ≠ 0) (hmem : (t0, s0, k) ∈ fibsL1) (hkn : k + n ≤ 4)
    (hiso : isoChk 0 1 t0 1 s0 r0 gX1 g01 n = true)
    (hr0 : 24 * (t0 : ZMod 7) * (r0 : ZMod 7) - (t0 : ZMod 7) - 12 * (s0 : ZMod 7) ^ 2 = 0) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  have cb : ‖(b : C7) - 1‖ < 1 := by
    have h := rk_close F.rb 1 h2
    rwa [Nat.cast_one] at h
  have cB : ‖(B : C7) - 1‖ < 1 := by
    have h := rk_close F.rB 1 h4
    rwa [Nat.cast_one] at h
  have hcard := card_L1 (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (Lemma223.isRat_rat a)
    (Lemma223.isRat_rat b) (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C)
    (Lemma223.isRat_rat r) haC hbC hdC (fibChkW_of_allW famAllW_L1 hmem) hkn hiso hr0
    (rk_small F.ra h1) cb (rk_close F.rd t0 h3) cB (rk_close F.rC s0 h5) (rk_close F.rr r0 h6)
    (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
    (fun σ => emb σ (y / (1 - y))) hpt (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rw [card_embeddings] at hcard
  rcases hcard with h | ⟨ha0, hb1, hXY⟩
  · exact h
  · exact ex_XY1_emb ρ F (by rw [h3]; exact ht0) ha0 hb1 hXY

theorem fin_L2 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    {t0 C0 r0 : ℕ} (h1 : va = 0) (h2 : vb = ((1 : ℕ) : ZMod 7)) (h3 : vd = (t0 : ZMod 7))
    (h4 : vB = ((2 : ℕ) : ZMod 7)) (h5 : vC = (C0 : ZMod 7)) (h6 : vr = (r0 : ZMod 7))
    (ht0 : (t0 : ZMod 7) ≠ 0) (hmem : (t0, 0, 4) ∈ fibsL2)
    (hiso : isoChk 0 1 t0 2 C0 r0 gX1 g01 0 = true)
    (hC0 : 2 * (C0 : ZMod 7) - 2 * (t0 : ZMod 7) + 1 = 0)
    (hr0 : 24 * (t0 : ZMod 7) * (r0 : ZMod 7) - (t0 : ZMod 7) -
      3 * (2 * (t0 : ZMod 7) - 1) ^ 2 = 0) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  have cb : ‖(b : C7) - 1‖ < 1 := by
    have h := rk_close F.rb 1 h2
    rwa [Nat.cast_one] at h
  have cB : ‖(B : C7) - 2‖ < 1 := by
    have h := rk_close F.rB 2 h4
    rwa [Nat.cast_ofNat] at h
  have hcard := card_L2 (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (Lemma223.isRat_rat a)
    (Lemma223.isRat_rat b) (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C)
    (Lemma223.isRat_rat r) haC hbC hdC (fibChkX_of_all famAllX_L2 hmem) (by norm_num) hiso
    hC0 hr0 (rk_small F.ra h1) cb (rk_close F.rd t0 h3) cB (rk_close F.rC C0 h5)
    (rk_close F.rr r0 h6)
    (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
    (fun σ => emb σ (y / (1 - y))) hpt (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rw [card_embeddings] at hcard
  rcases hcard with h | ⟨ha0, hb1, hXY⟩
  · exact h
  · exact ex_XY1_emb ρ F (by rw [h3]; exact ht0) ha0 hb1 hXY

theorem fin_HS0 [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    (h1 : va = 0) (h2 : vb = 0) (h3 : vd = 0) (h4 : vB = ((4 : ℕ) : ZMod 7))
    (h5 : vC = ((4 : ℕ) : ZMod 7)) (h6 : vr = ((0 : ℕ) : ZMod 7)) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  obtain ⟨c, hc, hon⟩ := chk_onc_HS0
  have hαc : ‖(24 * (0 : C7) - 2) - ((5 : ℕ) : C7)‖ < 1 := by
    have e : (24 * (0 : C7) - 2) - ((5 : ℕ) : C7) = -((7 : ℕ) : C7) := by
      first
        | (push_cast; ring)
        | norm_num
    rw [e, norm_neg]
    exact lt_of_le_of_lt (NahmDR.FlatExtra.norm_nat_dvd7 (dvd_refl 7)) (by norm_num)
  have hrn : ‖((0 : ℕ) : C7) - 0‖ < 1 := by
    rw [Nat.cast_zero, sub_zero, norm_zero]
    exact zero_lt_one
  have hcard := card_HS (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (r0 := 0) (r0c := 0)
    (αc := 24 * 0 - 2) (map_zero _) rfl famAllH_HS0 (αn := 5) (rn := 0) (by decide) hαc hrn
    hc hon (Lemma223.isRat_rat a) (Lemma223.isRat_rat b) (Lemma223.isRat_rat d)
    (Lemma223.isRat_rat B) (Lemma223.isRat_rat C) (Lemma223.isRat_rat r) haC hbC hdC
    (rk_small F.ra h1) (rk_small F.rb h2) (rk_small F.rd h3) (rk_close F.rB 4 h4)
    (rk_close F.rC 4 h5) (rk_close F.rr 0 h6) (fun σ => emb σ x) (fun σ => emb σ y)
    (fun σ => emb σ (x / (1 - x))) (fun σ => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rwa [card_embeddings] at hcard

theorem fin_HS4 [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    (h1 : va = 0) (h2 : vb = 0) (h3 : vd = 0) (h4 : vB = ((4 : ℕ) : ZMod 7))
    (h5 : vC = ((4 : ℕ) : ZMod 7)) (h6 : vr = ((4 : ℕ) : ZMod 7)) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  obtain ⟨c, hc, hon⟩ := chk_onc_HS4
  have hαc : ‖(24 * (4 : C7) - 2) - ((3 : ℕ) : C7)‖ < 1 := by
    have e : (24 * (4 : C7) - 2) - ((3 : ℕ) : C7) = ((91 : ℕ) : C7) := by
      first
        | (push_cast; ring)
        | norm_num
    rw [e]
    exact lt_of_le_of_lt (NahmDR.FlatExtra.norm_nat_dvd7 (by norm_num)) (by norm_num)
  have hrn : ‖((4 : ℕ) : C7) - 4‖ < 1 := by
    rw [Nat.cast_ofNat, sub_self, norm_zero]
    exact zero_lt_one
  have hcard := card_HS (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (r0 := 4) (r0c := 4)
    (αc := 24 * 4 - 2) (map_ofNat (algebraMap ℚ C7) 4) rfl famAllH_HS4 (αn := 3) (rn := 4)
    (by decide) hαc hrn hc hon (Lemma223.isRat_rat a) (Lemma223.isRat_rat b)
    (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C) (Lemma223.isRat_rat r)
    haC hbC hdC (rk_small F.ra h1) (rk_small F.rb h2) (rk_small F.rd h3) (rk_close F.rB 4 h4)
    (rk_close F.rC 4 h5) (rk_close F.rr 4 h6) (fun σ => emb σ x) (fun σ => emb σ y)
    (fun σ => emb σ (x / (1 - x))) (fun σ => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rwa [card_embeddings] at hcard

theorem fin_HS3 [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    (h1 : va = 0) (h2 : vb = 0) (h3 : vd = 0) (h4 : vB = ((4 : ℕ) : ZMod 7))
    (h5 : vC = ((4 : ℕ) : ZMod 7)) (h6 : vr = ((3 : ℕ) : ZMod 7)) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  obtain ⟨c, hc, hon⟩ := chk_onc_HS3
  have hcard := card_HS3 (ι := K →ₐ[ℚ] PadicAlgCl 7) hm hc hon (Lemma223.isRat_rat a)
    (Lemma223.isRat_rat b) (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C)
    (Lemma223.isRat_rat r) haC hbC hdC (rk_small F.ra h1) (rk_small F.rb h2) (rk_small F.rd h3)
    (rk_close F.rB 4 h4) (rk_close F.rC 4 h5) (rk_close F.rr 3 h6) (fun σ => emb σ x)
    (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x))) (fun σ => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
  rwa [card_embeddings] at hcard

theorem fin_p0 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr)
    (h1 : va = 0) (h2 : vb = 0) (h3 : vd = 0) (h4 : vB = ((4 : ℕ) : ZMod 7))
    (h5 : vC = ((4 : ℕ) : ZMod 7)) (h6 : vr = ((1 : ℕ) : ZMod 7)) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := kfacts_places F
  have cB : ‖(B : C7) - 4‖ < 1 := by
    have h := rk_close F.rB 4 h4
    rwa [Nat.cast_ofNat] at h
  have cC : ‖(C : C7) - 4‖ < 1 := by
    have h := rk_close F.rC 4 h5
    rwa [Nat.cast_ofNat] at h
  have cr : ‖(r : C7) - 1‖ < 1 := by
    have h := rk_close F.rr 1 h6
    rwa [Nat.cast_one] at h
  have hcard := card_p0' (ι := K →ₐ[ℚ] PadicAlgCl 7) hm (Lemma223.isRat_rat a)
    (Lemma223.isRat_rat b) (Lemma223.isRat_rat d) (Lemma223.isRat_rat B) (Lemma223.isRat_rat C)
    (Lemma223.isRat_rat r) haC hbC hdC (rk_small F.ra h1) (rk_small F.rb h2) (rk_small F.rd h3)
    cB cC cr (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
    (fun σ => emb σ (y / (1 - y))) hpt (fun σ τ hx hy => embedding_ext F.hgen hx hy) hDu
    (fun σ => Lem162.exists_int_poly (emb σ) x) (fun σ => Lem162.exists_int_poly (emb σ) y)
  rw [card_embeddings] at hcard
  rcases hcard with h | ⟨hba, hda, hG⟩
  · omega
  · exact ex_G_emb ρ F h1 hba hda hG

set_option maxHeartbeats 1000000 in
/-- **The 24 representatives.** -/
theorem rep_ok [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K} {u : R6}
    (hu : u ∈ reps24) (F : KF a b d B C r x y u) : Module.finrank ℚ K ≤ 4 := by
  simp only [reps24, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- (0, 0, 0, 0, 0, 0): the zero centre
    exact fin_ZC ρ F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (0, 0, 0, 0, 1, 0): third locus
    obtain ⟨c, hc, hon⟩ := chk_onc_L3a
    exact fin_L3 ρ F (s0 := 1) (B0 := 0) (r0 := 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc hon
  · -- (0, 0, 0, 1, 1, 0): fourth locus
    exact fin_L4 ρ F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (0, 0, 0, 2, 6, 6): third locus
    obtain ⟨c, hc, hon⟩ := chk_onc_L3b
    exact fin_L3 ρ F (s0 := 6) (B0 := 2) (r0 := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc hon
  · -- (0, 0, 0, 3, 5, 4): third locus
    obtain ⟨c, hc, hon⟩ := chk_onc_L3c
    exact fin_L3 ρ F (s0 := 5) (B0 := 3) (r0 := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc hon
  · -- (0, 0, 0, 4, 4, 0): half shift, no zero image
    exact fin_HS0 F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (0, 0, 0, 4, 4, 1): `p₀`
    exact fin_p0 ρ F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (0, 0, 0, 4, 4, 3): `p₀'`
    exact fin_HS3 F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (0, 0, 0, 4, 4, 4): half shift, no zero image
    exact fin_HS4 F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (0, 1, 1, 1, 0, 5)
    exact fin_L1 ρ F (t0 := 1) (s0 := 0) (r0 := 5) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_10 (by decide)
  · -- (0, 1, 1, 1, 2, 0)
    exact fin_L1 ρ F (t0 := 1) (s0 := 2) (r0 := 0) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_11 (by decide)
  · -- (0, 1, 1, 1, 3, 6)
    exact fin_L1 ρ F (t0 := 1) (s0 := 3) (r0 := 6) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_12 (by decide)
  · -- (0, 1, 1, 1, 4, 6)
    exact fin_L1 ρ F (t0 := 1) (s0 := 4) (r0 := 6) (k := 2) (n := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_13 (by decide)
  · -- (0, 1, 1, 2, 4, 6): second locus
    exact fin_L2 ρ F (t0 := 1) (C0 := 4) (r0 := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) chk_iso_14 (by decide)
      (by decide)
  · -- (0, 1, 2, 1, 0, 5)
    exact fin_L1 ρ F (t0 := 2) (s0 := 0) (r0 := 5) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_15 (by decide)
  · -- (0, 1, 2, 1, 1, 0)
    exact fin_L1 ρ F (t0 := 2) (s0 := 1) (r0 := 0) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_16 (by decide)
  · -- (0, 1, 2, 1, 3, 2)
    exact fin_L1 ρ F (t0 := 2) (s0 := 3) (r0 := 2) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_17 (by decide)
  · -- (0, 1, 2, 1, 4, 2)
    exact fin_L1 ρ F (t0 := 2) (s0 := 4) (r0 := 2) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_18 (by decide)
  · -- (0, 1, 2, 2, 5, 6): second locus
    exact fin_L2 ρ F (t0 := 2) (C0 := 5) (r0 := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) chk_iso_19 (by decide)
      (by decide)
  · -- (0, 1, 3, 1, 0, 5)
    exact fin_L1 ρ F (t0 := 3) (s0 := 0) (r0 := 5) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_20 (by decide)
  · -- (0, 1, 3, 1, 1, 4)
    exact fin_L1 ρ F (t0 := 3) (s0 := 1) (r0 := 4) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_21 (by decide)
  · -- (0, 1, 3, 1, 4, 3)
    exact fin_L1 ρ F (t0 := 3) (s0 := 4) (r0 := 3) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_22 (by decide)
  · -- (0, 1, 3, 1, 5, 1)
    exact fin_L1 ρ F (t0 := 3) (s0 := 5) (r0 := 1) (k := 4) (n := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      chk_iso_23 (by decide)
  · -- (0, 1, 3, 2, 6, 4): second locus
    exact fin_L2 ρ F (t0 := 3) (C0 := 6) (r0 := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) chk_iso_24 (by decide)
      (by decide)

/-- **Theorem 16.3.** Let `K = ℚ(x, y)` be a number field with a real embedding `ρ`, with the
facts `KFacts` at rational parameters whose residues modulo `7` are one of the 428 integral
curve fibres of the determinant-unit census. Then `[K : ℚ] ≤ 4`. -/
theorem thm163 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K} {v : R6}
    (hv : v ∈ fibs428) (F : KF a b d B C r x y v) : Module.finrank ℚ K ≤ 4 := by
  have hv' : v ∈ fibWords.map Prod.fst := hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv'
  obtain ⟨hw, hrep⟩ := fibWords_spec e he
  obtain ⟨a', b', d', B', C', r', x', y', F'⟩ :=
    kf_word e.2.1.toList e.1 e.2.2 hw a b d B C r x y F
  exact rep_ok ρ hrep F'

end NahmDR.Sec16.T163
