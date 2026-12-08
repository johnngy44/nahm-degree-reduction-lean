import NahmDR.EntryCanB
import NahmDR.Graph7b
import NahmDR.Thm163Move
import NahmDR.Pole14
import NahmDR.U1SPole
import NahmDR.Rep14
import NahmDR.BZRow
import NahmDR.Thm24Int
import NahmDR.R2b

/-!
# Entry (Section 19.3): a `7`-integral matrix with four global units

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.3: the
finite residue graph. A datum with a `7`-integral matrix and four global units
`X, 1 + X, Y, 1 + Y` has a matrix residue `(a₀, b₀, d₀) ∈ 𝔽₇³`.

* A covered residue reaches a regular residue by a word in `S`, `J`, `T₁`
  (`Graph7.reaches3_of_covered`). The datum is transported along the word (`EData.swap`,
  `EData.refl`, `EData.t1`), with its residues (`ResAt.swap`, `ResAt.refl`, `ResAt.t1`) and its
  four global units (`U4.swap`, `U4.refl`, `U4.t1`). At the regular residue the rows `U0.int`
  (`Pole14.finrank_le_four_reg`) and `U0.spole` (`Thm221.finrank_le_four`) apply: `good_reg`,
  `good_of_reaches`.
* An uncovered residue is treated in place (`uncovered_route`): the zero-cubic residues
  `(0, 1, 0)`, `(1, 6, 1)` are the rows `R1.int` and `R1.pole` (`Asm24.zero_cubic_int`,
  `Asm24.zero_cubic_pole` and their reflections); with integral shifts the three strata are the
  rows `U1.bzero.int`, `U1.repeated.int`, `U1.simple.int`; with a shift pole the residue is one
  of the 147 residues of row `R2` (`R2b.r2_finrank`).

`gen_route` combines the two cases. The shifts are examined only at the end of the word; they
need not be followed along the moves.

* `Rz k q`: the rational number `q` is `7`-integral with residue `k ∈ 𝔽₇`; `ResAt`: the matrix
  residues of a datum.
* `int_eqs`: the signed Nahm equations of a `7`-integral matrix with an exponent prime to `7`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Kap14

/-! ## Residues of rational numbers -/

/-- `q ≡ k` modulo `7`: the rational number `q` is `7`-integral with residue `k`. -/
def Rz (k : ZMod 7) (q : ℚ) : Prop := RK (φκ k) (q : C7)

namespace Rz

variable {k k' : ZMod 7} {q q' : ℚ}

theorem of_digit {n : ℕ} (h : ‖(q : C7) - (n : C7)‖ < 1) : Rz ((n : ℕ) : ZMod 7) q :=
  RK.digit h

theorem close (h : Rz k q) (n : ℕ) (hk : k = ((n : ℕ) : ZMod 7)) :
    ‖(q : C7) - (n : C7)‖ < 1 :=
  Sec16.T163.rk_close h n hk

theorem norm_le (h : Rz k q) : ‖(q : C7)‖ ≤ 1 := RK.norm_le h

theorem sub (h : Rz k q) (h' : Rz k' q') : Rz (k - k') (q - q') := by
  unfold Rz
  rw [map_sub φκ, Rat.cast_sub]
  exact RK.sub h h'

theorem mul (h : Rz k q) (h' : Rz k' q') : Rz (k * k') (q * q') := by
  unfold Rz
  rw [map_mul φκ, Rat.cast_mul]
  exact RK.mul h h'

theorem neg (h : Rz k q) : Rz (-k) (-q) := by
  unfold Rz
  rw [map_neg φκ, Rat.cast_neg]
  exact RK.neg h

theorem one : Rz 1 1 := by
  unfold Rz
  rw [map_one φκ, Rat.cast_one]
  exact RK.one

theorem pow (h : Rz k q) (n : ℕ) : Rz (k ^ n) (q ^ n) := by
  unfold Rz
  rw [map_pow φκ, Rat.cast_pow]
  exact RK.pow h n

theorem norm_one (h : Rz k q) (hk : k ≠ 0) : ‖(q : C7)‖ = 1 :=
  Sec16.T163.rk_norm_one h (Sec16.T163.φκ_ne_zero hk)

theorem ne_zero (h : Rz k q) (hk : k ≠ 0) : q ≠ 0 := by
  intro e
  have h1 := h.norm_one hk
  rw [e, Rat.cast_zero, norm_zero] at h1
  exact zero_ne_one h1

/-- `1/q ≡ k⁵` for `k ≠ 0`. -/
theorem inv (h : Rz k q) (hk : k ≠ 0) : Rz (k ^ 5) q⁻¹ := by
  have h1 : RK (φκ k)⁻¹ ((q : C7))⁻¹ := Sec16.T163.rk_inv h (h.norm_one hk)
  have e : (φκ k)⁻¹ = φκ (k ^ 5) := by
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul φκ, Graph7.mul_pow_five k hk, map_one φκ]
  unfold Rz
  rw [Rat.cast_inv, ← e]
  exact h1

end Rz

/-- The matrix residues `(a, b, d) ≡ v` of a datum. -/
structure ResAt (v : Graph7.V) (a b d : ℚ) : Prop where
  ha : Rz ((v.1 : ℕ) : ZMod 7) a
  hb : Rz ((v.2.1 : ℕ) : ZMod 7) b
  hd : Rz ((v.2.2 : ℕ) : ZMod 7) d

namespace ResAt

variable {v : Graph7.V} {a b d : ℚ}

/-- `S`. -/
theorem swap (h : ResAt v a b d) : ResAt (Graph7.moveS v) d b a := ⟨h.hd, h.hb, h.ha⟩

/-- `J`. -/
theorem refl (hv : Graph7.valid v) (h : ResAt v a b d) :
    ResAt (Graph7.moveJ v) (1 - a) (-b) (1 - d) := by
  obtain ⟨e1, e2, e3⟩ := Graph7.cast_moveJ v (Graph7.mem_allV hv)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact Rz.one.sub h.ha
  · rw [e2]
    exact h.hb.neg
  · rw [e3]
    exact Rz.one.sub h.hd

/-- `T₁`, for `a ≢ 0`. -/
theorem t1 (hv : Graph7.valid v) (h0 : v.1 ≠ 0) (h : ResAt v a b d) :
    ResAt (Graph7.moveT v) ((a - 1) / a) (-b / a) ((a * d - b ^ 2) / a) := by
  obtain ⟨e1, e2, e3⟩ := Graph7.cast_moveT v (Graph7.mem_allV hv) h0
  have hk : ((v.1 : ℕ) : ZMod 7) ≠ 0 := Graph7.cast_ne_zero v (Graph7.mem_allV hv) h0
  have hi := h.ha.inv hk
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, div_eq_mul_inv]
    exact (h.ha.sub Rz.one).mul hi
  · rw [e2, div_eq_mul_inv]
    exact h.hb.neg.mul hi
  · rw [e3, div_eq_mul_inv]
    exact ((h.ha.mul h.hd).sub (h.hb.pow 2)).mul hi

end ResAt

/-! ## The equations of a `7`-integral matrix -/

section Eqs

variable {K : Type*} [Field K] [CharZero K]

/-- **The signed Nahm equations of a `7`-integral matrix**, with an exponent prime to `7`. -/
theorem int_eqs {ρ : K →+* ℝ} {a b d B C r : ℚ} {x y : K} (E : EData ρ a b d B C r x y)
    (ia : ‖(a : C7)‖ ≤ 1) (ib : ‖(b : C7)‖ ≤ 1) (id : ‖(d : C7)‖ ≤ 1) :
    ∃ (m : ℕ) (α β δ : ℤ), Nat.Coprime 7 m ∧ a * (m : ℚ) = (α : ℚ) ∧ b * (m : ℚ) = (β : ℚ) ∧
      d * (m : ℚ) = (δ : ℚ) ∧ (1 - x) ^ m = x ^ α * y ^ β ∧ (1 - y) ^ m = x ^ β * y ^ δ := by
  have ca : Nat.Coprime 7 a.den := SemTr14.coprime_den_of_norm_le ia
  have cb : Nat.Coprime 7 b.den := SemTr14.coprime_den_of_norm_le ib
  have cd : Nat.Coprime 7 d.den := SemTr14.coprime_den_of_norm_le id
  have ea : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
  have eb : b * (b.den : ℚ) = (b.num : ℚ) := Rat.mul_den_eq_num b
  have ed : d * (d.den : ℚ) = (d.num : ℚ) := Rat.mul_den_eq_num d
  have h1 : a * ((a.den * b.den * d.den : ℕ) : ℚ) =
      ((a.num * ((b.den * d.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination ((b.den : ℚ) * (d.den : ℚ)) * ea
  have h2 : b * ((a.den * b.den * d.den : ℕ) : ℚ) =
      ((b.num * ((a.den * d.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination ((a.den : ℚ) * (d.den : ℚ)) * eb
  have h3 : d * ((a.den * b.den * d.den : ℕ) : ℚ) =
      ((d.num * ((a.den * b.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination ((a.den : ℚ) * (b.den : ℚ)) * ed
  obtain ⟨N1, N2⟩ := E.nahm h1 h2 h3
  refine ⟨2 * (a.den * b.den * d.den), 2 * (a.num * ((b.den * d.den : ℕ) : ℤ)),
    2 * (b.num * ((a.den * d.den : ℕ) : ℤ)), 2 * (d.num * ((a.den * b.den : ℕ) : ℤ)), ?_, ?_, ?_,
    ?_, N1, N2⟩
  · exact Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right ca cb) cd)
  · push_cast
    linear_combination (2 * (b.den : ℚ) * (d.den : ℚ)) * ea
  · push_cast
    linear_combination (2 * (a.den : ℚ) * (d.den : ℚ)) * eb
  · push_cast
    linear_combination (2 * (a.den : ℚ) * (b.den : ℚ)) * ed

/-- `1 < 1/(1 - x)` for `0 < x < 1`. -/
theorem inv_one_sub_gt {ρ : K →+* ℝ} {x : K} (hx : 0 < ρ x ∧ ρ x < 1) :
    1 < ρ ((1 - x)⁻¹) := by
  rw [map_inv₀ ρ, map_sub ρ, map_one ρ]
  have h1x : (0 : ℝ) < 1 - ρ x := by linarith [hx.2]
  have hWpos : (0 : ℝ) < (1 - ρ x)⁻¹ := inv_pos.mpr h1x
  have hW : (1 - ρ x)⁻¹ * (1 - ρ x) = 1 := inv_mul_cancel₀ h1x.ne'
  have hW' : (1 - ρ x)⁻¹ - (1 - ρ x)⁻¹ * ρ x = 1 := by linear_combination hW
  have h2 := mul_pos hWpos hx.1
  linarith

end Eqs

/-! ## Covered residues -/

/-- The statement proved at a vertex of the residue graph: every datum with four global units and
matrix residue `v` has degree at most four. -/
abbrev GoodAt {K : Type*} [Field K] [CharZero K] (ρ : K →+* ℝ) (v : Graph7.V) : Prop :=
  ∀ (a b d B C r : ℚ) (x y : K), EData ρ a b d B C r x y → U4 x y → ResAt v a b d →
    Module.finrank ℚ K ≤ 4

/-- **A regular residue**: rows `U0.int` and `U0.spole`. -/
theorem good_reg {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {v : Graph7.V}
    (hv : Graph7.valid v) (hreg : Graph7.regular v) : GoodAt ρ v := by
  intro a b d B C r x y E U R
  have hreg' := Graph7.regular_cen22 v (Graph7.mem_allV hv) hreg
  obtain ⟨m, α, β, δ, hm, haq, hbq, hdq, N1, N2⟩ :=
    int_eqs E R.ha.norm_le R.hb.norm_le R.hd.norm_le
  have ca := R.ha.close v.1 rfl
  have cb := R.hb.close v.2.1 rfl
  have cd := R.hd.close v.2.2 rfl
  by_cases hBC : ‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1
  · exact Pole14.finrank_le_four_reg hm a b d B C r haq hbq hdq (a0 := v.1) (b0 := v.2.1)
      (d0 := v.2.2) hv.1 hv.2.1 hv.2.2 ca cb cd hreg' hBC.1 hBC.2 E.hgen E.hx1 E.hy1 N1 N2 E.hD
      E.hl1 E.hl U.gX U.gX1 U.gY U.gY1
  · exact Thm221.finrank_le_four hm a b d B C r haq hbq hdq (a0 := v.1) (b0 := v.2.1)
      (d0 := v.2.2) hv.1 hv.2.1 hv.2.2 ca cb cd hreg' (seven_le_max hBC) E.hgen E.hx1 E.hy1 N1
      N2 E.hD E.hl1 E.hl U.gX U.gX1 U.gY U.gY1

/-- **A covered residue**: transport along a word in `S`, `J`, `T₁` to a regular residue. -/
theorem good_of_reaches {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) :
    ∀ {v : Graph7.V}, Graph7.Reaches3 v → Graph7.valid v → GoodAt ρ v := by
  intro v h
  induction h with
  | @base v hreg =>
    intro hv
    exact good_reg ρ hv hreg
  | @stepS v _ ih =>
    intro hv a b d B C r x y E U R
    have hv' := (Graph7.moves_valid v (Graph7.mem_allV hv)).1
    exact ih hv' d b a C B r y x E.swap U.swap R.swap
  | @stepJ v _ ih =>
    intro hv a b d B C r x y E U R
    have hv' := (Graph7.moves_valid v (Graph7.mem_allV hv)).2.1
    exact ih hv' _ _ _ _ _ _ _ _ E.refl (U.refl E.hx0 E.hx1 E.hy0 E.hy1) (R.refl hv)
  | @stepT v h0 _ ih =>
    intro hv a b d B C r x y E U R
    have hv' := (Graph7.moves_valid v (Graph7.mem_allV hv)).2.2 h0
    have ha0 : a ≠ 0 := R.ha.ne_zero (Graph7.cast_ne_zero v (Graph7.mem_allV hv) h0)
    exact ih hv' _ _ _ _ _ _ _ _ (E.t1 ha0) (U.t1 E.hx0 E.hx1) (R.t1 hv h0)

/-! ## Uncovered residues -/

/-- **An uncovered residue**: rows `R1.int`, `R1.pole`, `U1.bzero.int`, `U1.repeated.int`,
`U1.simple.int` and `R2`. -/
theorem uncovered_route {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {a b d B C r : ℚ}
    {x y : K} (E : EData ρ a b d B C r x y) (U : U4 x y) {a0 b0 d0 : ℕ}
    (hv : Graph7.valid (a0, b0, d0)) (R : ResAt (a0, b0, d0) a b d)
    (hunc : (a0, b0, d0) ∉ Graph7.coveredList) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hΔ : x + y = 1 → a * d - b ^ 2 ≠ -1) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨m, α, β, δ, hm, haq, hbq, hdq, N1, N2⟩ :=
    int_eqs E R.ha.norm_le R.hb.norm_le R.hd.norm_le
  have ca : ‖(a : C7) - ((a0 : ℕ) : C7)‖ < 1 := R.ha.close a0 rfl
  have cb : ‖(b : C7) - ((b0 : ℕ) : C7)‖ < 1 := R.hb.close b0 rfl
  have cd : ‖(d : C7) - ((d0 : ℕ) : C7)‖ < 1 := R.hd.close d0 rfl
  have hmem := Graph7.mem_allV hv
  have hdeg41 : Module.finrank ℚ K ≤ 41 := le_trans hdeg (by norm_num)
  have hl' : ∀ j ∈ [2, 3, 4], lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x))
      (y / (1 - y)) j = 0 := by
    intro j hj
    refine E.hl j ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj ⊢
    rcases hj with h2 | h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  by_cases hzc : Graph7.zeroCubicStratum (a0, b0, d0)
  · -- the zero-cubic residues: rows `R1.int`, `R1.pole`
    have hcases := Graph7.zeroCubic_cases (a0, b0, d0) hmem hunc hzc
    simp only [Prod.mk.injEq] at hcases
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have na : ‖(a : C7)‖ < 1 := by
        have h := ca
        rw [Nat.cast_zero, sub_zero] at h
        exact h
      have nb : ‖(b : C7) - 1‖ < 1 := by
        have h := cb
        rw [Nat.cast_one] at h
        exact h
      have nd : ‖(d : C7)‖ < 1 := by
        have h := cd
        rw [Nat.cast_zero, sub_zero] at h
        exact h
      by_cases hBC : ‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1
      · exact Asm24.zero_cubic_int hdeg41 hm a b d B C r haq hbq hdq E.hgen E.hx1 E.hy1 N1 N2
          U.gX U.gX1 U.gY U.gY1 E.hl1 hl' ρ na nb nd hBC.1 hBC.2 E.hD
      · exact Asm24.zero_cubic_pole hdeg41 hm a b d B C r haq hbq hdq E.hgen E.hx1 E.hy1 N1 N2
          U.gX U.gX1 U.gY U.gY1 E.hl1 hl' ρ na nb nd (seven_le_max hBC) E.hD
    · have na : ‖(a : C7) - 1‖ < 1 := by
        have h := ca
        rw [Nat.cast_one] at h
        exact h
      have h7 : ‖((7 : ℕ) : C7)‖ < 1 := small_of_dvd (dvd_refl 7)
      have nb : ‖(b : C7) + 1‖ < 1 := by
        have e : (b : C7) + 1 = ((b : C7) - ((6 : ℕ) : C7)) + ((7 : ℕ) : C7) := by
          push_cast
          ring
        rw [e]
        exact FlatExtra.nlt_add cb h7
      have nd : ‖(d : C7) - 1‖ < 1 := by
        have h := cd
        rw [Nat.cast_one] at h
        exact h
      by_cases hBC : ‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1
      · exact Asm24.zero_cubic_int_J hdeg41 hm a b d B C r haq hbq hdq E.hgen E.hx1 E.hy1 N1 N2
          U.gX U.gX1 U.gY U.gY1 E.hl1 hl' ρ na nb nd hBC.1 hBC.2 E.hD
      · exact Asm24.zero_cubic_pole_J hdeg41 hm a b d B C r haq hbq hdq E.hgen E.hx1 E.hy1 N1 N2
          U.gX U.gX1 U.gY U.gY1 E.hl1 hl' ρ na nb nd (seven_le_max hBC) E.hD
  · by_cases hBC : ‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1
    · -- integral shifts: the three `U1` rows
      rcases (Graph7.strata_partition (a0, b0, d0)).1 with hb0 | hz | hrep | hsim
      · have hb0' : b0 = 0 := hb0
        have sb : ‖(b : C7)‖ < 1 := by
          have h := cb
          rw [hb0', Nat.cast_zero, sub_zero] at h
          exact h
        exact BZ.finrank_le_four_bzero ρ hm a b d B C r haq hbq hdq (a0 := a0) (d0 := d0) hv.1
          hv.2.2 ca sb cd hBC.1 hBC.2 E.hgen E.hx1 E.hy1 N1 N2 E.hD E.hl1 E.hl U.gX U.gX1 U.gY
          U.gY1
      · exact absurd hz hzc
      · exact Rep14.finrank_le_four_repeated22 ρ hm a b d B C r haq hbq hdq (a0 := a0)
          (b0 := b0) (d0 := d0) hv.1 hv.2.1 hv.2.2 ca cb cd ⟨hunc, hrep⟩ hBC.1 hBC.2 E.hgen
          E.hx1 E.hy1 N1 N2 E.hD E.hl1 E.hl U.gX U.gX1 U.gY U.gY1
      · exact U1S.finrank_le_four_simple76 ρ hm a b d B C r haq hbq hdq (a0 := a0) (b0 := b0)
          (d0 := d0) hv.1 hv.2.1 hv.2.2 ca cb cd ⟨hunc, hsim⟩ hBC.1 hBC.2 E.hgen E.hx1 E.hy1
          N1 N2 E.hD E.hl1 E.hl U.gX U.gX1 U.gY U.gY1
    · -- a shift pole: row `R2`
      have hM := Graph7.uncovered_inM (a0, b0, d0) hmem hunc hzc
      exact R2b.r2_finrank ρ hm a b d B C r haq hbq hdq (a0 := a0) (b0 := b0) (d0 := d0) hv.1
        hv.2.1 hv.2.2 ca cb cd hM (seven_le_max hBC) E.hgen E.hx1 E.hy1 N1 N2 E.hD E.hl1 E.hl
        hdual hΔ U.gX U.gX1 U.gY U.gY1

/-! ## The finite residue graph -/

/-- **A `7`-integral matrix with four global units** (Section 19.3): a datum of degree at most
`24` has degree at most `4`. The two hypotheses on the point are used only by row `R2`. -/
theorem gen_route {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {a b d B C r : ℚ}
    {x y : K} (E : EData ρ a b d B C r x y) (U : U4 x y) (ia : ‖(a : C7)‖ ≤ 1)
    (ib : ‖(b : C7)‖ ≤ 1) (id : ‖(d : C7)‖ ≤ 1) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hΔ : x + y = 1 → a * d - b ^ 2 ≠ -1) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨a0, ha0, ca⟩ := UCap.exists_res ia
  obtain ⟨b0, hb0, cb⟩ := UCap.exists_res ib
  obtain ⟨d0, hd0, cd⟩ := UCap.exists_res id
  have hv : Graph7.valid (a0, b0, d0) := ⟨ha0, hb0, hd0⟩
  have R : ResAt (a0, b0, d0) a b d := ⟨Rz.of_digit ca, Rz.of_digit cb, Rz.of_digit cd⟩
  by_cases hcov : (a0, b0, d0) ∈ Graph7.coveredList
  · exact good_of_reaches ρ (Graph7.reaches3_of_covered hcov) hv a b d B C r x y E U R
  · exact uncovered_route ρ E U hv R hcov hdual hΔ hdeg

end NahmDR.Entry
