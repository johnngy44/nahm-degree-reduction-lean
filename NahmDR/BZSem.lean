import NahmDR.BZDefs
import NahmDR.Rep14Sem
import NahmDR.NCen
import NahmDR.Asm23c

/-!
# Row U1.bzero.int: the centre and the semantics of the census (Section 12)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 12.1 and the
census of the zero-coupling residues.

* `small_det_centre` (Lemma 12.1, location): for `b ≡ 0` and integral shifts, a place with a small
  determinant has `a + X` and `d + Y` small. Indeed `q(a + X)` is small (`Loc14.q_small`), and
  `q(h) ≡ d(d - 1)h³`; the same with the coordinates exchanged (`pt_swap`).
* `cen_card4` (Lemma 12.1, count): at most four places over the centre, from the Nahm equations
  alone (`Asm23.bz_count_rz`, i.e. `B0Loc.rank_zero_count`).
* `leaf_fib_card`: on a good leaf, over a root of `m` there are at most `deg_Y G` points.
* `quad_roots`, `quad_prod_false`: the quadratic leaf. If the product of `X` over `i` places over
  the root `x₁` and `j` places over the root `x₂` (`1 ≤ i ≤ 2`, `j ≤ 2`), times `X₀ⁿᶜ`, is `±1`,
  then `i = j` (no root lies in the prime field, and `x₁ + x₂ ≠ 0`), and the census test
  `X₀ⁿᶜ (x₁x₂)ⁱ ≠ ±1` is contradicted.
* `bz_count`: the count in `κ₇` (the tests of `leavesOKb`).
* `bz_card`: at most four places at a fibre of a representative with a centre.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.BZ

open FPoly BPoly Elim14 Kap14 DU14 DUZ NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Asm22

/-! ## The points of a leaf over a root of `m` -/

section Leaf

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K)

/-- On a good leaf, over a root `x` of `m` there are at most `deg_Y G` points. -/
theorem leaf_fib_card {p : FP × BP} (hp : leafOK p = true) {x : K} (hx : ev1 φ x p.1 = 0)
    (T : Finset K) (hT : ∀ y ∈ T, ev2 φ x y p.2 = 0) : T.card ≤ (btr p.2).length - 1 := by
  have hl := U1S.lead_ne_zero φ hp hx
  have hne : fib φ x (btr p.2) ≠ 0 := by
    intro h0
    have e := coeff_fib φ x (btr p.2) ((btr p.2).length - 1)
    rw [h0, Polynomial.coeff_zero] at e
    exact hl e.symm
  calc T.card ≤ (fib φ x (btr p.2)).natDegree := by
        refine Polynomial.card_le_degree_of_subset_roots fun w hw => ?_
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, eval_fib, ev2_btr]
        exact hT w hw
    _ ≤ (btr p.2).length - 1 := natDegree_fib_le φ x (btr p.2)

end Leaf

/-! ## The centre -/

/-- The exchange of the two coordinates. -/
theorem pt_swap {a b d B C r : C7} {m : ℕ} {α β δ : ℤ} {x y X Y : C7}
    (P : PtFacts a b d B C r m α β δ x y X Y) : PtFacts d b a C B r m δ β α y x Y X where
  hXx := P.hYy
  hYy := P.hXx
  ux := P.uy
  u1x := P.u1y
  uy := P.ux
  u1y := P.u1x
  E1 := P.E2.trans (mul_comm _ _)
  E2 := P.E1.trans (mul_comm _ _)
  uX := P.uY
  uX1 := P.uY1
  uY := P.uX
  uY1 := P.uX1
  hD0 := by
    rw [Asm24.hessDet_swap]
    exact P.hD0
  h1 := by
    rw [lam_swap]
    exact P.h1
  hl := fun j hj => by
    rw [lam_swap]
    exact P.hl j hj

/-- At a point with a small determinant, `q(a + X)` is small (integral shifts, `Ψ₂ = 0`). -/
theorem q_small_pt {a b d B C r : C7} {m : ℕ} {α β δ : ℤ} {x y X Y : C7} (ia : ‖a‖ ≤ 1)
    (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1)
    (P : PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ < 1) :
    ‖Cubic22.qcub a b d (a + X)‖ < 1 := by
  obtain ⟨iR, iA, iJ⟩ := Int14.int_vals ia ib id iB iC P.uX.le P.uY.le
  have hR := Loc14.R_small ia ib id iB iC P.uX.le P.uY.le P.hD0 hD
    (Psi_zero (P.hl 2 (by decide))) iR iA iJ
  exact Loc14.q_small ia ib id iB iC (Cubic22.i_add ia P.uX.le) hD hR

/-- **Lemma 12.1** (location): with `b` small and integral shifts, a point with a small
determinant has `a + X` and `d + Y` small. -/
theorem small_det_centre {a b d B C r : C7} {m : ℕ} {α β δ : ℤ} {x y X Y : C7} (ia : ‖a‖ ≤ 1)
    (sb : ‖b‖ < 1) (id : ‖d‖ ≤ 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1)
    (P : PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ ≠ 1) :
    ‖a + X‖ < 1 ∧ ‖d + Y‖ < 1 := by
  have ih : ‖a + X‖ ≤ 1 := Cubic22.i_add ia P.uX.le
  have ij : ‖d + Y‖ ≤ 1 := Cubic22.i_add id P.uY.le
  have iD : ‖hessDet a b d X Y‖ ≤ 1 := by
    unfold hessDet
    exact Cubic22.i_sub (Cubic22.i_mul ih ij) (Cubic22.i_pow sb.le 2)
  have hDs : ‖hessDet a b d X Y‖ < 1 := lt_of_le_of_ne iD hD
  have hprod : ‖(a + X) * (d + Y)‖ < 1 := by
    have e : (a + X) * (d + Y) = hessDet a b d X Y + b ^ 2 := by
      unfold hessDet
      ring
    rw [e]
    refine nlt_add hDs ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) sb two_ne_zero
  have hq1 := q_small_pt ia sb.le id iB iC P hDs
  have hDs' : ‖hessDet d b a Y X‖ < 1 := by
    rw [Asm24.hessDet_swap]
    exact hDs
  have hq2 := q_small_pt id sb.le ia iC iB (pt_swap P) hDs'
  have key1 : ‖d + Y‖ < 1 → ‖a + X‖ < 1 := by
    intro hj
    have ud : ‖d‖ = 1 := Asm23.bz_unit_of_small P.uY hj
    have hj' : ‖d - 1 + (1 + Y)‖ < 1 := by
      have e : d - 1 + (1 + Y) = d + Y := by ring
      rw [e]
      exact hj
    have ud1 : ‖d - 1‖ = 1 := Asm23.bz_unit_of_small P.uY1 hj'
    by_contra hc
    have uh : ‖a + X‖ = 1 := le_antisymm ih (not_lt.mp hc)
    have h := Asm23.bz_qcub_unit ia sb ud ud1 uh
    rw [h] at hq1
    exact lt_irrefl _ hq1
  have key2 : ‖a + X‖ < 1 → ‖d + Y‖ < 1 := by
    intro hh
    have ua : ‖a‖ = 1 := Asm23.bz_unit_of_small P.uX hh
    have hh' : ‖a - 1 + (1 + X)‖ < 1 := by
      have e : a - 1 + (1 + X) = a + X := by ring
      rw [e]
      exact hh
    have ua1 : ‖a - 1‖ = 1 := Asm23.bz_unit_of_small P.uX1 hh'
    by_contra hc
    have uj : ‖d + Y‖ = 1 := le_antisymm ij (not_lt.mp hc)
    have h := Asm23.bz_qcub_unit id sb ua ua1 uj
    rw [h] at hq2
    exact lt_irrefl _ hq2
  by_cases h : ‖a + X‖ < 1
  · exact ⟨h, key2 h⟩
  · have uh : ‖a + X‖ = 1 := le_antisymm ih (not_lt.mp h)
    have hj : ‖d + Y‖ < 1 := by
      rw [norm_mul, uh, one_mul] at hprod
      exact hprod
    exact ⟨key1 hj, hj⟩

/-- **Lemma 12.1** (count): at most four places over the rank-zero centre. -/
theorem cen_card4 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) {a0 d0 : ℕ} (ca : ‖a - a0‖ < 1) (sb : ‖b‖ < 1) (cd : ‖d - d0‖ < 1)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j) (Cs : Finset ι)
    (hcen : ∀ i ∈ Cs, ‖a + X i‖ < 1 ∧ ‖d + Y i‖ < 1) : Cs.card ≤ 4 := by
  rcases Cs.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
  · rw [h0, Finset.card_empty]
    norm_num
  have um : ‖(m : C7)‖ = 1 := Branch7.C7.norm_natCast_eq_one hm
  have P := hpt j
  obtain ⟨hhj, hjj⟩ := hcen j hj
  have ua : ‖a‖ = 1 := Asm23.bz_unit_of_small P.uX hhj
  have ud : ‖d‖ = 1 := Asm23.bz_unit_of_small P.uY hjj
  have hα : ‖(α : C7)‖ = 1 := by rw [← ha, norm_mul, ua, um, one_mul]
  have hδ : ‖(δ : C7)‖ = 1 := by rw [← hd, norm_mul, ud, um, one_mul]
  have hβ : ‖(β : C7)‖ < 1 := by
    rw [← hb, norm_mul, um, mul_one]
    exact sb
  have dig : ∀ {c z : C7} {n : ℕ}, ‖c - n‖ < 1 → ‖c + z‖ < 1 →
      ‖z - ((6 * n : ℕ) : C7)‖ < 1 := by
    intro c z n hc hz
    have e : z - ((6 * n : ℕ) : C7) = (c + z) - (c - n) - 7 * (n : C7) := by
      push_cast
      ring
    rw [e]
    refine Val14.nlt_sub (Val14.nlt_sub hz hc) ?_
    exact lt_of_le_of_lt (norm_seven_mul_le _ (norm_nat_le n)) (by norm_num)
  have hS : ∀ i ∈ Cs, ‖X i - ((6 * a0 : ℕ) : C7)‖ < 1 ∧ ‖Y i - ((6 * d0 : ℕ) : C7)‖ < 1 :=
    fun i hi => ⟨dig ca (hcen i hi).1, dig cd (hcen i hi).2⟩
  have hh := Asm23.bz_lin_small hm ha hhj (hS j hj).1
  have hjj' := Asm23.bz_lin_small hm hd hjj (hS j hj).2
  exact Asm23.bz_count_rz x y X Y (fun i => Asm23.sol_of_pt (hpt i)) hinj Cs j hj hS hβ hα hδ
    hh hjj'

/-- A place over the centre has the residue `-a₀` of `X`. -/
theorem cen_resB {a X : C7} {a0 : ℕ} (ca : ‖a - a0‖ < 1) (h : ‖a + X‖ < 1) :
    RK (φκ (-(a0 : ZMod 7))) X := by
  have h' : ‖X - -a‖ < 1 := by
    rw [sub_neg_eq_add, add_comm]
    exact h
  have e : φκ (-(a0 : ZMod 7)) = -φκ (a0 : ZMod 7) := map_neg _ _
  rw [e]
  exact ((RK.digit ca).neg).congr h'

/-- A product over a set covered by two disjoint sets. -/
theorem prod_two_sets {ι : Type*} [DecidableEq ι] (f : ι → κ7) (S U1 U2 : Finset ι)
    (hS : ∀ i, i ∈ S ↔ i ∈ U1 ∨ i ∈ U2) (hdis : ∀ i ∈ U1, i ∉ U2) :
    (∏ i ∈ U1, f i) * ∏ i ∈ U2, f i = ∏ i ∈ S, f i := by
  have e : S = U1 ∪ U2 := by
    ext i
    rw [Finset.mem_union]
    exact hS i
  rw [e, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 => hdis i h1 h2)]

/-! ## The quadratic leaf -/

/-- The roots of `m = m₀ + m₁ X + m₂ X²` in `κ₇`, given one of them. -/
theorem quad_roots {m0 m1 m2 : ZMod 7} (hm2 : m2 ≠ 0) {x1 : κ7}
    (r1 : φκ m0 + x1 * (φκ m1 + x1 * φκ m2) = 0) :
    ∃ x2 : κ7, φκ m0 + x2 * (φκ m1 + x2 * φκ m2) = 0 ∧ x1 * x2 = φκ (m0 * m2⁻¹) ∧
      ∀ x : κ7, φκ m0 + x * (φκ m1 + x * φκ m2) = 0 → x = x1 ∨ x = x2 := by
  have M2ne : φκ m2 ≠ 0 := Sec16.T163.φκ_ne_zero hm2
  have hI : φκ m2 * (φκ m2)⁻¹ = 1 := mul_inv_cancel₀ M2ne
  obtain ⟨x2, hx2⟩ : ∃ x2 : κ7, x2 = -(φκ m1 * (φκ m2)⁻¹) - x1 := ⟨_, rfl⟩
  refine ⟨x2, ?_, ?_, ?_⟩
  · linear_combination r1 - (x2 - x1) * φκ m1 * hI + (x2 - x1) * φκ m2 * hx2
  · have hprod : φκ m2 * (x1 * x2) = φκ m0 := by
      linear_combination φκ m2 * x1 * hx2 - x1 * φκ m1 * hI - r1
    rw [map_mul, map_inv₀]
    linear_combination (φκ m2)⁻¹ * hprod - (x1 * x2) * hI
  · intro x hx
    have hfac : φκ m2 * ((x - x1) * (x - x2)) = 0 := by
      linear_combination hx - r1 + (x - x1) * φκ m1 * hI - φκ m2 * (x - x1) * hx2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left M2ne) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)

/-- A polynomial without root in `𝔽₇` has no root of `κ₇` in the prime field. -/
theorem no_root_F7 {l : FP}
    (hroot : (List.range 7).all (fun c => decide (Rep14.fev l (c : ZMod 7) ≠ 0)) = true)
    {ξ : κ7} (hξ : ev1 φκ ξ l = 0) (c : ZMod 7) (hc : ξ = φκ c) : False := by
  have h := List.all_eq_true.mp hroot c.val (List.mem_range.mpr (ZMod.val_lt c))
  simp only [decide_eq_true_eq] at h
  rw [ZMod.natCast_zmod_val] at h
  have e := Rep14.ev1_phi φκ c l
  rw [← hc, hξ] at e
  exact Sec16.T163.φκ_ne_zero h e.symm

/-- **The norm of `X` over a quadratic leaf.** With `i` places over the root `x₁` and `j` over
`x₂` (`1 ≤ i ≤ 2`, `j ≤ 2`): if `a x₁ⁱ x₂ʲ = ±1` with `a` in the prime field, then `i = j`, which
the census test `a (x₁x₂)ᵏ ≠ ±1` excludes. -/
theorem quad_prod_false {m0 m1 m2 a : ZMod 7} (hm2 : m2 ≠ 0) (hm1 : m1 ≠ 0) (hm0 : m0 ≠ 0)
    (hnr : ∀ (ξ : κ7) (c : ZMod 7), φκ m0 + ξ * (φκ m1 + ξ * φκ m2) = 0 → ξ = φκ c → False)
    {x1 x2 : κ7} (r1 : φκ m0 + x1 * (φκ m1 + x1 * φκ m2) = 0)
    (r2 : φκ m0 + x2 * (φκ m1 + x2 * φκ m2) = 0) (h12 : x1 * x2 = φκ (m0 * m2⁻¹))
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hj2 : j ≤ 2)
    (hprod : φκ a * (x1 ^ i * x2 ^ j) = 1 ∨ φκ a * (x1 ^ i * x2 ^ j) = -1)
    (hn : ∀ k ∈ [1, 2], Rep14.pm1 (a * (m0 * m2⁻¹) ^ k) = false) : False := by
  obtain ⟨e, he, hE⟩ : ∃ e : ZMod 7, (e = 1 ∨ e = -1) ∧ φκ a * (x1 ^ i * x2 ^ j) = φκ e := by
    rcases hprod with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, map_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, map_neg, map_one]⟩
  have he0 : e ≠ 0 := by
    rcases he with h | h
    · rw [h]
      decide
    · rw [h]
      decide
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hE
    exact he0 (φκ.injective (by rw [map_zero]; exact hE.symm))
  have hn0 : m0 * m2⁻¹ ≠ 0 := mul_ne_zero hm0 (inv_ne_zero hm2)
  have hnr' : ∀ (ξ : κ7) (u w : ZMod 7), u ≠ 0 → φκ m0 + ξ * (φκ m1 + ξ * φκ m2) = 0 →
      ξ * φκ u = φκ w → False := by
    intro ξ u w hu hr h
    have hu' : φκ u ≠ 0 := Sec16.T163.φκ_ne_zero hu
    refine hnr ξ (w * u⁻¹) hr ?_
    rw [map_mul, map_inv₀, ← h, mul_assoc, mul_inv_cancel₀ hu', mul_one]
  have heq : ∀ k ∈ [1, 2], φκ a * (x1 ^ k * x2 ^ k) = 1 ∨ φκ a * (x1 ^ k * x2 ^ k) = -1 →
      False := by
    intro k hk hp
    have hpm : Rep14.pm1 (a * (m0 * m2⁻¹) ^ k) = true := by
      apply Rep14.pm1_of
      have e' : φκ (a * (m0 * m2⁻¹) ^ k) = φκ a * (x1 ^ k * x2 ^ k) := by
        rw [map_mul, map_pow, ← h12, mul_pow]
      rw [e']
      exact hp
    have hf := hn k hk
    rw [hpm] at hf
    exact absurd hf (by decide)
  have hi : i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj | hj <;> rw [hi, hj] at hE hprod
  · -- `(1, 0)`
    exact hnr' x1 a e ha0 r1 (by linear_combination hE)
  · -- `(1, 1)`
    exact heq 1 (by decide) hprod
  · -- `(1, 2)`
    refine hnr' x2 (a * (m0 * m2⁻¹)) e (mul_ne_zero ha0 hn0) r2 ?_
    rw [map_mul]
    linear_combination hE - φκ a * x2 * h12
  · -- `(2, 0)`
    refine hnr' x1 (a * m1) (-(a * m0) - m2 * e) (mul_ne_zero ha0 hm1) r1 ?_
    simp only [map_mul, map_sub, map_neg]
    linear_combination φκ a * r1 - φκ m2 * hE
  · -- `(2, 1)`
    refine hnr' x1 (a * (m0 * m2⁻¹)) e (mul_ne_zero ha0 hn0) r1 ?_
    rw [map_mul]
    linear_combination hE - φκ a * x1 * h12
  · -- `(2, 2)`
    exact heq 2 (by decide) hprod

/-! ## The count in `κ₇` -/

set_option maxHeartbeats 4000000 in
/-- **The count at a fibre** (residues in `κ₇`): the centre points `Cs` at `(X₀, Y₀)`, at most
four of them (an even number if `par`), the other points distinct on the leaves `L` with
`leavesOKb`, and the four norms `±1`: at most four points. -/
theorem bz_count {ι : Type*} [Fintype ι] [DecidableEq ι] {par : Bool} {X0 Y0 : ZMod 7}
    {L : List (FP × BP)} (hL : leavesOKb par X0 Y0 L = true) (Xb Yb : ι → κ7) (Cs : Finset ι)
    (hcen : ∀ i ∈ Cs, Xb i = φκ X0 ∧ Yb i = φκ Y0)
    (hdu : ∀ i ∉ Cs, ∃ p ∈ L, OnLeaf φκ (Xb i) (Yb i) p)
    (hinj : ∀ i j, i ∉ Cs → j ∉ Cs → Xb i = Xb j → Yb i = Yb j → i = j)
    (hcap : Cs.card ≤ 4) (hpar : par = true → Even Cs.card)
    (nX : ∏ i, Xb i = 1 ∨ ∏ i, Xb i = -1) (nX1 : ∏ i, (1 + Xb i) = 1 ∨ ∏ i, (1 + Xb i) = -1)
    (nY : ∏ i, Yb i = 1 ∨ ∏ i, Yb i = -1) (nY1 : ∏ i, (1 + Yb i) = 1 ∨ ∏ i, (1 + Yb i) = -1) :
    Fintype.card ι ≤ 4 := by
  classical
  have hcard : Cs.card + Csᶜ.card = Fintype.card ι := Finset.card_add_card_compl Cs
  -- the centre letters
  have cX : ∀ i ∈ Cs, Xb i = φκ X0 := fun i hi => (hcen i hi).1
  have cX1 : ∀ i ∈ Cs, 1 + Xb i = φκ (1 + X0) := fun i hi => by
    rw [(hcen i hi).1, map_add, map_one]
  have cY : ∀ i ∈ Cs, Yb i = φκ Y0 := fun i hi => (hcen i hi).2
  have cY1 : ∀ i ∈ Cs, 1 + Yb i = φκ (1 + Y0) := fun i hi => by
    rw [(hcen i hi).2, map_add, map_one]
  -- the leaves
  unfold leavesOKb at hL
  rw [Bool.and_eq_true] at hL
  obtain ⟨hall, hm⟩ := hL
  have hall' : ∀ p ∈ L, leafOK p = true := fun p hp => List.all_eq_true.mp hall p hp
  have hlive : ∀ i ∉ Cs, ∃ p ∈ L.filter ptLeaf, OnLeaf φκ (Xb i) (Yb i) p := by
    intro i hi
    obtain ⟨p, hp, hon⟩ := hdu i hi
    refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hon⟩
    have h2 : 2 ≤ (btr p.2).length := by
      by_contra hlt
      exact U1S.not_onLeaf_const φκ (hall' p hp) (by omega) hon
    simp only [ptLeaf, decide_eq_true_eq]
    exact h2
  have hfilt : ∀ p ∈ L.filter ptLeaf, leafOK p = true := fun p hp =>
    hall' p (List.mem_filter.mp hp).1
  generalize hF : L.filter ptLeaf = F at hm hlive hfilt
  rcases F with _ | ⟨p, _ | ⟨q, _ | ⟨q', F'⟩⟩⟩
  · -- no leaf with points: only centre points
    have hc0 : Csᶜ = ∅ := by
      refine Finset.subset_empty.mp fun i hi => ?_
      obtain ⟨p, hp, -⟩ := hlive i (Finset.mem_compl.mp hi)
      simp at hp
    have h0 : Csᶜ.card = 0 := by rw [hc0, Finset.card_empty]
    omega
  · -- one leaf with points
    simp only at hm
    have hok : leafOK p = true := hfilt p (List.mem_cons.mpr (Or.inl rfl))
    have hon : ∀ i ∉ Cs, OnLeaf φκ (Xb i) (Yb i) p := by
      intro i hi
      obtain ⟨l, hl, hl'⟩ := hlive i hi
      rw [List.mem_singleton] at hl
      rw [hl] at hl'
      exact hl'
    rw [Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · -- `m` and `G` linear: the rational point
      rw [Bool.and_eq_true] at hm
      obtain ⟨hrat, hm⟩ := hm
      simp only [isRat, Bool.and_eq_true, decide_eq_true_eq] at hrat
      obtain ⟨h2, hlin⟩ := hrat
      unfold Rep14.ratLeaf at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨hm1, hg1⟩, hr⟩ := hm
      have hpt : ∀ i ∉ Cs, Xb i = φκ (Rep14.ratC p) ∧ Yb i = φκ (Rep14.ratE p) := fun i hi =>
        Rep14.rat_point hlin h2 hm1 hg1 (hon i hi)
      have hnd : Csᶜ.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj => ?_
        have hi' := Finset.mem_compl.mp hi
        have hj' := Finset.mem_compl.mp hj
        exact hinj i j hi' hj' ((hpt i hi').1.trans (hpt j hj').1.symm)
          ((hpt i hi').2.trans (hpt j hj').2.symm)
      have d1 : ∀ i ∉ Cs, Xb i = φκ (Rep14.ratC p) := fun i hi => (hpt i hi).1
      have d2 : ∀ i ∉ Cs, 1 + Xb i = φκ (1 + Rep14.ratC p) := fun i hi => by
        rw [(hpt i hi).1, map_add, map_one]
      have d3 : ∀ i ∉ Cs, Yb i = φκ (Rep14.ratE p) := fun i hi => (hpt i hi).2
      have d4 : ∀ i ∉ Cs, 1 + Yb i = φκ (1 + Rep14.ratE p) := fun i hi => by
        rw [(hpt i hi).2, map_add, map_one]
      have p1 := Rep14.pm1_split Xb Cs _ _ cX (Rep14.prod_const_res Xb Cs _ d1) nX
      have p2 := Rep14.pm1_split (fun i => 1 + Xb i) Cs _ _ cX1
        (Rep14.prod_const_res (fun i => 1 + Xb i) Cs _ d2) nX1
      have p3 := Rep14.pm1_split Yb Cs _ _ cY (Rep14.prod_const_res Yb Cs _ d3) nY
      have p4 := Rep14.pm1_split (fun i => 1 + Yb i) Cs _ _ cY1
        (Rep14.prod_const_res (fun i => 1 + Yb i) Cs _ d4) nY1
      unfold Rep14.ratChk at hr
      have hnc : Cs.card ∈ List.range (4 + 1) := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp hr Cs.card hnc
      have h' := List.all_eq_true.mp h Csᶜ.card (List.mem_range.mpr (by omega))
      simp only [p1, p2, p3, p4, Bool.and_self, Bool.not_true, Bool.or_false,
        decide_eq_true_eq] at h'
      omega
    · -- `m` and `G` quadratic
      rw [Bool.and_eq_true] at hm
      obtain ⟨hpar', hq⟩ := hm
      have hev : Even Cs.card := hpar hpar'
      unfold quadChk at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨⟨⟨⟨⟨⟨h3, hG3⟩, hm2⟩, hm1⟩, hm0⟩, hroot⟩, hnorm⟩ := hq
      by_cases hU : Csᶜ.card = 0
      · omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hU)
      have hi0' : i0 ∉ Cs := Finset.mem_compl.mp hi0
      obtain ⟨m0, m1, m2, hmE⟩ := Rep14.list3 _ h3
      have g0 : (ftr p.1).getD 0 0 = m0 := by rw [hmE]; rfl
      have g1 : (ftr p.1).getD 1 0 = m1 := by rw [hmE]; rfl
      have g2 : (ftr p.1).getD 2 0 = m2 := by rw [hmE]; rfl
      rw [g2] at hm2
      rw [g1] at hm1
      rw [g0] at hm0
      rw [g0, g2] at hnorm
      -- the equation of the first coordinates
      have hrt : ∀ i ∉ Cs, ev1 φκ (Xb i) (ftr p.1) = 0 := fun i hi => by
        rw [ev1_ftr]
        exact (hon i hi).1
      have hrts : ∀ i ∉ Cs, φκ m0 + Xb i * (φκ m1 + Xb i * φκ m2) = 0 := fun i hi => by
        have h := hrt i hi
        rw [hmE, ev1_cons, ev1_cons, ev1_cons, ev1_nil, mul_zero, add_zero] at h
        exact h
      have hnr : ∀ (ξ : κ7) (c : ZMod 7), φκ m0 + ξ * (φκ m1 + ξ * φκ m2) = 0 → ξ = φκ c →
          False := by
        intro ξ c hr hc
        refine no_root_F7 hroot ?_ c hc
        rw [hmE, ev1_cons, ev1_cons, ev1_cons, ev1_nil, mul_zero, add_zero]
        exact hr
      obtain ⟨x1, hx1⟩ : ∃ x1 : κ7, x1 = Xb i0 := ⟨_, rfl⟩
      have r1 : φκ m0 + x1 * (φκ m1 + x1 * φκ m2) = 0 := by
        rw [hx1]
        exact hrts i0 hi0'
      obtain ⟨x2, r2, h12, hsplit⟩ := quad_roots hm2 r1
      -- the places over the two roots
      obtain ⟨U1, hU1⟩ : ∃ U1 : Finset ι, U1 = Csᶜ.filter (fun i => Xb i = x1) := ⟨_, rfl⟩
      obtain ⟨U2, hU2⟩ : ∃ U2 : Finset ι, U2 = Csᶜ.filter (fun i => ¬ Xb i = x1) := ⟨_, rfl⟩
      have m1' : ∀ i ∈ U1, i ∉ Cs ∧ Xb i = x1 := fun i hi => by
        rw [hU1] at hi
        obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hi
        exact ⟨Finset.mem_compl.mp k1, k2⟩
      have m2' : ∀ i ∈ U2, i ∉ Cs ∧ Xb i = x2 := fun i hi => by
        rw [hU2] at hi
        obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hi
        have k1' := Finset.mem_compl.mp k1
        exact ⟨k1', (hsplit (Xb i) (hrts i k1')).resolve_left k2⟩
      have hcnt : ∀ (ξ : κ7) (V : Finset ι), (∀ i ∈ V, i ∉ Cs ∧ Xb i = ξ) → V.card ≤ 2 := by
        intro ξ V hV
        rcases V.eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
        · rw [h0, Finset.card_empty]
          norm_num
        have hξ0 : ev1 φκ ξ p.1 = 0 := by
          rw [← (hV j0 hj0).2]
          exact (hon j0 (hV j0 hj0).1).1
        have hinjV : Set.InjOn Yb (V : Set ι) := by
          intro i hi j hj e
          have hi' := hV i (Finset.mem_coe.mp hi)
          have hj' := hV j (Finset.mem_coe.mp hj)
          exact hinj i j hi'.1 hj'.1 (hi'.2.trans hj'.2.symm) e
        have hT : ∀ y ∈ V.image Yb, ev2 φκ ξ y p.2 = 0 := by
          intro y hy
          obtain ⟨i, hi, hiy⟩ := Finset.mem_image.mp hy
          have k := (hon i (hV i hi).1).2
          rw [(hV i hi).2, hiy] at k
          exact k
        have h := leaf_fib_card φκ hok hξ0 (V.image Yb) hT
        rw [Finset.card_image_of_injOn hinjV, hG3] at h
        omega
      have hk1 : U1.card ≤ 2 := hcnt x1 U1 m1'
      have hk2 : U2.card ≤ 2 := hcnt x2 U2 m2'
      have hsum : U1.card + U2.card = Csᶜ.card := by
        rw [hU1, hU2]
        exact Finset.filter_card_add_filter_neg_card_eq_card _
      by_cases hc0 : Cs.card = 0
      · omega
      exfalso
      have hi0U : i0 ∈ U1 := by
        rw [hU1]
        exact Finset.mem_filter.mpr ⟨hi0, hx1.symm⟩
      have hpos : 0 < U1.card := Finset.card_pos.mpr ⟨i0, hi0U⟩
      have hi1 : 1 ≤ U1.card := by omega
      -- the product of `X`
      have e1 : ∀ i ∈ U1, Xb i = x1 := fun i hi => (m1' i hi).2
      have e2 : ∀ i ∈ U2, Xb i = x2 := fun i hi => (m2' i hi).2
      have f1 : ∏ i ∈ U1, Xb i = x1 ^ U1.card := by
        rw [Finset.prod_congr rfl e1, Finset.prod_const]
      have f2 : ∏ i ∈ U2, Xb i = x2 ^ U2.card := by
        rw [Finset.prod_congr rfl e2, Finset.prod_const]
      have n2' : ∀ i ∈ U2, ¬ Xb i = x1 := fun i hi => by
        rw [hU2] at hi
        exact (Finset.mem_filter.mp hi).2
      have hcov : ∀ i, i ∈ Csᶜ ↔ i ∈ U1 ∨ i ∈ U2 := by
        intro i
        rw [hU1, hU2, Finset.mem_filter, Finset.mem_filter]
        constructor
        · intro h
          by_cases hx : Xb i = x1
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr ⟨h, hx⟩
        · rintro (h | h)
          · exact h.1
          · exact h.1
      have f12 : (∏ i ∈ U1, Xb i) * ∏ i ∈ U2, Xb i = ∏ i ∈ Csᶜ, Xb i :=
        prod_two_sets Xb Csᶜ U1 U2 hcov fun i h1 h2 => n2' i h2 (m1' i h1).2
      have hP : ∏ i, Xb i = φκ (X0 ^ Cs.card) * (x1 ^ U1.card * x2 ^ U2.card) := by
        rw [Rep14.prod_split Xb Cs (φκ X0) cX, ← f12, f1, f2, map_pow]
      rw [hP] at nX
      -- the census test
      obtain ⟨rr, hrr⟩ := hev
      have hc24 : Cs.card = 2 ∨ Cs.card = 4 := by omega
      have hmem : Cs.card ∈ [2, 4] := by
        rcases hc24 with h | h
        · rw [h]
          decide
        · rw [h]
          decide
      have hn : ∀ k ∈ [1, 2], Rep14.pm1 (X0 ^ Cs.card * (m0 * m2⁻¹) ^ k) = false := by
        intro k hk
        have h := List.all_eq_true.mp (List.all_eq_true.mp hnorm Cs.card hmem) k hk
        simpa only [Bool.not_eq_true'] using h
      exact quad_prod_false hm2 hm1 hm0 hnr r1 r2 h12 hi1 hk1 hk2 nX hn
  · -- two leaves with points: two rational points
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨⟨⟨⟨hpar', hrp⟩, hrq⟩, hzp⟩, hzq⟩, hchk⟩ := hm
    have hev : Even Cs.card := hpar hpar'
    simp only [isRat, Bool.and_eq_true, decide_eq_true_eq] at hrp hrq
    simp only [ratNZ, Bool.and_eq_true, decide_eq_true_eq] at hzp hzq
    have hpq : ∀ i ∉ Cs, (Xb i = φκ (Rep14.ratC p) ∧ Yb i = φκ (Rep14.ratE p)) ∨
        (Xb i = φκ (Rep14.ratC q) ∧ Yb i = φκ (Rep14.ratE q)) := by
      intro i hi
      obtain ⟨l, hl, hon⟩ := hlive i hi
      rcases List.mem_cons.mp hl with h | h
      · rw [h] at hon
        exact Or.inl (Rep14.rat_point hrp.2 hrp.1 hzp.1 hzp.2 hon)
      · have h' : l = q := List.mem_singleton.mp h
        rw [h'] at hon
        exact Or.inr (Rep14.rat_point hrq.2 hrq.1 hzq.1 hzq.2 hon)
    obtain ⟨U1, hU1⟩ : ∃ U1 : Finset ι, U1 = Csᶜ.filter
        (fun i => Xb i = φκ (Rep14.ratC p) ∧ Yb i = φκ (Rep14.ratE p)) := ⟨_, rfl⟩
    obtain ⟨U2, hU2⟩ : ∃ U2 : Finset ι, U2 = Csᶜ.filter
        (fun i => ¬ (Xb i = φκ (Rep14.ratC p) ∧ Yb i = φκ (Rep14.ratE p))) := ⟨_, rfl⟩
    have m1' : ∀ i ∈ U1, i ∉ Cs ∧ Xb i = φκ (Rep14.ratC p) ∧ Yb i = φκ (Rep14.ratE p) :=
      fun i hi => by
        rw [hU1] at hi
        obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hi
        exact ⟨Finset.mem_compl.mp k1, k2⟩
    have m2' : ∀ i ∈ U2, i ∉ Cs ∧ Xb i = φκ (Rep14.ratC q) ∧ Yb i = φκ (Rep14.ratE q) :=
      fun i hi => by
        rw [hU2] at hi
        obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hi
        have k1' := Finset.mem_compl.mp k1
        exact ⟨k1', (hpq i k1').resolve_left k2⟩
    have hk1 : U1.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      exact hinj i j (m1' i hi).1 (m1' j hj).1 ((m1' i hi).2.1.trans (m1' j hj).2.1.symm)
        ((m1' i hi).2.2.trans (m1' j hj).2.2.symm)
    have hk2 : U2.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      exact hinj i j (m2' i hi).1 (m2' j hj).1 ((m2' i hi).2.1.trans (m2' j hj).2.1.symm)
        ((m2' i hi).2.2.trans (m2' j hj).2.2.symm)
    have hsum : U1.card + U2.card = Csᶜ.card := by
      rw [hU1, hU2]
      exact Finset.filter_card_add_filter_neg_card_eq_card _
    have n2' : ∀ i ∈ U2, ¬ (Xb i = φκ (Rep14.ratC p) ∧ Yb i = φκ (Rep14.ratE p)) :=
      fun i hi => by
        rw [hU2] at hi
        exact (Finset.mem_filter.mp hi).2
    have hcov : ∀ i, i ∈ Csᶜ ↔ i ∈ U1 ∨ i ∈ U2 := by
      intro i
      rw [hU1, hU2, Finset.mem_filter, Finset.mem_filter]
      constructor
      · intro h
        by_cases hx : Xb i = φκ (Rep14.ratC p) ∧ Yb i = φκ (Rep14.ratE p)
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, hx⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have f12 : ∀ f : ι → κ7, (∏ i ∈ U1, f i) * ∏ i ∈ U2, f i = ∏ i ∈ Csᶜ, f i := fun f =>
      prod_two_sets f Csᶜ U1 U2 hcov fun i h1 h2 => n2' i h2 (m1' i h1).2
    have hpr : ∀ (f : ι → κ7) (w1 w2 : ZMod 7), (∀ i ∈ U1, f i = φκ w1) →
        (∀ i ∈ U2, f i = φκ w2) → ∏ i ∈ Csᶜ, f i = φκ (w1 ^ U1.card * w2 ^ U2.card) := by
      intro f w1 w2 k1 k2
      rw [map_mul, map_pow, map_pow, ← f12 f, Finset.prod_congr rfl k1, Finset.prod_congr rfl k2,
        Finset.prod_const, Finset.prod_const]
    have q1 := hpr Xb (Rep14.ratC p) (Rep14.ratC q) (fun i hi => (m1' i hi).2.1)
      (fun i hi => (m2' i hi).2.1)
    have a1 : ∀ i ∈ U1, 1 + Xb i = φκ (1 + Rep14.ratC p) := fun i hi => by
      rw [(m1' i hi).2.1, map_add, map_one]
    have a2 : ∀ i ∈ U2, 1 + Xb i = φκ (1 + Rep14.ratC q) := fun i hi => by
      rw [(m2' i hi).2.1, map_add, map_one]
    have a3 : ∀ i ∈ U1, 1 + Yb i = φκ (1 + Rep14.ratE p) := fun i hi => by
      rw [(m1' i hi).2.2, map_add, map_one]
    have a4 : ∀ i ∈ U2, 1 + Yb i = φκ (1 + Rep14.ratE q) := fun i hi => by
      rw [(m2' i hi).2.2, map_add, map_one]
    have q2 := hpr (fun i => 1 + Xb i) (1 + Rep14.ratC p) (1 + Rep14.ratC q) a1 a2
    have q3 := hpr Yb (Rep14.ratE p) (Rep14.ratE q) (fun i hi => (m1' i hi).2.2)
      (fun i hi => (m2' i hi).2.2)
    have q4 := hpr (fun i => 1 + Yb i) (1 + Rep14.ratE p) (1 + Rep14.ratE q) a3 a4
    have p1 := Rep14.pm1_split Xb Cs _ _ cX q1 nX
    have p2 := Rep14.pm1_split (fun i => 1 + Xb i) Cs _ _ cX1 q2 nX1
    have p3 := Rep14.pm1_split Yb Cs _ _ cY q3 nY
    have p4 := Rep14.pm1_split (fun i => 1 + Yb i) Cs _ _ cY1 q4 nY1
    obtain ⟨rr, hrr⟩ := hev
    have hc024 : Cs.card = 0 ∨ Cs.card = 2 ∨ Cs.card = 4 := by omega
    have hmem : Cs.card ∈ [0, 2, 4] := by
      rcases hc024 with h | h | h
      · rw [h]
        decide
      · rw [h]
        decide
      · rw [h]
        decide
    unfold rat2Chk at hchk
    have h := List.all_eq_true.mp hchk Cs.card hmem
    have h' := List.all_eq_true.mp h U1.card (List.mem_range.mpr (by omega))
    have h'' := List.all_eq_true.mp h' U2.card (List.mem_range.mpr (by omega))
    simp only [p1, p2, p3, p4, Bool.and_self, Bool.not_true, Bool.or_false,
      decide_eq_true_eq] at h''
    omega
  · -- three leaves with points: excluded by the census
    simp at hm

/-! ## The bound at a fibre of a representative with a centre -/

/-- A census fibre of `matOKb`. -/
theorem bz_fib {par : Bool} {a0 b0 d0 : ZMod 7} (h : matOKb par a0 b0 d0 = true) {B0 C0 r0 : ℕ}
    (hB : B0 < 7) (hC : C0 < 7) (hr : r0 < 7) :
    leavesOKb par (-a0) (-d0)
        (NInt.leavesZ a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7) (r0 : ZMod 7)) = true ∨
      leavesOKb par (-a0) (-d0) (refine4 (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7))
        (NInt.leavesZ a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7) (r0 : ZMod 7))) = true := by
  simp only [matOKb, List.all_eq_true, List.mem_range] at h
  have h' := h B0 hB C0 hC r0 hr
  rw [fibOKb, Bool.or_eq_true] at h'
  exact h'

set_option maxHeartbeats 1600000 in
/-- **At most four places at a fibre of a representative with a centre** (Lemma 12.1,
Proposition 12.3). `hpar`: the parity of the centre contribution, needed when `par = true`. -/
theorem bz_card {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {aQ bQ dQ BQ CQ rQ : ℚ} (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ) {par : Bool} {a0 b0 d0 B0 C0 r0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (hr0 : r0 < 7)
    (ca : ‖(aQ : C7) - a0‖ < 1) (cb : ‖(bQ : C7) - b0‖ < 1) (cd : ‖(dQ : C7) - d0‖ < 1)
    (cB : ‖(BQ : C7) - B0‖ < 1) (cC : ‖(CQ : C7) - C0‖ < 1) (cr : ‖(rQ : C7) - r0‖ < 1)
    (hb0 : b0 = 0)
    (hrep : matOKb par (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (x y X Y : ι → C7)
    (hpt : ∀ i, PtFacts (aQ : C7) (bQ : C7) (dQ : C7) (BQ : C7) (CQ : C7) (rQ : C7) m α β δ (x i)
      (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hpar : par = true → ∀ Cs : Finset ι,
      (∀ i, i ∈ Cs ↔ ‖hessDet (aQ : C7) bQ dQ (X i) (Y i)‖ ≠ 1) → Even Cs.card)
    (nX : ∏ i, X i = 1 ∨ ∏ i, X i = -1) (nX1 : ∏ i, (1 + X i) = 1 ∨ ∏ i, (1 + X i) = -1)
    (nY : ∏ i, Y i = 1 ∨ ∏ i, Y i = -1) (nY1 : ∏ i, (1 + Y i) = 1 ∨ ∏ i, (1 + Y i) = -1) :
    Fintype.card ι ≤ 4 := by
  classical
  have ia : ‖(aQ : C7)‖ ≤ 1 := (RK.digit ca).norm_le
  have id : ‖(dQ : C7)‖ ≤ 1 := (RK.digit cd).norm_le
  have iB : ‖(BQ : C7)‖ ≤ 1 := (RK.digit cB).norm_le
  have iC : ‖(CQ : C7)‖ ≤ 1 := (RK.digit cC).norm_le
  have sb : ‖(bQ : C7)‖ < 1 := by
    have h := cb
    rw [hb0, Nat.cast_zero, sub_zero] at h
    exact h
  obtain ⟨Cs, hCsd⟩ : ∃ Cs : Finset ι,
      Cs = Finset.univ.filter fun i => ‖hessDet (aQ : C7) bQ dQ (X i) (Y i)‖ ≠ 1 := ⟨_, rfl⟩
  have hCsm : ∀ i, i ∈ Cs ↔ ‖hessDet (aQ : C7) bQ dQ (X i) (Y i)‖ ≠ 1 := by
    intro i
    rw [hCsd, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hDu : ∀ i ∉ Cs, ‖hessDet (aQ : C7) bQ dQ (X i) (Y i)‖ = 1 := fun i hi => by
    by_contra h
    exact hi ((hCsm i).mpr h)
  -- the centre points
  have hsm : ∀ i ∈ Cs, ‖(aQ : C7) + X i‖ < 1 ∧ ‖(dQ : C7) + Y i‖ < 1 := fun i hi =>
    small_det_centre ia sb id iB iC (hpt i) ((hCsm i).mp hi)
  have hcapc : Cs.card ≤ 4 := cen_card4 hm ha hb hd ca sb cd x y X Y hpt hinj Cs hsm
  have hcen : ∀ i ∈ Cs, res (X i) = φκ (-(a0 : ZMod 7)) ∧ res (Y i) = φκ (-(d0 : ZMod 7)) :=
    fun i hi =>
      ⟨Sec16.T163.rk_unique (RK_res (hpt i).uX.le) (cen_resB ca (hsm i hi).1),
        Sec16.T163.rk_unique (RK_res (hpt i).uY.le) (cen_resB cd (hsm i hi).2)⟩
  -- the determinant-unit points
  have hpf : ∀ i ∉ Cs,
      (∃ p ∈ NInt.leavesZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7)
        (r0 : ZMod 7), OnLeaf φκ (res (X i)) (res (Y i)) p) ∧
      (∃ p ∈ refine4 (vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7))
        (NInt.leavesZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7)
          (r0 : ZMod 7)), OnLeaf φκ (res (X i)) (res (Y i)) p) := by
    intro i hi
    have P := hpt i
    have hpf := point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i hi) (Psi_one P.h1)
      (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
      (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)
    try dsimp only at hpf
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, h4⟩ := hpf
    have hs : ∃ p ∈ NInt.leavesZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7)
        (C0 : ZMod 7) (r0 : ZMod 7), OnLeaf φκ (res (X i)) (res (Y i)) p :=
      solve_sound φκ (ev2_stripD φκ hD 6 _ h1) (ev2_stripD φκ hD 6 _ h2)
        (ev2_stripD φκ hD 6 _ h3) hx hx1 hy hy1 hD
    exact ⟨hs, refine4_sound φκ h4 hs⟩
  have hinj' : ∀ i j, i ∉ Cs → j ∉ Cs → res (X i) = res (X j) → res (Y i) = res (Y j) →
      i = j := by
    intro i j hi hj e1 e2
    have P := hpt i
    have Q := hpt j
    have nXX : ‖X j - X i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uX.le Q.uX.le e1
    have nYY : ‖Y j - Y i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uY.le Q.uY.le e2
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
      P.E2 Q.E1 Q.E2 (hDu i hi) ndx ndy
    exact (hinj j i ex ey).symm
  -- the norms in `κ₇`
  have sgn : ∀ {z : κ7} {c : C7}, RK z c → (c = 1 ∨ c = -1) → (z = 1 ∨ z = -1) := by
    intro z c h hc
    rcases hc with rfl | rfl
    · exact Or.inl (Sec16.T163.rk_unique h RK.one)
    · exact Or.inr (Sec16.T163.rk_unique h RK.one.neg)
  have rprod : ∀ (f : ι → κ7) (F : ι → C7), (∀ i, RK (f i) (F i)) →
      RK (∏ i, f i) (∏ i, F i) := by
    intro f F h
    have hh := Finset.prod_induction (s := (Finset.univ : Finset ι)) (fun i => (f i, F i))
      (fun p : κ7 × C7 => RK p.1 p.2) (fun p q hp hq => RK.mul hp hq) RK.one (fun i _ => h i)
    simpa only [Prod.fst_prod, Prod.snd_prod] using hh
  have nXb := sgn (rprod (fun i => res (X i)) X fun i => RK_res (hpt i).uX.le) nX
  have nX1b := sgn (rprod (fun i => 1 + res (X i)) (fun i => 1 + X i)
    fun i => RK.one.add (RK_res (hpt i).uX.le)) nX1
  have nYb := sgn (rprod (fun i => res (Y i)) Y fun i => RK_res (hpt i).uY.le) nY
  have nY1b := sgn (rprod (fun i => 1 + res (Y i)) (fun i => 1 + Y i)
    fun i => RK.one.add (RK_res (hpt i).uY.le)) nY1
  -- the count, with the leaves of the stripped elimination or of `refine4`
  have key : ∀ L : List (FP × BP),
      leavesOKb par (-(a0 : ZMod 7)) (-(d0 : ZMod 7)) L = true →
      (∀ i ∉ Cs, ∃ p ∈ L, OnLeaf φκ (res (X i)) (res (Y i)) p) → Fintype.card ι ≤ 4 :=
    fun L hL hdu => bz_count hL (fun i => res (X i)) (fun i => res (Y i)) Cs hcen hdu hinj'
      hcapc (fun hp => hpar hp Cs hCsm) nXb nX1b nYb nY1b
  rcases bz_fib hrep hB0 hC0 hr0 with h | h
  · exact key _ h fun i hi => (hpf i hi).1
  · exact key _ h fun i hi => (hpf i hi).2

end NahmDR.BZ
