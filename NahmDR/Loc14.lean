import NahmDR.Ent14
import NahmDR.Root14
import NahmDR.Kap14
import NahmDR.DU14Defs
import NahmDR.Chart14b

/-!
# Where the determinant-nonunit places lie (Lemma 14.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 14.4.
At a point with `X, 1 + X, Y, 1 + Y` units, `‖D‖ < 1` and `Ψ₂ = 0`:

* `R_small`: `‖R‖ < 1` (`36/5 R² = -D(R A_G + D J₂)`);
* `q_small`: `‖q(h)‖ < 1`, `h = a + X` (the chart at `H = h`: `h³R = (5/24) q(h)² + D(…)`);
* `locate`: `h` is congruent to a root `θO` of the monic lift of one of the admissible factors of
  `q̄` (the census `locOK`: `q̄` divides `∏ m̄_E · coord`, `coord = h(h - a)(h - a + 1)(b² - dh)
  (b² + (1 - d)h)` a unit at the point).
-/

namespace NahmDR.Loc14

open FPoly BPoly

/-! ## The census (computable) -/

/-- `q(h)` modulo `7`. -/
def qbarF (a b d : ZMod 7) : FP :=
  [-(b ^ 3 * (a * (a - 1))), b ^ 3 * (2 * a - 1 + b), -(b ^ 2 * (b + 2 * d - 1)), d * (d - 1)]

/-- `h(h - a)(h - a + 1)(b² - dh)(b² + (1 - d)h)` modulo `7`. -/
def coordF (a b d : ZMod 7) : FP :=
  fmul [0, 1] (fmul [-a, 1] (fmul [1 - a, 1] (fmul [b * b, -d] [b * b, 1 - d])))

/-- `Xᶠ + Σ mᵢ Xⁱ` modulo `7`. -/
def mbarF (m : List ℕ) : FP := m.map (fun c => (c : ZMod 7)) ++ [1]

def prodF : List FP → FP
  | [] => [1]
  | p :: l => fmul p (prodF l)

/-- **The location census at a matrix residue.** -/
def locOK (M : Cen14J.CMat) : Bool :=
  fzero (fmd (fmul (prodF (M.ents.map fun E => mbarF E.m)) (coordF M.a M.b M.d))
    (qbarF M.a M.b M.d))

/-- Every regular residue is a matrix of the census. -/
def regsCovered : Bool :=
  DU14.regs.all fun n => Cen14J.mats.any fun M => decide (49 * M.a + 7 * M.b + M.d = n)

end NahmDR.Loc14

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Kap14

namespace NahmDR.Loc14

open FPoly BPoly NahmDR.Ent14

theorem locOK_all : Cen14J.mats.all locOK = true := by native_decide

theorem regsCovered_ok : regsCovered = true := by native_decide

/-! ## Monic lifts split -/

/-- `Σ cᵢ Xⁱ` over `ℚ`. -/
def pvPol : List ℕ → ℚ[X]
  | [] => 0
  | c :: l => C (c : ℚ) + X * pvPol l

/-- The monic lift `Xᶠ + Σ mᵢ Xⁱ`. -/
def mPol (m : List ℕ) : ℚ[X] := X ^ m.length + pvPol m

theorem eval_pvPol (x : C7) : ∀ l : List ℕ, ((pvPol l).map (algebraMap ℚ C7)).eval x = pv l x
  | [] => by simp [pvPol, pv]
  | c :: l => by
    simp only [pvPol, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, eval_add, eval_mul,
      eval_X, eval_pvPol x l, pv, map_natCast, Polynomial.map_natCast, Polynomial.eval_natCast]

theorem eval_mPol (m : List ℕ) (x : C7) :
    ((mPol m).map (algebraMap ℚ C7)).eval x = mev m x := by
  rw [mPol, Polynomial.map_add, eval_add, eval_pvPol, Polynomial.map_pow, Polynomial.map_X,
    eval_pow, eval_X, mev]

theorem coeff_pvPol : ∀ (l : List ℕ) (j : ℕ), (pvPol l).coeff j = ((l.getD j 0 : ℕ) : ℚ)
  | [], j => by simp [pvPol]
  | c :: l, 0 => by simp [pvPol]
  | c :: l, j + 1 => by
    simp only [pvPol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, coeff_pvPol l j,
      List.getD_cons_succ]

theorem degree_pvPol_lt (l : List ℕ) : (pvPol l).degree < l.length := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_pvPol, List.getD_eq_default _ _ hj, Nat.cast_zero]

theorem mPol_monic (m : List ℕ) : (mPol m).Monic := by
  rw [mPol]
  exact (monic_X_pow _).add_of_left (by rw [degree_X_pow]; exact degree_pvPol_lt m)

open NahmDR.Branch7 (ιA) in
/-- **The monic lift splits** over `ℂ₇`. -/
theorem mev_factor (m : List ℕ) : ∃ s : Multiset C7, ∀ x : C7, mev m x = (s.map fun r => x - r).prod := by
  set PA := (mPol m).map (algebraMap ℚ (PadicAlgCl 7)) with hPA
  have hmon : PA.Monic := (mPol_monic m).map _
  have hsplit : PA.Splits (RingHom.id _) := IsAlgClosed.splits PA
  have hfac := Polynomial.eq_prod_roots_of_splits_id hsplit
  refine ⟨PA.roots.map ιA, fun x => ?_⟩
  have hcomp : (algebraMap ℚ C7) = ιA.comp (algebraMap ℚ (PadicAlgCl 7)) := RingHom.ext_rat _ _
  have e1 : (mPol m).map (algebraMap ℚ C7) = PA.map ιA := by
    rw [hPA, Polynomial.map_map, ← hcomp]
  have key : (PA.map ιA).eval x = ιA PA.leadingCoeff * ((PA.roots.map ιA).map fun r => x - r).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, eval_mul, eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    simp [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [← eval_mPol, e1, key, hmon.leadingCoeff, map_one, one_mul]

theorem norm_prod_one (s : Multiset C7) (f : C7 → C7) (hf : ∀ r ∈ s, ‖f r‖ = 1) :
    ‖(s.map f).prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
      hf a (Multiset.mem_cons_self a s), ih (fun r hr => hf r (Multiset.mem_cons_of_mem hr)), one_mul]

/-- **A point congruent to a root.** -/
theorem root_close {m : List ℕ} {h : C7} (hh : ‖h‖ ≤ 1) (hm : ‖mev m h‖ < 1) :
    ∃ θO : C7, mev m θO = 0 ∧ ‖h - θO‖ < 1 := by
  obtain ⟨s, hs⟩ := mev_factor m
  by_contra hc
  push_neg at hc
  -- every root is integral and far from `h`
  have hroot : ∀ r ∈ s, mev m r = 0 := by
    intro r hr
    rw [hs r]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, sub_self r⟩)
  have hfar : ∀ r ∈ s, ‖h - r‖ = 1 := by
    intro r hr
    have h1 : 1 ≤ ‖h - r‖ := hc r (hroot r hr)
    have h2 : ‖h - r‖ ≤ 1 := Root14.nle_sub1 hh (root_le_one (hroot r hr))
    exact le_antisymm h2 h1
  have hn : ‖mev m h‖ = 1 := by
    rw [hs h]
    exact norm_prod_one s _ hfar
  rw [hn] at hm
  exact lt_irrefl _ hm

/-! ## Residues of the census polynomials -/

/-- `coord(h) = h(h - a)(h - a + 1)(b² - dh)(b² + (1 - d)h)`. -/
def coordC {R : Type*} [CommRing R] (a b d h : R) : R :=
  h * ((h - a) * ((1 - a + h) * ((b * b - d * h) * (b * b + (1 - d) * h))))

theorem ev1_qbarF (a0 b0 d0 : ZMod 7) (x : κ7) :
    ev1 φκ x (qbarF a0 b0 d0) = Cubic22.qcub (φκ a0) (φκ b0) (φκ d0) x := by
  simp only [qbarF, ev1_cons, ev1_nil, map_neg, map_mul, map_pow, map_sub, map_add, map_one,
    map_ofNat]
  unfold Cubic22.qcub
  ring

theorem ev1_coordF (a0 b0 d0 : ZMod 7) (x : κ7) :
    ev1 φκ x (coordF a0 b0 d0) = coordC (φκ a0) (φκ b0) (φκ d0) x := by
  simp only [coordF, ev1_fmul, ev1_cons, ev1_nil, map_neg, map_mul, map_sub, map_one, map_zero]
  unfold coordC
  ring

theorem RK_qcub {za zb zd zh : κ7} {a b d h : C7} (ra : RK za a) (rb : RK zb b) (rd : RK zd d)
    (rh : RK zh h) : RK (Cubic22.qcub za zb zd zh) (Cubic22.qcub a b d h) := by
  obtain ⟨oa, rfl, rfl⟩ := ra
  obtain ⟨ob, rfl, rfl⟩ := rb
  obtain ⟨od, rfl, rfl⟩ := rd
  obtain ⟨oh, rfl, rfl⟩ := rh
  exact ⟨Cubic22.qcub oa ob od oh, Cubic22.map_qcub O7.subtype oa ob od oh,
    Cubic22.map_qcub πκ oa ob od oh⟩

theorem RK_coordC {za zb zd zh : κ7} {a b d h : C7} (ra : RK za a) (rb : RK zb b) (rd : RK zd d)
    (rh : RK zh h) : RK (coordC za zb zd zh) (coordC a b d h) := by
  unfold coordC
  exact rh.mul ((rh.sub ra).mul (((RK.one.sub ra).add rh).mul
    (((rb.mul rb).sub (rd.mul rh)).mul ((rb.mul rb).add ((RK.one.sub rd).mul rh)))))

theorem RK_mbarF {x : κ7} {h : C7} (rh : RK x h) :
    ∀ m : List ℕ, RK (ev1 φκ x (mbarF m)) (mev m h)
  | [] => by
    have e : mbarF [] = [1] := rfl
    rw [e, ev1_cons, ev1_nil, map_one, mul_zero, add_zero]
    have e2 : mev [] h = 1 := by simp [mev, pv]
    rw [e2]
    exact RK.one
  | c :: m => by
    have e : mbarF (c :: m) = (c : ZMod 7) :: mbarF m := rfl
    have e2 : mev (c :: m) h = (c : C7) + h * mev m h := by
      simp only [mev, pv, List.length_cons, pow_succ]
      ring
    rw [e, ev1_cons, e2]
    exact (RK.φnat c).add (rh.mul (RK_mbarF rh m))

theorem prodF_zero {x : κ7} : ∀ {L : List FP}, ev1 φκ x (prodF L) = 0 → ∃ p ∈ L, ev1 φκ x p = 0
  | [], h => by
    rw [prodF, ev1_cons, ev1_nil, map_one, mul_zero, add_zero] at h
    exact absurd h one_ne_zero
  | p :: L, h => by
    rw [prodF, ev1_fmul] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact ⟨p, List.mem_cons.mpr (Or.inl rfl), h0⟩
    · obtain ⟨q, hq, hq0⟩ := prodF_zero h0
      exact ⟨q, List.mem_cons_of_mem _ hq, hq0⟩

/-! ## The location -/

/-- `‖R‖ < 1` at a determinant-nonunit point with `Ψ₂ = 0`. -/
theorem R_small {a b d B C X Y : C7} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1)
    (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (hD : ‖hessDet a b d X Y‖ < 1) (h2 : Psi a b d B C X Y 2 = 0)
    (iR : ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.R1‖ ≤ 1)
    (iA : ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.AG‖ ≤ 1)
    (iJ : ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.J2‖ ≤ 1) :
    ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.R1‖ < 1 := by
  have p2 := Div14.psi2_div a b d B C X Y hD0
  rw [h2, Div14.psi_one a b d B C X Y hD0] at p2
  generalize QPoly.eval (Div14.pt a b d B C X Y) Div14.R1 = R at p2 iR ⊢
  generalize QPoly.eval (Div14.pt a b d B C X Y) Div14.AG = A at p2 iA
  generalize QPoly.eval (Div14.pt a b d B C X Y) Div14.J2 = J at p2 iJ
  generalize hessDet a b d X Y = E at p2 hD
  have e : (36 / 5 : C7) * R ^ 2 = -(E * (R * A + E * J)) := by linear_combination -p2
  have n36 : ‖(36 / 5 : C7)‖ = 1 := by
    rw [norm_div]
    have h36 : ‖((36 : ℕ) : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (by norm_num)
    have h5 : ‖((5 : ℕ) : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (by norm_num)
    rw [Nat.cast_ofNat] at h36 h5
    rw [h36, h5, div_one]
  have hle : ‖E * (R * A + E * J)‖ < 1 := by
    rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) hD
    refine nle_add ?_ ?_
    · rw [norm_mul]
      exact mul_le_one₀ iR (norm_nonneg _) iA
    · rw [norm_mul]
      exact mul_le_one₀ hD.le (norm_nonneg _) iJ
  have h3 := congrArg norm e
  rw [norm_mul, n36, one_mul, norm_neg, norm_pow] at h3
  by_contra hc
  push_neg at hc
  have h1 : ‖R‖ = 1 := le_antisymm iR hc
  rw [h1, one_pow] at h3
  rw [← h3] at hle
  exact lt_irrefl _ hle

/-- `‖q(h)‖ < 1` when `‖R‖ < 1`, `‖D‖ < 1` (the chart at `H = h`). -/
theorem q_small {a b d B C X Y : C7} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1)
    (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (ih : ‖a + X‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ < 1)
    (hR : ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.R1‖ < 1) :
    ‖Cubic22.qcub a b d (a + X)‖ < 1 := by
  obtain ⟨r0, r1, r2, n0, n1, n2, e⟩ := Chart14.chart_expand (L0 := 1) (L1 := 0) Chart14.chartR_ok
    ia ib id iB iC ih ih hD.le (X := X) (Y := Y) (H := a + X)
  simp only [Finset.sum_range_one, Finset.sum_range_zero, sub_self, pow_zero, pow_one, one_mul,
    zero_mul, add_zero, zero_add] at e
  rw [Chart14.eval_of_chk Chart14.rho00_chk, QPoly.eval_smul, QPoly.eval_mul,
    Chart14.eval_qP] at e
  have e5 : algebraMap ℚ C7 (5 / 24) = 5 / 24 := by rw [map_div₀, map_ofNat, map_ofNat]
  rw [e5] at e
  generalize Cubic22.qcub a b d (a + X) = q at e ⊢
  have key : (5 / 24 : C7) * (q * q) = (a + X) ^ 3 * QPoly.eval (Div14.pt a b d B C X Y) Div14.R1 -
      hessDet a b d X Y * (r1 + hessDet a b d X Y * r2) := by linear_combination -e
  have n524 : ‖(5 / 24 : C7)‖ = 1 := by
    rw [norm_div]
    have h5 : ‖((5 : ℕ) : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (by norm_num)
    have h24 : ‖((24 : ℕ) : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (by norm_num)
    rw [Nat.cast_ofNat] at h5 h24
    rw [h5, h24, div_one]
  have hlt : ‖(a + X) ^ 3 * QPoly.eval (Div14.pt a b d B C X Y) Div14.R1 -
      hessDet a b d X Y * (r1 + hessDet a b d X Y * r2)‖ < 1 := by
    refine Val14.nlt_sub ?_ ?_
    · rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ih)) hR
    · rw [norm_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) hD
      refine nle_add n1 ?_
      rw [norm_mul]
      exact mul_le_one₀ hD.le (norm_nonneg _) n2
  rw [← key, norm_mul, n524, one_mul, norm_mul] at hlt
  by_contra hc
  push_neg at hc
  have : 1 ≤ ‖q‖ * ‖q‖ := one_le_mul_of_one_le_of_one_le hc hc
  linarith

/-- **The location of a determinant-nonunit point** (Lemma 14.4(b)). -/
theorem locate {a b d X Y : C7} {a0 b0 d0 : ℕ} (ra : ‖a - a0‖ < 1) (rb : ‖b - b0‖ < 1)
    (rd : ‖d - d0‖ < 1) (nb : ‖b‖ = 1) (nX : ‖X‖ = 1) (n1X : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1)
    (n1Y : ‖1 + Y‖ = 1) (hD : ‖hessDet a b d X Y‖ < 1)
    (hq : ‖Cubic22.qcub a b d (a + X)‖ < 1) {M : Cen14J.CMat} (hM : locOK M = true)
    (hMa : M.a = a0) (hMb : M.b = b0) (hMd : M.d = d0) :
    ‖a + X‖ = 1 ∧ ∃ E ∈ M.ents, ∃ θO : C7, mev E.m θO = 0 ∧ ‖a + X - θO‖ < 1 := by
  subst hMa hMb hMd
  -- `h = a + X` is a unit
  have nD := hD
  have hdY : (a + X) * (d + Y) = b ^ 2 + hessDet a b d X Y := by unfold hessDet; ring
  have hlt0 : ‖hessDet a b d X Y‖ < ‖b ^ 2‖ := by rw [norm_pow, nb, one_pow]; exact hD
  have nb2 : ‖b ^ 2 + hessDet a b d X Y‖ = 1 := by
    rw [nadd_of_lt hlt0, norm_pow, nb, one_pow]
  have ia : ‖a‖ ≤ 1 := (RK.digit ra).norm_le
  have id : ‖d‖ ≤ 1 := (RK.digit rd).norm_le
  have ih : ‖a + X‖ ≤ 1 := nle_add ia nX.le
  have idY : ‖d + Y‖ ≤ 1 := nle_add id nY.le
  have nh : ‖a + X‖ = 1 := by
    have e := congrArg norm hdY
    rw [norm_mul, nb2] at e
    by_contra hc
    have hlt : ‖a + X‖ < 1 := lt_of_le_of_ne ih hc
    have : ‖a + X‖ * ‖d + Y‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) idY) hlt
    rw [e] at this
    exact lt_irrefl _ this
  refine ⟨nh, ?_⟩
  -- residues
  have rh := RK_res ih
  have rA := RK.digit ra
  have rB := RK.digit rb
  have rDd := RK.digit rd
  have hq0 : ev1 φκ (res (a + X)) (qbarF (M.a : ZMod 7) (M.b : ZMod 7) (M.d : ZMod 7)) = 0 := by
    rw [ev1_qbarF]
    exact (RK_qcub rA rB rDd rh).eq_zero_iff.mpr hq
  -- the coordinates are units
  have hc1 : ‖coordC a b d (a + X)‖ = 1 := by
    have e1 : a + X - a = X := by ring
    have e2 : 1 - a + (a + X) = 1 + X := by ring
    have e3 : b * b - d * (a + X) = (a + X) * Y - hessDet a b d X Y := by unfold hessDet; ring
    have e4 : b * b + (1 - d) * (a + X) = (a + X) * (1 + Y) - hessDet a b d X Y := by
      unfold hessDet; ring
    have l3 : ‖-hessDet a b d X Y‖ < ‖(a + X) * Y‖ := by
      rw [norm_neg, norm_mul, nh, nY, one_mul]; exact hD
    have l4 : ‖-hessDet a b d X Y‖ < ‖(a + X) * (1 + Y)‖ := by
      rw [norm_neg, norm_mul, nh, n1Y, one_mul]; exact hD
    have u3 : ‖(a + X) * Y - hessDet a b d X Y‖ = 1 := by
      rw [sub_eq_add_neg, nadd_of_lt l3, norm_mul, nh, nY, one_mul]
    have u4 : ‖(a + X) * (1 + Y) - hessDet a b d X Y‖ = 1 := by
      rw [sub_eq_add_neg, nadd_of_lt l4, norm_mul, nh, n1Y, one_mul]
    unfold coordC
    rw [e1, e2, e3, e4, norm_mul, norm_mul, norm_mul, norm_mul, nh, nX, n1X, u3, u4]
    norm_num
  have hcne : ev1 φκ (res (a + X)) (coordF (M.a : ZMod 7) (M.b : ZMod 7) (M.d : ZMod 7)) ≠ 0 := by
    rw [ev1_coordF]
    exact (RK_coordC rA rB rDd rh).ne_zero hc1
  -- the census
  have hM' : fzero (fmd (fmul (prodF (M.ents.map fun E => mbarF E.m))
      (coordF (M.a : ZMod 7) (M.b : ZMod 7) (M.d : ZMod 7)))
      (qbarF (M.a : ZMod 7) (M.b : ZMod 7) (M.d : ZMod 7))) = true := hM
  have hprod := ev1_zero_of_fmd φκ (res (a + X)) hM' hq0
  rw [ev1_fmul] at hprod
  have hp0 := (mul_eq_zero.mp hprod).resolve_right hcne
  obtain ⟨p, hp, hp0⟩ := prodF_zero hp0
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hp
  have hm : ‖mev E.m (a + X)‖ < 1 := (RK_mbarF rh E.m).eq_zero_iff.mp hp0
  obtain ⟨θO, hθ, hclose⟩ := root_close ih hm
  exact ⟨E, hE, θO, hθ, hclose⟩

end NahmDR.Loc14
