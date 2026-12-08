import NahmDR.Res22
import NahmDR.Branch7

/-!
# Gauss norms over `ℂ₇`

Generic facts used for the first-order systems of Sections 15.3 and 20.2 of
"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868):

* `k7_infinite`: the residue field `k₇` is infinite (a root of `Xᑫ − X − 1`, `q = #k₇`, would
  reduce to an element with `ωᑫ = ω` and `ωᑫ − ω − 1 = 0`).
* `IntPoly f`: all coefficients of `f ∈ ℂ₇[X]` are integral; `redP` is the reduction, and
  `eval_redP`: reduction commutes with evaluation at integral points.
* `gauss` (the Gauss norm is the sup norm on the unit disc): if `‖f(s)‖ ≤ 1` for all integral `s`
  outside a finite set, then `f` is integral. `gauss_le`: the same with the bound `‖w‖`.
* `redP_eq`: an integral polynomial whose values reduce to the values of `P ∈ k₇[X]` (outside a
  finite set) has reduction `P`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

open Polynomial NahmDR.Strassmann NahmDR.Res22 NahmDR.FlatExtra

namespace NahmDR.GaussN

/-- The quotient ring structure of `k₇` (a shortcut for the instance search). -/
noncomputable instance instCommRingK7 : CommRing k7 := Ideal.Quotient.commRing mO

/-- In a finite domain every element satisfies `xᑫ = x`. -/
theorem pow_card_fin {R : Type*} [CommRing R] [IsDomain R] [Fintype R] (x : R) :
    x ^ Fintype.card R = x := by
  classical
  letI : Field R := Fintype.fieldOfDomain R
  exact FiniteField.pow_card x

/-! ## The residue field is infinite -/

theorem norm_le_one_of_root {w : C7} {q : ℕ} (hq : 2 ≤ q) (h : w ^ q - w - 1 = 0) :
    ‖w‖ ≤ 1 := by
  by_contra hw
  have hw1 : 1 < ‖w‖ := not_le.mp hw
  have e : w ^ q = w + 1 := by linear_combination h
  have h1 : ‖w + 1‖ ≤ ‖w‖ := nle_add le_rfl (by rw [norm_one]; exact hw1.le)
  have h2 : ‖w‖ < ‖w ^ q‖ := by
    rw [norm_pow]
    calc ‖w‖ = ‖w‖ ^ 1 := (pow_one _).symm
      _ < ‖w‖ ^ q := pow_lt_pow_right₀ hw1 (by omega)
  rw [e] at h2
  exact absurd h1 (not_le.mpr h2)

/-- **The residue field `k₇` is infinite.** -/
theorem k7_infinite : Infinite k7 := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  haveI : Fintype k7 := Fintype.ofFinite k7
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Fintype.card k7 := ⟨_, rfl⟩
  have hq2 : 2 ≤ q := by
    have h1 : 1 < Fintype.card k7 := Fintype.one_lt_card
    omega
  have hdeg : (X ^ q - (X + 1) : (PadicAlgCl 7)[X]).degree ≠ 0 := by
    have hlt : (X + 1 : (PadicAlgCl 7)[X]).degree < (X ^ q : (PadicAlgCl 7)[X]).degree := by
      rw [degree_X_pow, show (X + 1 : (PadicAlgCl 7)[X]) = X + C 1 by rw [map_one],
        degree_X_add_C]
      exact_mod_cast (show 1 < q by omega)
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    exact_mod_cast (show q ≠ 0 by omega)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  have hζ' : ζ ^ q - (ζ + 1) = 0 := by simpa using hζ
  have hw : (Branch7.ιA ζ) ^ q - Branch7.ιA ζ - 1 = 0 := by
    have e := congrArg Branch7.ιA hζ'
    rw [map_sub, map_add, map_pow, map_one, map_zero] at e
    linear_combination e
  have hw1 := norm_le_one_of_root hq2 hw
  obtain ⟨ω, hωd⟩ : ∃ ω : k7, ω = res (oc (Branch7.ιA ζ) hw1) := ⟨_, rfl⟩
  have hres : ω ^ q - ω - 1 = 0 := by
    have e : oc (Branch7.ιA ζ) hw1 ^ q - oc (Branch7.ιA ζ) hw1 - 1 = 0 :=
      oc_ext (by
        simp only [SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
          ZeroMemClass.coe_zero, coe_oc]
        exact hw)
    have e2 := congrArg res e
    rw [map_sub, map_sub, map_pow, map_one, map_zero, ← hωd] at e2
    exact e2
  have hpow : ω ^ q = ω := by
    rw [hq]
    exact pow_card_fin ω
  rw [hpow, sub_self, zero_sub, neg_eq_zero] at hres
  exact one_ne_zero hres

/-! ## Integral polynomials and their reductions -/

/-- All coefficients are integral. -/
def IntPoly (f : C7[X]) : Prop := ∀ n, ‖f.coeff n‖ ≤ 1

/-- The reduction of an integral polynomial. -/
def redP (f : C7[X]) (hf : IntPoly f) : k7[X] :=
  ∑ n ∈ Finset.range (f.natDegree + 1), monomial n (res (oc (f.coeff n) (hf n)))

theorem coeff_redP (f : C7[X]) (hf : IntPoly f) (n : ℕ) :
    (redP f hf).coeff n = res (oc (f.coeff n) (hf n)) := by
  unfold redP
  rw [finset_sum_coeff]
  by_cases hn : n < f.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg hb]
    · intro h
      exact absurd (Finset.mem_range.mpr hn) h
  · rw [Finset.sum_eq_zero]
    · have h0 : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have e : oc (f.coeff n) (hf n) = 0 := oc_ext (by rw [coe_oc, h0]; rfl)
      rw [e, map_zero]
    · intro b hb
      have hbn : b ≠ n := by
        intro e
        rw [e] at hb
        exact hn (Finset.mem_range.mp hb)
      rw [coeff_monomial, if_neg hbn]

theorem natDegree_redP_le (f : C7[X]) (hf : IntPoly f) :
    (redP f hf).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_redP]
  have h0 : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn)
  have e : oc (f.coeff n) (hf n) = 0 := oc_ext (by rw [coe_oc, h0]; rfl)
  rw [e, map_zero]

theorem norm_eval_le_one {f : C7[X]} (hf : IntPoly f) {x : C7} (hx : ‖x‖ ≤ 1) :
    ‖f.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Finset.induction_on (Finset.range (f.natDegree + 1)) ?_ ?_
  · rw [Finset.sum_empty, norm_zero]
    exact zero_le_one
  · intro a s has ih
    rw [Finset.sum_insert has]
    refine nle_add ?_ ih
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hf a) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hx)

/-- **Reduction commutes with evaluation.** -/
theorem eval_redP {f : C7[X]} (hf : IntPoly f) {x : C7} (hx : ‖x‖ ≤ 1) :
    (redP f hf).eval (res (oc x hx)) = res (oc (f.eval x) (norm_eval_le_one hf hx)) := by
  have hN : (redP f hf).natDegree < f.natDegree + 1 :=
    Nat.lt_succ_of_le (natDegree_redP_le f hf)
  rw [eval_eq_sum_range' hN]
  have e : oc (f.eval x) (norm_eval_le_one hf hx) =
      ∑ i ∈ Finset.range (f.natDegree + 1), oc (f.coeff i) (hf i) * oc x hx ^ i := by
    refine oc_ext ?_
    have hs : ((∑ i ∈ Finset.range (f.natDegree + 1), oc (f.coeff i) (hf i) * oc x hx ^ i : O7) :
        C7) = ∑ i ∈ Finset.range (f.natDegree + 1),
          ((oc (f.coeff i) (hf i) * oc x hx ^ i : O7) : C7) :=
      map_sum O7.subtype _ _
    rw [hs, coe_oc, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_redP, map_mul, map_pow]

/-! ## The Gauss norm -/

/-- **The Gauss norm is the sup norm.** If `‖f(s)‖ ≤ 1` at all integral `s` outside a finite
set, then all coefficients of `f` are integral. -/
theorem gauss {f : C7[X]} (E : Finset C7)
    (hf : ∀ s : C7, ‖s‖ ≤ 1 → s ∉ E → ‖f.eval s‖ ≤ 1) : IntPoly f := by
  classical
  haveI := k7_infinite
  by_contra hne
  unfold IntPoly at hne
  push_neg at hne
  obtain ⟨n1, hn1⟩ := hne
  have hn1d : n1 ∈ Finset.range (f.natDegree + 1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    by_contra hlt
    rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hlt), norm_zero] at hn1
    exact absurd hn1 (by norm_num)
  obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image (Finset.range (f.natDegree + 1))
    (fun n => ‖f.coeff n‖) ⟨n1, hn1d⟩
  obtain ⟨c, hc⟩ : ∃ c : C7, c = f.coeff n0 := ⟨_, rfl⟩
  have hM : 1 < ‖c‖ := lt_of_lt_of_le hn1 (by rw [hc]; exact hmax n1 hn1d)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hM
    exact absurd hM (by norm_num)
  have nc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  -- the normalised polynomial
  obtain ⟨g, hg⟩ : ∃ g : C7[X], g = C c⁻¹ * f := ⟨_, rfl⟩
  have hgc : ∀ n, g.coeff n = c⁻¹ * f.coeff n := fun n => by rw [hg, coeff_C_mul]
  have hgi : IntPoly g := by
    intro n
    rw [hgc, norm_mul, norm_inv]
    by_cases hn : n ∈ Finset.range (f.natDegree + 1)
    · rw [inv_mul_le_iff₀ nc0, mul_one, hc]
      exact hmax n hn
    · have h0 : f.coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by
          have := Finset.mem_range.not.mp hn
          omega)
      rw [h0, norm_zero, mul_zero]
      exact zero_le_one
  have hg0 : g.coeff n0 = 1 := by rw [hgc, ← hc, inv_mul_cancel₀ hc0]
  have hred0 : redP g hgi ≠ 0 := by
    intro h
    have e := coeff_redP g hgi n0
    rw [h, coeff_zero] at e
    have e1 : oc (g.coeff n0) (hgi n0) = 1 := oc_ext (by rw [coe_oc, hg0]; rfl)
    rw [e1, map_one] at e
    exact zero_ne_one e
  -- a residue avoiding the roots and the exceptional residues
  obtain ⟨xb, hxb⟩ := Infinite.exists_notMem_finset
    ((redP g hgi).roots.toFinset ∪
      E.image fun e => if he : ‖e‖ ≤ 1 then res (oc e he) else 0)
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective xb
  have hx0' : res x0 = xb := hx0
  have hs1 : ‖(x0 : C7)‖ ≤ 1 := x0.2
  have hsE : (x0 : C7) ∉ E := by
    intro hmem
    apply hxb
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x0 : C7), hmem, ?_⟩)
    dsimp only
    rw [dif_pos hs1, ← hx0']
    rfl
  have hroot : (redP g hgi).eval xb ≠ 0 := by
    intro h0
    apply hxb
    refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ?_)
    exact (mem_roots hred0).mpr h0
  have hxeq : oc (x0 : C7) hs1 = x0 := oc_ext rfl
  have hev := eval_redP hgi hs1
  rw [hxeq, hx0'] at hev
  rw [hev] at hroot
  have hnorm : ‖g.eval (x0 : C7)‖ = 1 := res_ne_zero.mp hroot
  have hfe : f.eval (x0 : C7) = c * g.eval (x0 : C7) := by
    rw [hg, eval_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hle := hf (x0 : C7) hs1 hsE
  rw [hfe, norm_mul, hnorm, mul_one] at hle
  exact absurd hle (not_le.mpr hM)

/-- **Gauss with a bound `‖w‖`.** -/
theorem gauss_le {f : C7[X]} {w : C7} (hw : w ≠ 0) (E : Finset C7)
    (hf : ∀ s : C7, ‖s‖ ≤ 1 → s ∉ E → ‖f.eval s‖ ≤ ‖w‖) : ∀ n, ‖f.coeff n‖ ≤ ‖w‖ := by
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h := gauss (f := C w⁻¹ * f) E fun s hs hsE => by
    rw [eval_mul, eval_C, norm_mul, norm_inv, inv_mul_le_iff₀ nw, mul_one]
    exact hf s hs hsE
  intro n
  have hn := h n
  rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀ nw, mul_one] at hn
  exact hn

/-- **Identification of the reduction** from the values (outside a finite set). -/
theorem redP_eq {f : C7[X]} (hf : IntPoly f) {P : k7[X]} (E : Finset C7)
    (h : ∀ x : C7, ∀ hx : ‖x‖ ≤ 1, x ∉ E →
      res (oc (f.eval x) (norm_eval_le_one hf hx)) = P.eval (res (oc x hx))) :
    redP f hf = P := by
  classical
  haveI := k7_infinite
  have hz : redP f hf - P = 0 := by
    refine eq_zero_of_infinite_isRoot _ ?_
    have hsub : {y : k7 | y ∉ E.image fun e => if he : ‖e‖ ≤ 1 then res (oc e he) else 0} ⊆
        {y | IsRoot (redP f hf - P) y} := by
      intro y hy
      obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective y
      have hx0' : res x0 = y := hx0
      have hs1 : ‖(x0 : C7)‖ ≤ 1 := x0.2
      have hxeq : oc (x0 : C7) hs1 = x0 := oc_ext rfl
      have hsE : (x0 : C7) ∉ E := by
        intro hmem
        apply hy
        refine Finset.mem_image.mpr ⟨(x0 : C7), hmem, ?_⟩
        dsimp only
        rw [dif_pos hs1, hxeq, hx0']
      have e1 := eval_redP hf hs1
      have e2 := h (x0 : C7) hs1 hsE
      rw [hxeq, hx0'] at e1 e2
      show (redP f hf - P).eval y = 0
      rw [eval_sub, e1, e2, sub_self]
    refine Set.Infinite.mono hsub ?_
    exact Set.Finite.infinite_compl (Finset.finite_toSet _)
  exact sub_eq_zero.mp hz

end NahmDR.GaussN
