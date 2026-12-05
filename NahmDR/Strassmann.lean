import Mathlib

/-!
# Prototype: Strassmann's bound from Weierstrass preparation

The local arguments of the paper (Sections 10–11, 14, 22–24) bound the number of embeddings of `K`
whose image lies on a `7`-adic disc by Strassmann's theorem: a power series with integral
coefficients whose reduction has order `w` has at most `w` zeros on the open unit disc. Mathlib has
no Strassmann theorem, but it has Weierstrass preparation over complete local rings
(`PowerSeries.exists_isWeierstrassFactorization`). This file tests that route:

* `card_roots_le`: if every point of a finite set `S` of a domain `B` is the image of `X` under a
  ring map `A⟦X⟧ → B` (over `A`) killing `g`, then `#S ≤ w`. Purely algebraic: `g = f · u` with `f`
  monic of degree `w` and `u` a unit, so every such point is a root of `f`.
* `card_roots_maximalIdeal_le`: the case `A = B = ℤ₇`, where the maps are evaluation of power series
  at points of norm `< 1` (Mathlib's `PowerSeries.eval₂Hom`, which needs a linear topology on the
  target: `isLinearTopology_padicInt`).

Not part of the proof yet: this is an experiment in what Mathlib supports.
-/

namespace NahmDR

namespace Strassmann

open PowerSeries

section Algebraic

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- A ring map out of `A⟦X⟧` that is `algebraMap` on constants is `aeval` on polynomials. -/
theorem ringHom_coe (φ : PowerSeries A →+* B) (hC : ∀ a, φ (PowerSeries.C a) = algebraMap A B a)
    (p : Polynomial A) : φ (p : PowerSeries A) = Polynomial.aeval (φ PowerSeries.X) p := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C, Polynomial.aeval_C, hC]
  | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, map_add]
  | monomial n a h =>
    calc φ ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial A) : PowerSeries A)
        = φ ((Polynomial.C a * Polynomial.X ^ n : Polynomial A) : PowerSeries A) *
            φ PowerSeries.X := by
          rw [pow_succ, ← mul_assoc, Polynomial.coe_mul,
            map_mul φ ((Polynomial.C a * Polynomial.X ^ n : Polynomial A) : PowerSeries A),
            Polynomial.coe_X]
      _ = Polynomial.aeval (φ PowerSeries.X) (Polynomial.C a * Polynomial.X ^ n) *
            φ PowerSeries.X := by rw [h]
      _ = Polynomial.aeval (φ PowerSeries.X) (Polynomial.C a * Polynomial.X ^ (n + 1)) := by
          rw [pow_succ, ← mul_assoc,
            map_mul (Polynomial.aeval (φ PowerSeries.X)) (Polynomial.C a * Polynomial.X ^ n)
              Polynomial.X, Polynomial.aeval_X]

variable [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- A zero of `g` (in the sense of a ring map killing `g`) is a root of the Weierstrass polynomial
of `g`. -/
theorem aeval_weierstrassDistinguished_eq_zero (g : PowerSeries A)
    (hg : g.map (IsLocalRing.residue A) ≠ 0) (φ : PowerSeries A →+* B)
    (hC : ∀ a, φ (PowerSeries.C a) = algebraMap A B a) (hφ : φ g = 0) :
    Polynomial.aeval (φ PowerSeries.X) (g.weierstrassDistinguished hg) = 0 := by
  have H := g.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg
  have hu : IsUnit (φ (g.weierstrassUnit hg)) := H.isUnit.map φ
  rw [← ringHom_coe φ hC]
  have h1 := congrArg φ H.eq_mul
  rw [hφ, map_mul] at h1
  exact hu.mul_left_eq_zero.mp h1.symm

/-- **Algebraic Strassmann bound.** -/
theorem card_roots_le [IsDomain B] (g : PowerSeries A) (hg : g.map (IsLocalRing.residue A) ≠ 0)
    (S : Finset B)
    (hS : ∀ ξ ∈ S, ∃ φ : PowerSeries A →+* B, (∀ a, φ (PowerSeries.C a) = algebraMap A B a) ∧
      φ PowerSeries.X = ξ ∧ φ g = 0) :
    S.card ≤ (g.map (IsLocalRing.residue A)).order.toNat := by
  classical
  have H := g.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg
  have hmon : (g.weierstrassDistinguished hg).Monic := H.isDistinguishedAt.monic
  have hfB : (g.weierstrassDistinguished hg).map (algebraMap A B) ≠ 0 := (hmon.map _).ne_zero
  have hsub : S ⊆ ((g.weierstrassDistinguished hg).map (algebraMap A B)).roots.toFinset := by
    intro ξ hξ
    obtain ⟨φ, hC, hX, h0⟩ := hS ξ hξ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfB, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap, ← hX]
    exact aeval_weierstrassDistinguished_eq_zero g hg φ hC h0
  calc S.card ≤ ((g.weierstrassDistinguished hg).map (algebraMap A B)).roots.toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ Multiset.card ((g.weierstrassDistinguished hg).map (algebraMap A B)).roots :=
        Multiset.toFinset_card_le _
    _ ≤ ((g.weierstrassDistinguished hg).map (algebraMap A B)).natDegree :=
        Polynomial.card_roots' _
    _ = (g.weierstrassDistinguished hg).natDegree := hmon.natDegree_map _
    _ = (g.map (IsLocalRing.residue A)).order.toNat := H.natDegree_eq_toNat_order_map

end Algebraic

/-! ## Evaluation over `ℤ₇` -/

section Padic

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The topology of `ℤ₇` is linear: the ideals `(7ⁿ)` form a basis at `0`. -/
instance isLinearTopology_padicInt : IsLinearTopology ℤ_[7] ℤ_[7] := by
  rw [isLinearTopology_iff_hasBasis_ideal]
  refine ⟨fun s => ⟨fun hs => ?_, fun ⟨I, hI, hIs⟩ => Filter.mem_of_superset hI hIs⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 7 : ℝ) < 1)
  have hpos : (0 : ℝ) < (1 / 7 : ℝ) ^ n := by positivity
  have hmem : ∀ x : ℤ_[7], x ∈ Ideal.span {((7 : ℕ) : ℤ_[7]) ^ n} ↔ ‖x‖ ≤ (1 / 7 : ℝ) ^ n := by
    intro x
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, one_div, inv_pow]
    norm_num
  refine ⟨Ideal.span {((7 : ℕ) : ℤ_[7]) ^ n}, ?_, ?_⟩
  · refine Metric.mem_nhds_iff.mpr ⟨(1 / 7 : ℝ) ^ n, hpos, fun x hx => ?_⟩
    rw [SetLike.mem_coe, hmem]
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le
  · intro x hx
    rw [SetLike.mem_coe, hmem] at hx
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hx hn

theorem hasEval_of_norm_lt_one {ξ : ℤ_[7]} (hξ : ‖ξ‖ < 1) : PowerSeries.HasEval ξ :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hξ

/-- **Strassmann on the open disc of `ℤ₇`.** A power series over `ℤ₇` whose reduction has order
`w` has at most `w` zeros of norm `< 1` in `ℤ₇`. -/
theorem card_roots_maximalIdeal_le (g : PowerSeries ℤ_[7])
    (hg : g.map (IsLocalRing.residue ℤ_[7]) ≠ 0) (S : Finset ℤ_[7])
    (hS : ∀ ξ ∈ S, ‖ξ‖ < 1 ∧ PowerSeries.eval₂ (RingHom.id ℤ_[7]) ξ g = 0) :
    S.card ≤ (g.map (IsLocalRing.residue ℤ_[7])).order.toNat := by
  refine card_roots_le g hg S fun ξ hξ => ?_
  obtain ⟨hn, h0⟩ := hS ξ hξ
  have hcont : Continuous (RingHom.id ℤ_[7]) := by
    rw [RingHom.coe_id]
    exact continuous_id
  refine ⟨PowerSeries.eval₂Hom hcont (hasEval_of_norm_lt_one hn), fun a => ?_, ?_, ?_⟩
  · simp [PowerSeries.coe_eval₂Hom]
  · simp [PowerSeries.coe_eval₂Hom]
  · rw [PowerSeries.coe_eval₂Hom, h0]

end Padic

/-! ## Evaluation on the unit disc of `ℂ₇`

Counting embeddings of `K` needs zeros in `ℂ₇`, not only in `ℤ₇`. The closed unit disc `O7` of
`ℂ₇` is a complete ring with a linear topology (the closed balls of radius `7⁻ⁿ` are ideals,
because the norm is nonarchimedean), so power series over `ℤ₇` can be evaluated at its points of
norm `< 1`. -/

section Complex

/-- `ℂ₇` with only the structure of a normed field. With all of Mathlib imported, `ℂ₇` (a
completion) also receives the norms of completions of normed groups and rings, which are not
definitionally the norm of its `NormedField` instance (the one in the lemmas about `ℂ₇`). -/
def C7 : Type := ℂ_[7]

noncomputable instance : NormedField C7 := PadicComplex.instNormedField 7

/-- The uniform structure of the normed field is that of the completion. -/
instance : CompleteSpace C7 := (inferInstance : CompleteSpace ℂ_[7])

theorem C7.isNonarchimedean (x y : C7) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicComplex.isNonarchimedean 7 x y

/-- `ℚ₇ → ℂ₇`. -/
noncomputable def ιQ : ℚ_[7] →+* C7 := algebraMap ℚ_[7] ℂ_[7]

/-- The norm of `ℂ₇` extends that of `ℚ₇`. -/
theorem norm_ιQ (q : ℚ_[7]) : ‖ιQ q‖ = ‖q‖ :=
  (PadicComplex.norm_extends 7 (algebraMap ℚ_[7] (PadicAlgCl 7) q)).trans
    ((PadicAlgCl.spectralNorm_eq 7 _).symm.trans (spectralNorm_extends (L := PadicAlgCl 7) q))

/-- The closed unit disc of `ℂ₇`, as a subring. -/
noncomputable def O7 : Subring C7 where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    exact (C7.isNonarchimedean a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_O7 {x : C7} : x ∈ O7 ↔ ‖x‖ ≤ 1 := Iff.rfl

noncomputable instance : CompleteSpace O7 :=
  (isClosed_le continuous_norm continuous_const : IsClosed {x : C7 | ‖x‖ ≤ 1}).completeSpace_coe

instance : IsUniformAddGroup O7 := IsUniformAddGroup.comap O7.subtype

/-- The closed ball of radius `7⁻ⁿ` in `O7`, an ideal. -/
noncomputable def ballIdeal (n : ℕ) : Ideal O7 where
  carrier := {x | ‖(x : C7)‖ ≤ (1 / 7 : ℝ) ^ n}
  add_mem' {a b} ha hb := (C7.isNonarchimedean a b).trans (max_le ha hb)
  zero_mem' := by
    show ‖((0 : O7) : C7)‖ ≤ (1 / 7 : ℝ) ^ n
    simp only [ZeroMemClass.coe_zero, norm_zero]
    positivity
  smul_mem' c {x} hx := by
    show ‖((c * x : O7) : C7)‖ ≤ (1 / 7 : ℝ) ^ n
    have hx' : ‖(x : C7)‖ ≤ (1 / 7 : ℝ) ^ n := hx
    have hc : ‖(c : C7)‖ ≤ 1 := c.2
    rw [MulMemClass.coe_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx'

theorem mem_ballIdeal {n : ℕ} {x : O7} :
    x ∈ ballIdeal n ↔ ‖(x : C7)‖ ≤ (1 / 7 : ℝ) ^ n := Iff.rfl

/-- Neighbourhoods of `0` in `O7`: the open balls. -/
theorem nhds_zero_basis_O7 : (nhds (0 : O7)).HasBasis (fun ε : ℝ => 0 < ε)
    (fun ε => {x : O7 | ‖(x : C7)‖ < ε}) := by
  rw [nhds_subtype_eq_comap, ZeroMemClass.coe_zero]
  exact (NormedAddCommGroup.nhds_zero_basis_norm_lt (E := C7)).comap Subtype.val

instance isLinearTopology_O7 : IsLinearTopology O7 O7 := by
  rw [isLinearTopology_iff_hasBasis_ideal]
  refine ⟨fun s => ⟨fun hs => ?_, fun ⟨I, hI, hIs⟩ => Filter.mem_of_superset hI hIs⟩⟩
  obtain ⟨ε, hε, hball⟩ := nhds_zero_basis_O7.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 7 : ℝ) < 1)
  have hpos : (0 : ℝ) < (1 / 7 : ℝ) ^ n := by positivity
  refine ⟨ballIdeal n, ?_, ?_⟩
  · refine nhds_zero_basis_O7.mem_iff.mpr ⟨(1 / 7 : ℝ) ^ n, hpos, fun x hx => ?_⟩
    have hx' : ‖(x : C7)‖ < (1 / 7 : ℝ) ^ n := hx
    rw [SetLike.mem_coe, mem_ballIdeal]
    exact hx'.le
  · intro x hx
    rw [SetLike.mem_coe, mem_ballIdeal] at hx
    exact hball (show ‖(x : C7)‖ < ε from lt_of_le_of_lt hx hn)

/-- `ℤ₇ → ℂ₇`, an isometric ring map. -/
noncomputable def ιC : ℤ_[7] →+* C7 := ιQ.comp PadicInt.Coe.ringHom

theorem norm_ιC (x : ℤ_[7]) : ‖ιC x‖ = ‖x‖ := norm_ιQ (x : ℚ_[7])

/-- `ℤ₇ → O7`. -/
noncomputable def ιZ : ℤ_[7] →+* O7 :=
  ιC.codRestrict O7 fun x => by
    rw [mem_O7, norm_ιC]
    exact x.2

theorem continuous_ιZ : Continuous ιZ :=
  ((AddMonoidHomClass.isometry_of_norm ιC norm_ιC).continuous).subtype_mk _

noncomputable instance : Algebra ℤ_[7] O7 := ιZ.toAlgebra

theorem hasEval_O7 {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) : PowerSeries.HasEval ξ := by
  show Filter.Tendsto (fun n : ℕ => ξ ^ n) Filter.atTop (nhds 0)
  rw [tendsto_subtype_rng]
  simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hξ

/-- **Strassmann on the open unit disc of `ℂ₇`.** A power series over `ℤ₇` whose reduction has
order `w` has at most `w` zeros of norm `< 1` in `ℂ₇`. -/
theorem card_roots_O7_le (g : PowerSeries ℤ_[7]) (hg : g.map (IsLocalRing.residue ℤ_[7]) ≠ 0)
    (S : Finset O7) (hS : ∀ ξ ∈ S, ‖(ξ : C7)‖ < 1 ∧ PowerSeries.eval₂ ιZ ξ g = 0) :
    S.card ≤ (g.map (IsLocalRing.residue ℤ_[7])).order.toNat := by
  refine card_roots_le g hg S fun ξ hξ => ?_
  obtain ⟨hn, h0⟩ := hS ξ hξ
  refine ⟨PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hn), fun a => ?_, ?_, ?_⟩
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
    rfl
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  · rw [PowerSeries.coe_eval₂Hom, h0]

end Complex

end Strassmann

end NahmDR
