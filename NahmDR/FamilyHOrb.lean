import NahmDR.FamilyHAsm
import NahmDR.FamilyHOrbTab
import NahmDR.Kap14
import NahmDR.Val7

/-!
# Family H: the orbit classes (the analogue of Proposition 6.1)

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868). On the two orbit classes of the shift-pole chart the reductions modulo seven
do not decide, and `μ̄ = φ̄ ψ̄²` (`orbTarget`). This file proves `OrbFalse`: the first-order
expansion at the base point `(τ₀, b₀, 0)` is contradictory.

1. `exists_root_phi`: a root `z ∈ ℂ₇` of `μ` with residue `x̄`, `φ̄(x̄) = 0`.
2. `newton`: `‖φ(z)‖ ≤ 1/7` (since `μ ≡ φ ψ² mod 7` and `ψ(z)` is a unit).
3. `e_bound`: `‖φ(z)‖ ≤ ‖τ - τ₀‖/7`, from the Nahm relation `zᵐ (1 + z)ⁿ = (1 - z)ⁿ` (`A = 1 + α`
   with `‖α‖ = ‖φ(z)‖` and `A^{P} = (z¹⁶)^{Q}`, `z¹⁶ ≡ 1 mod 7`).
4. `lin_core`: with `π` the largest of `τ - τ₀`, `B/C - b₀`, `1/C`, the decomposition of
   `(π ŵ)^D Qⱼ` (`orb_check`) gives `‖a + b z‖ < 1` for the first-order coefficients; since
   `x̄ ∉ 𝔽₇` both residues vanish, and `lin_check` leaves only `ŝ̄ = t̂̄ = ŵ̄ = 0`, which is
   impossible for the pivot.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Polynomial NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.Kap14

namespace NahmDR

namespace FamilyH

open FPoly Residue7 Calc QuintT

/-! ## Norms in `ℂ₇` -/

theorem norm_qC (q : ℚ) : ‖algebraMap ℚ C7 q‖ = ‖(q : ℚ_[7])‖ := by
  rw [Calc.algebraMap_F, ← map_ratCast ιQ, norm_ιQ]

theorem norm_qC_le {q : ℚ} (hq : ¬ 7 ∣ q.den) : ‖algebraMap ℚ C7 q‖ ≤ 1 := by
  rw [norm_qC]
  exact Padic.norm_rat_le_one hq

theorem norm_evalMonAux_le {w : ℕ → C7} (hw : ∀ k, ‖w k‖ ≤ 1) :
    ∀ (m : Mon) (i : ℕ), ‖QPoly.evalMonAux w i m‖ ≤ 1
  | [], i => by simp [QPoly.evalMonAux]
  | e :: es, i => by
    simp only [QPoly.evalMonAux, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hw i)) (norm_nonneg _)
      (norm_evalMonAux_le hw es (i + 1))

/-- A `7`-integral polynomial is integral on the unit polydisc. -/
theorem norm_eval_le_one {w : ℕ → C7} (hw : ∀ k, ‖w k‖ ≤ 1) :
    ∀ P : QPoly, FamilyT.int7B P = true → ‖QPoly.eval w P‖ ≤ 1
  | [], _ => by simp
  | (m, c) :: P, h => by
    simp only [FamilyT.int7B, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [QPoly.eval_cons]
    refine nle_add ?_ (norm_eval_le_one hw P (by simpa [FamilyT.int7B] using h.2))
    rw [norm_mul]
    exact mul_le_one₀ (norm_qC_le h.1) (norm_nonneg _) (norm_evalMonAux_le hw m 0)

/-- `M = 7ʲ M'` with `7 ∤ M'`. -/
theorem exists_seven_pow (M : ℕ) (hM : M ≠ 0) : ∃ j M', ¬ 7 ∣ M' ∧ M = 7 ^ j * M' := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases h : 7 ∣ M
    · obtain ⟨M1, rfl⟩ := h
      have hM1 : M1 ≠ 0 := by
        rintro rfl
        exact hM (by simp)
      obtain ⟨j, M', h1, h2⟩ := ih M1 (by omega) hM1
      exact ⟨j + 1, M', h1, by rw [h2, pow_succ]; ring⟩
    · exact ⟨0, M, h, by simp⟩

/-- `‖(1 + u)ᴹ - 1‖ = ‖M‖ ‖u‖` for `‖u‖ ≤ 1/7`. -/
theorem norm_pow_sub_one {u : C7} (hu : ‖u‖ ≤ 7⁻¹) (M : ℕ) :
    ‖(1 + u) ^ M - 1‖ = ‖(M : C7)‖ * ‖u‖ := by
  by_cases hM : M = 0
  · subst hM
    simp
  obtain ⟨j, M', hM', rfl⟩ := exists_seven_pow M hM
  have hcop : Nat.Coprime 7 M' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hM'
  have hN : ‖(((M' : ℤ)) : C7)‖ = 1 := by
    rw [Int.cast_natCast]
    exact C7.norm_natCast_eq_one hcop
  have h := Val7.pow_lin hu j (M' : ℤ)
  have nL : ‖(7 : C7) ^ j * ((M' : ℤ) : C7) * u‖ = (7⁻¹ : ℝ) ^ j * ‖u‖ := by
    rw [norm_mul, norm_mul, Val7.norm_seven_pow, hN, mul_one]
  have hpow : ((1 + u) ^ 7 ^ j) ^ (M' : ℤ) = (1 + u) ^ (7 ^ j * M') := by
    rw [zpow_natCast, ← pow_mul]
  rw [hpow] at h
  have hMn : ‖((7 ^ j * M' : ℕ) : C7)‖ = (7⁻¹ : ℝ) ^ j := by
    push_cast
    rw [norm_mul, Val7.norm_seven_pow, C7.norm_natCast_eq_one hcop, mul_one]
  rw [hMn]
  by_cases h0 : u = 0
  · subst h0
    simp
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hlt : ‖(1 + u) ^ (7 ^ j * M') - 1 - (7 : C7) ^ j * ((M' : ℤ) : C7) * u‖ <
      ‖(7 : C7) ^ j * ((M' : ℤ) : C7) * u‖ := by
    rw [nL]
    refine lt_of_le_of_lt h ?_
    have h7 : (0 : ℝ) < (7⁻¹ : ℝ) ^ j := by positivity
    have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu (by norm_num)
    have hsq : ‖u‖ ^ 2 < ‖u‖ := by
      have h2 := mul_lt_mul_of_pos_left hu1 hpos
      rw [mul_one] at h2
      rw [sq]
      exact h2
    exact mul_lt_mul_of_pos_left hsq h7
  have e : (1 + u) ^ (7 ^ j * M') - 1 = (7 : C7) ^ j * ((M' : ℤ) : C7) * u +
      ((1 + u) ^ (7 ^ j * M') - 1 - (7 : C7) ^ j * ((M' : ℤ) : C7) * u) := by ring
  rw [e, nadd_of_lt hlt, nL]

theorem norm_one_add {u : C7} (hu : ‖u‖ < 1) : ‖1 + u‖ = 1 := by
  rw [nadd_of_lt (by rw [norm_one]; exact hu), norm_one]

/-- `(1 + α)ᴾ = (1 + u)^Q` with `7 ∤ P` gives `‖α‖ ≤ ‖Q‖/7`. -/
theorem key_bound1 {α u : C7} (hα : ‖α‖ ≤ 7⁻¹) (hu : ‖u‖ ≤ 7⁻¹) {P Q : ℕ} (hP : ¬ 7 ∣ P)
    (h : (1 + α) ^ P = (1 + u) ^ Q) : ‖α‖ ≤ ‖(Q : C7)‖ * 7⁻¹ := by
  have hcop : Nat.Coprime 7 P := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hP
  have h1 := norm_pow_sub_one hα P
  rw [C7.norm_natCast_eq_one hcop, one_mul, h, norm_pow_sub_one hu Q] at h1
  rw [← h1]
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

/-- `(1 + α)ᴾ (1 + u)^Q = 1` with `7 ∤ P` gives `‖α‖ ≤ ‖Q‖/7`. -/
theorem key_bound2 {α u : C7} (hα : ‖α‖ ≤ 7⁻¹) (hu : ‖u‖ ≤ 7⁻¹) {P Q : ℕ} (hP : ¬ 7 ∣ P)
    (h : (1 + α) ^ P * (1 + u) ^ Q = 1) : ‖α‖ ≤ ‖(Q : C7)‖ * 7⁻¹ := by
  have hcop : Nat.Coprime 7 P := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hP
  have h1 := norm_pow_sub_one hα P
  rw [C7.norm_natCast_eq_one hcop, one_mul] at h1
  have hu1 : ‖(1 + u) ^ Q‖ = 1 := by
    rw [norm_pow, norm_one_add (lt_of_le_of_lt hu (by norm_num)), one_pow]
  have e : ((1 + α) ^ P - 1) * (1 + u) ^ Q = -((1 + u) ^ Q - 1) := by
    linear_combination h
  have h2 := congrArg norm e
  rw [norm_mul, hu1, mul_one, norm_neg, norm_pow_sub_one hu Q, h1] at h2
  rw [h2]
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

/-- A root of a monic integer quadratic is integral. -/
theorem quad_root_le_one {h : C7} {c1 c0 : ℤ} (hh : h ^ 2 + (c1 : C7) * h + (c0 : C7) = 0) :
    ‖h‖ ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  have hpos : 0 < ‖h‖ := lt_trans one_pos hgt
  have e : h ^ 2 = -((c1 : C7) * h + (c0 : C7)) := by linear_combination hh
  have n1 : ‖(c1 : C7) * h‖ ≤ ‖h‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_int_le c1)
  have n0 : ‖(c0 : C7)‖ ≤ ‖h‖ := (norm_int_le c0).trans hgt.le
  have hs : ‖(c1 : C7) * h + (c0 : C7)‖ ≤ ‖h‖ := nle_add n1 n0
  have h2 := congrArg norm e
  rw [norm_neg, norm_pow] at h2
  have h3 : ‖h‖ ^ 2 ≤ ‖h‖ := by
    rw [h2]
    exact hs
  nlinarith

/-! ## Residues of integer polynomials -/

theorem RK_int (k : ℤ) : RK ((Int.castRingHom κ7) k) (algebraMap ℤ C7 k) := by
  rw [eq_intCast (Int.castRingHom κ7) k, eq_intCast (algebraMap ℤ C7) k]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_coe, Int.cast_natCast]
    exact RK.nat n
  | negSucc n =>
    rw [Int.cast_negSucc, Int.cast_negSucc]
    exact (RK.nat (n + 1)).neg

theorem RK_aeval_int {x : κ7} {c : C7} (h : RK x c) (P : ℤ[X]) :
    RK ((P.map (Int.castRingHom κ7)).eval x) (aeval c P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, eval_C, aeval_C]
    exact RK_int a
  | add p q hp hq =>
    rw [Polynomial.map_add, eval_add, map_add]
    exact hp.add hq
  | monomial n a _ =>
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, eval_mul,
      eval_pow, eval_C, eval_X, map_mul, map_pow, aeval_C, aeval_X]
    exact (RK_int a).mul (h.pow (n + 1))

theorem RK_unique {x x' : κ7} {c : C7} (h : RK x c) (h' : RK x' c) : x = x' := by
  obtain ⟨o, ho, rfl⟩ := h
  obtain ⟨o', ho', rfl⟩ := h'
  have e : o = o' := Subtype.ext (ho.trans ho'.symm)
  rw [e]

theorem map_kappa (P : ℤ[X]) :
    P.map (Int.castRingHom κ7) = (P.map (Int.castRingHom (ZMod 7))).map φκ := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

theorem norm_eq_one_of_RK {x : κ7} {c : C7} (h : RK x c) (hx : x ≠ 0) : ‖c‖ = 1 := by
  apply le_antisymm h.norm_le
  by_contra hlt
  push_neg at hlt
  exact hx (h.eq_zero_iff.mpr hlt)

/-! ## A root of `μ` above a root of `φ̄` -/

theorem one_le_norm_prod (s : Multiset C7) (f : C7 → C7) (hf : ∀ r ∈ s, 1 ≤ ‖f r‖) :
    1 ≤ ‖(s.map f).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have h1 := hf a (Multiset.mem_cons_self a s)
    have h2 := ih (fun r hr => hf r (Multiset.mem_cons_of_mem hr))
    nlinarith

theorem int_factor (μ : ℤ[X]) (hmon : μ.Monic) :
    ∃ s : Multiset C7, ∀ x : C7, aeval x μ = (s.map fun r => x - r).prod := by
  set PA := μ.map (algebraMap ℤ (PadicAlgCl 7)) with hPA
  have hmonA : PA.Monic := hmon.map _
  have hsplit : PA.Splits (RingHom.id _) := IsAlgClosed.splits PA
  have hfac := Polynomial.eq_prod_roots_of_splits_id hsplit
  refine ⟨PA.roots.map ιA, fun x => ?_⟩
  have hcomp : algebraMap ℤ C7 = ιA.comp (algebraMap ℤ (PadicAlgCl 7)) := RingHom.ext_int _ _
  have e1 : μ.map (algebraMap ℤ C7) = PA.map ιA := by
    rw [hPA, Polynomial.map_map, ← hcomp]
  have key : (PA.map ιA).eval x =
      ιA PA.leadingCoeff * ((PA.roots.map ιA).map fun r => x - r).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, eval_mul, eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    simp [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [aeval_def, eval₂_eq_eval_map, e1, key, hmonA.leadingCoeff, map_one, one_mul]

theorem root_close_int (μ : ℤ[X]) (hmon : μ.Monic) {h : C7} (hm : ‖aeval h μ‖ < 1) :
    ∃ z : C7, aeval z μ = 0 ∧ ‖h - z‖ < 1 := by
  obtain ⟨s, hs⟩ := int_factor μ hmon
  by_contra hc
  push_neg at hc
  have hroot : ∀ r ∈ s, aeval r μ = 0 := by
    intro r hr
    rw [hs r]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, sub_self r⟩)
  have hfar : ∀ r ∈ s, 1 ≤ ‖h - r‖ := fun r hr => hc r (hroot r hr)
  have := one_le_norm_prod s (fun r => h - r) hfar
  rw [← hs h] at this
  linarith

/-- **A root of `μ` whose residue is a root of `φ̄`.** -/
theorem exists_root_phi (μ : ℤ[X]) (hmon : μ.Monic) (c1 c0 : ℤ) (G : (ZMod 7)[X])
    (hμ : μ.map (Int.castRingHom (ZMod 7)) =
      (X ^ 2 + Polynomial.C ((c1 : ℤ) : ZMod 7) * X + Polynomial.C ((c0 : ℤ) : ZMod 7)) * G) :
    ∃ (z : C7) (x : κ7), aeval z μ = 0 ∧ ‖z‖ ≤ 1 ∧ RK x z ∧
      x ^ 2 + ((c1 : ℤ) : κ7) * x + ((c0 : ℤ) : κ7) = 0 := by
  -- a root of `φ` in the algebraic closure
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq
    (((c1 : ℤ) : PadicAlgCl 7) ^ 2 - 4 * ((c0 : ℤ) : PadicAlgCl 7)) (by norm_num : 0 < 2)
  obtain ⟨hf, hhf⟩ : ∃ h : PadicAlgCl 7, 2 * h = 1 :=
    ⟨(2 : PadicAlgCl 7)⁻¹, mul_inv_cancel₀ two_ne_zero⟩
  obtain ⟨α, hα⟩ : ∃ a : PadicAlgCl 7, a = (-((c1 : ℤ) : PadicAlgCl 7) + κ) * hf := ⟨_, rfl⟩
  have hα' : α ^ 2 + ((c1 : ℤ) : PadicAlgCl 7) * α + ((c0 : ℤ) : PadicAlgCl 7) = 0 := by
    rw [hα]
    linear_combination hf ^ 2 * hκ + (((c1 : ℤ) : PadicAlgCl 7) ^ 2 * hf -
      ((c1 : ℤ) : PadicAlgCl 7) * κ * hf - ((c0 : ℤ) : PadicAlgCl 7) * (2 * hf + 1)) * hhf
  obtain ⟨h, hh⟩ : ∃ h : C7, h = ιA α := ⟨_, rfl⟩
  have hh2 : h ^ 2 + ((c1 : ℤ) : C7) * h + ((c0 : ℤ) : C7) = 0 := by
    have e := congrArg ιA hα'
    rw [map_add, map_add, map_mul, map_pow, map_intCast, map_intCast, map_zero] at e
    rw [hh]
    exact e
  have hh1 : ‖h‖ ≤ 1 := quad_root_le_one hh2
  obtain ⟨x, hx⟩ : ∃ x : κ7, x = res h := ⟨_, rfl⟩
  have hRK : RK x h := by
    rw [hx]
    exact RK_res hh1
  -- `φ̄(x) = 0`
  have hφx : x ^ 2 + ((c1 : ℤ) : κ7) * x + ((c0 : ℤ) : κ7) = 0 := by
    have h1 : RK (x ^ 2 + ((Int.castRingHom κ7) c1) * x + ((Int.castRingHom κ7) c0))
        (h ^ 2 + (algebraMap ℤ C7 c1) * h + (algebraMap ℤ C7 c0)) :=
      ((hRK.pow 2).add ((RK_int c1).mul hRK)).add (RK_int c0)
    rw [eq_intCast (Int.castRingHom κ7) c1, eq_intCast (Int.castRingHom κ7) c0,
      eq_intCast (algebraMap ℤ C7) c1, eq_intCast (algebraMap ℤ C7) c0, hh2] at h1
    exact h1.eq_zero_iff.mpr (by simp)
  -- `‖μ(h)‖ < 1`
  have hμh : ‖aeval h μ‖ < 1 := by
    have h1 := RK_aeval_int hRK μ
    rw [map_kappa, hμ, Polynomial.map_mul, eval_mul] at h1
    have h2 : ((X ^ 2 + Polynomial.C ((c1 : ℤ) : ZMod 7) * X +
        Polynomial.C ((c0 : ℤ) : ZMod 7)).map φκ).eval x = 0 := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      rw [map_intCast, map_intCast]
      exact hφx
    rw [h2, zero_mul] at h1
    exact h1.eq_zero_iff.mp rfl
  obtain ⟨z, hz, hhz⟩ := root_close_int μ hmon hμh
  have hzh : ‖z - h‖ < 1 := by rwa [norm_sub_rev]
  have hz1 : ‖z‖ ≤ 1 := by
    have e : z = (z - h) + h := by ring
    rw [e]
    exact nle_add hzh.le hh1
  exact ⟨z, x, hz, hz1, hRK.congr hzh, hφx⟩

/-! ## Newton's step -/

/-- **`‖φ(z)‖ ≤ 1/7`** when `μ ≡ φ ψ² (mod 7)` and `ψ̄(z̄) ≠ 0`. -/
theorem newton {μ Φ Ψ : ℤ[X]} {z : C7} {x : κ7} (hRK : RK x z) (hz : aeval z μ = 0)
    (hred : (μ - Φ * Ψ ^ 2).map (Int.castRingHom (ZMod 7)) = 0)
    (hΨ : (Ψ.map (Int.castRingHom κ7)).eval x ≠ 0) : ‖aeval z Φ‖ ≤ 7⁻¹ := by
  have hdvd : Polynomial.C (7 : ℤ) ∣ μ - Φ * Ψ ^ 2 := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have h := congrArg (fun p => Polynomial.coeff p i) hred
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h
  obtain ⟨η, hη⟩ := hdvd
  have e := congrArg (aeval z) hη
  simp only [map_sub, map_mul, map_pow, aeval_C, eq_intCast, Int.cast_ofNat, map_ofNat] at e
  rw [hz, zero_sub] at e
  have hΨ1 : ‖aeval z Ψ‖ = 1 := norm_eq_one_of_RK (RK_aeval_int hRK Ψ) hΨ
  have hη1 : ‖aeval z η‖ ≤ 1 := (RK_aeval_int hRK η).norm_le
  have e2 : aeval z Φ * aeval z Ψ ^ 2 = -(7 * aeval z η) := by
    linear_combination -e
  have h1 := congrArg norm e2
  rw [norm_mul, norm_pow, hΨ1, one_pow, mul_one, norm_neg] at h1
  rw [h1]
  exact norm_seven_mul_le _ hη1

/-! ## Evaluations at a point of `ℂ₇` -/

/-- The point `(0, 0, a₂, a₃, a₄, a₅, a₆, 0, …)`. -/
def pt7 (a2 a3 a4 a5 a6 : C7) : ℕ → C7 := fun k =>
  if k = 2 then a2 else if k = 3 then a3 else if k = 4 then a4 else if k = 5 then a5
    else if k = 6 then a6 else 0

theorem aeval_monF_C7 (z : C7) (v : ℕ → ℚ[X]) (i : ℕ) (m : Mon) :
    aeval z (monF v i m) = QPoly.evalMonAux (fun k => aeval z (v k)) i m := by
  induction m generalizing i with
  | nil => simp [monF, QPoly.evalMonAux]
  | cons e es ih => simp only [monF, QPoly.evalMonAux, map_mul, map_pow, ih]

theorem aeval_spec_C7 (z : C7) (v : ℕ → ℚ[X]) (Q : QPoly) :
    aeval z (spec id v Q) = QPoly.eval (fun k => aeval z (v k)) Q := by
  induction Q with
  | nil => simp [spec]
  | cons t Q ih =>
    obtain ⟨m, c⟩ := t
    simp only [spec, map_add, map_mul, aeval_C, aeval_monF_C7, ih, QPoly.eval_cons,
      QPoly.evalMon, id]

theorem aeval_spec_pt7 (z : C7) (τ B C : ℚ) (Q : QPoly) :
    aeval z (spec id (ptT τ B C) Q) =
      QPoly.eval (pt7 z (algebraMap ℚ C7 τ) (algebraMap ℚ C7 B) (algebraMap ℚ C7 C) 0) Q := by
  rw [aeval_spec_C7]
  congr 1
  funext k
  simp only [ptT, pt7]
  split_ifs <;> simp

/-- A rational polynomial vanishing at `Xv` vanishes at every root of `μ`. -/
theorem aeval_eq_zero_of_minpoly {Xv : ℝ} (hint : IsIntegral ℤ Xv) {z : C7}
    (hz : aeval z (minpoly ℤ Xv) = 0) {P : ℚ[X]} (hP : aeval Xv P = 0) : aeval z P = 0 := by
  have hmin : minpoly ℚ Xv = (minpoly ℤ Xv).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ Xv hP
  rw [hq, map_mul, hmin, aeval_map_algebraMap, hz, zero_mul]

theorem evalMon_six (v : ℕ → C7) {m : Mon} (hlen : m.length ≤ 6) (h0 : m.getD 0 0 = 0)
    (h1 : m.getD 1 0 = 0) :
    QPoly.evalMon v m = v 2 ^ m.getD 2 0 * v 3 ^ m.getD 3 0 * v 4 ^ m.getD 4 0 *
      v 5 ^ m.getD 5 0 := by
  rw [QPoly.evalMon, evalMonAux_eq_evalMonZ, evalMonZ_prod v m 0 6 hlen]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, zero_add, h0, h1, pow_zero]
  ring

theorem pow_div_identity (x w : C7) (hw : w ≠ 0) (a b D : ℕ) (hab : a + b ≤ D) :
    w ^ D * ((x / w) ^ a * (1 / w) ^ b) = x ^ a * w ^ (D - a - b) := by
  obtain ⟨r, rfl⟩ : ∃ r, D = a + b + r := ⟨D - a - b, by omega⟩
  rw [show a + b + r - a - b = r by omega]
  have h1 : (x / w) ^ a * w ^ a = x ^ a := by rw [← mul_pow, div_mul_cancel₀ x hw]
  have h2 : (1 / w) ^ b * w ^ b = 1 := by rw [← mul_pow, one_div_mul_cancel hw, one_pow]
  calc w ^ (a + b + r) * ((x / w) ^ a * (1 / w) ^ b)
      = ((x / w) ^ a * w ^ a) * ((1 / w) ^ b * w ^ b) * w ^ r := by rw [pow_add, pow_add]; ring
    _ = x ^ a * w ^ r := by rw [h1, h2, mul_one]

theorem eval_termU (v : ℕ → C7) (D : ℕ) (τ0 b0 : ℚ) (m : Mon) (c : ℚ) :
    QPoly.eval v (termU D τ0 b0 (m, c)) = algebraMap ℚ C7 c * (v 2 ^ m.getD 2 0 *
      ((algebraMap ℚ C7 τ0 + v 6 * v 3) ^ m.getD 3 0 *
        ((algebraMap ℚ C7 b0 + v 6 * v 4) ^ m.getD 4 0 *
          (v 6 * v 5) ^ (D - m.getD 4 0 - m.getD 5 0)))) := by
  simp only [termU, tauSub, bSub, wSub, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow,
    QPoly.eval_add, QPoly.eval_const, QPoly.eval_var]

/-- **The substitution.** At `v` with `v₆ v₅ = w₀ ≠ 0`, `U` is `w₀^D` times `Q` at the point
`(X, τ₀ + v₆ v₃, (b₀ + v₆ v₄)/w₀, 1/w₀)`. -/
theorem eval_substU (v : ℕ → C7) (D : ℕ) (τ0 b0 : ℚ) {w0 : C7} (hw0 : v 6 * v 5 = w0)
    (hw : w0 ≠ 0) {vold : ℕ → C7} (h2 : vold 2 = v 2)
    (h3 : vold 3 = algebraMap ℚ C7 τ0 + v 6 * v 3)
    (h4 : vold 4 = (algebraMap ℚ C7 b0 + v 6 * v 4) / w0) (h5 : vold 5 = 1 / w0) :
    ∀ Q : QPoly, shapeQ D Q = true →
      QPoly.eval v (substU D τ0 b0 Q) = w0 ^ D * QPoly.eval vold Q
  | [], _ => by simp [substU]
  | (m, c) :: Q, hQ => by
    simp only [shapeQ, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hQ
    obtain ⟨⟨⟨⟨hlen, hm0⟩, hm1⟩, hdeg⟩, hQ'⟩ := hQ
    have ih := eval_substU v D τ0 b0 hw0 hw h2 h3 h4 h5 Q (by
      simp only [shapeQ, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hQ' ⊢
      exact hQ')
    have hsub : substU D τ0 b0 ((m, c) :: Q) = QPoly.add (termU D τ0 b0 (m, c)) (substU D τ0 b0 Q) :=
      rfl
    rw [hsub, QPoly.eval_add, ih, eval_termU, QPoly.eval_cons, evalMon_six vold hlen.le hm0 hm1,
      h2, h3, h4, h5, hw0]
    have key := pow_div_identity (algebraMap ℚ C7 b0 + v 6 * v 4) w0 hw (m.getD 4 0) (m.getD 5 0)
      D hdeg
    calc algebraMap ℚ C7 c * (v 2 ^ m.getD 2 0 *
          ((algebraMap ℚ C7 τ0 + v 6 * v 3) ^ m.getD 3 0 *
            ((algebraMap ℚ C7 b0 + v 6 * v 4) ^ m.getD 4 0 *
              w0 ^ (D - m.getD 4 0 - m.getD 5 0)))) + w0 ^ D * QPoly.eval vold Q
        = algebraMap ℚ C7 c * v 2 ^ m.getD 2 0 *
            (algebraMap ℚ C7 τ0 + v 6 * v 3) ^ m.getD 3 0 *
              (w0 ^ D * (((algebraMap ℚ C7 b0 + v 6 * v 4) / w0) ^ m.getD 4 0 *
                (1 / w0) ^ m.getD 5 0)) + w0 ^ D * QPoly.eval vold Q := by
          rw [key]
          ring
      _ = w0 ^ D * (algebraMap ℚ C7 c * (v 2 ^ m.getD 2 0 *
            (algebraMap ℚ C7 τ0 + v 6 * v 3) ^ m.getD 3 0 *
              ((algebraMap ℚ C7 b0 + v 6 * v 4) / w0) ^ m.getD 4 0 * (1 / w0) ^ m.getD 5 0) +
            QPoly.eval vold Q) := by ring

/-! ## The first-order argument -/

theorem pivot (s t w : ℚ) (hw : w ≠ 0) :
    ∃ ρ : ℚ, ρ ≠ 0 ∧ ‖(s : ℚ_[7])‖ ≤ ‖(ρ : ℚ_[7])‖ ∧ ‖(t : ℚ_[7])‖ ≤ ‖(ρ : ℚ_[7])‖ ∧
      ‖(w : ℚ_[7])‖ ≤ ‖(ρ : ℚ_[7])‖ ∧ (ρ = s ∨ ρ = t ∨ ρ = w) := by
  have hwpos : 0 < ‖(w : ℚ_[7])‖ := by
    rw [norm_pos_iff]
    exact_mod_cast hw
  rcases le_total ‖(s : ℚ_[7])‖ ‖(t : ℚ_[7])‖ with hst | hts
  · rcases le_total ‖(t : ℚ_[7])‖ ‖(w : ℚ_[7])‖ with htw | hwt
    · exact ⟨w, hw, hst.trans htw, htw, le_rfl, Or.inr (Or.inr rfl)⟩
    · refine ⟨t, ?_, hst, le_rfl, hwt, Or.inr (Or.inl rfl)⟩
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hwt
      linarith
  · rcases le_total ‖(s : ℚ_[7])‖ ‖(w : ℚ_[7])‖ with hsw | hws
    · exact ⟨w, hw, hsw, hts.trans hsw, le_rfl, Or.inr (Or.inr rfl)⟩
    · refine ⟨s, ?_, le_rfl, hts, hws, Or.inl rfl⟩
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hws
      linarith

/-- **`a + b z` with `z̄ ∉ 𝔽₇`.** -/
theorem abz {z : C7} (hz : ‖z‖ ≤ 1)
    (hnotF : ∀ c : ℚ, ¬ 7 ∣ c.den → ¬ ‖z - algebraMap ℚ C7 c‖ < 1) {a b : ℚ}
    (ha : ¬ 7 ∣ a.den) (hb : ¬ 7 ∣ b.den)
    (h : ‖algebraMap ℚ C7 a + algebraMap ℚ C7 b * z‖ < 1) :
    ‖(a : ℚ_[7])‖ < 1 ∧ ‖(b : ℚ_[7])‖ < 1 := by
  have hb' : ‖(b : ℚ_[7])‖ < 1 := by
    by_contra hge
    push_neg at hge
    have hb1 : ‖(b : ℚ_[7])‖ = 1 := le_antisymm (Padic.norm_rat_le_one hb) hge
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hb1
      exact zero_ne_one hb1
    have hc : ¬ 7 ∣ (-a / b).den := by
      apply not_dvd_den_of_norm
      rw [Rat.cast_div, Rat.cast_neg, norm_div, norm_neg, hb1, div_one]
      exact Padic.norm_rat_le_one ha
    apply hnotF (-a / b) hc
    have h2 : algebraMap ℚ C7 (-a / b) * algebraMap ℚ C7 b = -algebraMap ℚ C7 a := by
      rw [← map_mul, div_mul_cancel₀ (-a) hb0, map_neg]
    have e1 : algebraMap ℚ C7 b * (z - algebraMap ℚ C7 (-a / b)) =
        algebraMap ℚ C7 a + algebraMap ℚ C7 b * z := by
      linear_combination -h2
    have e2 := congrArg norm e1
    rw [norm_mul, norm_qC b, hb1, one_mul] at e2
    rw [e2]
    exact h
  refine ⟨?_, hb'⟩
  have hbz : ‖algebraMap ℚ C7 b * z‖ < 1 := by
    rw [norm_mul, norm_qC]
    calc ‖(b : ℚ_[7])‖ * ‖z‖ ≤ ‖(b : ℚ_[7])‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ < 1 := by rwa [mul_one]
  have ha' : algebraMap ℚ C7 a =
      (algebraMap ℚ C7 a + algebraMap ℚ C7 b * z) + -(algebraMap ℚ C7 b * z) := by ring
  rw [← norm_qC, ha']
  exact nlt_add h (by rwa [norm_neg])

theorem red_lin3 {x y w a b c : ℚ} (hx : ¬ 7 ∣ x.den) (hy : ¬ 7 ∣ y.den) (hw : ¬ 7 ∣ w.den)
    (ha : ¬ 7 ∣ a.den) (hb : ¬ 7 ∣ b.den) (hc : ¬ 7 ∣ c.den) :
    ¬ 7 ∣ (x * a + y * b + w * c).den ∧
      red (x * a + y * b + w * c) = red x * red a + red y * red b + red w * red c := by
  obtain ⟨xS, hxS⟩ : ∃ s : S7, S7.subtype s = x := ⟨⟨x, mem_S7_of_den hx⟩, rfl⟩
  obtain ⟨yS, hyS⟩ : ∃ s : S7, S7.subtype s = y := ⟨⟨y, mem_S7_of_den hy⟩, rfl⟩
  obtain ⟨wS, hwS⟩ : ∃ s : S7, S7.subtype s = w := ⟨⟨w, mem_S7_of_den hw⟩, rfl⟩
  obtain ⟨aS, haS⟩ : ∃ s : S7, S7.subtype s = a := ⟨⟨a, mem_S7_of_den ha⟩, rfl⟩
  obtain ⟨bS, hbS⟩ : ∃ s : S7, S7.subtype s = b := ⟨⟨b, mem_S7_of_den hb⟩, rfl⟩
  obtain ⟨cS, hcS⟩ : ∃ s : S7, S7.subtype s = c := ⟨⟨c, mem_S7_of_den hc⟩, rfl⟩
  have hsum : S7.subtype (xS * aS + yS * bS + wS * cS) = x * a + y * b + w * c := by
    rw [map_add, map_add, map_mul, map_mul, map_mul, hxS, haS, hyS, hbS, hwS, hcS]
  have h7 : ¬ 7 ∣ (x * a + y * b + w * c).den := by
    apply not_dvd_den_of_norm
    rw [← hsum]
    exact norm_subtype7 _
  refine ⟨h7, ?_⟩
  rw [← res7_of_val hsum h7, map_add, map_add, map_mul, map_mul, map_mul, res7_of_val hxS hx,
    res7_of_val haS ha, res7_of_val hyS hy, res7_of_val hbS hb, res7_of_val hwS hw,
    res7_of_val hcS hc]

theorem norm_sub_lt_of_red {a b : ℚ} (ha : ¬ 7 ∣ a.den) (hb : ¬ 7 ∣ b.den) (h : red a = red b) :
    ‖((a - b : ℚ) : ℚ_[7])‖ < 1 := by
  obtain ⟨aS, haS⟩ : ∃ s : S7, S7.subtype s = a := ⟨⟨a, mem_S7_of_den ha⟩, rfl⟩
  obtain ⟨bS, hbS⟩ : ∃ s : S7, S7.subtype s = b := ⟨⟨b, mem_S7_of_den hb⟩, rfl⟩
  have h1 : res7 (aS - bS) = 0 := by
    rw [map_sub, res7_of_val haS ha, res7_of_val hbS hb, h, sub_self]
  have h2 := (res7_eq_zero_iff (aS - bS)).mp h1
  have e : ((aS - bS : S7) : ℚ) = a - b := by
    show S7.subtype (aS - bS) = a - b
    rw [map_sub, haS, hbS]
  rwa [e] at h2

/-- **The first-order contradiction.** -/
theorem lin_core (i : ℕ) (hi : i = 1 ∨ i = 2) {z : C7} (hz : ‖z‖ ≤ 1)
    (hnotF : ∀ c : ℚ, ¬ 7 ∣ c.den → ¬ ‖z - algebraMap ℚ C7 c‖ < 1)
    {τ Bq Cq : ℚ} (hC0 : Cq ≠ 0)
    (hs : ‖((τ - tau0 i : ℚ) : ℚ_[7])‖ < 1) (ht : ‖((Bq / Cq - b0 i : ℚ) : ℚ_[7])‖ < 1)
    (hw : ‖((1 / Cq : ℚ) : ℚ_[7])‖ < 1)
    (he : ∀ v : ℕ → C7, v 2 = z →
      ‖QPoly.eval v (phiQ i)‖ ≤ ‖((τ - tau0 i : ℚ) : ℚ_[7])‖ * 7⁻¹)
    (hQ : ∀ j, j = 2 ∨ j = 3 → QPoly.eval
      (pt7 z (algebraMap ℚ C7 τ) (algebraMap ℚ C7 Bq) (algebraMap ℚ C7 Cq) 0) (QH j) = 0) :
    False := by
  have hchk : orbCheck i 2 = true ∧ orbCheck i 3 = true := by
    rcases hi with rfl | rfl
    · exact ⟨orb_check.1, orb_check.2.1⟩
    · exact ⟨orb_check.2.2.1, orb_check.2.2.2⟩
  -- the coordinates `s, t, w` and the pivot `ρ`
  obtain ⟨s, hs_def⟩ : ∃ s : ℚ, s = τ - tau0 i := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℚ, t = Bq / Cq - b0 i := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℚ, w = 1 / Cq := ⟨_, rfl⟩
  have hs' : ‖(s : ℚ_[7])‖ < 1 := by rw [hs_def]; exact hs
  have ht' : ‖(t : ℚ_[7])‖ < 1 := by rw [ht_def]; exact ht
  have hw' : ‖(w : ℚ_[7])‖ < 1 := by rw [hw_def]; exact hw
  have hw0 : w ≠ 0 := by
    rw [hw_def, one_div]
    exact inv_ne_zero hC0
  obtain ⟨ρ, hρ0, hsρ, htρ, hwρ, hρc⟩ := pivot s t w hw0
  have hρpos : 0 < ‖(ρ : ℚ_[7])‖ := by
    rw [norm_pos_iff]
    exact_mod_cast hρ0
  have hρ7 : ‖(ρ : ℚ_[7])‖ ≤ 7⁻¹ := by
    rcases hρc with h | h | h <;> rw [h]
    · exact norm_le_seventh hs'
    · exact norm_le_seventh ht'
    · exact norm_le_seventh hw'
  have iρ : ¬ 7 ∣ ρ.den := not_dvd_den_of_norm (hρ7.trans (by norm_num))
  have hscale : ∀ q : ℚ, ‖(q : ℚ_[7])‖ ≤ ‖(ρ : ℚ_[7])‖ → ‖((q / ρ : ℚ) : ℚ_[7])‖ ≤ 1 := by
    intro q hq
    rw [Rat.cast_div, norm_div, div_le_one hρpos]
    exact hq
  obtain ⟨sh, hsh⟩ : ∃ x : ℚ, x = s / ρ := ⟨_, rfl⟩
  obtain ⟨th, hth⟩ : ∃ x : ℚ, x = t / ρ := ⟨_, rfl⟩
  obtain ⟨wh, hwh⟩ : ∃ x : ℚ, x = w / ρ := ⟨_, rfl⟩
  have nsh : ‖(sh : ℚ_[7])‖ ≤ 1 := by rw [hsh]; exact hscale s hsρ
  have nth : ‖(th : ℚ_[7])‖ ≤ 1 := by rw [hth]; exact hscale t htρ
  have nwh : ‖(wh : ℚ_[7])‖ ≤ 1 := by rw [hwh]; exact hscale w hwρ
  have ish : ¬ 7 ∣ sh.den := not_dvd_den_of_norm nsh
  have ith : ¬ 7 ∣ th.den := not_dvd_den_of_norm nth
  have iwh : ¬ 7 ∣ wh.den := not_dvd_den_of_norm nwh
  have hρs : ρ * sh = s := by rw [hsh, ← mul_div_assoc, mul_div_cancel_left₀ s hρ0]
  have hρt : ρ * th = t := by rw [hth, ← mul_div_assoc, mul_div_cancel_left₀ t hρ0]
  have hρw : ρ * wh = w := by rw [hwh, ← mul_div_assoc, mul_div_cancel_left₀ w hρ0]
  have hpiv : sh = 1 ∨ th = 1 ∨ wh = 1 := by
    rcases hρc with h | h | h
    · left
      rw [hsh, ← h]
      exact div_self hρ0
    · right; left
      rw [hth, ← h]
      exact div_self hρ0
    · right; right
      rw [hwh, ← h]
      exact div_self hρ0
  -- the point `(X, ŝ, t̂, ŵ, ρ) = (z, sh, th, wh, ρ)`
  obtain ⟨v, hv⟩ : ∃ v : ℕ → C7, v = pt7 z (algebraMap ℚ C7 sh) (algebraMap ℚ C7 th)
      (algebraMap ℚ C7 wh) (algebraMap ℚ C7 ρ) := ⟨_, rfl⟩
  have v2 : v 2 = z := by rw [hv]; simp [pt7]
  have v3 : v 3 = algebraMap ℚ C7 sh := by rw [hv]; simp [pt7]
  have v4 : v 4 = algebraMap ℚ C7 th := by rw [hv]; simp [pt7]
  have v5 : v 5 = algebraMap ℚ C7 wh := by rw [hv]; simp [pt7]
  have v6 : v 6 = algebraMap ℚ C7 ρ := by rw [hv]; simp [pt7]
  have hvle : ∀ k, ‖v k‖ ≤ 1 := by
    intro k
    rw [hv]
    simp only [pt7]
    split_ifs
    · exact hz
    · exact norm_qC_le ish
    · exact norm_qC_le ith
    · exact norm_qC_le iwh
    · exact norm_qC_le iρ
    · simp
  -- the original point
  obtain ⟨vold, hvold⟩ : ∃ v : ℕ → C7, v = pt7 z (algebraMap ℚ C7 τ) (algebraMap ℚ C7 Bq)
      (algebraMap ℚ C7 Cq) 0 := ⟨_, rfl⟩
  have hw0' : v 6 * v 5 = algebraMap ℚ C7 w := by rw [v6, v5, ← map_mul, hρw]
  have hwnz : algebraMap ℚ C7 w ≠ 0 := (_root_.map_ne_zero _).mpr hw0
  have o2 : vold 2 = v 2 := by rw [v2, hvold]; simp [pt7]
  have o3 : vold 3 = algebraMap ℚ C7 (tau0 i) + v 6 * v 3 := by
    rw [v6, v3, ← map_mul, ← map_add, hρs, hs_def, show tau0 i + (τ - tau0 i) = τ by ring,
      hvold]
    simp [pt7]
  have o4 : vold 4 = (algebraMap ℚ C7 (b0 i) + v 6 * v 4) / algebraMap ℚ C7 w := by
    rw [v6, v4, ← map_mul, ← map_add, ← map_div₀, hρt, ht_def, hw_def]
    have e : (b0 i + (Bq / Cq - b0 i)) / (1 / Cq) = Bq := by
      rw [show b0 i + (Bq / Cq - b0 i) = Bq / Cq by ring, one_div, div_inv_eq_mul,
        div_mul_cancel₀ Bq hC0]
    rw [e, hvold]
    simp [pt7]
  have o5 : vold 5 = 1 / algebraMap ℚ C7 w := by
    rw [← map_one (algebraMap ℚ C7), ← map_div₀, hw_def, one_div, one_div, inv_inv, hvold]
    simp [pt7]
  -- the first-order relations
  have hmain : ∀ j, j = 2 ∨ j = 3 →
      red sh * red (aLit i j 1).1 + red th * red (aLit i j 2).1 + red wh * red (aLit i j 3).1 = 0 ∧
      red sh * red (aLit i j 1).2 + red th * red (aLit i j 2).2 + red wh * red (aLit i j 3).2 = 0 := by
    intro j hj
    have hc : orbCheck i j = true := by
      rcases hj with rfl | rfl
      · exact hchk.1
      · exact hchk.2
    unfold orbCheck orbCheckU at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, int7q] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hshape, hdec⟩, hP2⟩, hS0⟩, hS1⟩, hS2⟩, hS3⟩, ha1⟩, ha1'⟩, ha2⟩, ha2'⟩,
      ha3⟩, ha3'⟩ := hc
    obtain ⟨iL0, hL0⟩ := red_lin3 ish ith iwh ha1 ha2 ha3
    obtain ⟨iL1, hL1⟩ := red_lin3 ish ith iwh ha1' ha2' ha3'
    -- `U = 0` at `v`
    have hU := eval_substU v (j + 1) (tau0 i) (b0 i) hw0' hwnz o2 o3 o4 o5 (QH j) hshape
    rw [hvold, hQ j hj, mul_zero] at hU
    have hdecv := congrArg (QPoly.eval v) hdec
    rw [QPoly.eval_sub, QPoly.eval_nil, sub_eq_zero, hU] at hdecv
    simp only [decomp, linX, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var,
      QPoly.eval_const, QPoly.eval_smul, v2, v3, v4, v5, v6] at hdecv
    generalize hE : QPoly.eval v (phiQ i) = E at hdecv
    generalize hS0e : QPoly.eval v (Slit i j 0) = S0 at hdecv
    generalize hS1e : QPoly.eval v (Slit i j 1) = S1 at hdecv
    generalize hS2e : QPoly.eval v (Slit i j 2) = S2 at hdecv
    generalize hS3e : QPoly.eval v (Slit i j 3) = S3 at hdecv
    generalize hP2e : QPoly.eval v (hiPart (substU (j + 1) (tau0 i) (b0 i) (QH j))) = P2 at hdecv
    -- the bounds
    have nE : ‖E‖ ≤ ‖(ρ : ℚ_[7])‖ * 7⁻¹ := by
      rw [← hE]
      exact (he v v2).trans
        (mul_le_mul_of_nonneg_right (by rw [← hs_def]; exact hsρ) (by norm_num))
    have nE1 : ‖E‖ ≤ 7⁻¹ := nE.trans (by nlinarith)
    have nS0 : ‖S0‖ ≤ 1 := by rw [← hS0e]; exact norm_eval_le_one hvle _ hS0
    have nS1 : ‖S1‖ ≤ 1 := by rw [← hS1e]; exact norm_eval_le_one hvle _ hS1
    have nS2 : ‖S2‖ ≤ 1 := by rw [← hS2e]; exact norm_eval_le_one hvle _ hS2
    have nS3 : ‖S3‖ ≤ 1 := by rw [← hS3e]; exact norm_eval_le_one hvle _ hS3
    have nP2 : ‖P2‖ ≤ 1 := by rw [← hP2e]; exact norm_eval_le_one hvle _ hP2
    have nρC : ‖algebraMap ℚ C7 ρ‖ = ‖(ρ : ℚ_[7])‖ := norm_qC ρ
    have nshC : ‖algebraMap ℚ C7 sh‖ ≤ 1 := norm_qC_le ish
    have nthC : ‖algebraMap ℚ C7 th‖ ≤ 1 := norm_qC_le ith
    have nwhC : ‖algebraMap ℚ C7 wh‖ ≤ 1 := norm_qC_le iwh
    have key : algebraMap ℚ C7 ρ *
        (algebraMap ℚ C7 (sh * (aLit i j 1).1 + th * (aLit i j 2).1 + wh * (aLit i j 3).1) +
          algebraMap ℚ C7 (sh * (aLit i j 1).2 + th * (aLit i j 2).2 + wh * (aLit i j 3).2) * z) =
        -(E * S0 + algebraMap ℚ C7 ρ * E * (algebraMap ℚ C7 sh * S1 + algebraMap ℚ C7 th * S2 +
          algebraMap ℚ C7 wh * S3) + algebraMap ℚ C7 ρ ^ 2 * P2) := by
      simp only [map_add, map_mul]
      linear_combination (-1 : C7) * hdecv
    -- `‖ρ (L₀ + L₁ z)‖ ≤ ‖ρ‖/7`
    have b1 : ‖E * S0‖ ≤ ‖(ρ : ℚ_[7])‖ * 7⁻¹ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) nS0).trans nE
    have hin : ‖algebraMap ℚ C7 sh * S1 + algebraMap ℚ C7 th * S2 + algebraMap ℚ C7 wh * S3‖ ≤ 1 :=
      nle_add (nle_add (by rw [norm_mul]; exact mul_le_one₀ nshC (norm_nonneg _) nS1)
        (by rw [norm_mul]; exact mul_le_one₀ nthC (norm_nonneg _) nS2))
        (by rw [norm_mul]; exact mul_le_one₀ nwhC (norm_nonneg _) nS3)
    have b2 : ‖algebraMap ℚ C7 ρ * E * (algebraMap ℚ C7 sh * S1 + algebraMap ℚ C7 th * S2 +
        algebraMap ℚ C7 wh * S3)‖ ≤ ‖(ρ : ℚ_[7])‖ * 7⁻¹ := by
      rw [norm_mul, norm_mul, nρC]
      calc ‖(ρ : ℚ_[7])‖ * ‖E‖ * ‖algebraMap ℚ C7 sh * S1 + algebraMap ℚ C7 th * S2 +
            algebraMap ℚ C7 wh * S3‖ ≤ ‖(ρ : ℚ_[7])‖ * 7⁻¹ * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left nE1 (norm_nonneg _)) hin (norm_nonneg _)
            positivity
        _ = ‖(ρ : ℚ_[7])‖ * 7⁻¹ := mul_one _
    have b3 : ‖algebraMap ℚ C7 ρ ^ 2 * P2‖ ≤ ‖(ρ : ℚ_[7])‖ * 7⁻¹ := by
      rw [norm_mul, norm_pow, nρC]
      calc ‖(ρ : ℚ_[7])‖ ^ 2 * ‖P2‖ ≤ ‖(ρ : ℚ_[7])‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left nP2 (by positivity)
        _ = ‖(ρ : ℚ_[7])‖ * ‖(ρ : ℚ_[7])‖ := by ring
        _ ≤ ‖(ρ : ℚ_[7])‖ * 7⁻¹ := mul_le_mul_of_nonneg_left hρ7 (norm_nonneg _)
    have hbound : ‖algebraMap ℚ C7 ρ *
        (algebraMap ℚ C7 (sh * (aLit i j 1).1 + th * (aLit i j 2).1 + wh * (aLit i j 3).1) +
          algebraMap ℚ C7 (sh * (aLit i j 1).2 + th * (aLit i j 2).2 + wh * (aLit i j 3).2) * z)‖ ≤
        ‖(ρ : ℚ_[7])‖ * 7⁻¹ := by
      rw [key, norm_neg]
      exact nle_add (nle_add b1 b2) b3
    rw [norm_mul, nρC] at hbound
    have h7 := le_of_mul_le_mul_left hbound hρpos
    have hlt := lt_of_le_of_lt h7 (by norm_num : (7⁻¹ : ℝ) < 1)
    obtain ⟨hn0, hn1⟩ := abz hz hnotF iL0 iL1 hlt
    refine ⟨?_, ?_⟩
    · rw [← hL0]
      exact red_eq_zero_of_norm_lt hn0
    · rw [← hL1]
      exact red_eq_zero_of_norm_lt hn1
  -- the residue equations
  obtain ⟨e1, e2⟩ := hmain 2 (Or.inl rfl)
  obtain ⟨e3, e4⟩ := hmain 3 (Or.inr rfl)
  obtain ⟨z1, z2, z3⟩ := lin_check i hi (red sh) (red th) (red wh) e1 e2 e3 e4
  have hred1 : red (1 : ℚ) = 1 := by native_decide
  rcases hpiv with h | h | h
  · rw [h, hred1] at z1
    exact absurd z1 (by decide)
  · rw [h, hred1] at z2
    exact absurd z2 (by decide)
  · rw [h, hred1] at z3
    exact absurd z3 (by decide)

/-! ## Integer polynomials from coefficient lists -/

/-- `a₀ + a₁ X + a₂ X² + …` over `ℤ`. -/
noncomputable def zPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => Polynomial.C a + X * zPoly l

theorem map_zPoly7 (l : List ℤ) :
    (zPoly l).map (Int.castRingHom (ZMod 7)) = toPoly (l.map fun a : ℤ => (a : ZMod 7)) := by
  induction l with
  | nil => simp [zPoly]
  | cons a l ih =>
    simp only [zPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      ih, List.map_cons, toPoly_cons, Int.coe_castRingHom]

theorem eval_zPoly_kappa (x : κ7) (l : List ℤ) :
    ((zPoly l).map (Int.castRingHom κ7)).eval x =
      l.foldr (fun (a : ℤ) (acc : κ7) => (a : κ7) + x * acc) 0 := by
  induction l with
  | nil => simp [zPoly]
  | cons a l ih =>
    simp only [zPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X, ih, List.foldr_cons, Int.coe_castRingHom]

theorem aeval_zPoly (z : C7) (l : List ℤ) :
    aeval z (zPoly l) = l.foldr (fun (a : ℤ) (acc : C7) => (a : C7) + z * acc) 0 := by
  induction l with
  | nil => simp [zPoly]
  | cons a l ih =>
    simp only [zPoly, map_add, map_mul, aeval_C, aeval_X, ih, List.foldr_cons, algebraMap_int_eq,
      Int.coe_castRingHom]

theorem toPoly_quadZ (c1 c0 : ℤ) :
    toPoly ([c0, c1, 1].map fun a : ℤ => (a : ZMod 7)) =
      X ^ 2 + Polynomial.C ((c1 : ℤ) : ZMod 7) * X + Polynomial.C ((c0 : ℤ) : ZMod 7) := by
  simp only [List.map_cons, List.map_nil, toPoly_cons, toPoly_nil, Int.cast_one, map_one,
    mul_zero, add_zero]
  ring

/-- `μ̄ = φ̄ ψ̄²` on the first orbit. -/
theorem fac1 : toPoly (orbTarget 1) = toPoly ([-1, -1, 1].map fun a : ℤ => (a : ZMod 7)) *
    toPoly ([-1, 3, 1].map fun a : ℤ => (a : ZMod 7)) ^ 2 := by
  rw [← toPoly_fpow, ← toPoly_fmul]
  exact toPoly_eq_of_feq (by native_decide)

/-- `μ̄ = φ̄ ψ̄²` on the second orbit. -/
theorem fac2 : toPoly (orbTarget 2) = toPoly ([-1, 1, 1].map fun a : ℤ => (a : ZMod 7)) *
    toPoly ([-1, -3, 1].map fun a : ℤ => (a : ZMod 7)) ^ 2 := by
  rw [← toPoly_fpow, ← toPoly_fmul]
  exact toPoly_eq_of_feq (by native_decide)

/-- `φ̄` has no root in `𝔽₇`. -/
theorem hnF1 : ∀ r : ZMod 7, r ^ 2 + ((-1 : ℤ) : ZMod 7) * r + ((-1 : ℤ) : ZMod 7) ≠ 0 := by
  native_decide

theorem hnF2 : ∀ r : ZMod 7, r ^ 2 + ((1 : ℤ) : ZMod 7) * r + ((-1 : ℤ) : ZMod 7) ≠ 0 := by
  native_decide

theorem facts_orb1 :
    ¬ 7 ∣ (tau0 1).den ∧ red (tau0 1) = 5 ∧ ¬ 7 ∣ (b0 1).den ∧ red (b0 1) = 1 := by
  native_decide

theorem facts_orb2 :
    ¬ 7 ∣ (tau0 2).den ∧ red (tau0 2) = 4 ∧ ¬ 7 ∣ (b0 2).den ∧ red (b0 2) = 3 := by
  native_decide

theorem not_res_of_quad {x : κ7} {c1 c0 : ℤ}
    (hx : x ^ 2 + ((c1 : ℤ) : κ7) * x + ((c0 : ℤ) : κ7) = 0)
    (hF : ∀ r : ZMod 7, r ^ 2 + ((c1 : ℤ) : ZMod 7) * r + ((c0 : ℤ) : ZMod 7) ≠ 0)
    (r : ZMod 7) : x ≠ φκ r := by
  rintro rfl
  apply hF r
  apply φκ.injective
  rw [map_zero, map_add, map_add, map_mul, map_pow, map_intCast, map_intCast]
  exact hx

theorem four_ne_zero_kappa : (4 : κ7) ≠ 0 := by
  have h : ((4 : ℕ) : κ7) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff κ7 7]
    norm_num
  exact_mod_cast h

/-- The Nahm relation at a root of `μ`. -/
theorem rel_at_root {Xv : ℝ} (hint : IsIntegral ℤ Xv) {z : C7}
    (hz : aeval z (minpoly ℤ Xv) = 0) {m n : ℕ}
    (hrel : (1 - Xv) ^ n = Xv ^ m * (1 + Xv) ^ n) :
    (1 - z) ^ n = z ^ m * (1 + z) ^ n := by
  have hP : aeval Xv ((1 - X) ^ n - X ^ m * (1 + X) ^ n : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, map_mul, map_add, map_one, aeval_X]
    rw [hrel, sub_self]
  have h := aeval_eq_zero_of_minpoly hint hz hP
  simp only [map_sub, map_pow, map_mul, map_add, map_one, aeval_X] at h
  exact sub_eq_zero.mp h

/-- `z¹⁶ ≡ 1` to first order. -/
theorem norm_z16 {z : C7} {x : κ7} (hRK : RK x z) {Φ Q R : ℤ[X]}
    (hid : (X ^ 16 - 1 : ℤ[X]) = Φ * Q + 7 * R) (hΦ : ‖aeval z Φ‖ ≤ 7⁻¹) :
    ‖z ^ 16 - 1‖ ≤ 7⁻¹ := by
  have e := congrArg (aeval z) hid
  simp only [map_sub, map_pow, aeval_X, map_one, map_add, map_mul, map_ofNat] at e
  rw [e]
  refine nle_add ?_ (norm_seven_mul_le _ (RK_aeval_int hRK R).norm_le)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (RK_aeval_int hRK Q).norm_le).trans hΦ

theorem hid1 : (X ^ 16 - 1 : ℤ[X]) = zPoly [-1, -1, 1] *
    (X ^ 14 + X ^ 13 + 2 * X ^ 12 + 3 * X ^ 11 + 5 * X ^ 10 + 8 * X ^ 9 + 13 * X ^ 8 +
      21 * X ^ 7 + 34 * X ^ 6 + 55 * X ^ 5 + 89 * X ^ 4 + 144 * X ^ 3 + 233 * X ^ 2 +
        377 * X + 610) + 7 * (141 * X + 87) := by
  simp only [zPoly, map_neg, map_one, mul_zero, add_zero]
  ring

theorem hid2 : (X ^ 16 - 1 : ℤ[X]) = zPoly [-1, 1, 1] *
    (X ^ 14 - X ^ 13 + 2 * X ^ 12 - 3 * X ^ 11 + 5 * X ^ 10 - 8 * X ^ 9 + 13 * X ^ 8 -
      21 * X ^ 7 + 34 * X ^ 6 - 55 * X ^ 5 + 89 * X ^ 4 - 144 * X ^ 3 + 233 * X ^ 2 -
        377 * X + 610) + 7 * (87 - 141 * X) := by
  simp only [zPoly, map_neg, map_one, mul_zero, add_zero]
  ring

theorem aeval_phi1 (z : C7) : aeval z (zPoly [-1, -1, 1]) = z ^ 2 - z - 1 := by
  rw [aeval_zPoly]
  simp only [List.foldr_cons, List.foldr_nil]
  push_cast
  ring

theorem aeval_phi2 (z : C7) : aeval z (zPoly [-1, 1, 1]) = z ^ 2 + z - 1 := by
  rw [aeval_zPoly]
  simp only [List.foldr_cons, List.foldr_nil]
  push_cast
  ring

theorem eval_phiQ1 (v : ℕ → C7) : QPoly.eval v (phiQ 1) = v 2 ^ 2 - v 2 - 1 := by
  rw [phiQ, if_pos rfl]
  simp only [QPoly.eval_add, QPoly.eval_pow, QPoly.eval_var, QPoly.eval_sub, QPoly.eval_neg,
    QPoly.eval_const, map_one]
  ring

theorem eval_phiQ2 (v : ℕ → C7) : QPoly.eval v (phiQ 2) = v 2 ^ 2 + v 2 - 1 := by
  rw [phiQ, if_neg (by norm_num)]
  simp only [QPoly.eval_add, QPoly.eval_pow, QPoly.eval_var, QPoly.eval_sub, QPoly.eval_const,
    map_one]
  ring

/-! ## The defect `‖φ(z)‖ ≤ ‖τ - τ₀‖/7` -/

/-- Orbit `1`: `A = z³ (z - 1)/(1 + z) = 1 + φ(z)(z² + 1)/(1 + z)` and `Aⁿ = (-1)ⁿ z^{m + 3n}`. -/
theorem e_bound1 {z : C7} {m n : ℕ} (hn7 : ¬ 7 ∣ n) (hrelz : (1 - z) ^ n = z ^ m * (1 + z) ^ n)
    (h1pz : ‖1 + z‖ = 1) (hz2 : ‖z ^ 2 + 1‖ = 1) (hφ : ‖z ^ 2 - z - 1‖ ≤ 7⁻¹)
    (hu : ‖z ^ 16 - 1‖ ≤ 7⁻¹) :
    ‖z ^ 2 - z - 1‖ ≤ ‖((m + 3 * n : ℕ) : C7)‖ * 7⁻¹ := by
  have h1z : (1 + z) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1pz
    exact zero_ne_one h1pz
  obtain ⟨A, hA⟩ : ∃ A : C7, A = z ^ 3 * (z - 1) / (1 + z) := ⟨_, rfl⟩
  have hA1 : A * (1 + z) = z ^ 3 * (z - 1) := by
    rw [hA]
    exact div_mul_cancel₀ _ h1z
  have hAm : (A - 1) * (1 + z) = (z ^ 2 - z - 1) * (z ^ 2 + 1) := by
    rw [sub_mul, hA1]
    ring
  have nA : ‖A - 1‖ = ‖z ^ 2 - z - 1‖ := by
    have h := congrArg norm hAm
    rw [norm_mul, norm_mul, h1pz, hz2, mul_one, mul_one] at h
    exact h
  have hAn : A ^ n = (-1) ^ n * z ^ (m + 3 * n) := by
    have key : A ^ n * (1 + z) ^ n = (-1) ^ n * z ^ (m + 3 * n) * (1 + z) ^ n := by
      rw [← mul_pow A (1 + z) n, hA1, mul_pow, show z - 1 = -(1 - z) by ring,
        neg_pow (1 - z) n, hrelz]
      ring
    exact mul_right_cancel₀ (pow_ne_zero n h1z) key
  have hneg : ((-1 : C7) ^ n) ^ 32 = 1 := by
    rw [← pow_mul, mul_comm n 32, pow_mul]
    norm_num
  have hP : (1 + (A - 1)) ^ (32 * n) = (1 + (z ^ 16 - 1)) ^ (2 * (m + 3 * n)) := by
    rw [show 1 + (A - 1) = A by ring, show (1 : C7) + (z ^ 16 - 1) = z ^ 16 by ring,
      mul_comm 32 n, pow_mul, hAn, mul_pow, hneg, one_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have h7 : ¬ 7 ∣ 32 * n := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_seven).mp h with h | h
    · norm_num at h
    · exact hn7 h
  have hb := key_bound1 (by rw [nA]; exact hφ) hu h7 hP
  rw [nA, Nat.cast_mul, norm_mul, C7.norm_natCast_eq_one (N := 2) (by norm_num), one_mul] at hb
  exact hb

/-- Orbit `2`: `A = z³ (z + 1)/(1 - z) = 1 + φ(z)(z² + 1)/(1 - z)` and `Aⁿ zᵐ = z^{3n}`. -/
theorem e_bound2 {z : C7} {m n : ℕ} (hn7 : ¬ 7 ∣ n) (hrelz : (1 - z) ^ n = z ^ m * (1 + z) ^ n)
    (h1pz : ‖1 + z‖ = 1) (h1mz : ‖1 - z‖ = 1) (hz1 : ‖z‖ = 1) (hz2 : ‖z ^ 2 + 1‖ = 1)
    (hφ : ‖z ^ 2 + z - 1‖ ≤ 7⁻¹) (hu : ‖z ^ 16 - 1‖ ≤ 7⁻¹) :
    ‖z ^ 2 + z - 1‖ ≤ ‖(m : C7) - 3 * n‖ * 7⁻¹ := by
  have ne_of_norm : ∀ w : C7, ‖w‖ = 1 → w ≠ 0 := fun w hw h0 => by
    rw [h0, norm_zero] at hw
    exact zero_ne_one hw
  have h1z := ne_of_norm _ h1pz
  have h1mz0 := ne_of_norm _ h1mz
  have hz0 := ne_of_norm _ hz1
  obtain ⟨A, hA⟩ : ∃ A : C7, A = z ^ 3 * (z + 1) / (1 - z) := ⟨_, rfl⟩
  have hA1 : A * (1 - z) = z ^ 3 * (z + 1) := by
    rw [hA]
    exact div_mul_cancel₀ _ h1mz0
  have hAm : (A - 1) * (1 - z) = (z ^ 2 + z - 1) * (z ^ 2 + 1) := by
    rw [sub_mul, hA1]
    ring
  have nA : ‖A - 1‖ = ‖z ^ 2 + z - 1‖ := by
    have h := congrArg norm hAm
    rw [norm_mul, norm_mul, h1mz, hz2, mul_one, mul_one] at h
    exact h
  have hAn : A ^ n * z ^ m = z ^ (3 * n) := by
    have key : A ^ n * z ^ m * (1 + z) ^ n = z ^ (3 * n) * (1 + z) ^ n := by
      calc A ^ n * z ^ m * (1 + z) ^ n = A ^ n * (z ^ m * (1 + z) ^ n) := by ring
        _ = A ^ n * (1 - z) ^ n := by rw [hrelz]
        _ = (A * (1 - z)) ^ n := by rw [mul_pow]
        _ = (z ^ 3 * (z + 1)) ^ n := by rw [hA1]
        _ = z ^ (3 * n) * (1 + z) ^ n := by rw [mul_pow, ← pow_mul, add_comm z 1]
    exact mul_right_cancel₀ (pow_ne_zero n h1z) key
  have h7 : ¬ 7 ∣ 16 * n := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_seven).mp h with h | h
    · norm_num at h
    · exact hn7 h
  rcases le_or_gt m (3 * n) with hle | hlt
  · -- `Aⁿ = z^{3n - m}`
    obtain ⟨k, hk⟩ : ∃ k, 3 * n = m + k := ⟨3 * n - m, by omega⟩
    have hAk : A ^ n = z ^ k := by
      have h2 : A ^ n * z ^ m = z ^ k * z ^ m := by
        rw [hAn, hk, pow_add]
        ring
      exact mul_right_cancel₀ (pow_ne_zero m hz0) h2
    have hP : (1 + (A - 1)) ^ (16 * n) = (1 + (z ^ 16 - 1)) ^ k := by
      rw [show 1 + (A - 1) = A by ring, show (1 : C7) + (z ^ 16 - 1) = z ^ 16 by ring,
        mul_comm 16 n, pow_mul, hAk, ← pow_mul, ← pow_mul, mul_comm k 16]
    have hb := key_bound1 (by rw [nA]; exact hφ) hu h7 hP
    rw [nA] at hb
    have hk' : ((k : ℕ) : C7) = -((m : C7) - 3 * n) := by
      have h3 := congrArg (Nat.cast : ℕ → C7) hk
      push_cast at h3
      linear_combination (-1 : C7) * h3
    rwa [hk', norm_neg] at hb
  · -- `Aⁿ z^{m - 3n} = 1`
    obtain ⟨k, hk⟩ : ∃ k, m = 3 * n + k := ⟨m - 3 * n, by omega⟩
    have hAk : A ^ n * z ^ k = 1 := by
      have h2 : A ^ n * z ^ k * z ^ (3 * n) = 1 * z ^ (3 * n) := by
        calc A ^ n * z ^ k * z ^ (3 * n) = A ^ n * z ^ (3 * n + k) := by
              rw [pow_add]
              ring
          _ = A ^ n * z ^ m := by rw [hk]
          _ = 1 * z ^ (3 * n) := by rw [hAn, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero (3 * n) hz0) h2
    have hP : (1 + (A - 1)) ^ (16 * n) * (1 + (z ^ 16 - 1)) ^ k = 1 := by
      rw [show 1 + (A - 1) = A by ring, show (1 : C7) + (z ^ 16 - 1) = z ^ 16 by ring,
        mul_comm 16 n, pow_mul, ← pow_mul z 16 k, mul_comm 16 k, pow_mul z k 16, ← mul_pow, hAk,
        one_pow]
    have hb := key_bound2 (by rw [nA]; exact hφ) hu h7 hP
    rw [nA] at hb
    have hk' : ((k : ℕ) : C7) = (m : C7) - 3 * n := by
      have h3 := congrArg (Nat.cast : ℕ → C7) hk
      push_cast at h3
      linear_combination (-1 : C7) * h3
    rwa [hk'] at hb

theorem cast_orb1 {τ : ℚ} {m n : ℕ} (hm : (m : ℚ) = (τ - 1) * n) (hn : ¬ 7 ∣ n) :
    ‖((m + 3 * n : ℕ) : C7)‖ = ‖((τ - tau0 1 : ℚ) : ℚ_[7])‖ := by
  have hcop : Nat.Coprime 7 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hn
  have e2 : ((m + 3 * n : ℕ) : ℚ) = (n : ℚ) * (τ - tau0 1) := by
    rw [show tau0 1 = -2 from if_pos rfl]
    push_cast
    rw [hm]
    ring
  rw [← map_natCast (algebraMap ℚ C7), e2, map_mul, norm_mul, map_natCast,
    C7.norm_natCast_eq_one hcop, one_mul, norm_qC]

theorem cast_orb2 {τ : ℚ} {m n : ℕ} (hm : (m : ℚ) = (τ - 1) * n) (hn : ¬ 7 ∣ n) :
    ‖(m : C7) - 3 * n‖ = ‖((τ - tau0 2 : ℚ) : ℚ_[7])‖ := by
  have hcop : Nat.Coprime 7 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hn
  have e1 : (m : C7) - 3 * n = algebraMap ℚ C7 ((n : ℚ) * (τ - tau0 2)) := by
    have e2 : (n : ℚ) * (τ - tau0 2) = (m : ℚ) - 3 * n := by
      rw [show tau0 2 = 4 from if_neg (by norm_num), hm]
      ring
    rw [e2, map_sub, map_mul, map_natCast, map_natCast, map_ofNat]
  rw [e1, map_mul, norm_mul, map_natCast, C7.norm_natCast_eq_one hcop, one_mul, norm_qC]

/-! ## The two orbits -/

theorem orb_hQ {τ B C : ℚ} {Xv : ℝ} (hint : IsIntegral ℤ Xv) {z : C7}
    (hz : aeval z (minpoly ℤ Xv) = 0)
    (hQ2 : aeval Xv (spec id (ptT τ B C) Q2Hlit) = 0)
    (hQ3 : aeval Xv (spec id (ptT τ B C) Q3Hlit) = 0) :
    ∀ j, j = 2 ∨ j = 3 → QPoly.eval
      (pt7 z (algebraMap ℚ C7 τ) (algebraMap ℚ C7 B) (algebraMap ℚ C7 C) 0) (QH j) = 0 := by
  intro j hj
  rcases hj with rfl | rfl
  · rw [show QH 2 = Q2Hlit from if_pos rfl, ← aeval_spec_pt7]
    exact aeval_eq_zero_of_minpoly hint hz hQ2
  · rw [show QH 3 = Q3Hlit from if_neg (by norm_num), ← aeval_spec_pt7]
    exact aeval_eq_zero_of_minpoly hint hz hQ3

/-- The scalars of the shift-pole chart near the base point. -/
theorem orb_scalars {τ B C : ℚ} (i : ℕ) (hτ7 : ¬ 7 ∣ τ.den) (hC7 : 7 ∣ C.den)
    (hBC7 : ¬ 7 ∣ (B / C).den) (hd1 : ¬ 7 ∣ (tau0 i).den) (hd2 : ¬ 7 ∣ (b0 i).den)
    (hτr : red τ = red (tau0 i)) (hbr : red (B / C) = red (b0 i)) :
    C ≠ 0 ∧ ‖((τ - tau0 i : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((B / C - b0 i : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((1 / C : ℚ) : ℚ_[7])‖ < 1 := by
  have hCn := one_lt_norm_of_dvd_den hC7
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hCn
    linarith
  refine ⟨hC0, norm_sub_lt_of_red hτ7 hd1 hτr, norm_sub_lt_of_red hBC7 hd2 hbr, ?_⟩
  rw [Rat.cast_div, Rat.cast_one, norm_div, norm_one]
  exact (div_lt_one (by linarith)).mpr hCn

theorem num_cast_of_lt {τ : ℚ} (hτ : 1 < τ) :
    (((τ - 1).num.toNat : ℕ) : ℚ) = (τ - 1) * ((τ - 1).den : ℚ) := by
  have hpos : 0 < (τ - 1).num := Rat.num_pos.mpr (by linarith)
  have h1 : (((τ - 1).num.toNat : ℕ) : ℚ) = ((τ - 1).num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  rw [h1]
  exact (Rat.mul_den_eq_num (τ - 1)).symm

theorem den_sub_one_of {τ : ℚ} (hτ7 : ¬ 7 ∣ τ.den) : ¬ 7 ∣ (τ - 1).den := by
  intro h7
  have hle : ‖((τ - 1 : ℚ) : ℚ_[7])‖ ≤ 1 := by
    rw [Rat.cast_sub, Rat.cast_one, sub_eq_add_neg]
    exact nadd_le (Padic.norm_rat_le_one hτ7) (by simp)
  exact not_dvd_den_of_norm hle h7

/-- **Orbit `1`** (`τ̄ = 5`, `B/C ≡ 1`). -/
theorem orb1 {τ B C : ℚ} {Xv : ℝ} (hτ : 1 < τ) (hint : IsIntegral ℤ Xv)
    (hrel : (1 - Xv) ^ (τ - 1).den = Xv ^ (τ - 1).num.toNat * (1 + Xv) ^ (τ - 1).den)
    (hQ2 : aeval Xv (spec id (ptT τ B C) Q2Hlit) = 0)
    (hQ3 : aeval Xv (spec id (ptT τ B C) Q3Hlit) = 0)
    (hτ7 : ¬ 7 ∣ τ.den) (hC7 : 7 ∣ C.den) (hBC7 : ¬ 7 ∣ (B / C).den)
    (hτr : red τ = 5) (hbr : red (B / C) = 1)
    (hμ : (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) = toPoly (orbTarget 1)) : False := by
  have hmon : (minpoly ℤ Xv).Monic := minpoly.monic hint
  obtain ⟨hd1, hr1, hd2, hr2⟩ := facts_orb1
  obtain ⟨hC0, hs, ht, hw⟩ :=
    orb_scalars 1 hτ7 hC7 hBC7 hd1 hd2 (hτr.trans hr1.symm) (hbr.trans hr2.symm)
  -- the root
  have hμ' : (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) =
      (X ^ 2 + Polynomial.C ((-1 : ℤ) : ZMod 7) * X + Polynomial.C ((-1 : ℤ) : ZMod 7)) *
        toPoly ([-1, 3, 1].map fun a : ℤ => (a : ZMod 7)) ^ 2 := by
    rw [hμ, fac1, toPoly_quadZ]
  obtain ⟨z, x, hz, hz1, hRK, hx⟩ := exists_root_phi (minpoly ℤ Xv) hmon (-1) (-1) _ hμ'
  have hx' : x ^ 2 - x - 1 = 0 := by
    have h := hx
    push_cast at h
    linear_combination h
  have hxr : ∀ k : ℤ, x ≠ (k : κ7) := fun k h =>
    not_res_of_quad hx hnF1 (k : ZMod 7) (by rw [map_intCast]; exact h)
  have hnotF : ∀ c : ℚ, ¬ 7 ∣ c.den → ¬ ‖z - algebraMap ℚ C7 c‖ < 1 := fun c hc hlt =>
    not_res_of_quad hx hnF1 (red c) (RK_unique hRK ((RK.rat hc).congr hlt))
  -- units
  have h1pz : ‖1 + z‖ = 1 := norm_eq_one_of_RK (RK.one.add hRK) fun h0 =>
    hxr (-1) (by push_cast; linear_combination h0)
  have hz2 : ‖z ^ 2 + 1‖ = 1 := norm_eq_one_of_RK ((hRK.pow 2).add RK.one) fun h0 =>
    hxr (-2) (by push_cast; linear_combination h0 - hx')
  -- Newton
  have hred : (minpoly ℤ Xv - zPoly [-1, -1, 1] * zPoly [-1, 3, 1] ^ 2).map
      (Int.castRingHom (ZMod 7)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, hμ, map_zPoly7, map_zPoly7,
      fac1, sub_self]
  have hΨ : ((zPoly [-1, 3, 1]).map (Int.castRingHom κ7)).eval x ≠ 0 := by
    rw [eval_zPoly_kappa]
    simp only [List.foldr_cons, List.foldr_nil]
    push_cast
    intro h0
    have h4 : (4 : κ7) * x = 0 := by linear_combination h0 - hx'
    rcases mul_eq_zero.mp h4 with h | h
    · exact four_ne_zero_kappa h
    · exact hxr 0 (by rw [h, Int.cast_zero])
  have hφ7 := newton hRK hz hred hΨ
  have hφ : ‖z ^ 2 - z - 1‖ ≤ 7⁻¹ := by
    rw [← aeval_phi1]
    exact hφ7
  have hu : ‖z ^ 16 - 1‖ ≤ 7⁻¹ := norm_z16 hRK hid1 hφ7
  -- the defect
  have hn7 := den_sub_one_of hτ7
  have hb := e_bound1 hn7 (rel_at_root hint hz hrel) h1pz hz2 hφ hu
  rw [cast_orb1 (num_cast_of_lt hτ) hn7] at hb
  have he : ∀ v : ℕ → C7, v 2 = z →
      ‖QPoly.eval v (phiQ 1)‖ ≤ ‖((τ - tau0 1 : ℚ) : ℚ_[7])‖ * 7⁻¹ := by
    intro v hv
    rw [eval_phiQ1, hv]
    exact hb
  exact lin_core 1 (Or.inl rfl) hz1 hnotF hC0 hs ht hw he (orb_hQ hint hz hQ2 hQ3)

/-- **Orbit `2`** (`τ̄ = 4`, `B/C ≡ 3`). -/
theorem orb2 {τ B C : ℚ} {Xv : ℝ} (hτ : 1 < τ) (hint : IsIntegral ℤ Xv)
    (hrel : (1 - Xv) ^ (τ - 1).den = Xv ^ (τ - 1).num.toNat * (1 + Xv) ^ (τ - 1).den)
    (hQ2 : aeval Xv (spec id (ptT τ B C) Q2Hlit) = 0)
    (hQ3 : aeval Xv (spec id (ptT τ B C) Q3Hlit) = 0)
    (hτ7 : ¬ 7 ∣ τ.den) (hC7 : 7 ∣ C.den) (hBC7 : ¬ 7 ∣ (B / C).den)
    (hτr : red τ = 4) (hbr : red (B / C) = 3)
    (hμ : (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) = toPoly (orbTarget 2)) : False := by
  have hmon : (minpoly ℤ Xv).Monic := minpoly.monic hint
  obtain ⟨hd1, hr1, hd2, hr2⟩ := facts_orb2
  obtain ⟨hC0, hs, ht, hw⟩ :=
    orb_scalars 2 hτ7 hC7 hBC7 hd1 hd2 (hτr.trans hr1.symm) (hbr.trans hr2.symm)
  -- the root
  have hμ' : (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) =
      (X ^ 2 + Polynomial.C ((1 : ℤ) : ZMod 7) * X + Polynomial.C ((-1 : ℤ) : ZMod 7)) *
        toPoly ([-1, -3, 1].map fun a : ℤ => (a : ZMod 7)) ^ 2 := by
    rw [hμ, fac2, toPoly_quadZ]
  obtain ⟨z, x, hz, hz1, hRK, hx⟩ := exists_root_phi (minpoly ℤ Xv) hmon 1 (-1) _ hμ'
  have hx' : x ^ 2 + x - 1 = 0 := by
    have h := hx
    push_cast at h
    linear_combination h
  have hxr : ∀ k : ℤ, x ≠ (k : κ7) := fun k h =>
    not_res_of_quad hx hnF2 (k : ZMod 7) (by rw [map_intCast]; exact h)
  have hnotF : ∀ c : ℚ, ¬ 7 ∣ c.den → ¬ ‖z - algebraMap ℚ C7 c‖ < 1 := fun c hc hlt =>
    not_res_of_quad hx hnF2 (red c) (RK_unique hRK ((RK.rat hc).congr hlt))
  -- units
  have h1pz : ‖1 + z‖ = 1 := norm_eq_one_of_RK (RK.one.add hRK) fun h0 =>
    hxr (-1) (by push_cast; linear_combination h0)
  have h1mz : ‖1 - z‖ = 1 := norm_eq_one_of_RK (RK.one.sub hRK) fun h0 =>
    hxr 1 (by push_cast; linear_combination -h0)
  have hzn : ‖z‖ = 1 := norm_eq_one_of_RK hRK fun h0 =>
    hxr 0 (by rw [h0, Int.cast_zero])
  have hz2 : ‖z ^ 2 + 1‖ = 1 := norm_eq_one_of_RK ((hRK.pow 2).add RK.one) fun h0 =>
    hxr 2 (by push_cast; linear_combination hx' - h0)
  -- Newton
  have hred : (minpoly ℤ Xv - zPoly [-1, 1, 1] * zPoly [-1, -3, 1] ^ 2).map
      (Int.castRingHom (ZMod 7)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, hμ, map_zPoly7, map_zPoly7,
      fac2, sub_self]
  have hΨ : ((zPoly [-1, -3, 1]).map (Int.castRingHom κ7)).eval x ≠ 0 := by
    rw [eval_zPoly_kappa]
    simp only [List.foldr_cons, List.foldr_nil]
    push_cast
    intro h0
    have h4 : (4 : κ7) * x = 0 := by linear_combination hx' - h0
    rcases mul_eq_zero.mp h4 with h | h
    · exact four_ne_zero_kappa h
    · exact hxr 0 (by rw [h, Int.cast_zero])
  have hφ7 := newton hRK hz hred hΨ
  have hφ : ‖z ^ 2 + z - 1‖ ≤ 7⁻¹ := by
    rw [← aeval_phi2]
    exact hφ7
  have hu : ‖z ^ 16 - 1‖ ≤ 7⁻¹ := norm_z16 hRK hid2 hφ7
  -- the defect
  have hn7 := den_sub_one_of hτ7
  have hb := e_bound2 hn7 (rel_at_root hint hz hrel) h1pz h1mz hzn hz2 hφ hu
  rw [cast_orb2 (num_cast_of_lt hτ) hn7] at hb
  have he : ∀ v : ℕ → C7, v 2 = z →
      ‖QPoly.eval v (phiQ 2)‖ ≤ ‖((τ - tau0 2 : ℚ) : ℚ_[7])‖ * 7⁻¹ := by
    intro v hv
    rw [eval_phiQ2, hv]
    exact hb
  exact lin_core 2 (Or.inr rfl) hz1 hnotF hC0 hs ht hw he (orb_hQ hint hz hQ2 hQ3)

/-- **The orbit classes do not occur.** -/
theorem orbFalse : OrbFalse := by
  unfold OrbFalse
  intro τ B C Xv i hτ hint hrel hQ2 hQ3 hτ7 hC7 hBC7 horb hμ
  rcases horb with ⟨rfl, hτr, hbr⟩ | ⟨rfl, hτr, hbr⟩
  · exact orb1 hτ hint hrel hQ2 hQ3 hτ7 hC7 hBC7 hτr hbr hμ
  · exact orb2 hτ hint hrel hQ2 hQ3 hτ7 hC7 hBC7 hτr hbr hμ

end FamilyH

end NahmDR
