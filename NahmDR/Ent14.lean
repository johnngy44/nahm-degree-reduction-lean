import NahmDR.Cen14JSem

/-!
# The census at a centre: the residue homs, the facts and discreteness (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
A census entry `E` of a regular matrix residue `M` is a monic factor `X^f + m_{f-1}X^{f-1} + … + m₀`
of `q̄` (`f = 1, 2, 3`). For an exact root `θO ∈ ℂ₇` of its integer lift (`mev E.m θO = 0`) the
residue ring `S` of the census maps to `Rk 1` with `θ ↦ θO` (`ιk 1`, `qhom1`, `chom`). This file
turns `Cen14J.matOK M = true` into statements about `ℂ₇` (`CentreSem`, `centreSem_of`):

* `cq`, `cdq`: `‖q(θO)‖ ≤ 1/7`, `‖q'(θO)‖ = 1` (`centreOK`);
* `disc`: every element of `ℚ⟮θO⟯` is `0` or has norm in `7^ℤ` (the max-norm on the basis
  `1, θO, θO²`, from `fieldOK`: every nonzero residue is a unit);
* `cfg`: at an exact root `H` of `q` with `‖H - θO‖ ≤ 1/7`, for every shift residue: the facts
  (F1)–(F6), the negation of Proposition 14.7, the `H₂` dichotomy, and the exclusion of the
  support for the residues `r'` with a set bit (Proposition 14.8).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J
  NahmDR.Cfg14

namespace NahmDR.Ent14

/-! ## Rational norms -/

theorem rat_norm_zpow {c : ℚ} (hc : c ≠ 0) : ∃ k : ℤ, ‖(c : C7)‖ = 7 ^ k := by
  have h0 : (c : ℚ_[7]) ≠ 0 := by exact_mod_cast hc
  refine ⟨-(c : ℚ_[7]).valuation, ?_⟩
  rw [← map_ratCast ιQ c, norm_ιQ, Padic.norm_eq_zpow_neg_valuation h0]
  norm_num

theorem rat_lt_one {c : ℚ} (h : ‖(c : C7)‖ < 1) : ‖(c : C7)‖ ≤ 7⁻¹ := by
  by_cases hc : c = 0
  · rw [hc, Rat.cast_zero, norm_zero]
    norm_num
  obtain ⟨k, hk⟩ := rat_norm_zpow hc
  rw [hk] at h ⊢
  have hk1 : k < 0 := by
    by_contra hk0
    push_neg at hk0
    have := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 7) hk0
    linarith
  calc (7 : ℝ) ^ k ≤ 7 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 7⁻¹ := by norm_num

theorem coprime_seven {n : ℕ} (hn : n < 7) (h0 : n ≠ 0) : Nat.Coprime 7 n := by
  interval_cases n <;> first | exact absurd rfl h0 | decide

/-- **The residue of an integral rational.** -/
theorem rat_res {c : ℚ} (h : ‖(c : C7)‖ ≤ 1) :
    ∃ n : ℕ, n < 7 ∧ Rg (ιk 1) (n : F7) (c : C7) ∧ (n = 0 ↔ ‖(c : C7)‖ < 1) := by
  obtain ⟨n, hn, hc⟩ := UCap.exists_res h
  have hsmall : ‖(c : C7) - (n : C7)‖ ≤ 7⁻¹ := by
    have e : (c : C7) - (n : C7) = ((c - n : ℚ) : C7) := by rw [Rat.cast_sub, Rat.cast_natCast]
    rw [e] at hc ⊢
    exact rat_lt_one hc
  refine ⟨n, hn, ⟨⟨(c : C7), mem_O7.mpr h⟩, rfl, ?_⟩, ?_⟩
  · have e : πk 1 (⟨(c : C7), mem_O7.mpr h⟩ : O7) = πk 1 (n : O7) := by
      rw [πk_eq]
      simpa using hsmall
    rw [e, map_natCast, map_natCast]
  · constructor
    · rintro rfl
      have e := hsmall
      rw [Nat.cast_zero, sub_zero] at e
      linarith [(by norm_num : (7 : ℝ)⁻¹ < 1)]
    · intro hlt
      by_contra hn0
      have n1 : ‖(n : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (coprime_seven hn hn0)
      have e : (n : C7) = (c : C7) - ((c : C7) - (n : C7)) := by ring
      have h2 : ‖(n : C7)‖ < 1 := by
        rw [e]
        exact Val14.nlt_sub hlt (lt_of_le_of_lt hsmall (by norm_num))
      rw [n1] at h2
      exact lt_irrefl _ h2

/-- A rational close to a digit has that residue. -/
theorem rat_res_of_close {c : ℚ} {n : ℕ} (h : ‖(c : C7) - (n : C7)‖ < 1) :
    Rg (ιk 1) (n : F7) (c : C7) := by
  have hsmall : ‖(c : C7) - (n : C7)‖ ≤ 7⁻¹ := by
    have e : (c : C7) - (n : C7) = ((c - n : ℚ) : C7) := by rw [Rat.cast_sub, Rat.cast_natCast]
    rw [e] at h ⊢
    exact rat_lt_one h
  have hc1 : ‖(c : C7)‖ ≤ 1 := by
    have e : (c : C7) = ((c : C7) - (n : C7)) + (n : C7) := by ring
    rw [e]
    exact nle_add (hsmall.trans (by norm_num)) (norm_nat_le n)
  refine ⟨⟨(c : C7), mem_O7.mpr hc1⟩, rfl, ?_⟩
  have e : πk 1 (⟨(c : C7), mem_O7.mpr hc1⟩ : O7) = πk 1 (n : O7) := by
    rw [πk_eq]
    simpa using hsmall
  rw [e, map_natCast, map_natCast]

/-! ## Monic factors -/

/-- `Σ cᵢ xⁱ`. -/
def pv : List ℕ → C7 → C7
  | [], _ => 0
  | c :: l, x => (c : C7) + x * pv l x

/-- The monic polynomial `X^f + Σ cᵢ Xⁱ` (`f` the length of `m`). -/
def mev (m : List ℕ) (x : C7) : C7 := x ^ m.length + pv m x

theorem mev1 {m0 : ℕ} {x : C7} (h : mev [m0] x = 0) : x = -(m0 : C7) := by
  have e : mev [m0] x = x ^ 1 + ((m0 : C7) + x * 0) := rfl
  rw [e] at h
  linear_combination h

theorem mev2 {m0 m1 : ℕ} {x : C7} (h : mev [m0, m1] x = 0) :
    x ^ 2 = -(m0 : C7) - (m1 : C7) * x := by
  have e : mev [m0, m1] x = x ^ 2 + ((m0 : C7) + x * ((m1 : C7) + x * 0)) := rfl
  rw [e] at h
  linear_combination h

theorem mev3 {m0 m1 m2 : ℕ} {x : C7} (h : mev [m0, m1, m2] x = 0) :
    x ^ 3 = -(m0 : C7) - (m1 : C7) * x - (m2 : C7) * x ^ 2 := by
  have e : mev [m0, m1, m2] x =
      x ^ 3 + ((m0 : C7) + x * ((m1 : C7) + x * ((m2 : C7) + x * 0))) := rfl
  rw [e] at h
  linear_combination h

/-- A root of a monic polynomial with integer coefficients is integral. -/
theorem root_le_one {m : List ℕ} {x : C7} (h : mev m x = 0) : ‖x‖ ≤ 1 := by
  by_contra hc
  push_neg at hc
  have hpv : ∀ l : List ℕ, ‖pv l x‖ ≤ ‖x‖ ^ (l.length - 1) := by
    intro l
    induction l with
    | nil => simp [pv]
    | cons c l ih =>
      show ‖(c : C7) + x * pv l x‖ ≤ ‖x‖ ^ (l.length + 1 - 1)
      rw [Nat.add_sub_cancel]
      refine nle_add ((norm_nat_le c).trans (one_le_pow₀ hc.le)) ?_
      rw [norm_mul]
      cases l with
      | nil => simp [pv]
      | cons c' l' =>
        have e : (c' :: l').length - 1 + 1 = (c' :: l').length := by simp
        calc ‖x‖ * ‖pv (c' :: l') x‖ ≤ ‖x‖ * ‖x‖ ^ ((c' :: l').length - 1) :=
              mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          _ = ‖x‖ ^ (c' :: l').length := by rw [← pow_succ', e]
  have e : x ^ m.length = -pv m x := by
    have h' : x ^ m.length + pv m x = 0 := h
    linear_combination h'
  have h1 := congrArg norm e
  rw [norm_pow, norm_neg] at h1
  cases m with
  | nil =>
    simp [mev, pv] at h
  | cons c l =>
    have h2 := hpv (c :: l)
    rw [← h1] at h2
    have h3 : ‖x‖ ^ ((c :: l).length - 1) < ‖x‖ ^ (c :: l).length :=
      pow_lt_pow_right₀ hc (by simp)
    linarith

/-! ## The residue homs at a root -/

section Homs

variable {θO : C7} (h1 : ‖θO‖ ≤ 1)

/-- `θO` in `O7`. -/
def θO7 : O7 := ⟨θO, mem_O7.mpr h1⟩

/-- Its residue. -/
def ηO : Rk 1 := πk 1 (θO7 h1)

theorem Rg_centre {S : Type*} [CommRing S] {ψ : S →+* Rk 1} {θ : S} (hψ : ψ θ = ηO h1) {H : C7}
    (hH : ‖H - θO‖ ≤ 7⁻¹) : Rg ψ θ H := by
  have hH1 : ‖H‖ ≤ 1 := by
    have e : H = (H - θO) + θO := by ring
    rw [e]
    exact nle_add (hH.trans (by norm_num)) h1
  refine ⟨⟨H, mem_O7.mpr hH1⟩, rfl, ?_⟩
  rw [hψ, ηO, πk_eq]
  simpa [θO7] using hH

theorem η_quad {m0 m1 : ℕ} (h : mev [m0, m1] θO = 0) :
    ηO h1 * ηO h1 = ιk 1 (-(m0 : F7)) + ιk 1 (-(m1 : F7)) * ηO h1 := by
  have e : θO7 h1 ^ 2 = -(m0 : O7) - (m1 : O7) * θO7 h1 := by
    apply Subtype.ext
    simp [θO7, mev2 h]
  have e2 := congrArg (πk 1) e
  simp only [map_pow, map_sub, map_neg, map_mul, map_natCast] at e2
  rw [ηO, ← sq, e2]
  simp only [map_neg, map_natCast]
  ring

theorem η_cub {m0 m1 m2 : ℕ} (h : mev [m0, m1, m2] θO = 0) :
    ηO h1 ^ 3 = ιk 1 (-(m0 : F7)) + ιk 1 (-(m1 : F7)) * ηO h1 + ιk 1 (-(m2 : F7)) * ηO h1 ^ 2 := by
  have e : θO7 h1 ^ 3 = -(m0 : O7) - (m1 : O7) * θO7 h1 - (m2 : O7) * θO7 h1 ^ 2 := by
    apply Subtype.ext
    simp [θO7, mev3 h]
  have e2 := congrArg (πk 1) e
  simp only [map_pow, map_sub, map_neg, map_mul, map_natCast] at e2
  rw [ηO, e2]
  simp only [map_neg, map_natCast]
  ring

theorem η_rat {m0 : ℕ} (h : mev [m0] θO = 0) : ιk 1 (-(m0 : F7)) = ηO h1 := by
  have e : θO7 h1 = -(m0 : O7) := by
    apply Subtype.ext
    simp [θO7, mev1 h]
  rw [ηO, e]
  simp only [map_neg, map_natCast]

end Homs

/-! ## Fields -/

theorem field_F7 : ∀ x : F7, x = 0 ∨ x * finv 7 x = 1 := by native_decide

theorem val_lt7 (x : F7) : x.val < 7 := by
  have := ZMod.val_lt x
  simpa using this

theorem field_QA {n t : F7} (h : fieldOK (finv 49) (eltsQ n t) = true) :
    ∀ x : QA n t, x = 0 ∨ x * finv 49 x = 1 := by
  intro x
  have hx : x ∈ eltsQ n t := by
    refine List.mem_map.mpr ⟨7 * x.re.val + x.im.val, List.mem_range.mpr ?_, ?_⟩
    · have := val_lt7 x.re
      have := val_lt7 x.im
      omega
    · have h1 : (7 * x.re.val + x.im.val) / 7 = x.re.val := by have := val_lt7 x.im; omega
      have h2 : (7 * x.re.val + x.im.val) % 7 = x.im.val := by have := val_lt7 x.im; omega
      rw [h1, h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have := List.all_eq_true.mp h x hx
  simpa [Bool.or_eq_true, decide_eq_true_eq] using this

theorem field_Cub {c0 c1 c2 : F7} (h : fieldOK (finv 343) (eltsC c0 c1 c2) = true) :
    ∀ x : Cub c0 c1 c2, x = 0 ∨ x * finv 343 x = 1 := by
  intro x
  have hx : x ∈ eltsC c0 c1 c2 := by
    refine List.mem_map.mpr ⟨49 * x.x0.val + 7 * x.x1.val + x.x2.val, List.mem_range.mpr ?_, ?_⟩
    · have := val_lt7 x.x0
      have := val_lt7 x.x1
      have := val_lt7 x.x2
      omega
    · have a1 := val_lt7 x.x1
      have a2 := val_lt7 x.x2
      have h1 : (49 * x.x0.val + 7 * x.x1.val + x.x2.val) / 49 = x.x0.val := by omega
      have h2 : (49 * x.x0.val + 7 * x.x1.val + x.x2.val) / 7 % 7 = x.x1.val := by omega
      have h3 : (49 * x.x0.val + 7 * x.x1.val + x.x2.val) % 7 = x.x2.val := by omega
      rw [h1, h2, h3, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have := List.all_eq_true.mp h x hx
  simpa [Bool.or_eq_true, decide_eq_true_eq] using this


/-! ## Discreteness of `ℚ⟮θO⟯` -/

/-- An element of `ℚ⟮θO⟯` is `u₀ + u₁θO + u₂θO²` (reduction modulo a monic `mQ` with root `θO`). -/
theorem repr_adjoin {θO : C7} (mQ : ℚ[X]) (hmon : mQ.Monic) (hdeg : mQ.natDegree ≤ 3)
    (hroot : aeval θO mQ = 0) {z : C7} (hz : z ∈ IntermediateField.adjoin ℚ ({θO} : Set C7)) :
    ∃ u0 u1 u2 : ℚ, (mQ.natDegree ≤ 2 → u2 = 0) ∧ (mQ.natDegree ≤ 1 → u1 = 0) ∧
      z = u0 + u1 * θO + u2 * θO ^ 2 := by
  have hint : IsIntegral ℚ θO := ⟨mQ, hmon, by rw [← aeval_def]; exact hroot⟩
  have hz' : z ∈ Algebra.adjoin ℚ ({θO} : Set C7) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_integral hint]
    exact hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).mp hz'
  have hne1 : mQ ≠ 1 := by
    rintro rfl
    simp at hroot
  have e : aeval θO P = aeval θO (P %ₘ mQ) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div P hmon]
    rw [map_add, map_mul, hroot, zero_mul, add_zero]
  have hRdeg : (P %ₘ mQ).natDegree < mQ.natDegree :=
    Polynomial.natDegree_modByMonic_lt P hmon hne1
  refine ⟨(P %ₘ mQ).coeff 0, (P %ₘ mQ).coeff 1, (P %ₘ mQ).coeff 2, ?_, ?_, ?_⟩
  · intro h2
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h1
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [e, aeval_eq_sum_range' (p := P %ₘ mQ) (n := 3) (by omega) θO]
    simp [Finset.sum_range_succ, Algebra.smul_def, eq_ratCast]

/-- The maximum of three norms is one of them. -/
theorem max3_cases (x y z : ℝ) :
    max x (max y z) = x ∨ max x (max y z) = y ∨ max x (max y z) = z := by
  rcases max_choice x (max y z) with h | h
  · exact Or.inl h
  · rcases max_choice y z with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))

/-- **The max-norm on the basis `1, θO, θO²`.** Given the residue ring `S` of the centre (with a
hom `ψ`, `θ ↦ θO`), in which every nonzero element is a unit, and in which the residues of the
basis are independent. -/
theorem norm_basis {S : Type*} [CommRing S] {ψ : S →+* Rk 1} (κ : F7 →+* S)
    (hκ : ∀ x, ψ (κ x) = ιk 1 x) {θ : S} {θO : C7} (h1 : ‖θO‖ ≤ 1) (hθ : ψ θ = ηO h1)
    {inv : S → S} (hfield : ∀ x : S, x = 0 ∨ x * inv x = 1) {f : ℕ}
    (hind : ∀ n0 n1 n2 : F7, (f ≤ 2 → n2 = 0) → (f ≤ 1 → n1 = 0) →
      κ n0 + κ n1 * θ + κ n2 * θ ^ 2 = 0 → n0 = 0 ∧ n1 = 0 ∧ n2 = 0)
    {u0 u1 u2 : ℚ} (hu2 : f ≤ 2 → u2 = 0) (hu1 : f ≤ 1 → u1 = 0)
    (hne : ¬(u0 = 0 ∧ u1 = 0 ∧ u2 = 0)) :
    ∃ k : ℤ, ‖(u0 : C7) + u1 * θO + u2 * θO ^ 2‖ = 7 ^ k := by
  -- the largest coefficient norm is a power of 7
  set N := max ‖(u0 : C7)‖ (max ‖(u1 : C7)‖ ‖(u2 : C7)‖) with hN
  have hNpos : 0 < N := by
    by_contra hc
    push_neg at hc
    have z0 : ‖(u0 : C7)‖ ≤ 0 := (le_max_left _ _).trans hc
    have z1 : ‖(u1 : C7)‖ ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
    have z2 : ‖(u2 : C7)‖ ≤ 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
    exact hne ⟨by exact_mod_cast norm_le_zero_iff.mp z0, by exact_mod_cast norm_le_zero_iff.mp z1,
      by exact_mod_cast norm_le_zero_iff.mp z2⟩
  have hne0 : ∀ u : ℚ, N = ‖(u : C7)‖ → u ≠ 0 := by
    intro u h h0
    rw [h, h0, Rat.cast_zero, norm_zero] at hNpos
    exact lt_irrefl _ hNpos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, N = 7 ^ k := by
    rcases max3_cases ‖(u0 : C7)‖ ‖(u1 : C7)‖ ‖(u2 : C7)‖ with h | h | h
    · rw [← hN] at h
      rw [h]
      exact rat_norm_zpow (hne0 u0 h)
    · rw [← hN] at h
      rw [h]
      exact rat_norm_zpow (hne0 u1 h)
    · rw [← hN] at h
      rw [h]
      exact rat_norm_zpow (hne0 u2 h)
  -- scale by 7^k
  have nsc : ∀ u : ℚ, ‖((u * 7 ^ k : ℚ) : C7)‖ = ‖(u : C7)‖ * N⁻¹ := by
    intro u
    rw [Rat.cast_mul, norm_mul, Rat.cast_zpow, Rat.cast_ofNat, norm_zpow, NahmDR.Gauss7.C7.norm_seven, inv_zpow,
      ← hk]
  have hsc : ∀ u : ℚ, ‖(u : C7)‖ ≤ N → ‖((u * 7 ^ k : ℚ) : C7)‖ ≤ 1 := by
    intro u hu
    rw [nsc]
    calc ‖(u : C7)‖ * N⁻¹ ≤ N * N⁻¹ := mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hNpos.le)
      _ = 1 := mul_inv_cancel₀ hNpos.ne'
  have b0 : ‖(u0 : C7)‖ ≤ N := le_max_left _ _
  have b1 : ‖(u1 : C7)‖ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : ‖(u2 : C7)‖ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨n0, hn0, r0, i0⟩ := rat_res (hsc u0 b0)
  obtain ⟨n1, hn1, r1, i1⟩ := rat_res (hsc u1 b1)
  obtain ⟨n2, hn2, r2, i2⟩ := rat_res (hsc u2 b2)
  have hθ' : Rg ψ θ θO := Rg_centre h1 hθ (by rw [sub_self, norm_zero]; norm_num)
  have rres : Rg ψ (κ (n0 : F7) + κ (n1 : F7) * θ + κ (n2 : F7) * θ ^ 2)
      (((u0 * 7 ^ k : ℚ) : C7) + ((u1 * 7 ^ k : ℚ) : C7) * θO + ((u2 * 7 ^ k : ℚ) : C7) * θO ^ 2) :=
    ((Rg.map κ hκ r0).add ((Rg.map κ hκ r1).mul hθ')).add ((Rg.map κ hκ r2).mul (hθ'.pow 2))
  have cz : ∀ n : ℕ, n < 7 → ((n : ℕ) : F7) = 0 → n = 0 := by
    intro n hn h0
    have := (CharP.cast_eq_zero_iff (ZMod (7 ^ 1)) (7 ^ 1) n).mp h0
    simp only [pow_one] at this
    omega
  -- some scaled coefficient is a unit, so the residue is nonzero
  have hnz : κ (n0 : F7) + κ (n1 : F7) * θ + κ (n2 : F7) * θ ^ 2 ≠ 0 := by
    intro h0
    have hz2 : f ≤ 2 → ((n2 : ℕ) : F7) = 0 := by
      intro hf
      have : n2 = 0 := i2.mpr (by rw [hu2 hf, zero_mul, Rat.cast_zero, norm_zero]; norm_num)
      rw [this, Nat.cast_zero]
    have hz1 : f ≤ 1 → ((n1 : ℕ) : F7) = 0 := by
      intro hf
      have : n1 = 0 := i1.mpr (by rw [hu1 hf, zero_mul, Rat.cast_zero, norm_zero]; norm_num)
      rw [this, Nat.cast_zero]
    obtain ⟨z0, z1, z2⟩ := hind _ _ _ hz2 hz1 h0
    have l0 := i0.mp (cz n0 hn0 z0)
    have l1 := i1.mp (cz n1 hn1 z1)
    have l2 := i2.mp (cz n2 hn2 z2)
    rw [nsc] at l0 l1 l2
    have hmax : N * N⁻¹ < 1 := by
      rcases max3_cases ‖(u0 : C7)‖ ‖(u1 : C7)‖ ‖(u2 : C7)‖ with h | h | h
      · rw [← hN] at h
        rw [← h] at l0
        exact l0
      · rw [← hN] at h
        rw [← h] at l1
        exact l1
      · rw [← hN] at h
        rw [← h] at l2
        exact l2
    rw [mul_inv_cancel₀ hNpos.ne'] at hmax
    exact lt_irrefl _ hmax
  rcases hfield (κ (n0 : F7) + κ (n1 : F7) * θ + κ (n2 : F7) * θ ^ 2) with h0 | hu
  · exact absurd h0 hnz
  · have hw := rres.norm_eq_one hu
    refine ⟨k, ?_⟩
    have e : ((u0 * 7 ^ k : ℚ) : C7) + ((u1 * 7 ^ k : ℚ) : C7) * θO +
        ((u2 * 7 ^ k : ℚ) : C7) * θO ^ 2 =
        (((7 : ℚ) ^ k : ℚ) : C7) * ((u0 : C7) + u1 * θO + u2 * θO ^ 2) := by
      push_cast
      ring
    rw [e, norm_mul, Rat.cast_zpow, Rat.cast_ofNat, norm_zpow, NahmDR.Gauss7.C7.norm_seven, inv_zpow,
      inv_mul_eq_one₀ (zpow_ne_zero k (by norm_num))] at hw
    exact hw.symm

/-- **Discreteness.** Every element of `ℚ⟮θO⟯` is `0` or has norm in `7^ℤ`. -/
theorem disc_adjoin {S : Type*} [CommRing S] {ψ : S →+* Rk 1} (κ : F7 →+* S)
    (hκ : ∀ x, ψ (κ x) = ιk 1 x) {θ : S} {θO : C7} (h1 : ‖θO‖ ≤ 1) (hθ : ψ θ = ηO h1)
    {inv : S → S} (hfield : ∀ x : S, x = 0 ∨ x * inv x = 1) (mQ : ℚ[X]) (hmon : mQ.Monic)
    (hdeg : mQ.natDegree ≤ 3) (hroot : aeval θO mQ = 0)
    (hind : ∀ n0 n1 n2 : F7, (mQ.natDegree ≤ 2 → n2 = 0) → (mQ.natDegree ≤ 1 → n1 = 0) →
      κ n0 + κ n1 * θ + κ n2 * θ ^ 2 = 0 → n0 = 0 ∧ n1 = 0 ∧ n2 = 0)
    {z : C7} (hz : z ∈ IntermediateField.adjoin ℚ ({θO} : Set C7)) :
    z = 0 ∨ ∃ k : ℤ, ‖z‖ = 7 ^ k := by
  obtain ⟨u0, u1, u2, hu2, hu1, rfl⟩ := repr_adjoin mQ hmon hdeg hroot hz
  by_cases hne : u0 = 0 ∧ u1 = 0 ∧ u2 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hne
    left
    simp
  · right
    exact norm_basis κ hκ h1 hθ hfield hind hu2 hu1 hne

/-- Consequences of discreteness. -/
theorem lt_one_disc {z : C7} (h : z = 0 ∨ ∃ k : ℤ, ‖z‖ = 7 ^ k) (hz : ‖z‖ < 1) : ‖z‖ ≤ 7⁻¹ := by
  rcases h with rfl | ⟨k, hk⟩
  · rw [norm_zero]
    norm_num
  · rw [hk] at hz ⊢
    have hk1 : k < 0 := by
      by_contra hk0
      push_neg at hk0
      have := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 7) hk0
      linarith
    calc (7 : ℝ) ^ k ≤ 7 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 7⁻¹ := by norm_num

theorem dich_disc {z : C7} (h : z = 0 ∨ ∃ k : ℤ, ‖z‖ = 7 ^ k) (hz : ‖z‖ ≤ 7⁻¹) :
    ‖z‖ = 7⁻¹ ∨ ‖z‖ ≤ 7⁻¹ ^ 2 := by
  rcases h with rfl | ⟨k, hk⟩
  · right
    rw [norm_zero]
    positivity
  · rw [hk] at hz ⊢
    have hk1 : k ≤ -1 := by
      by_contra hk0
      push_neg at hk0
      have h0 : (7 : ℝ) ^ (-1 : ℤ) < 7 ^ k := zpow_lt_zpow_right₀ (by norm_num) hk0
      rw [zpow_neg_one] at h0
      linarith
    rcases eq_or_lt_of_le hk1 with he | hlt
    · left
      rw [he, zpow_neg_one]
    · right
      calc (7 : ℝ) ^ k ≤ 7 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 7⁻¹ ^ 2 := by norm_num


/-! ## The cubic at residues -/

theorem Rg_qcub {S : Type*} [CommRing S] {ψ : S →+* Rk 1} {a' b' d' h' : S} {a b d h : C7}
    (ha : Rg ψ a' a) (hb : Rg ψ b' b) (hd : Rg ψ d' d) (hh : Rg ψ h' h) :
    Rg ψ (Cubic22.qcub a' b' d' h') (Cubic22.qcub a b d h) := by
  obtain ⟨za, rfl, πa⟩ := ha
  obtain ⟨zb, rfl, πb⟩ := hb
  obtain ⟨zd, rfl, πd⟩ := hd
  obtain ⟨zh, rfl, πh⟩ := hh
  exact ⟨Cubic22.qcub za zb zd zh, Cubic22.map_qcub O7.subtype za zb zd zh,
    by rw [Cubic22.map_qcub, Cubic22.map_qcub, πa, πb, πd, πh]⟩

theorem Rg_dqcub {S : Type*} [CommRing S] {ψ : S →+* Rk 1} {a' b' d' h' : S} {a b d h : C7}
    (ha : Rg ψ a' a) (hb : Rg ψ b' b) (hd : Rg ψ d' d) (hh : Rg ψ h' h) :
    Rg ψ (Cubic22.dqcub a' b' d' h') (Cubic22.dqcub a b d h) := by
  obtain ⟨za, rfl, πa⟩ := ha
  obtain ⟨zb, rfl, πb⟩ := hb
  obtain ⟨zd, rfl, πd⟩ := hd
  obtain ⟨zh, rfl, πh⟩ := hh
  exact ⟨Cubic22.dqcub za zb zd zh, Cubic22.map_dqcub O7.subtype za zb zd zh,
    by rw [Cubic22.map_dqcub, Cubic22.map_dqcub, πa, πb, πd, πh]⟩

/-! ## The configurations at a centre, generically -/

/-- **The facts and the support exclusion at a centre**, in a residue ring `S`. -/
theorem cfg_generic {S : Type*} [CommRing S] [DecidableEq S] {ψ : S →+* Rk 1} (κ : F7 →+* S)
    (hκ : ∀ x, ψ (κ x) = ιk 1 x) {θ : S} {θO : C7} (h1 : ‖θO‖ ≤ 1) (hθ : ψ θ = ηO h1)
    {inv : S → S} (hfield : ∀ x : S, x = 0 ∨ x * inv x = 1) {a0 b0 d0 : F7} {a b d : C7}
    (ra : Rg (ιk 1) a0 a) (rb : Rg (ιk 1) b0 b) (rd : Rg (ιk 1) d0 d)
    (hres : (entRes κ inv θ (rtAt (pt3 a0 b0 d0))).1 = true)
    {H : C7} (hq : Cubic22.qcub a b d H = 0) (hH : ‖H - θO‖ ≤ 7⁻¹) {n : ℕ} (hn : n < 49)
    {B C D t h : C7} (rB : Rg (ιk 1) ((n / 7 : ℕ) : F7) B) (rC : Rg (ιk 1) ((n % 7 : ℕ) : F7) C)
    (hD : ‖D‖ ≤ 1) (ht : ‖t‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    Val14.Facts (Chart14.jetsAt a b d B C H D t h) ∧
      ¬(‖(Chart14.jetsAt a b d B C H D t h).H2‖ ≤ 7⁻¹ ∧
        ‖(Chart14.jetsAt a b d B C H D t h).H3‖ = 1 ∧ ‖(Chart14.jetsAt a b d B C H D t h).T3‖ = 1 ∧
        ‖(Chart14.jetsAt a b d B C H D t h).j00 * (Chart14.jetsAt a b d B C H D t h).T3 -
          (Chart14.jetsAt a b d B C H D t h).k00 * (Chart14.jetsAt a b d B C H D t h).H3‖ < 7⁻¹) ∧
      (‖(Chart14.jetsAt a b d B C H D t h).H2‖ < 1 →
        ‖(Chart14.jetsAt a b d B C H D t h).H2‖ ≤ 7⁻¹) ∧
      ∀ {k : ℕ}, k < 6 →
        ((entRes κ inv θ (rtAt (pt3 a0 b0 d0))).2.getD n []).getD k true = true → ‖H‖ = 1 →
        ∀ {r' ζ : C7}, Rg (ιk 1) ((k + 1 : ℕ) : F7) r' → ‖ζ‖ ≤ 1 →
          ¬(‖Val14.Qv (Chart14.jetsAt a b d B C H D t h) H ζ‖ < 1 ∧
            ‖QPoly.eval (Chart14.wS a b d B C H D t h) M3T * r' *
                (Chart14.jetsAt a b d B C H D t h).D2 ^ 2 +
              ζ * Val14.cv (Chart14.jetsAt a b d B C H D t h) H ζ‖ < 1) := by
  have hθH : Rg ψ θ H := Rg_centre h1 hθ hH
  obtain ⟨hr, hs⟩ := jets_rel κ hκ ra rb rd rB rC hθH hD ht hh hq
  have hcfg := entRes_cfg κ hres hn
  obtain ⟨F, hP, hH2⟩ := cfg_spec hr hs hcfg
  refine ⟨F, hP, hH2, ?_⟩
  intro k hk hbit hH1 r' ζ hr' hζ
  have hbit' : (cfgMask κ inv θ (jvAt κ (btAt κ θ (rtAt (pt3 a0 b0 d0))) ((n / 7 : ℕ) : F7)
      ((n % 7 : ℕ) : F7))).getD k false = true := by
    rw [entRes_mask κ hn, cfgMask_eq, getD_map_range _ _ hk] at hbit
    rw [cfgMask_eq, getD_map_range _ _ hk]
    exact hbit
  have h01 := cfgOK_r01 hcfg
  exact mask_spec κ hκ hθH hH1 hr hs h01 (hfield _) hk hbit' hr' hζ

end NahmDR.Ent14
