import NahmDR.Thm221

/-!
# Residues of integral elements are periodic under the Frobenius map

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.5,
Lemma 24.3. The paper expands around a lift of the residue `x̄` in the maximal unramified
subfield. The formal proof (`Frob24b.frob_restriction`) uses the base point `x^{7^f}` instead,
where `f ≥ 1` is a period of `x̄` under `u ↦ u⁷`. This file provides the period:

* `frobR`: the seventh-power map of a commutative ring of characteristic `7`, a ring
  homomorphism; `eval_pow7`: `p(η⁷) = p(η)⁷` for `p ∈ ℤ[T]`.
* `exists_period`: in a domain of characteristic `7`, a root `ξ` of a monic `p ∈ ℤ[T]` satisfies
  `ξ^{7^f} = ξ` for some `f ≥ 1` (the iterates `ξ^{7^j}`, `j ≤ deg p`, are roots of `p`, so two
  of them coincide, and the seventh-power map is injective).
* `period_of_isIntegral`: for `w ∈ ℂ₇` integral over `ℤ`, `‖w^{7^f} − w‖ < 1` for some `f ≥ 1`;
  `period_emb`: the same for the image of an integral element of a field `K` under an
  embedding.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Res22 NahmDR.Thm221

namespace NahmDR.Per24

theorem seven_zero (R : Type*) [CommRing R] [CharP R 7] : (7 : R) = 0 := by
  exact_mod_cast CharP.cast_eq_zero R 7

theorem add_pow7 {R : Type*} [CommRing R] [CharP R 7] (x y : R) :
    (x + y) ^ 7 = x ^ 7 + y ^ 7 := by
  have e : (x + y) ^ 7 =
      x ^ 7 + y ^ 7 + 7 * (x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) ^ 2) := by ring
  rw [e, seven_zero R, zero_mul, add_zero]

/-- The seventh-power map of a commutative ring of characteristic seven. -/
def frobR (R : Type*) [CommRing R] [CharP R 7] : R →+* R where
  toFun x := x ^ 7
  map_one' := one_pow 7
  map_mul' x y := mul_pow x y 7
  map_zero' := zero_pow (by norm_num)
  map_add' x y := add_pow7 x y

section Generic

variable {R : Type*} [CommRing R] [CharP R 7]

theorem frobR_apply (x : R) : frobR R x = x ^ 7 := rfl

/-- `p(η⁷) = p(η)⁷` for a polynomial with integer coefficients. -/
theorem eval_pow7 (p : Polynomial ℤ) (η : R) :
    p.eval₂ (Int.castRingHom R) (η ^ 7) = p.eval₂ (Int.castRingHom R) η ^ 7 := by
  have hc : (frobR R).comp (Int.castRingHom R) = Int.castRingHom R := RingHom.ext_int _ _
  have h : frobR R (p.eval₂ (Int.castRingHom R) η) =
      p.eval₂ ((frobR R).comp (Int.castRingHom R)) (frobR R η) :=
    Polynomial.hom_eval₂ _ _ _ _
  rw [hc, frobR_apply, frobR_apply] at h
  exact h.symm

theorem eval_pow7_iter (p : Polynomial ℤ) {ξ : R} (h : p.eval₂ (Int.castRingHom R) ξ = 0) :
    ∀ j : ℕ, p.eval₂ (Int.castRingHom R) (ξ ^ 7 ^ j) = 0
  | 0 => by
    rw [pow_zero, pow_one]
    exact h
  | j + 1 => by
    rw [pow_succ (7 : ℕ) j, pow_mul, eval_pow7, eval_pow7_iter p h j]
    exact zero_pow (by norm_num)

variable [IsDomain R]

/-- The seventh-power map of a domain of characteristic seven is injective. -/
theorem pow7_inj {a b : R} (h : a ^ 7 = b ^ 7) : a = b := by
  have e : (a - b) ^ 7 = a ^ 7 - b ^ 7 := by
    have h1 := RingHom.map_sub (frobR R) a b
    rw [frobR_apply, frobR_apply, frobR_apply] at h1
    exact h1
  rw [h, sub_self] at e
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp e)

theorem pow7_iter_inj {a b : R} : ∀ i : ℕ, a ^ 7 ^ i = b ^ 7 ^ i → a = b
  | 0, h => by
    rw [pow_zero, pow_one, pow_one] at h
    exact h
  | i + 1, h => by
    rw [pow_succ (7 : ℕ) i, pow_mul, pow_mul] at h
    exact pow7_iter_inj i (pow7_inj h)

/-- **A period.** A root of a monic integer polynomial in a domain of characteristic seven is
fixed by an iterate of the seventh-power map. -/
theorem exists_period {p : Polynomial ℤ} (hp : p.Monic) {ξ : R}
    (h : p.eval₂ (Int.castRingHom R) ξ = 0) : ∃ f : ℕ, ξ ^ 7 ^ (f + 1) = ξ := by
  classical
  have hq0 : p.map (Int.castRingHom R) ≠ 0 := (hp.map _).ne_zero
  have hroot : ∀ j ∈ Finset.range (p.natDegree + 1),
      (fun j : ℕ => ξ ^ 7 ^ j) j ∈ (p.map (Int.castRingHom R)).roots.toFinset := by
    intro j _
    show ξ ^ 7 ^ j ∈ (p.map (Int.castRingHom R)).roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def,
      Polynomial.eval_map]
    exact eval_pow7_iter p h j
  have hcard : (p.map (Int.castRingHom R)).roots.toFinset.card <
      (Finset.range (p.natDegree + 1)).card := by
    rw [Finset.card_range]
    calc (p.map (Int.castRingHom R)).roots.toFinset.card
        ≤ Multiset.card (p.map (Int.castRingHom R)).roots := Multiset.toFinset_card_le _
      _ ≤ (p.map (Int.castRingHom R)).natDegree := Polynomial.card_roots' _
      _ = p.natDegree := hp.natDegree_map _
      _ < p.natDegree + 1 := lt_add_one _
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hroot
  have heq' : ξ ^ 7 ^ i = ξ ^ 7 ^ j := heq
  have key : ∀ i j : ℕ, i < j → ξ ^ 7 ^ i = ξ ^ 7 ^ j → ∃ f : ℕ, ξ ^ 7 ^ (f + 1) = ξ := by
    intro i j hlt he
    obtain ⟨f, hf⟩ : ∃ f : ℕ, j = f + 1 + i := ⟨j - i - 1, by omega⟩
    have e : (ξ ^ 7 ^ (f + 1)) ^ 7 ^ i = ξ ^ 7 ^ j := by
      rw [← pow_mul, ← pow_add, ← hf]
    exact ⟨f, pow7_iter_inj i (e.trans he.symm)⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hlt heq'
  · exact key j i hgt heq'.symm

end Generic

/-! ## Integral elements of `ℂ₇` -/

/-- **Periodicity of the residue**: for `w ∈ ℂ₇` integral over `ℤ`, `w^{7^f} ≡ w` modulo the
open unit disc, for some `f ≥ 1`. -/
theorem period_of_isIntegral {w : C7} (hw : IsIntegral ℤ w) :
    ∃ f : ℕ, ‖w ^ 7 ^ (f + 1) - w‖ < 1 := by
  have hle : ‖w‖ ≤ 1 := norm_le_one_of_isIntegral hw
  obtain ⟨p, hp, hev⟩ := hw
  -- the equation in the unit disc
  have hc : O7.subtype.comp (Int.castRingHom O7) = algebraMap ℤ C7 := RingHom.ext_int _ _
  have h2 : O7.subtype (p.eval₂ (Int.castRingHom O7) (oc w hle)) =
      p.eval₂ (O7.subtype.comp (Int.castRingHom O7)) (O7.subtype (oc w hle)) :=
    Polynomial.hom_eval₂ _ _ _ _
  rw [hc] at h2
  have h3 : O7.subtype (p.eval₂ (Int.castRingHom O7) (oc w hle)) = 0 := h2.trans hev
  have h3' : ‖((p.eval₂ (Int.castRingHom O7) (oc w hle) : O7) : C7)‖ < 1 := by
    have e : ((p.eval₂ (Int.castRingHom O7) (oc w hle) : O7) : C7) = 0 := h3
    rw [e, norm_zero]
    exact zero_lt_one
  -- the equation in the residue ring
  have hc2 : res.comp (Int.castRingHom O7) = Int.castRingHom k7 := RingHom.ext_int _ _
  have h4 : res (p.eval₂ (Int.castRingHom O7) (oc w hle)) =
      p.eval₂ (res.comp (Int.castRingHom O7)) (res (oc w hle)) :=
    Polynomial.hom_eval₂ _ _ _ _
  rw [hc2, res_small h3'] at h4
  obtain ⟨f, hf⟩ := exists_period hp h4.symm
  refine ⟨f, ?_⟩
  have h5 : res (oc w hle ^ 7 ^ (f + 1)) = res (oc w hle) := by
    rw [RingHom.map_pow res]
    exact hf
  have h6 := res_eq.mp h5
  simp only [SubmonoidClass.coe_pow, coe_oc] at h6
  exact h6

/-- Periodicity of the residue of an integral element of a field at an embedding. -/
theorem period_emb {K : Type*} [Field K] [CharZero K] (σ : K →ₐ[ℚ] PadicAlgCl 7) {w : K}
    (hw : IsIntegral ℤ w) : ∃ f : ℕ, ‖emb σ w ^ 7 ^ (f + 1) - emb σ w‖ < 1 :=
  period_of_isIntegral (map_isIntegral_int (emb σ) hw)

end NahmDR.Per24
