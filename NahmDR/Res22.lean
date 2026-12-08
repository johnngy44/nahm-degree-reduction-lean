import NahmDR.FlatExtra

/-!
# The residue ring of the unit disc of `ℂ₇`

The closed unit disc `O7 = {‖x‖ ≤ 1}` of `ℂ₇` is a ring, the open unit disc `mO = {‖x‖ < 1}` is
a prime ideal of it, and `k7 = O7 / mO` is a domain of characteristic `7`. The residue map
`res : O7 → k7` turns congruences modulo the open disc into equations:

* `res_eq_zero`: `res x = 0 ↔ ‖x‖ < 1`;
* `res_eq`: `res x = res y ↔ ‖x - y‖ < 1`;
* `res_ne_zero`: `res x ≠ 0 ↔ ‖x‖ = 1`;
* `φ7 : 𝔽₇ → k7`, injective, with `res n = φ7 n` for natural numbers `n`.

This is used in the whole-field assembly of Section 22.6 of "A complete classification of
modular Nahm sums of rank two" (arXiv:2611.12868), where the residues of `h = a + X` at the places
over `7` are roots of a cubic over the residue field.
-/

noncomputable section

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra

namespace NahmDR.Res22

/-- The open unit disc of `ℂ₇`, an ideal of the closed unit disc. -/
def mO : Ideal O7 where
  carrier := {x | ‖(x : C7)‖ < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (C7.isNonarchimedean a b) (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : O7) : C7)‖ < 1
    simp only [ZeroMemClass.coe_zero, norm_zero]
    exact zero_lt_one
  smul_mem' c {x} hx := by
    show ‖((c * x : O7) : C7)‖ < 1
    have hx' : ‖(x : C7)‖ < 1 := hx
    have hc : ‖(c : C7)‖ ≤ 1 := c.2
    rw [MulMemClass.coe_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hx'

theorem mem_mO {x : O7} : x ∈ mO ↔ ‖(x : C7)‖ < 1 := Iff.rfl

instance mO_isPrime : mO.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : O7) ∈ mO := by
      rw [htop]
      exact Submodule.mem_top
    have h1' : ‖((1 : O7) : C7)‖ < 1 := h1
    rw [OneMemClass.coe_one, norm_one] at h1'
    exact lt_irrefl _ h1'
  · intro x y hxy
    have hxy' : ‖((x * y : O7) : C7)‖ < 1 := hxy
    rw [MulMemClass.coe_mul, norm_mul] at hxy'
    by_cases hx : ‖(x : C7)‖ < 1
    · exact Or.inl hx
    · by_cases hy : ‖(y : C7)‖ < 1
      · exact Or.inr hy
      · exfalso
        have ex : ‖(x : C7)‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
        have ey : ‖(y : C7)‖ = 1 := le_antisymm y.2 (not_lt.mp hy)
        rw [ex, ey, one_mul] at hxy'
        exact lt_irrefl _ hxy'

/-- The residue ring of the unit disc. -/
abbrev k7 : Type := O7 ⧸ mO

/-- The residue map. -/
def res : O7 →+* k7 := Ideal.Quotient.mk mO

theorem res_eq_zero {x : O7} : res x = 0 ↔ ‖(x : C7)‖ < 1 := by
  unfold res
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact mem_mO

theorem res_eq {x y : O7} : res x = res y ↔ ‖(x : C7) - (y : C7)‖ < 1 := by
  have e : res (x - y) = res x - res y := RingHom.map_sub res x y
  have h : res x = res y ↔ res (x - y) = 0 := by
    rw [e]
    exact sub_eq_zero.symm
  exact h.trans res_eq_zero

theorem res_ne_zero {x : O7} : res x ≠ 0 ↔ ‖(x : C7)‖ = 1 := by
  rw [ne_eq, res_eq_zero, not_lt]
  exact ⟨fun h => le_antisymm x.2 h, fun h => le_of_eq h.symm⟩

/-- An element of the unit disc. -/
def oc (x : C7) (hx : ‖x‖ ≤ 1) : O7 := ⟨x, hx⟩

theorem coe_oc (x : C7) (hx : ‖x‖ ≤ 1) : ((oc x hx : O7) : C7) = x := rfl

theorem oc_ext {x y : O7} (h : (x : C7) = (y : C7)) : x = y := Subtype.ext h

/-- The inclusion of the unit disc. -/
theorem sub_apply (z : O7) : O7.subtype z = (z : C7) := rfl

theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → O7) :
    ((∏ i ∈ s, f i : O7) : C7) = ∏ i ∈ s, (f i : C7) :=
  map_prod O7.subtype f s

/-! ## Characteristic seven -/

theorem coe_natCast (n : ℕ) : ((n : O7) : C7) = (n : C7) := rfl

theorem res_natCast_eq_zero (n : ℕ) : res (n : O7) = 0 ↔ 7 ∣ n := by
  have hp : Nat.Prime 7 := by norm_num
  rw [res_eq_zero, coe_natCast]
  constructor
  · intro h
    by_contra hnd
    have hc : Nat.Coprime 7 n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
    rw [C7.norm_natCast_eq_one hc] at h
    exact lt_irrefl _ h
  · intro h
    exact lt_of_le_of_lt (norm_nat_dvd7 h) (by norm_num)

instance k7_charP : CharP k7 7 := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast res n]
  exact res_natCast_eq_zero n

/-- `𝔽₇ → k7`. -/
def φ7 : ZMod 7 →+* k7 := ZMod.castHom (dvd_refl 7) k7

theorem φ7_injective : Function.Injective φ7 := ZMod.castHom_injective k7

theorem φ7_natCast (n : ℕ) : φ7 (n : ZMod 7) = res (n : O7) := by
  rw [map_natCast, map_natCast]

/-- The residue of an element congruent to a natural number. -/
theorem res_of_cong {z : O7} {n : ℕ} (h : ‖(z : C7) - (n : C7)‖ < 1) :
    res z = φ7 (n : ZMod 7) := by
  rw [φ7_natCast, res_eq, coe_natCast]
  exact h

/-- A unit has a nonzero residue. -/
theorem res_unit {z : O7} (h : ‖(z : C7)‖ = 1) : res z ≠ 0 := res_ne_zero.mpr h

/-- A small element has residue zero. -/
theorem res_small {z : O7} (h : ‖(z : C7)‖ < 1) : res z = 0 := res_eq_zero.mpr h

end NahmDR.Res22
