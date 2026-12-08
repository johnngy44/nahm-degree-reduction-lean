import NahmDR.EntryCanB
import NahmDR.NInt
import NahmDR.UProd
import NahmDR.TPoleRowI

/-!
# Entry (Section 19.2): a canonical datum with `v₇(h) > 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.2,
rows `E1b.n.*` of Table 6. For the canonical matrix `(1, -h; -h, τ)` with `h = M/N`,
`M = 7ˢ M₀`, `s ≥ 1`:

* `τ` integral, shifts integral: row `E1b.n.int` (`NInt.n_int_finrank`);
* `τ` integral, a shift pole: row `E1b.n.pole` (`UProd.finrank_le_two_pole_all`);
* `τ` has a pole: rows `E1b.n.tpole.*` (`TPoleRow.tpole_finrank`), with the inverse shift
  variables `J = (τB + hC)/(τ - h²)`, `K = (hB + C)/(τ - h²)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap

/-- **A canonical datum with `v₇(h) > 0`** has degree at most four. -/
theorem can_N {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {h τ B C r : ℚ} {x y : K}
    (E : EData ρ 1 (-h) τ B C r x y) {M N d : ℕ} {n : ℤ} (hM : 0 < M) (hN : 0 < N)
    (hd : 0 < d) (hhN : h * (N : ℚ) = (M : ℚ)) (hτd : τ * (d : ℚ) = (n : ℚ))
    (hcop : Nat.Coprime n.natAbs d) (hM7 : 7 ∣ M) (hN7 : ¬ 7 ∣ N) (hh1 : h ≠ 1)
    (hτ1 : τ ≠ 1) (hτh : τ ≠ h ^ 2) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1)
    (hdeg : Module.finrank ℚ K ≤ 24) : Module.finrank ℚ K ≤ 4 := by
  obtain ⟨hMN, hnd, hτh'⟩ := can_facts hN hd hhN hτd hh1 hτ1 hτh
  obtain ⟨E1, E2⟩ := can_eqs E hhN hτd
  obtain ⟨hD, hl1, hl⟩ := can_lam E
  have hl2 := hl 2 (by simp)
  have hl3 := hl 3 (by simp)
  have hl4 := hl 4 (by simp)
  have hl5 := hl 5 (by simp)
  obtain ⟨s, M0, hM0, hMs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' 7 (by norm_num)
  have hs : 1 ≤ s := by
    by_contra hn
    have hs0 : s = 0 := by omega
    have h1 := hMs
    rw [hs0, pow_zero, one_mul] at h1
    rw [h1] at hM7
    exact hM0 hM7
  have cM0 : Nat.Coprime 7 M0 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hM0
  have cN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hN7
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hτq : τ = (n : ℚ) / (d : ℚ) := eq_div_of_mul_eq hdq hτd
  have nh : ‖(h : C7)‖ ≤ 1 := le_of_mul_nat hhN hN7
  obtain ⟨hp, hhp⟩ := exists_zint nh
  have hNM : (N : ℤ_[7]) * hp = (M : ℤ_[7]) := zmul_nat hhp hhN
  by_cases hd7 : 7 ∣ d
  · -- `τ` has a pole: rows `E1b.n.tpole`
    obtain ⟨gX, gy, i1X, i1y, ix⟩ :=
      can_units hN hM hd E.hx0 E.hy0 E.hx1 E.hy1 E1 E2 hnd hτh'
    have hn7 : ¬ 7 ∣ n.natAbs := fun h7n => not_dvd_of_coprime hcop h7n hd7
    have cn : Nat.Coprime 7 n.natAbs := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hn7
    have hτp : 1 < ‖(τ : C7)‖ := pole_of_mul_int hτd hd7 hn7
    obtain ⟨J, Kq, R, hBJ, hCJ, hrR⟩ := inv_shift (B := B) (C := C) (r := r) hτh
    have D : TPoleEmb.Datum K s M0 N M d n h τ B C r J Kq R hp x y (x / (1 - x)) :=
      { hs := hs
        hM0 := cM0
        hN := cN
        hM := hMs
        hd := hd
        hτ1 := hnd
        hτh := hτh'
        hB := hBJ
        hC := hCJ
        hr := hrR
        hh := hhp
        hNM := hNM
        hdeg := hdeg
        hgen := E.hgen
        hx0 := E.hx0
        hy0 := E.hy0
        hx1 := E.hx1
        hy1 := E.hy1
        hX := rfl
        E1 := E1
        E2 := E2
        hdet := hD
        hlam := hl1 }
    exact TPoleRow.tpole_finrank D hτq cn hτp hl2 hl3 hl4 hl5 gX gy ρ hρx hρy
  · -- `τ` is integral
    have cd : Nat.Coprime 7 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hd7
    have hτi : ‖(τ : C7)‖ ≤ 1 := le_of_mul_int hτd hd7
    obtain ⟨τp, hτp⟩ := exists_zint hτi
    by_cases hBC : ‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1
    · -- row `E1b.n.int`
      exact NInt.n_int_finrank hs cM0 cN hMs hd cd hnd hτh' h τ B C r hτq hp τp hhp hτp hNM
        E.hgen E.hx0 E.hy0 E.hx1 E.hy1 rfl E1 E2 hD hl1 hl2 hl3 hl4 hl5 (normQ_le hBC.1)
        (normQ_le hBC.2) ρ
    · -- row `E1b.n.pole`
      have hk : 1 < max ‖(B : ℚ_[7])‖ ‖(C : ℚ_[7])‖ := one_lt_maxQ hBC
      have h2 : Module.finrank ℚ K ≤ 2 :=
        UProd.finrank_le_two_pole_all hs cM0 cN hMs hd cd hnd hτh' h τ B C r hτq hp τp hhp hτp
          hNM E.hgen E.hx0 E.hy0 E.hx1 E.hy1 rfl E1 E2 hD hl1 hl2 hl3 hl4 hk
      exact le_trans h2 (by norm_num)

end NahmDR.Entry
