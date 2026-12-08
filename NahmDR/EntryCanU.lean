import NahmDR.EntryCanB
import NahmDR.CanI4
import NahmDR.R3

/-!
# Entry (Section 19.2): a canonical datum with `h` a `7`-adic unit

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.2,
rows `E1b.u.*` and `R3` of Table 6. For the canonical matrix `(1, -h; -h, τ)` with `h = M/N`,
`7 ∤ M`, `7 ∤ N`, all four letters are units above `7` (`can_local_units`), and:

* `τ` has a pole at `7`: row `E1b.u.tpole` (`CanT.canon_tpole_finrank`);
* `τ` is integral, residues `(-h, τ) ≡ (6, 1)`: row `R3` (`Asm24.r3_finrank`);
* otherwise: rows `E1b.u.int` (`CanU.canon_int_finrank`) and `E1b.u.pole`
  (`CanU.canon_pole_finrank`), according to the shifts.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap

/-- **A canonical datum with `h` a `7`-adic unit** has degree at most four. -/
theorem can_U {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {h τ B C r : ℚ} {x y : K}
    (E : EData ρ 1 (-h) τ B C r x y) {M N d : ℕ} {n : ℤ} (hM : 0 < M) (hN : 0 < N)
    (hd : 0 < d) (hhN : h * (N : ℚ) = (M : ℚ)) (hτd : τ * (d : ℚ) = (n : ℚ))
    (hcop : Nat.Coprime n.natAbs d) (hM7 : ¬ 7 ∣ M) (hN7 : ¬ 7 ∣ N) (hh1 : h ≠ 1)
    (hτ1 : τ ≠ 1) (hτh : τ ≠ h ^ 2) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1)
    (hprod : x + y = 1 → τ - h ^ 2 ≠ -1) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨hMN, hnd, hτh'⟩ := can_facts hN hd hhN hτd hh1 hτ1 hτh
  obtain ⟨E1, E2⟩ := can_eqs E hhN hτd
  obtain ⟨gX, gy, i1X, i1y, ix⟩ :=
    can_units hN hM hd E.hx0 E.hy0 E.hx1 E.hy1 E1 E2 hnd hτh'
  have cM : Nat.Coprime 7 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hM7
  have cN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hN7
  have hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧
      ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 := fun σ =>
    can_local_units cM cN hMN hN hd E.hx0 E.hy0 E.hx1 E.hy1 E1 E2 gX gy i1X i1y σ
  obtain ⟨F1, F2⟩ := can_F1 E.hx0 E.hy0 E1 E2
  obtain ⟨c1, c2, c3⟩ := can_casts hhN hτd
  have nh : ‖(h : C7)‖ = 1 := unit_of_mul_nat hhN hM7 hN7
  have hbu : ‖((-h : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_neg, norm_neg]
    exact nh
  have hbm1 : -h ≠ -1 := fun e => hh1 (neg_inj.mp e)
  by_cases hd7 : 7 ∣ d
  · -- `τ` has a pole: row `E1b.u.tpole`
    have hn7 : ¬ 7 ∣ n.natAbs := fun h7n => not_dvd_of_coprime hcop h7n hd7
    have hτp : 1 < ‖(τ : C7)‖ := pole_of_mul_int hτd hd7 hn7
    have hm0 : 2 * N * d ≠ 0 :=
      (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) hd).ne'
    exact CanT.canon_tpole_finrank hm0 (-h) τ B C r c1 c2 c3 hbu hτp E.hgen E.hx0 E.hy0 E.hx1
      E.hy1 F1 F2 E.hD E.hl1 E.hl hU ρ hρx hρy hbm1
  · -- `τ` is integral
    have cd : Nat.Coprime 7 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hd7
    have hm : Nat.Coprime 7 (2 * N * d) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by decide) cN) cd
    have hτi : ‖(τ : C7)‖ ≤ 1 := le_of_mul_int hτd hd7
    obtain ⟨b0, hb0, cb⟩ := UCap.exists_res (a := -h) (le_of_eq hbu)
    obtain ⟨d0, hd0, cdd⟩ := UCap.exists_res (a := τ) hτi
    have hb0z : b0 ≠ 0 := by
      intro e
      have h1 := cb
      rw [e, Nat.cast_zero, sub_zero] at h1
      linarith
    by_cases hR3 : b0 = 6 ∧ d0 = 1
    · -- row `R3`
      obtain ⟨hb6, hd1⟩ := hR3
      have h7 : ‖((7 : ℕ) : C7)‖ < 1 := small_of_dvd (dvd_refl 7)
      have nb : ‖((-h : ℚ) : C7) + 1‖ < 1 := by
        have e : ((-h : ℚ) : C7) + 1 =
            (((-h : ℚ) : C7) - ((b0 : ℕ) : C7)) + ((7 : ℕ) : C7) := by
          rw [hb6]
          push_cast
          ring
        rw [e]
        exact FlatExtra.nlt_add cb h7
      have nd : ‖(τ : C7) - 1‖ < 1 := by
        have h1 := cdd
        rw [hd1, Nat.cast_one] at h1
        exact h1
      have hl' : ∀ j ∈ [2, 3, 4], lam ((1 : ℚ) : K) ((-h : ℚ) : K) (τ : K) (B : K) (C : K)
          (x / (1 - x)) (y / (1 - y)) j = 0 := by
        intro j hj
        refine E.hl j ?_
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj ⊢
        rcases hj with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      have hloc := fun σ : K →ₐ[ℚ] PadicAlgCl 7 => four_of_U E.hx1 E.hy1 σ (hU σ)
      have hdeg41 : Module.finrank ℚ K ≤ 41 := le_trans hdeg (by norm_num)
      exact Asm24.r3_finrank hdeg41 hm 1 (-h) τ B C r c1 c2 c3 E.hgen E.hx0 E.hy0 E.hx1 E.hy1
        F1 F2 (fun σ => (hloc σ).1) (fun σ => (hloc σ).2.1) (fun σ => (hloc σ).2.2.1)
        (fun σ => (hloc σ).2.2.2) ix gy.2.2 E.hl1 hl' ρ rfl nb nd hbm1 E.hD
    · by_cases hBC : ‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1
      · -- row `E1b.u.int`
        exact CanU.canon_int_finrank hm (-h) τ B C r c1 c2 c3 hb0 hd0 cb cdd hb0z hR3 hBC.1
          hBC.2 E.hgen E.hx0 E.hy0 E.hx1 E.hy1 F1 F2 E.hD E.hl1 E.hl hU gX gy ρ
      · -- row `E1b.u.pole`
        have hpole : 7 ≤ max ‖(B : C7)‖ ‖(C : C7)‖ := seven_le_max hBC
        have hprod' : x + y = 1 → τ - (-h) ^ 2 ≠ -1 := by
          intro hxy
          have e : τ - (-h) ^ 2 = τ - h ^ 2 := by ring
          rw [e]
          exact hprod hxy
        exact CanU.canon_pole_finrank hm (-h) τ B C r c1 c2 c3 hb0 hd0 cb cdd hb0z hR3 hpole
          E.hgen E.hx0 E.hy0 E.hx1 E.hy1 F1 F2 E.hD E.hl1 E.hl hU gX gy ρ hρx hρy hbm1 hprod'

end NahmDR.Entry
