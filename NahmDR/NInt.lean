import NahmDR.HPos
import NahmDR.NCub
import NahmDR.Int14
import NahmDR.UCapFacts
import NahmDR.Thm163

/-!
# Row `E1b.n.int`: Theorem 11.3 (ii)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 11.3 (ii):
the canonical matrix `(1, −h; −h, τ)` with `v₇(h) > 0`, `7`-integral `τ` and integral shifts
`B, C`. The data are those of `HPos.finrank_le_two_of_ucap` (`h = M/N`, `M = 7ˢ M₀`, `τ = n/d`,
the squared Nahm equations), with `λ₂ = … = λ₅ = 0` and a real embedding.

* **No `T` place** (letters units, `D` small): `TPlace.tplace_at` gives `1 < ‖B‖`.
* **A `U` place** (letters and `D` units): there is no nonunit place
  (`NUInt.no_nonunit_of_unit_place_int`), so every place is `U`. At a `U` place `Ψ₁ = D³ r` is
  integral (`Int14.int_vals`), so `r` is integral. The facts `KFacts` of Theorem 16.3 hold at
  the residues `(1, 0, τ̄, B̄, C̄, r̄)` (Nahm exponents `m = 2Nd`, `α = 2Nd`, `β = −2Md`,
  `δ = 2nN`), and the census of `NInt` gives `[K : ℚ] ≤ 4`: Theorem 16.3 on the curve fibres,
  Lemma 12.4 on the two cubic fibres (`cub_census`), and `matOKn` on the rest (`kf_censusN`).
* **Otherwise** every place is nonunit and there are at most two
  (`Units7.nonunit_embeddings_le_two'`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Units7 NahmDR.Kap14

namespace NahmDR.NInt

variable {K : Type*} [Field K] [CharZero K]

/-- **Row `E1b.n.int`** (Theorem 11.3 (ii)): `[K : ℚ] ≤ 4`. -/
theorem n_int_finrank [FiniteDimensional ℚ K] {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hd7 : Nat.Coprime 7 d) (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hlam5 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 5 = 0)
    (hB : ‖(Bq : ℚ_[7])‖ ≤ 1) (hC : ‖(Cq : ℚ_[7])‖ ≤ 1) (ρ : K →+* ℝ) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hN (by decide))
  have hM0' : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hM0 (by decide))
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (pow_pos (by norm_num) s) hM0'
  have hh' : ‖(hq : C7)‖ < 1 := TPlace.norm_hq_lt hs hM0 hN hM hh hNM
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hτ' : ‖(τq : C7)‖ ≤ 1 := by
    rw [← hιτ, norm_ιC]
    exact PadicInt.norm_le_one τ
  have nR : ∀ q : ℚ, ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := fun q => by rw [← map_ratCast ιQ, norm_ιQ]
  have hBC : ‖(Bq : C7)‖ ≤ 1 := by rw [nR]; exact hB
  have hCC : ‖(Cq : C7)‖ ≤ 1 := by rw [nR]; exact hC
  have tri := fun σ => HPos.place_trichotomy hN0 hMpos hd hτ1 hτh hh' hτ' hx0 hy0 hx1 hy1 hX E1
    E2 σ
  -- no `T` place: it would have `1 < ‖B‖`
  have noT : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 → ‖emb σ (1 - x)‖ = 1 →
      ‖emb σ y‖ = 1 → ‖emb σ (1 - y)‖ = 1 →
      ¬ ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1 := by
    intro σ h1 h2 h3 h4 hD
    obtain ⟨E1', e1, e2, -, E2'⟩ := TPlace.signed_eqs (d := d) (n := n) hy0 hx1 hX E1 E2
    obtain ⟨-, -, -, -, -, -, -, -, -, hB1, -, -⟩ := TPlace.tplace_at (Bq := Bq) (Cq := Cq)
      (rq := rq) hh' hx1 hy1 hX E1' E2' hdet hlam1 hlam2 hlam3 σ h1 h2 h3 h4 hD
    linarith
  by_cases hU : ∃ σU : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σU x‖ = 1 ∧ ‖emb σU (1 - x)‖ = 1 ∧
      ‖emb σU y‖ = 1 ∧ ‖emb σU (1 - y)‖ = 1 ∧
      ‖emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1
  swap
  · -- all places are nonunit
    rw [← card_embeddings, ← Finset.card_univ]
    refine le_trans (Finset.card_le_card ?_)
      ((nonunit_embeddings_le_two' hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq hτq h τ hh hτ hNM
        hgen hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1).trans (by norm_num))
    intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases tri σ with hNσ | ⟨h1, h2, h3, h4, h5⟩
    · exact hNσ
    · exfalso
      rcases lt_or_eq_of_le h5 with hlt | heq
      · exact noT σ h1 h2 h3 h4 hlt
      · exact hU ⟨σ, h1, h2, h3, h4, heq⟩
  -- every place is `U`
  obtain ⟨σU, hUx, hU1x, hUy, hU1y, hUD⟩ := hU
  have allU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧
      ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1 := by
    intro σ
    rcases tri σ with hNσ | ⟨h1, h2, h3, h4, h5⟩
    · exact absurd hNσ (NUInt.no_nonunit_of_unit_place_int hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq
        rq h τ hh hτ hNM hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1 hB hC σU hUx hUy hU1x hU1y hUD σ)
    · exact ⟨h1, h2, h3, h4, le_antisymm h5 (not_lt.mp (noT σ h1 h2 h3 h4))⟩
  -- the data in the form of `KFacts`
  have c1 : ((1 : ℚ) : K) = 1 := Rat.cast_one
  have cb : ((-hq : ℚ) : K) = -(hq : K) := Rat.cast_neg hq
  have hDK : hessDet ((1 : ℚ) : K) ((-hq : ℚ) : K) (τq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0 := by
    rw [c1, cb, ← hX]
    exact hdet
  have hl1K : lam ((1 : ℚ) : K) ((-hq : ℚ) : K) (τq : K) (Bq : K) (Cq : K) (x / (1 - x))
      (y / (1 - y)) 1 = (rq : K) := by
    rw [c1, cb, ← hX]
    exact hlam1
  have hlK : ∀ j ∈ [2, 3, 4, 5], lam ((1 : ℚ) : K) ((-hq : ℚ) : K) (τq : K) (Bq : K) (Cq : K)
      (x / (1 - x)) (y / (1 - y)) j = 0 := by
    intro j hj
    rw [c1, cb, ← hX]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hlam2
    · exact hlam3
    · exact hlam4
    · exact hlam5
  have hUK : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧
      ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 := fun σ =>
    ⟨(allU σ).1, (allU σ).2.1, (allU σ).2.2.1, (allU σ).2.2.2.1⟩
  have hDuK : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (hessDet ((1 : ℚ) : K) ((-hq : ℚ) : K) (τq : K)
      (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
    intro σ
    rw [c1, cb, ← hX]
    exact (allU σ).2.2.2.2
  -- the Nahm equations with one denominator `2Nd`
  have hqN : (N : ℚ) * hq = M := by
    have e := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) hNM
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, hh] at e
    exact_mod_cast e
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hτd : τq * d = n := by
    rw [hτq]
    exact div_mul_cancel₀ (n : ℚ) hdq
  have hm7 : Nat.Coprime 7 (2 * N * d) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (by decide) hN) hd7
  have N1 : (1 - x) ^ (2 * N * d) = x ^ (((2 * N * d : ℕ) : ℤ)) *
      y ^ (-((2 * M * d : ℕ) : ℤ)) := by
    have e : (1 - x) ^ (2 * N * d) * y ^ (2 * M * d) = x ^ (2 * N * d) := by
      rw [pow_mul (1 - x) (2 * N) d, pow_mul y (2 * M) d, pow_mul x (2 * N) d, ← mul_pow, E1]
    rw [zpow_neg, zpow_natCast, zpow_natCast, ← e, mul_assoc ((1 - x) ^ (2 * N * d)),
      mul_inv_cancel₀ (pow_ne_zero _ hy0), mul_one]
  have N2 : (1 - y) ^ (2 * N * d) = x ^ (-((2 * M * d : ℕ) : ℤ)) * y ^ (2 * n * N) := by
    rw [zpow_neg, zpow_natCast, ← E2, mul_comm ((1 - y) ^ (2 * N * d)), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
  have ha' : (1 : ℚ) * ((2 * N * d : ℕ) : ℚ) = ((((2 * N * d : ℕ) : ℤ)) : ℚ) := by
    first
      | (push_cast; ring)
      | push_cast
  have hb' : (-hq) * ((2 * N * d : ℕ) : ℚ) = ((-((2 * M * d : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 * (d : ℚ)) * hqN
  have hd' : τq * ((2 * N * d : ℕ) : ℚ) = ((2 * n * N : ℤ) : ℚ) := by
    push_cast
    linear_combination (2 * (N : ℚ)) * hτd
  -- `r` is integral: `Ψ₁ = D³ r` at the `U` place
  have P := Thm221.pt_of 1 (-hq) τq Bq Cq rq hx1 hy1 N1 N2 hDK hl1K hlK σU (hUK σU)
  have hD1 : ‖hessDet ((1 : ℚ) : C7) ((-hq : ℚ) : C7) (τq : C7) (emb σU (x / (1 - x)))
      (emb σU (y / (1 - y)))‖ = 1 := by
    have e := hDuK σU
    rwa [map_hessDet (emb σU), map_ratCast (emb σU), map_ratCast (emb σU),
      map_ratCast (emb σU)] at e
  have ia : ‖((1 : ℚ) : C7)‖ ≤ 1 := by rw [Rat.cast_one, norm_one]
  have ib : ‖((-hq : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_neg, norm_neg]
    exact hh'.le
  obtain ⟨iR, -, -⟩ := Int14.int_vals ia ib hτ' hBC hCC P.uX.le P.uY.le
  have hr : ‖(rq : C7)‖ ≤ 1 := by
    have e := (Asm22.Psi_one P.h1).symm.trans (Div14.psi_one _ _ _ _ _ _ _ P.hD0)
    have hn := congrArg norm e
    rw [norm_mul, norm_pow, hD1, one_pow, one_mul] at hn
    rw [hn]
    exact iR
  -- the residues
  obtain ⟨τ0, hτ0, cτ⟩ := UCap.exists_res hτ'
  obtain ⟨J0, hJ0, cJ⟩ := UCap.exists_res hBC
  obtain ⟨K0, hK0, cK⟩ := UCap.exists_res hCC
  obtain ⟨R0, hR0, cR⟩ := UCap.exists_res hr
  have ca : ‖((1 : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_one, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have cb0 : ‖((-hq : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero, Rat.cast_neg, norm_neg]
    exact hh'
  have F : Sec16.T163.KFacts 1 (-hq) τq Bq Cq rq x y ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
      (τ0 : ZMod 7) (J0 : ZMod 7) (K0 : ZMod 7) (R0 : ZMod 7) :=
    { nahm := ⟨2 * N * d, ((2 * N * d : ℕ) : ℤ), -((2 * M * d : ℕ) : ℤ), 2 * n * N, hm7, ha',
        hb', hd', N1, N2⟩
      hgen := hgen
      hx0 := hx0
      hy0 := hy0
      hx1 := hx1
      hy1 := hy1
      hD0 := hDK
      hl1 := hl1K
      hl := hlK
      hU := hUK
      hDu := hDuK
      ra := RK.digit ca
      rb := RK.digit cb0
      rd := RK.digit cτ
      rB := RK.digit cJ
      rC := RK.digit cK
      rr := RK.digit cR }
  -- the census at `(1, 0, τ̄, B̄, C̄, r̄)`
  by_cases h428 : (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7), (J0 : ZMod 7),
      (K0 : ZMod 7), (R0 : ZMod 7)) ∈ Sec16.fibs428
  · exact Sec16.T163.thm163 ρ h428 F
  by_cases hcub : (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7), (J0 : ZMod 7),
      (K0 : ZMod 7), (R0 : ZMod 7)) ∈ cubFibs
  · exact (cub_census ρ hcub F).trans (by norm_num)
  have hex : exFibN (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7), (J0 : ZMod 7),
      (K0 : ZMod 7), (R0 : ZMod 7)) = false := by
    simp only [exFibN, U1S.exFib, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨h428, no5n hτ0 hJ0 hK0 hR0⟩, hcub⟩
  exact kf_censusN (v := (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7), (J0 : ZMod 7),
    (K0 : ZMod 7), (R0 : ZMod 7))) F (matn_all hτ0) hex

end NahmDR.NInt
