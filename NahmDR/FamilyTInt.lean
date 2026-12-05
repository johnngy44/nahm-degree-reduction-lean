import NahmDR.FamilyOne
import NahmDR.FamilyTQ
import NahmDR.Residue7

/-!
# Family T: the integral chart at depth zero

Row E1a.T of Table 6, the part of the integral chart (Section 7.4 of the paper) that the reduction
modulo seven settles without refinement. For `h, B, C ∈ ℚ ∩ ℤ₇` with `0 < h < 1`:

* the Nahm relation is `X^{N-M} (1 + X)^M = 1` for `h = M/N` (`famT_rel`), so `X` is an algebraic
  integer and its minimal polynomial `μ` reduces modulo seven to a polynomial `μ̄` coprime to `X`
  and `X + 1`;
* `λ₂ = λ₃ = λ₄ = 0` gives `Q₂(X) = Q₃(X) = Q₄(X) = 0` (`famT_Q_root`), hence `μ̄ ∣ Q̄ⱼ`;
* for every residue class `(h̄, B̄, C̄)` outside the eleven classes of `famTExc`, a checked gcd
  certificate shows that a common divisor of `Q̄₂, Q̄₃, Q̄₄` coprime to `X` and `X + 1` has degree
  at most four (`famT_table`, by running `checkPs` on all `343` classes).

Hence `[K : ℚ] ≤ 4` on those classes (`famT_int_depth0`). The eleven remaining classes are the two
identically vanishing classes `(0, 2, 5), (0, 5, 2)` of the paper, the classes with `h̄ ∈ {0, 1}`
where the reduced equations share a repeated or a large factor, and are treated by the digit
refinement of Lemma 7.3 (not yet formalized).
-/

namespace NahmDR

namespace FamilyT

open Calc QPoly FPoly Residue7

/-! ## The residue table -/

/-- The classes `(h̄, B̄, C̄)` not settled at depth zero. -/
def famTExc : List (ZMod 7 × ZMod 7 × ZMod 7) :=
  [(0, 0, 0), (0, 2, 5), (0, 5, 2), (1, 0, 0), (1, 1, 6), (1, 2, 5), (1, 3, 4), (1, 4, 3),
    (1, 4, 4), (1, 5, 2), (1, 6, 1)]

/-- The reductions `Q̄₂, Q̄₃, Q̄₄` at the residues `(a, b, c)` of `(h, B, C)`. -/
def famTPs (a b c : ZMod 7) : List FP :=
  [redQ a b c Q2lit, redQ a b c Q3lit, redQ a b c Q4lit]

/-- **The depth-zero table.** Every class outside `famTExc` has a certificate with bound `4`. -/
theorem famT_table : ∀ a b c : ZMod 7, (a, b, c) ∉ famTExc → checkPs (famTPs a b c) 4 = true := by
  native_decide

/-! ## The equations at the Nahm point -/

/-- `Ψⱼ` of family T from the calculator, for `j ≤ 4`. -/
theorem famT_Psi (X h B C : ℝ) (hD : (1 + X) ^ 2 - h ^ 2 ≠ 0) {j : ℕ} (hj : j ≤ 4) :
    eval (FamilyOne.wT X h B C) (get psiT4 j) = Psi 1 (-h) 1 B C X X j := by
  have e1 : eval (FamilyOne.wT X h B C) (const 6 1) = 1 := by simp [eval_const]
  have e2 : eval (FamilyOne.wT X h B C) (neg (var 6 3)) = -h := by
    simp [eval_neg, eval_var, FamilyOne.wT]
  have e3 : eval (FamilyOne.wT X h B C) (var 6 4) = B := by simp [eval_var, FamilyOne.wT]
  have e4 : eval (FamilyOne.wT X h B C) (var 6 5) = C := by simp [eval_var, FamilyOne.wT]
  have e5 : eval (FamilyOne.wT X h B C) (var 6 2) = X := by simp [eval_var, FamilyOne.wT]
  have hD' : hessDet (eval (FamilyOne.wT X h B C) (const 6 1))
      (eval (FamilyOne.wT X h B C) (neg (var 6 3))) (eval (FamilyOne.wT X h B C) (const 6 1))
      (eval (FamilyOne.wT X h B C) (var 6 2)) (eval (FamilyOne.wT X h B C) (var 6 2)) ≠ 0 := by
    rw [e1, e2, e5, hessDet]
    convert hD using 1
    ring
  have hc := PsiL_correct (FamilyOne.wT X h B C) 6 (const 6 1) (neg (var 6 3)) (const 6 1)
    (var 6 4) (var 6 5) (var 6 2) (var 6 2) (by decide) (by decide) (by decide) (by decide) 4
    famT_degAll hD' hj
  rw [e1, e2, e3, e4, e5] at hc
  exact hc

/-- `λⱼ = 0` gives `Qⱼ(X) = 0` (`j = 2, 3, 4`). -/
theorem famT_Q_root (X h B C : ℝ) (hX : 0 < X) (hh : 0 < h) (hD : (1 + X) ^ 2 - h ^ 2 ≠ 0)
    (Q : QPoly) {j : ℕ} (hj : j ≤ 4) (hchk : sub (get psiT4 j) (mul (facT j) Q) = [])
    (hlam : lam 1 (-h) 1 B C X X j = 0) : eval (FamilyOne.wT X h B C) Q = 0 := by
  have e1 : eval (FamilyOne.wT X h B C) (const 6 1) = 1 := by simp [eval_const]
  have e5 : eval (FamilyOne.wT X h B C) (var 6 2) = X := by simp [eval_var, FamilyOne.wT]
  have e6 : eval (FamilyOne.wT X h B C) (var 6 3) = h := by simp [eval_var, FamilyOne.wT]
  have hk := congrArg (eval (FamilyOne.wT X h B C)) hchk
  rw [eval_sub, eval_mul, eval_nil, sub_eq_zero, famT_Psi X h B C hD hj, Psi, hlam, mul_zero]
    at hk
  have hfac : eval (FamilyOne.wT X h B C) (facT j) = (1 + (X + h)) ^ j * (X * (1 + X)) := by
    simp only [facT, eval_mul, eval_pow, eval_add, e1, e5, e6]
  rw [hfac] at hk
  have hne : (1 + (X + h)) ^ j * (X * (1 + X)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hk.symm).resolve_left hne

theorem aeval_spec_ptT (Xv : ℝ) (p3 p4 p5 : ℚ) (Q : QPoly) :
    Polynomial.aeval Xv (spec id (ptT p3 p4 p5) Q) =
      eval (FamilyOne.wT Xv (p3 : ℝ) (p4 : ℝ) (p5 : ℝ)) Q := by
  rw [aeval_spec]
  congr 1
  funext k
  simp only [ptT, FamilyOne.wT]
  split_ifs <;> simp [eq_ratCast]

/-- The Nahm relation, for real exponent `h = M/N` (`0 < M < N`): if `1 - x = x · x^{-h}`, then
`X = x/(1 - x)` satisfies `X^{N-M} (X + 1)^M = 1`. -/
theorem famT_rel_real (hr : ℝ) (N M : ℕ) (hNpos : 0 < N) (hMN : M < N)
    (hhc : hr = (M : ℝ) / (N : ℝ)) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hN : 1 - x = x * x ^ (-hr)) :
    (x / (1 - x)) ^ (N - M) * (x / (1 - x) + 1) ^ M = 1 := by
  have hx0 : 0 < x := hx.1
  have hu0 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hneg : -hr * (N : ℝ) = -((M : ℕ) : ℝ) := by
    rw [hhc, neg_mul, div_mul_cancel₀ (M : ℝ) hN0]
  have hpow : (x ^ (-hr)) ^ N = (x ^ M)⁻¹ := by
    rw [← Real.rpow_natCast (x ^ (-hr)) N, ← Real.rpow_mul hx0.le, hneg,
      Real.rpow_neg hx0.le, Real.rpow_natCast]
  have key : (1 - x) ^ N * x ^ M = x ^ N := by
    rw [hN, mul_pow, hpow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0.ne'), mul_one]
  have hsplit : x ^ N = x ^ (N - M) * x ^ M := by rw [← pow_add, Nat.sub_add_cancel hMN.le]
  have key2 : (1 - x) ^ N = x ^ (N - M) := by
    rw [hsplit] at key
    exact mul_right_cancel₀ (pow_ne_zero _ hx0.ne') key
  have hX1 : x / (1 - x) + 1 = 1 / (1 - x) := by
    rw [show (1 : ℝ) / (1 - x) = (x + (1 - x)) / (1 - x) by ring, add_div, div_self hu0]
  rw [hX1, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
    Nat.sub_add_cancel hMN.le, key2, div_self (pow_ne_zero _ hx0.ne')]

/-- **The Nahm relation of family T.** For `h = M/N` (`0 < M < N`, `M = num h`, `N = den h`) and
`1 - x = x^{1-h}`, `X = x/(1 - x)` satisfies `X^{N-M} (X + 1)^M = 1`. -/
theorem famT_rel (h : ℚ) (hh0 : 0 < h) (hh1 : h < 1) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hN : 1 - x = x ^ ((1 : ℚ) : ℝ) * x ^ ((-h : ℚ) : ℝ)) :
    1 ≤ h.den - h.num.toNat ∧ 1 ≤ h.num.toNat ∧
      (x / (1 - x)) ^ (h.den - h.num.toNat) * (x / (1 - x) + 1) ^ h.num.toNat = 1 := by
  have hnum : 0 < h.num := Rat.num_pos.mpr hh0
  have hMz : ((h.num.toNat : ℕ) : ℤ) = h.num := Int.toNat_of_nonneg hnum.le
  have hNpos : (0 : ℝ) < h.den := Nat.cast_pos.mpr h.den_pos
  have hhc : (h : ℝ) = (h.num.toNat : ℝ) / (h.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hMz.symm
  have hMN : h.num.toNat < h.den := by
    have h1 : (h : ℝ) < 1 := by exact_mod_cast hh1
    rw [hhc, div_lt_one hNpos] at h1
    exact_mod_cast h1
  have hM1 : 1 ≤ h.num.toNat := by
    have h2 : (0 : ℤ) < ((h.num.toNat : ℕ) : ℤ) := by rw [hMz]; exact hnum
    omega
  rw [Rat.cast_one, Real.rpow_one, Rat.cast_neg] at hN
  exact ⟨by omega, hM1, famT_rel_real h h.den h.num.toNat h.den_pos hMN hhc x hx hN⟩

/-! ## The theorem -/

open scoped IntermediateField in
/-- **Family T, integral chart, depth zero: `[K : ℚ] ≤ 4`.** Matrix `(1, -h; -h, 1)` with
`0 < h < 1`, rational shifts `B, C`; `h, B, C` are `7`-integral and their residue class is not one
of the eleven classes of `famTExc`; `λ₂ = λ₃ = λ₄ = 0`. -/
theorem famT_int_depth0 (h B C : ℚ) (hh0 : 0 < h) (hh1 : h < 1)
    (h7 : ¬ 7 ∣ h.den) (hB7 : ¬ 7 ∣ B.den) (hC7 : ¬ 7 ∣ C.den)
    (hcls : (red h, red B, red C) ∉ famTExc)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ ((1 : ℚ) : ℝ) * y ^ ((-h : ℚ) : ℝ))
    (hN₂ : 1 - y = x ^ ((-h : ℚ) : ℝ) * y ^ ((1 : ℚ) : ℝ))
    (hlam : ∀ j ∈ ({2, 3, 4} : Finset ℕ), lamAt 1 (-h) 1 B C x y j = 0) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 4 := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hh1R : (h : ℝ) < 1 := by exact_mod_cast hh1
  have hh' : (h : ℝ) ^ 2 < 1 := by nlinarith
  have hxy : x = y := nahm_point_symm (by norm_num) (by push_cast; nlinarith) rfl hx hy hN₁ hN₂
  subst hxy
  obtain ⟨hk, hM, hrel⟩ := famT_rel h hh0 hh1 x hx hN₁
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  set Xv := x / (1 - x) with hXv
  have hXpos : 0 < Xv := div_pos hx.1 hx1
  have hD1 : 0 < 1 + Xv - h := by linarith
  have hD2 : 0 < 1 + Xv + h := by linarith
  have hDpos : 0 < (1 + Xv) ^ 2 - (h : ℝ) ^ 2 := by nlinarith
  have hlamj : ∀ j ∈ ({2, 3, 4} : Finset ℕ), lam 1 (-(h : ℝ)) 1 B C Xv Xv j = 0 := by
    intro j hj
    simpa [lamAt] using hlam j hj
  have hroot : ∀ Q ∈ [Q2lit, Q3lit, Q4lit],
      Polynomial.aeval Xv (spec id (ptT h B C) Q) = 0 := by
    intro Q hQ
    rw [aeval_spec_ptT]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact famT_Q_root Xv h B C hXpos hhR hDpos.ne' Q2lit (by norm_num) famT_Q_check.1
        (hlamj 2 (by simp))
    · exact famT_Q_root Xv h B C hXpos hhR hDpos.ne' Q3lit (by norm_num) famT_Q_check.2.1
        (hlamj 3 (by simp))
    · exact famT_Q_root Xv h B C hXpos hhR hDpos.ne' Q4lit (by norm_num) famT_Q_check.2.2
        (hlamj 4 (by simp))
  have hint7 : ∀ Q ∈ [Q2lit, Q3lit, Q4lit], ∀ t ∈ Q, ¬ 7 ∣ t.2.den := by
    intro Q hQ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact int7_of_int7B Q_int7.1
    · exact int7_of_int7B Q_int7.2.1
    · exact int7_of_int7B Q_int7.2.2
  have hfin := finrank_le_of_checkPs Xv _ _ hk hM hrel (famTPs (red h) (red B) (red C)) 4
    (famT_table _ _ _ hcls) (fun hint P hP => by
      simp only [famTPs, List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl
      · exact minpoly_map_dvd Xv hint Q2lit (hint7 _ (by simp)) h B C h7 hB7 hC7
          (hroot _ (by simp))
      · exact minpoly_map_dvd Xv hint Q3lit (hint7 _ (by simp)) h B C h7 hB7 hC7
          (hroot _ (by simp))
      · exact minpoly_map_dvd Xv hint Q4lit (hint7 _ (by simp)) h B C h7 hB7 hC7
          (hroot _ (by simp)))
  have hxX : x = Xv / (1 + Xv) := by
    rw [eq_div_iff (show (0 : ℝ) < 1 + Xv by linarith).ne', hXv]
    field_simp
    ring
  have hfield : jointField x x = ℚ⟮Xv⟯ := by
    have hmem : x ∈ ℚ⟮Xv⟯ := by
      rw [hxX]
      exact div_mem (IntermediateField.mem_adjoin_simple_self ℚ Xv)
        (add_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self ℚ Xv))
    refine FamilyOne.jointField_eq_adjoin hmem hmem ?_
    have hxm : x ∈ jointField x x := IntermediateField.subset_adjoin ℚ _ (by simp)
    rw [hXv]
    exact div_mem hxm (sub_mem (one_mem _) hxm)
  rw [hfield]
  exact hfin

end FamilyT

end NahmDR
