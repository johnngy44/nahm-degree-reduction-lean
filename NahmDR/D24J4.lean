import NahmDR.D24J4Data
import NahmDR.D24Width

/-!
# Theorem 4.1: the count for `j = 4`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, proof of Theorem 4.1, the case where the component `G` of `f_r` through the Nahm point
divides `Ψ₂` and `Ψ₃` but not `Ψ₄`.

* `vST`, `eval_toST`, `applyAll_Lsub4`, `Psixy4_eq_rhs`: the coordinates `S = a + X`, `T = d + Y` of
  `D24J4Data`, the order of the substitutions there, and the check `div4Chk_ok` (one coefficient
  of `Bⁱ Cʲ` at a time) assembled into one identity.
* `Psi4xy_div`: Lemma 4.23 for `j = 4` in `ℚ[X, Y]`, from `div4Chk_ok`.
* `Psi4xy_eq`: `Ψ₄ = D⁴ σ₄ + f_r Φ₄` with `σ₄ = c₄₀ + r c₄₁ D² + r² c₄₂ D⁴ + r³ c₄₃ D⁶ + r⁴ c₄₄ D⁸`,
  of degree at most `8` in `X` and in `Y` (the proof of Corollary 4.25 for `j = 4`).
* `bound_j4`: if `λ₁ = r`, `λ₄ = 0`, and an irreducible factor `G` of `f_r` through the Nahm point
  has degrees `w` in `X` and `h` in `Y` with `w + h ≤ 3` and does not divide `Ψ₄`, then `ℚ(x, y)`
  is a number field of degree at most `8 (w + h) ≤ 24`.
* `Sixfold22`: the remaining case `w = h = 2`, where Theorem 4.17 (sixfold cancellation along the
  determinant conic) is needed; `caseJ4_of` derives `CaseJ4` from it, with the width lemma and the
  decoupled cases.
* `initial_bound_of`: Theorem 4.1 (`InitialBoundStatement`) from `Sixfold22` and `CaseCommon`.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## The coordinates `S, T` -/

/-- The point with `S = a + X` and `T = d + Y` in the variables `35`, `36`. -/
def vST (a b d B C : ℚ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  if i = 35 then MvPolynomial.C a + X 0 else if i = 36 then MvPolynomial.C d + X 1 else
    vXY a b d B C i

section Coord

variable (a b d B C : ℚ)

theorem vST_update :
    Function.update (Function.update (vST a b d B C) 36 (X 1)) 35 (X 0) = vXY a b d B C := by
  funext i
  by_cases h35 : i = 35
  · subst h35
    rw [Function.update_self]
    simp [vXY]
  · by_cases h36 : i = 36
    · subst h36
      rw [Function.update_of_ne (by decide : (36 : ℕ) ≠ 35), Function.update_self]
      simp [vXY]
    · rw [Function.update_of_ne h35, Function.update_of_ne h36]
      simp [vST, h35, h36]

/-- Evaluating after `toST` at `vST` is evaluating at `vXY`. -/
theorem eval_toST (p : QPoly) :
    QPoly.eval (vST a b d B C) (toST p) = QPoly.eval (vXY a b d B C) p := by
  rw [toST, Univ.eval_substVar, Univ.eval_substVar]
  have h36 : QPoly.eval (vST a b d B C) (QPoly.sub (QPoly.var 37 36) (QPoly.var 37 32)) = X 1 := by
    simp [QPoly.eval_sub, QPoly.eval_var, vST, vXY]
  rw [h36]
  have h35 : QPoly.eval (Function.update (vST a b d B C) 36 (X 1))
      (QPoly.sub (QPoly.var 37 35) (QPoly.var 37 30)) = X 0 := by
    simp [QPoly.eval_sub, QPoly.eval_var, vST, vXY]
  rw [h35, vST_update]

theorem degX_vST (i : ℕ) : degreeOf 0 (vST a b d B C i) ≤ wtX i := by
  unfold vST
  split_ifs with h35 h36
  · subst h35
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_C]
      exact Nat.zero_le _
    · rw [degreeOf_X, if_pos rfl]
      simp [wtX]
  · subst h36
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_C]
      exact Nat.zero_le _
    · rw [degreeOf_X, if_neg (show (0 : Fin 2) ≠ 1 by decide)]
      exact Nat.zero_le _
  · exact degX_vXY a b d B C i

theorem degY_vST (i : ℕ) : degreeOf 1 (vST a b d B C i) ≤ wtY i := by
  unfold vST
  split_ifs with h35 h36
  · subst h35
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_C]
      exact Nat.zero_le _
    · rw [degreeOf_X, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
      exact Nat.zero_le _
  · subst h36
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_C]
      exact Nat.zero_le _
    · rw [degreeOf_X, if_pos rfl]
      simp [wtY]
  · exact degY_vXY a b d B C i

end Coord

/-- The substitutions of `Lsub4` are those of `Div14.Lsub`, in another order. -/
theorem Lsub4_pre : ∀ is ∈ Lsub4, is.1 < 30 ∧ ∀ t ∈ is.2, ∀ k < 30, t.1.getD k 0 = 0 := by
  intro is h
  apply Div14.Lsub_pre
  unfold Lsub4 at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hi30 : i < 30 := by
    simp only [ord4, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
      or_false] at hi
    omega
  unfold Div14.Lsub
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi30, rfl⟩

/-- The order of the substitutions does not matter. -/
theorem applyAll_Lsub4 {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℕ → R) :
    Univ.applyAll v Lsub4 = Univ.applyAll v Div14.Lsub := by
  funext k
  by_cases hk : k < 30
  · have hmem : k ∈ ord4 := by
      simp only [ord4, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
        or_false]
      omega
    have e4 : Univ.applyAll v Lsub4 k = QPoly.eval v (Div14.sig k) :=
      Div14.applyAll_map v Div14.sig ord4 k hmem
    rw [e4, Div14.applyAll_Lsub v hk]
  · rw [Univ.applyAll_of_ge v (n := 30) Lsub4 (fun is h => (Lsub4_pre is h).1) k (by omega),
      Univ.applyAll_of_ge v (n := 30) Div14.Lsub (fun is h => (Div14.Lsub_pre is h).1) k
        (by omega)]

/-- The decomposition by the exponent of the variable `z`, over any range beyond the largest
exponent. -/
theorem eval_eq_sum_groupAt_lt {S : Type*} [CommRing S] [Algebra ℚ S] (v : ℕ → S) (z : ℕ)
    (q : QPoly) {N : ℕ} (hN : Univ.maxExp z q < N) :
    QPoly.eval v q = ∑ k ∈ Finset.range N, v z ^ k * QPoly.eval v (Univ.groupAt z k q) := by
  rw [eval_eq_sum_groupAt v z q]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro k hk hk'
    rw [Finset.mem_range] at hk hk'
    rw [groupAt_eq_nil_of_lt (z := z) (k := k) (q := q) (by omega), QPoly.eval_nil, mul_zero]

theorem eval_lhs4 (a b d B C : ℚ) (P : QPoly) (i j : ℕ) :
    QPoly.eval (vST a b d B C) (lhs4 P i j) =
      QPoly.eval (Univ.applyAll (vXY a b d B C) Div14.Lsub) (piece4 P i j) := by
  rw [lhs4, eval_toST, Univ.eval_substAll (vXY a b d B C) (n := 30) Lsub4 _ Lsub4_pre,
    Univ.eval_normalize, applyAll_Lsub4]

/-- `Ψ₄` is the right-hand side `rhs4`, evaluated at `S = a + X`, `T = d + Y`: the coefficients of
`Bⁱ Cʲ` agree by `div4Chk_ok`. -/
theorem Psixy4_eq_rhs (a b d B C : ℚ) :
    Psixy 4 a b d B C = QPoly.eval (vST a b d B C) rhs4 := by
  have hchk := div4Chk_ok
  simp only [chk4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨⟨⟨h6, h7⟩, h33⟩, h34⟩, hall⟩ := hchk
  have hw6 : Univ.applyAll (vXY a b d B C) Div14.Lsub 6 = vST a b d B C 33 := by
    rw [Div14.applyAll_Lsub (vXY a b d B C) (k := 6) (by norm_num)]
    simp [Div14.sig, QPoly.eval_var, vST, vXY]
  have hw7 : Univ.applyAll (vXY a b d B C) Div14.Lsub 7 = vST a b d B C 34 := by
    rw [Div14.applyAll_Lsub (vXY a b d B C) (k := 7) (by norm_num)]
    simp [Div14.sig, QPoly.eval_var, vST, vXY]
  have hL : Psixy 4 a b d B C = ∑ i ∈ Finset.range 6,
      Univ.applyAll (vXY a b d B C) Div14.Lsub 6 ^ i * ∑ j ∈ Finset.range 6,
        Univ.applyAll (vXY a b d B C) Div14.Lsub 7 ^ j *
          QPoly.eval (Univ.applyAll (vXY a b d B C) Div14.Lsub) (piece4 (BP.psiLit 4) i j) := by
    rw [Psixy, Sj, Univ.eval_substAll (vXY a b d B C) (n := 30) Div14.Lsub _ Div14.Lsub_pre,
      eval_eq_sum_groupAt_lt (Univ.applyAll (vXY a b d B C) Div14.Lsub) 6 _ h6]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_eq_sum_groupAt_lt (Univ.applyAll (vXY a b d B C) Div14.Lsub) 7 _
      (h7 i (Finset.mem_range.mp hi))]
    rfl
  have hR : QPoly.eval (vST a b d B C) rhs4 = ∑ i ∈ Finset.range 6,
      vST a b d B C 33 ^ i * ∑ j ∈ Finset.range 6,
        vST a b d B C 34 ^ j * QPoly.eval (vST a b d B C) (rhs4p rhs4 i j) := by
    rw [eval_eq_sum_groupAt_lt (vST a b d B C) 33 _ h33]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_eq_sum_groupAt_lt (vST a b d B C) 34 _ (h34 i (Finset.mem_range.mp hi))]
    rfl
  rw [hL, hR, hw6, hw7]
  refine Finset.sum_congr rfl fun i hi => congrArg (fun s => vST a b d B C 33 ^ i * s) ?_
  refine Finset.sum_congr rfl fun j hj => congrArg (fun s => vST a b d B C 34 ^ j * s) ?_
  have h0 : Univ.normalize (Div14.padM 37
      (QPoly.sub (lhs4 (BP.psiLit 4) i j) (rhs4p rhs4 i j))) = [] :=
    List.isEmpty_iff.mp (hall i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
  have e := Univ.eval_normalize (vST a b d B C)
    (Div14.padM 37 (QPoly.sub (lhs4 (BP.psiLit 4) i j) (rhs4p rhs4 i j)))
  rw [h0, QPoly.eval_nil, Div14.eval_padM, QPoly.eval_sub] at e
  rw [← eval_lhs4 a b d B C (BP.psiLit 4) i j]
  exact sub_eq_zero.mp e.symm

/-! ## The cofactors in `ℚ[X, Y]` -/

/-- `c₄₀ ∈ ℚ[X, Y]`. -/
def c40xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vST a b d B C) c40Q

/-- `c₄₁ ∈ ℚ[X, Y]`. -/
def c41xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vST a b d B C) c41Q

/-- `c₄₂ ∈ ℚ[X, Y]`. -/
def c42xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vST a b d B C) c42Q

/-- `c₄₃ ∈ ℚ[X, Y]`. -/
def c43xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vST a b d B C) c43Q

/-- `σ₄ = c₄₀ + r c₄₁ D² + r² c₄₂ D⁴ + r³ c₄₃ D⁶ + r⁴ c₄₄ D⁸` (proof of Corollary 4.25). -/
def sigma4 (a b d B C r : ℚ) : MvPolynomial (Fin 2) ℚ :=
  c40xy a b d B C + MvPolynomial.C r * c41xy a b d B C * Dxy a b d B C ^ 2 +
    MvPolynomial.C (r ^ 2) * c42xy a b d B C * Dxy a b d B C ^ 4 +
      MvPolynomial.C (r ^ 3) * c43xy a b d B C * Dxy a b d B C ^ 6 +
        MvPolynomial.C (292896 / 125 * r ^ 4) * Dxy a b d B C ^ 8

variable (a b d B C r : ℚ)

/-- **Lemma 4.23 for `j = 4`**, as an identity in `ℚ[X, Y]`. -/
theorem Psi4xy_div : Psixy 4 a b d B C =
    MvPolynomial.C (292896 / 125 : ℚ) * R1xy a b d B C ^ 4 +
      c43xy a b d B C * R1xy a b d B C ^ 3 * Dxy a b d B C +
        c42xy a b d B C * R1xy a b d B C ^ 2 * Dxy a b d B C ^ 2 +
          c41xy a b d B C * R1xy a b d B C * Dxy a b d B C ^ 3 +
            c40xy a b d B C * Dxy a b d B C ^ 4 := by
  have e := Psixy4_eq_rhs a b d B C
  have eR : QPoly.eval (vST a b d B C) R1st = R1xy a b d B C := by
    rw [R1st, eval_toST]
    rfl
  have eD : QPoly.eval (vST a b d B C) Dst = Dxy a b d B C := by
    simp only [Dst, Dxy, Div14.Dq, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_add, QPoly.eval_var]
    simp [vST, vXY]
  have e4 : algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (292896 / 125) =
      MvPolynomial.C (292896 / 125 : ℚ) := by
    rw [MvPolynomial.algebraMap_eq]
  simp only [rhs4, hor3, hor2, hor1, D2st, D3st, D4st, QPoly.eval_add, QPoly.eval_smul,
    QPoly.eval_mul, eR, eD, e4] at e
  rw [c40xy, c41xy, c42xy, c43xy]
  linear_combination e

/-- `Ψ₄ = D⁴ σ₄ + f_r Φ₄`, from Lemma 4.23 and `R₁ = f_r + r D³`. -/
theorem Psi4xy_eq : Psixy 4 a b d B C = Dxy a b d B C ^ 4 * sigma4 a b d B C r +
    fr a b d B C r * (MvPolynomial.C (292896 / 125 : ℚ) * (fr a b d B C r ^ 3 +
      4 * MvPolynomial.C r * fr a b d B C r ^ 2 * Dxy a b d B C ^ 3 +
        6 * MvPolynomial.C r ^ 2 * fr a b d B C r * Dxy a b d B C ^ 6 +
          4 * MvPolynomial.C r ^ 3 * Dxy a b d B C ^ 9) +
      c43xy a b d B C * (fr a b d B C r ^ 2 +
        3 * MvPolynomial.C r * fr a b d B C r * Dxy a b d B C ^ 3 +
          3 * MvPolynomial.C r ^ 2 * Dxy a b d B C ^ 6) * Dxy a b d B C +
      c42xy a b d B C * (fr a b d B C r + 2 * MvPolynomial.C r * Dxy a b d B C ^ 3) *
        Dxy a b d B C ^ 2 + c41xy a b d B C * Dxy a b d B C ^ 3) := by
  rw [Psi4xy_div, sigma4, fr]
  simp only [map_mul, map_pow]
  ring

theorem deg_c43xy : degreeOf 0 (c43xy a b d B C) ≤ 2 ∧ degreeOf 1 (c43xy a b d B C) ≤ 2 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vST a b d B C) _).trans wdeg_c4.1,
    (degreeOf_eval_le 1 _ wtY (degY_vST a b d B C) _).trans wdeg_c4.2.1⟩

theorem deg_c42xy : degreeOf 0 (c42xy a b d B C) ≤ 4 ∧ degreeOf 1 (c42xy a b d B C) ≤ 4 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vST a b d B C) _).trans wdeg_c4.2.2.1,
    (degreeOf_eval_le 1 _ wtY (degY_vST a b d B C) _).trans wdeg_c4.2.2.2.1⟩

theorem deg_c41xy : degreeOf 0 (c41xy a b d B C) ≤ 6 ∧ degreeOf 1 (c41xy a b d B C) ≤ 6 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vST a b d B C) _).trans wdeg_c4.2.2.2.2.1,
    (degreeOf_eval_le 1 _ wtY (degY_vST a b d B C) _).trans wdeg_c4.2.2.2.2.2.1⟩

theorem deg_c40xy : degreeOf 0 (c40xy a b d B C) ≤ 8 ∧ degreeOf 1 (c40xy a b d B C) ≤ 8 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vST a b d B C) _).trans wdeg_c4.2.2.2.2.2.2.1,
    (degreeOf_eval_le 1 _ wtY (degY_vST a b d B C) _).trans wdeg_c4.2.2.2.2.2.2.2⟩

theorem deg_sigma4 :
    degreeOf 0 (sigma4 a b d B C r) ≤ 8 ∧ degreeOf 1 (sigma4 a b d B C r) ≤ 8 := by
  have key : ∀ j : Fin 2, degreeOf j (c40xy a b d B C) ≤ 8 → degreeOf j (c41xy a b d B C) ≤ 6 →
      degreeOf j (c42xy a b d B C) ≤ 4 → degreeOf j (c43xy a b d B C) ≤ 2 →
      degreeOf j (Dxy a b d B C) ≤ 1 → degreeOf j (sigma4 a b d B C r) ≤ 8 := by
    intro j h0 h1 h2 h3 hD
    have t1 : degreeOf j (MvPolynomial.C r * c41xy a b d B C * Dxy a b d B C ^ 2) ≤ 8 := by
      calc degreeOf j (MvPolynomial.C r * c41xy a b d B C * Dxy a b d B C ^ 2)
          ≤ degreeOf j (MvPolynomial.C r * c41xy a b d B C) + degreeOf j (Dxy a b d B C ^ 2) :=
            degreeOf_mul_le _ _ _
        _ ≤ degreeOf j (c41xy a b d B C) + 2 * degreeOf j (Dxy a b d B C) :=
            Nat.add_le_add (degreeOf_C_mul_le _ _ _) (degreeOf_pow_le _ _ _)
        _ ≤ 6 + 2 * 1 := Nat.add_le_add h1 (Nat.mul_le_mul le_rfl hD)
        _ = 8 := by norm_num
    have t2 : degreeOf j (MvPolynomial.C (r ^ 2) * c42xy a b d B C * Dxy a b d B C ^ 4) ≤ 8 := by
      calc degreeOf j (MvPolynomial.C (r ^ 2) * c42xy a b d B C * Dxy a b d B C ^ 4)
          ≤ degreeOf j (MvPolynomial.C (r ^ 2) * c42xy a b d B C) +
              degreeOf j (Dxy a b d B C ^ 4) :=
            degreeOf_mul_le _ _ _
        _ ≤ degreeOf j (c42xy a b d B C) + 4 * degreeOf j (Dxy a b d B C) :=
            Nat.add_le_add (degreeOf_C_mul_le _ _ _) (degreeOf_pow_le _ _ _)
        _ ≤ 4 + 4 * 1 := Nat.add_le_add h2 (Nat.mul_le_mul le_rfl hD)
        _ = 8 := by norm_num
    have t3 : degreeOf j (MvPolynomial.C (r ^ 3) * c43xy a b d B C * Dxy a b d B C ^ 6) ≤ 8 := by
      calc degreeOf j (MvPolynomial.C (r ^ 3) * c43xy a b d B C * Dxy a b d B C ^ 6)
          ≤ degreeOf j (MvPolynomial.C (r ^ 3) * c43xy a b d B C) +
              degreeOf j (Dxy a b d B C ^ 6) :=
            degreeOf_mul_le _ _ _
        _ ≤ degreeOf j (c43xy a b d B C) + 6 * degreeOf j (Dxy a b d B C) :=
            Nat.add_le_add (degreeOf_C_mul_le _ _ _) (degreeOf_pow_le _ _ _)
        _ ≤ 2 + 6 * 1 := Nat.add_le_add h3 (Nat.mul_le_mul le_rfl hD)
        _ = 8 := by norm_num
    have t4 : degreeOf j (MvPolynomial.C (292896 / 125 * r ^ 4) * Dxy a b d B C ^ 8) ≤ 8 := by
      calc degreeOf j (MvPolynomial.C (292896 / 125 * r ^ 4) * Dxy a b d B C ^ 8)
          ≤ degreeOf j (Dxy a b d B C ^ 8) := degreeOf_C_mul_le _ _ _
        _ ≤ 8 * degreeOf j (Dxy a b d B C) := degreeOf_pow_le _ _ _
        _ ≤ 8 * 1 := Nat.mul_le_mul le_rfl hD
        _ = 8 := by norm_num
    unfold sigma4
    exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
      (max_le ((degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
        (max_le h0 t1)) t2)) t3)) t4)
  exact ⟨key 0 (deg_c40xy a b d B C).1 (deg_c41xy a b d B C).1 (deg_c42xy a b d B C).1
      (deg_c43xy a b d B C).1 (deg_Dxy a b d B C).1,
    key 1 (deg_c40xy a b d B C).2 (deg_c41xy a b d B C).2 (deg_c42xy a b d B C).2
      (deg_c43xy a b d B C).2 (deg_Dxy a b d B C).2⟩

/-! ## Values at the Nahm point -/

variable {a b d B C r}

theorem aeval_Psi4xy_eq_zero {X₀ Y₀ : ℝ} (hD : hessDet (a : ℝ) b d X₀ Y₀ ≠ 0)
    (h4 : lam (a : ℝ) b d B C X₀ Y₀ 4 = 0) : aeval ![X₀, Y₀] (Psixy 4 a b d B C) = 0 := by
  rw [aeval_Psixy (j := 4) (by simp) a b d B C X₀ Y₀ hD, Psi, h4, mul_zero]

theorem aeval_sigma4_eq_zero {P : Fin 2 → ℝ} (hD : aeval P (Dxy a b d B C) ≠ 0)
    (hf : aeval P (fr a b d B C r) = 0) (hΨ : aeval P (Psixy 4 a b d B C) = 0) :
    aeval P (sigma4 a b d B C r) = 0 := by
  have h := congrArg (aeval P : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ) (Psi4xy_eq a b d B C r)
  rw [hΨ, map_add, map_mul, map_mul, hf, zero_mul, add_zero, map_pow] at h
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact absurd h' (pow_ne_zero 4 hD)
  · exact h'

/-! ## The count for `j = 4` and small width -/

/-- **Theorem 4.1, the count for `j = 4`** when the degrees `w` in `X` and `h` in `Y` of the
component satisfy `w + h ≤ 3`: if `λ₁ = r` and `λ₄ = 0` at the Nahm point, and an irreducible
factor `G` of `f_r` that vanishes there does not divide `Ψ₄`, then `ℚ(x, y)` is a number field of
degree at most `8 (w + h) ≤ 24`. -/
theorem bound_j4 (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (h1 : lamAt a b d B C x y 1 = r)
    (h4 : lamAt a b d B C x y 4 = 0) {G : MvPolynomial (Fin 2) ℚ}
    (hG : Irreducible G) (hGf : G ∣ fr a b d B C r)
    (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0) (hGΨ : ¬ G ∣ Psixy 4 a b d B C)
    (hwh : degreeOf 0 G + degreeOf 1 G ≤ 3) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 24 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hD : hessDet (a : ℝ) b d (x / (1 - x)) (y / (1 - y)) ≠ 0 :=
    (hessDet_pos ha hΔ (div_pos hx.1 (sub_pos.mpr hx.2)) (div_pos hy.1 (sub_pos.mpr hy.2))).ne'
  have hfP := aeval_fr_eq_zero hD h1
  have hΨP := aeval_Psi4xy_eq_zero hD h4
  have hDP : aeval ![x / (1 - x), y / (1 - y)] (Dxy a b d B C) ≠ 0 := by
    rw [aeval_Dxy]
    exact hD
  have hσP := aeval_sigma4_eq_zero hDP hfP hΨP
  have hGσ : ¬ G ∣ sigma4 a b d B C r := by
    intro h
    apply hGΨ
    rw [Psi4xy_eq a b d B C r]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hGf _)
  obtain ⟨hfin, hdim⟩ := bound_of_not_dvd hx1 hy1 hG hGσ hGP hσP
  refine ⟨hfin, hdim.trans ?_⟩
  obtain ⟨hs0, hs1⟩ := deg_sigma4 a b d B C r
  calc degreeOf 0 G * degreeOf 1 (sigma4 a b d B C r) +
        degreeOf 1 G * degreeOf 0 (sigma4 a b d B C r)
      ≤ degreeOf 0 G * 8 + degreeOf 1 G * 8 :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hs1) (Nat.mul_le_mul le_rfl hs0)
    _ = (degreeOf 0 G + degreeOf 1 G) * 8 := by ring
    _ ≤ 3 * 8 := Nat.mul_le_mul hwh le_rfl
    _ = 24 := by norm_num

/-! ## `CaseJ4` from the sixfold case -/

/-- **The case `w = h = 2` of `j = 4`** (Theorem 4.17, sixfold cancellation along the determinant
conic): a component of `f_r` through the Nahm point of degree `2` in `X` and in `Y` that divides
`Ψ₂` and `Ψ₃` but not `Ψ₄`, outside the decoupled degenerate cases. -/
def Sixfold22 : Prop :=
  ∀ (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ), CaseHyp a b d B C r x y G →
    ¬ (b = 0 ∧ (a = 1 ∨ d = 1)) → G ∣ Psixy 2 a b d B C → G ∣ Psixy 3 a b d B C →
    ¬ G ∣ Psixy 4 a b d B C → degreeOf 0 G = 2 → degreeOf 1 G = 2 → Bound24 x y

theorem caseJ4_of (hS : Sixfold22) : CaseJ4 := by
  unfold CaseJ4
  intro a b d B C r x y G hyp g2 g3 g4
  by_cases hdec : b = 0 ∧ (a = 1 ∨ d = 1)
  · exact decoupled_bound a b d B C r x y G hyp hdec
  obtain ⟨hw, hh⟩ := widthJ2 a b d B C r x y G hyp hdec g2
  by_cases hsmall : degreeOf 0 G + degreeOf 1 G ≤ 3
  · have hyp' := hyp
    unfold CaseHyp at hyp'
    obtain ⟨ha, hΔ, -, hx, hy, -, -, h1, -, -, h4, hG, hGf, hGP⟩ := hyp'
    exact bound_j4 ha hΔ hx hy h1 h4 hG hGf hGP g4 hsmall
  · exact hS a b d B C r x y G hyp hdec g2 g3 g4 (by omega) (by omega)

/-- **Theorem 4.1** (`InitialBoundStatement`) from the sixfold case `Sixfold22` (Theorem 4.17 for
components of degree `(2, 2)`) and the common components `CaseCommon` (Theorem 4.19 and
Proposition 4.18). -/
theorem initial_bound_of (hS : Sixfold22) (hc : CaseCommon) : InitialBoundStatement :=
  initial_bound_of_cases caseJ3 (caseJ4_of hS) hc

end NahmDR.D24
