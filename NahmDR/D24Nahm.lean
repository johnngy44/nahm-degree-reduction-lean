import NahmDR.D24J4

/-!
# Components of degree `(2, 2)`: the Nahm relations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, proof of Theorem 4.1, the case of a component `G` of `f_r` of degree `2` in `X` and in
`Y` that divides `Ψ₂`.

For such a component the degree bound does not need the sixfold cancellation along the determinant
conic. A common component of `f_r` and `Ψ₂` of degree `(2, 2)` forces the parameters into one of
five loci (`Core22`), and on each of them the Nahm equations themselves give a polynomial relation
of degree at most `1` in `X` and in `Y` at the Nahm point `(X₀, Y₀) = (x/(1 - x), y/(1 - y))`:

* `a = d`: then `(1 - x)/(1 - y) = (x/y)^(a - b)` with `a - b > 0`, so `x = y` and `X₀ = Y₀`;
* `b = a`, `d = a + 1`: then `1 - y = (1 - x) y`, so `Y₀ = X₀ + 1`;
* `b = d`, `a = d + 1`: then `1 - x = (1 - y) x`, so `X₀ = Y₀ + 1`;
* `a = 1`, `b = -1`: then `(1 - x) y = x`, so `X₀ (1 + Y₀) = Y₀`;
* `d = 1`, `b = -1`: then `(1 - y) x = y`, so `Y₀ (1 + X₀) = X₀`.

An irreducible `G` of degree `(2, 2)` does not divide a nonzero polynomial of degree at most
`(1, 1)`, so the count (`bound_of_not_dvd`) gives `[ℚ(x, y) : ℚ] ≤ 2·1 + 2·1 = 4`.

* `bil`, `aeval_bil`, `degreeOf_bil_le`, `bil_ne_zero`: the polynomials `c₀ + c₁ X + c₂ Y + c₃ X Y`.
* `bound_of_bil`: the bound from such a relation at the Nahm point.
* `nahm_diag`, `nahm_stepY`, `nahm_stepX`, `nahm_a1`, `nahm_d1`: the five Nahm relations.
* `Core22`: the algebraic statement that remains (no real numbers and no Nahm equations in it).
* `sixfold22_of_core : Core22 → Sixfold22` and `initial_bound_of_core`.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## Polynomials of degree at most `1` in `X` and in `Y` -/

/-- `c₀ + c₁ X + c₂ Y + c₃ X Y`. -/
def bil (c0 c1 c2 c3 : ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C c0 + MvPolynomial.C c1 * X 0 + MvPolynomial.C c2 * X 1 +
    MvPolynomial.C c3 * (X 0 * X 1)

theorem aeval_bil (c0 c1 c2 c3 : ℚ) (u v : ℝ) :
    aeval ![u, v] (bil c0 c1 c2 c3) = (c0 : ℝ) + c1 * u + c2 * v + c3 * (u * v) := by
  simp only [bil, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    eq_ratCast]

theorem degreeOf_bil_le (c0 c1 c2 c3 : ℚ) :
    degreeOf 0 (bil c0 c1 c2 c3) ≤ 1 ∧ degreeOf 1 (bil c0 c1 c2 c3) ≤ 1 := by
  have h00 : degreeOf (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [degreeOf_X, if_pos rfl]
  have h01 : degreeOf (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [degreeOf_X, if_neg (show (0 : Fin 2) ≠ 1 by decide)]
  have h10 : degreeOf (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [degreeOf_X, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  have h11 : degreeOf (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [degreeOf_X, if_pos rfl]
  have key : ∀ i : Fin 2, degreeOf i (X 0 : MvPolynomial (Fin 2) ℚ) ≤ 1 →
      degreeOf i (X 1 : MvPolynomial (Fin 2) ℚ) ≤ 1 →
      degreeOf i (X 0 : MvPolynomial (Fin 2) ℚ) + degreeOf i (X 1 : MvPolynomial (Fin 2) ℚ) ≤ 1 →
      degreeOf i (bil c0 c1 c2 c3) ≤ 1 := by
    intro i hX0 hX1 hsum
    have t0 : degreeOf i (MvPolynomial.C c0 : MvPolynomial (Fin 2) ℚ) ≤ 1 :=
      (degreeOf_C c0 i).le.trans (Nat.zero_le 1)
    have t1 : degreeOf i (MvPolynomial.C c1 * X 0 : MvPolynomial (Fin 2) ℚ) ≤ 1 :=
      (degreeOf_C_mul_le _ i c1).trans hX0
    have t2 : degreeOf i (MvPolynomial.C c2 * X 1 : MvPolynomial (Fin 2) ℚ) ≤ 1 :=
      (degreeOf_C_mul_le _ i c2).trans hX1
    have t3 : degreeOf i (MvPolynomial.C c3 * (X 0 * X 1) : MvPolynomial (Fin 2) ℚ) ≤ 1 :=
      (degreeOf_C_mul_le _ i c3).trans ((degreeOf_mul_le i _ _).trans hsum)
    unfold bil
    exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
      (max_le ((degreeOf_add_le _ _ _).trans (max_le t0 t1)) t2)) t3)
  exact ⟨key 0 (by omega) (by omega) (by omega), key 1 (by omega) (by omega) (by omega)⟩

/-- A polynomial `c₀ + c₁ X + c₂ Y + c₃ X Y` with a nonzero value at a rational point is nonzero. -/
theorem bil_ne_zero {c0 c1 c2 c3 : ℚ} (u v : ℚ) (h : c0 + c1 * u + c2 * v + c3 * (u * v) ≠ 0) :
    bil c0 c1 c2 c3 ≠ 0 := by
  intro h0
  apply h
  have e := congrArg (aeval (![u, v] : Fin 2 → ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ) h0
  simp only [bil, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.algebraMap_self_apply, map_zero] at e
  exact e

/-- **The bound from a relation of degree at most `(1, 1)` at the Nahm point.** An irreducible
`G` of degree `2` in `X` and in `Y` through the Nahm point does not divide it, and the count gives
`[ℚ(x, y) : ℚ] ≤ 4`. -/
theorem bound_of_bil {c0 c1 c2 c3 : ℚ} {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hne : bil c0 c1 c2 c3 ≠ 0)
    (hrel : (c0 : ℝ) + c1 * (x / (1 - x)) + c2 * (y / (1 - y)) +
      c3 * (x / (1 - x) * (y / (1 - y))) = 0)
    {G : MvPolynomial (Fin 2) ℚ} (hG : Irreducible G)
    (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0) (hw : degreeOf 0 G = 2)
    (hh : degreeOf 1 G = 2) : Bound24 x y := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  obtain ⟨hb0, hb1⟩ := degreeOf_bil_le c0 c1 c2 c3
  have hnd : ¬ G ∣ bil c0 c1 c2 c3 := by
    intro h
    obtain ⟨h0, -⟩ := degreeOf_le_of_dvd hne h
    omega
  have hHP : aeval ![x / (1 - x), y / (1 - y)] (bil c0 c1 c2 c3) = 0 := by
    rw [aeval_bil]
    exact hrel
  obtain ⟨hfin, hdim⟩ := bound_of_not_dvd hx1 hy1 hG hnd hGP hHP
  unfold Bound24
  refine ⟨hfin, hdim.trans ?_⟩
  rw [hw, hh]
  omega

/-! ## The Nahm relations -/

/-- **`a = d`**: the Nahm equations give `x = y`. -/
theorem nahm_diag {a b d : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (had : a = d) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN1 : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN2 : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ)) :
    x = y := by
  rw [← had] at hΔ hN2
  have hab : b < a := by
    by_contra h
    have h' : a ≤ b := not_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_pos ha (lt_of_lt_of_le ha h')).le]
  have he : (0 : ℝ) < (a : ℝ) - (b : ℝ) := by
    have hcast : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
    linarith
  have hsum : (b : ℝ) + ((a : ℝ) - (b : ℝ)) = (a : ℝ) := by ring
  have hxa : x ^ (a : ℝ) = x ^ (b : ℝ) * x ^ ((a : ℝ) - (b : ℝ)) := by
    rw [← Real.rpow_add hx.1, hsum]
  have hya : y ^ (a : ℝ) = y ^ (b : ℝ) * y ^ ((a : ℝ) - (b : ℝ)) := by
    rw [← Real.rpow_add hy.1, hsum]
  have hc : 0 < x ^ (b : ℝ) * y ^ (b : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hy.1 _)
  have e1 : 1 - x = x ^ (b : ℝ) * y ^ (b : ℝ) * x ^ ((a : ℝ) - (b : ℝ)) := by
    rw [hN1, hxa]
    ring
  have e2 : 1 - y = x ^ (b : ℝ) * y ^ (b : ℝ) * y ^ ((a : ℝ) - (b : ℝ)) := by
    rw [hN2, hya]
    ring
  rcases lt_trichotomy x y with h | h | h
  · exfalso
    have h2 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1.le h he) hc
    linarith
  · exact h
  · exfalso
    have h2 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hy.1.le h he) hc
    linarith

/-- **`b = a`, `d = a + 1`**: the Nahm equations give `Y₀ = X₀ + 1`. -/
theorem nahm_stepY {a b d : ℚ} (hb : b = a) (hd : d = a + 1) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN1 : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN2 : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ)) :
    y / (1 - y) - x / (1 - x) - 1 = 0 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  rw [hb] at hN1 hN2
  rw [hd] at hN2
  have h : 1 - y = (1 - x) * y := by
    rw [hN2, hN1]
    push_cast
    rw [Real.rpow_add_one hy.1.ne']
    ring
  have hY : y / (1 - y) = 1 / (1 - x) := by
    rw [div_eq_div_iff hy1 hx1]
    linear_combination (-1 : ℝ) * h
  have hone : x + (1 - x) = 1 := by ring
  have hX : x / (1 - x) + 1 = 1 / (1 - x) := by
    rw [div_add_one hx1, hone]
  linarith

/-- **`b = d`, `a = d + 1`**: the Nahm equations give `X₀ = Y₀ + 1`. -/
theorem nahm_stepX {a b d : ℚ} (hb : b = d) (ha : a = d + 1) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN1 : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN2 : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ)) :
    x / (1 - x) - y / (1 - y) - 1 = 0 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  rw [hb] at hN1 hN2
  rw [ha] at hN1
  have h : 1 - x = (1 - y) * x := by
    rw [hN1, hN2]
    push_cast
    rw [Real.rpow_add_one hx.1.ne']
    ring
  have hX : x / (1 - x) = 1 / (1 - y) := by
    rw [div_eq_div_iff hx1 hy1]
    linear_combination (-1 : ℝ) * h
  have hone : y + (1 - y) = 1 := by ring
  have hY : y / (1 - y) + 1 = 1 / (1 - y) := by
    rw [div_add_one hy1, hone]
  linarith

/-- **`a = 1`, `b = -1`**: the first Nahm equation gives `X₀ (1 + Y₀) = Y₀`. -/
theorem nahm_a1 {a b : ℚ} (ha : a = 1) (hb : b = -1) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN1 : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) :
    x / (1 - x) + x / (1 - x) * (y / (1 - y)) - y / (1 - y) = 0 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  rw [ha, hb] at hN1
  simp only [Rat.cast_one, Rat.cast_neg, Real.rpow_one, Real.rpow_neg_one] at hN1
  have h : (1 - x) * y = x := by
    rw [hN1, mul_assoc, inv_mul_cancel₀ hy.1.ne', mul_one]
  have hX : x / (1 - x) = y := by
    rw [div_eq_iff hx1]
    linear_combination (-1 : ℝ) * h
  have hY : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y hy1
  rw [hX]
  linear_combination (-1 : ℝ) * hY

/-- **`d = 1`, `b = -1`**: the second Nahm equation gives `Y₀ (1 + X₀) = X₀`. -/
theorem nahm_d1 {b d : ℚ} (hd : d = 1) (hb : b = -1) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN2 : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ)) :
    y / (1 - y) + x / (1 - x) * (y / (1 - y)) - x / (1 - x) = 0 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  rw [hd, hb] at hN2
  simp only [Rat.cast_one, Rat.cast_neg, Real.rpow_one, Real.rpow_neg_one] at hN2
  have h : (1 - y) * x = y := by
    rw [hN2, mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx.1.ne', mul_one]
  have hY : y / (1 - y) = x := by
    rw [div_eq_iff hy1]
    linear_combination (-1 : ℝ) * h
  have hX : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x hx1
  rw [hY]
  linear_combination (-1 : ℝ) * hX

/-! ## The degree-`(2, 2)` case from its algebraic core -/

/-- **The algebraic core of the degree-`(2, 2)` case.** An irreducible common factor of `f_r` and
`Ψ₂` of degree `2` in `X` and in `Y` exists only on five parameter loci. The statement contains no
real numbers and no Nahm equations; on each locus the Nahm equations give a relation of degree at
most `(1, 1)` (`nahm_diag`, `nahm_stepY`, `nahm_stepX`, `nahm_a1`, `nahm_d1`). -/
def Core22 : Prop :=
  ∀ (a b d B C r : ℚ) (G : MvPolynomial (Fin 2) ℚ), 0 < a → 0 < a * d - b ^ 2 →
    ¬ (b = 0 ∧ (a = 1 ∨ d = 1)) → Irreducible G → G ∣ fr a b d B C r → G ∣ Psixy 2 a b d B C →
    degreeOf 0 G = 2 → degreeOf 1 G = 2 →
    a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1)

/-- **The degree-`(2, 2)` case of `j = 4` from `Core22`.** Neither `G ∣ Ψ₃` nor `G ∤ Ψ₄` is
used, and the bound obtained is `4`. -/
theorem sixfold22_of_core (hcore : Core22) : Sixfold22 := by
  unfold Sixfold22
  intro a b d B C r x y G hyp hdec g2 _ _ hw hh
  unfold CaseHyp at hyp
  obtain ⟨ha, hΔ, -, hx, hy, hN1, hN2, -, -, -, -, hG, hGf, hGP⟩ := hyp
  rcases hcore a b d B C r G ha hΔ hdec hG hGf g2 hw hh with
    had | ⟨hb, hd⟩ | ⟨hb, ha'⟩ | ⟨ha1, hb⟩ | ⟨hd1, hb⟩
  · -- `a = d`: `X₀ = Y₀`
    have hxy := nahm_diag ha hΔ had hx hy hN1 hN2
    refine bound_of_bil (c0 := 0) (c1 := 1) (c2 := -1) (c3 := 0) hx hy
      (bil_ne_zero 1 0 (by norm_num)) ?_ hG hGP hw hh
    rw [hxy]
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  · -- `b = a`, `d = a + 1`: `Y₀ = X₀ + 1`
    have hrel := nahm_stepY hb hd hx hy hN1 hN2
    refine bound_of_bil (c0 := -1) (c1 := -1) (c2 := 1) (c3 := 0) hx hy
      (bil_ne_zero 0 0 (by norm_num)) ?_ hG hGP hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · -- `b = d`, `a = d + 1`: `X₀ = Y₀ + 1`
    have hrel := nahm_stepX hb ha' hx hy hN1 hN2
    refine bound_of_bil (c0 := -1) (c1 := 1) (c2 := -1) (c3 := 0) hx hy
      (bil_ne_zero 0 0 (by norm_num)) ?_ hG hGP hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · -- `a = 1`, `b = -1`: `X₀ (1 + Y₀) = Y₀`
    have hrel := nahm_a1 ha1 hb hx hy hN1
    refine bound_of_bil (c0 := 0) (c1 := 1) (c2 := -1) (c3 := 1) hx hy
      (bil_ne_zero 1 0 (by norm_num)) ?_ hG hGP hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · -- `d = 1`, `b = -1`: `Y₀ (1 + X₀) = X₀`
    have hrel := nahm_d1 hd1 hb hx hy hN2
    refine bound_of_bil (c0 := 0) (c1 := -1) (c2 := 1) (c3 := 1) hx hy
      (bil_ne_zero 0 1 (by norm_num)) ?_ hG hGP hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel

/-- **Theorem 4.1** (`InitialBoundStatement`) from the algebraic core `Core22` of the
degree-`(2, 2)` case and the common components `CaseCommon`. -/
theorem initial_bound_of_core (hcore : Core22) (hc : CaseCommon) : InitialBoundStatement :=
  initial_bound_of (sixfold22_of_core hcore) hc

end NahmDR.D24
