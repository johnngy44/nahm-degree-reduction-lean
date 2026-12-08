import NahmDR.D24Low
import NahmDR.D24Swap
import NahmDR.D24ZeroGen

/-!
# Common components: the reduction to the case of degree `(1, 1)`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. Let `G` be an irreducible component of `f_r` through the Nahm point that divides `Ψ₂`,
`Ψ₃` and `Ψ₄` (`CaseCommon`). Outside the decoupled degenerate cases `G` has degree at most `2` in
`X` and in `Y` (`widthJ2`), and divides `σ₂` and `σ₃`. Then:

* `b = 0`: impossible (`zero_all`);
* degree `(2, 2)`: the five loci (`core22`), where a Nahm relation of degree at most `(1, 1)` gives
  the bound;
* degree `0` in `X` or in `Y`: impossible (`axis_case`, `axis_y_case`);
* degree `(2, 1)` or `(1, 2)`: the five loci (`thin_loci`), and again a Nahm relation;
* degree `(1, 1)`: the remaining case `CaseBil`.

`caseCommon_of_bil : CaseBil → CaseCommon`.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## The exchange symmetry for `σ₂` and `σ₃` -/

section Swap

variable (a b d B Cq r : ℚ)

theorem rename_sigma2 :
    rename (Equiv.swap (0 : Fin 2) 1) (sigma2 a b d B Cq r) = sigma2 d b a Cq B r := by
  unfold sigma2
  simp only [map_add, map_mul, map_pow, rename_Dxy, rename_AGxy, rename_J2xy, rename_C]

theorem rename_c30xy :
    rename (Equiv.swap (0 : Fin 2) 1) (c30xy a b d B Cq) = c30xy d b a Cq B :=
  swap_eval a b d B Cq c30_uses swapC30_ok

theorem rename_c31xy :
    rename (Equiv.swap (0 : Fin 2) 1) (c31xy a b d B Cq) = c31xy d b a Cq B :=
  swap_eval a b d B Cq c31_uses swapC31_ok

theorem rename_c32xy :
    rename (Equiv.swap (0 : Fin 2) 1) (c32xy a b d B Cq) = c32xy d b a Cq B :=
  swap_eval a b d B Cq c32_uses swapC32_ok

theorem rename_sigma3 :
    rename (Equiv.swap (0 : Fin 2) 1) (sigma3 a b d B Cq r) = sigma3 d b a Cq B r := by
  unfold sigma3
  simp only [map_add, map_mul, map_pow, rename_Dxy, rename_c30xy, rename_c31xy, rename_c32xy,
    rename_C]

end Swap

theorem degreeOf_zero_rename_swap (G : MvPolynomial (Fin 2) ℚ) :
    degreeOf 0 (rename (Equiv.swap (0 : Fin 2) 1) G) = degreeOf 1 G :=
  (degreeOf_one_eq G).symm

theorem degreeOf_one_rename_swap (G : MvPolynomial (Fin 2) ℚ) :
    degreeOf 1 (rename (Equiv.swap (0 : Fin 2) 1) G) = degreeOf 0 G := by
  rw [degreeOf_one_eq, rename_swap_swap]

theorem aeval_rename_swap (G : MvPolynomial (Fin 2) ℚ) (u v : ℝ) :
    aeval ![v, u] (rename (Equiv.swap (0 : Fin 2) 1) G) = aeval ![u, v] G := by
  have h : ∀ i : Fin 2, ((![v, u] : Fin 2 → ℝ) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) i =
      (![u, v] : Fin 2 → ℝ) i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp
  rw [aeval_rename, funext h]

/-! ## The algebraic cases -/

section Cases

variable {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ}

/-- **The thin case**: a common component of `f_r` and `σ₂` of degree `(2, 1)` or `(1, 2)`
exists only on the five parameter loci (`b ≠ 0`). -/
theorem thin_loci (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hG : Irreducible G)
    (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hdeg : (degreeOf 0 G = 2 ∧ degreeOf 1 G = 1) ∨ (degreeOf 0 G = 1 ∧ degreeOf 1 G = 2)) :
    a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1) := by
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  by_cases had : a = d
  · exact Or.inl had
  by_cases hd1 : d = 1
  · have ha1 : a ≠ 1 := fun h => had (h.trans hd1.symm)
    have hΔ' : 0 < d * a - b ^ 2 := by
      rw [mul_comm]
      exact hΔ
    have hGf' : rename (Equiv.swap (0 : Fin 2) 1) G ∣ fr d b a Cq B r := by
      rw [← rename_fr a b d B Cq r]
      exact map_dvd _ hGf
    have hG2' : rename (Equiv.swap (0 : Fin 2) 1) G ∣ sigma2 d b a Cq B r := by
      rw [← rename_sigma2 a b d B Cq r]
      exact map_dvd _ hG2
    have hdeg' : (degreeOf 0 (rename (Equiv.swap (0 : Fin 2) 1) G) = 2 ∧
        degreeOf 1 (rename (Equiv.swap (0 : Fin 2) 1) G) = 1) ∨
        (degreeOf 0 (rename (Equiv.swap (0 : Fin 2) 1) G) = 1 ∧
          degreeOf 1 (rename (Equiv.swap (0 : Fin 2) 1) G) = 2) := by
      rw [degreeOf_zero_rename_swap, degreeOf_one_rename_swap]
      omega
    rcases thin_generic hd0 hΔ' hb ha1 (irreducible_rename_swap hG) hGf' hG2' hdeg' with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact thin_generic ha hΔ hb hd1 hG hGf hG2 hdeg

/-- **The axis case in `Y`**: a common component of `f_r`, `σ₂`, `σ₃` of degree `0` in `X` has no
real zero with `Y > 0` (`b ≠ 0`). -/
theorem axis_y_case (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hG : Irreducible G)
    (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hG3 : G ∣ sigma3 a b d B Cq r) (hw : degreeOf 0 G = 0) (hh : degreeOf 1 G ≤ 2)
    {x y : ℝ} (hy : 0 < y) (hGz : aeval ![x, y] G = 0) : False := by
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  have hΔ' : 0 < d * a - b ^ 2 := by
    rw [mul_comm]
    exact hΔ
  refine axis_case (a := d) (b := b) (d := a) (B := Cq) (Cq := B) (r := r)
    (G := rename (Equiv.swap (0 : Fin 2) 1) G) (x := y) (y := x) hd0 hΔ' hb
    (irreducible_rename_swap hG) ?_ ?_ ?_ ?_ ?_ hy ?_
  · rw [← rename_fr a b d B Cq r]
    exact map_dvd _ hGf
  · rw [← rename_sigma2 a b d B Cq r]
    exact map_dvd _ hG2
  · rw [← rename_sigma3 a b d B Cq r]
    exact map_dvd _ hG3
  · rw [degreeOf_zero_rename_swap]
    exact hh
  · rw [degreeOf_one_rename_swap]
    exact hw
  · rw [aeval_rename_swap]
    exact hGz

end Cases

/-! ## The bound from a Nahm relation -/

/-- **The bound from a relation of degree at most `(1, 1)` at the Nahm point** that the component
does not divide: `[ℚ(x, y) : ℚ] ≤ 4`. -/
theorem bound_of_bil_of_not_dvd {c0 c1 c2 c3 : ℚ} {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hrel : (c0 : ℝ) + c1 * (x / (1 - x)) + c2 * (y / (1 - y)) +
      c3 * (x / (1 - x) * (y / (1 - y))) = 0)
    {G : MvPolynomial (Fin 2) ℚ} (hG : Irreducible G)
    (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0) (hnd : ¬ G ∣ bil c0 c1 c2 c3)
    (hw : degreeOf 0 G ≤ 2) (hh : degreeOf 1 G ≤ 2) : Bound24 x y := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  obtain ⟨hb0, hb1⟩ := degreeOf_bil_le c0 c1 c2 c3
  have hHP : aeval ![x / (1 - x), y / (1 - y)] (bil c0 c1 c2 c3) = 0 := by
    rw [aeval_bil]
    exact hrel
  obtain ⟨hfin, hdim⟩ := bound_of_not_dvd hx1 hy1 hG hnd hGP hHP
  unfold Bound24
  refine ⟨hfin, hdim.trans ?_⟩
  calc degreeOf 0 G * degreeOf 1 (bil c0 c1 c2 c3) + degreeOf 1 G * degreeOf 0 (bil c0 c1 c2 c3)
      ≤ 2 * 1 + 2 * 1 := Nat.add_le_add (Nat.mul_le_mul hw hb1) (Nat.mul_le_mul hh hb0)
    _ ≤ 24 := by norm_num

/-- A polynomial of degree `2` in `X` or in `Y` does not divide a nonzero polynomial of degree at
most `(1, 1)`. -/
theorem not_dvd_bil_of_deg {G : MvPolynomial (Fin 2) ℚ}
    (h2 : 2 ≤ degreeOf 0 G ∨ 2 ≤ degreeOf 1 G) (c0 c1 c2 c3 : ℚ)
    (hne : bil c0 c1 c2 c3 ≠ 0) : ¬ G ∣ bil c0 c1 c2 c3 := by
  intro h
  obtain ⟨h0, h1⟩ := degreeOf_le_of_dvd hne h
  obtain ⟨hb0, hb1⟩ := degreeOf_bil_le c0 c1 c2 c3
  omega

/-- **The bound on the five loci**, for a component that divides none of the Nahm relations. -/
theorem bound_of_loci {a b d : ℚ} {x y : ℝ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN1 : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN2 : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ))
    (hG : Irreducible G) (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0)
    (hw : degreeOf 0 G ≤ 2) (hh : degreeOf 1 G ≤ 2)
    (hnd : ∀ c0 c1 c2 c3 : ℚ, bil c0 c1 c2 c3 ≠ 0 → ¬ G ∣ bil c0 c1 c2 c3)
    (hloci : a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨
      (d = 1 ∧ b = -1)) : Bound24 x y := by
  rcases hloci with had | ⟨hb, hd⟩ | ⟨hb, ha'⟩ | ⟨ha1, hb⟩ | ⟨hd1, hb⟩
  · -- `a = d`: `X₀ = Y₀`
    have hxy := nahm_diag ha hΔ had hx hy hN1 hN2
    refine bound_of_bil_of_not_dvd (c0 := 0) (c1 := 1) (c2 := -1) (c3 := 0) hx hy ?_ hG hGP
      (hnd _ _ _ _ (bil_ne_zero 1 0 (by norm_num))) hw hh
    rw [hxy]
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  · -- `b = a`, `d = a + 1`: `Y₀ = X₀ + 1`
    have hrel := nahm_stepY hb hd hx hy hN1 hN2
    refine bound_of_bil_of_not_dvd (c0 := -1) (c1 := -1) (c2 := 1) (c3 := 0) hx hy ?_ hG hGP
      (hnd _ _ _ _ (bil_ne_zero 0 0 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · -- `b = d`, `a = d + 1`: `X₀ = Y₀ + 1`
    have hrel := nahm_stepX hb ha' hx hy hN1 hN2
    refine bound_of_bil_of_not_dvd (c0 := -1) (c1 := 1) (c2 := -1) (c3 := 0) hx hy ?_ hG hGP
      (hnd _ _ _ _ (bil_ne_zero 0 0 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · -- `a = 1`, `b = -1`: `X₀ (1 + Y₀) = Y₀`
    have hrel := nahm_a1 ha1 hb hx hy hN1
    refine bound_of_bil_of_not_dvd (c0 := 0) (c1 := 1) (c2 := -1) (c3 := 1) hx hy ?_ hG hGP
      (hnd _ _ _ _ (bil_ne_zero 1 0 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · -- `d = 1`, `b = -1`: `Y₀ (1 + X₀) = X₀`
    have hrel := nahm_d1 hd1 hb hx hy hN2
    refine bound_of_bil_of_not_dvd (c0 := 0) (c1 := -1) (c2 := 1) (c3 := 1) hx hy ?_ hG hGP
      (hnd _ _ _ _ (bil_ne_zero 0 1 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel

/-! ## The reduction of `CaseCommon` to the case of degree `(1, 1)` -/

/-- **The remaining case**: a common component of degree `(1, 1)`, `b ≠ 0`. -/
def CaseBil : Prop :=
  ∀ (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ), CaseHyp a b d B C r x y G →
    b ≠ 0 → G ∣ Psixy 2 a b d B C → G ∣ Psixy 3 a b d B C → G ∣ Psixy 4 a b d B C →
    degreeOf 0 G = 1 → degreeOf 1 G = 1 → Bound24 x y

/-- **The common components**, up to the case of degree `(1, 1)`. -/
theorem caseCommon_of_bil (hbil : CaseBil) : CaseCommon := by
  unfold CaseCommon
  intro a b d B C r x y G hyp g2 g3 g4
  by_cases hdec : b = 0 ∧ (a = 1 ∨ d = 1)
  · exact decoupled_bound a b d B C r x y G hyp hdec
  obtain ⟨hw, hh⟩ := widthJ2 a b d B C r x y G hyp hdec g2
  have hyp' := hyp
  unfold CaseHyp at hyp'
  obtain ⟨ha, hΔ, -, hx, hy, hN1, hN2, -, -, -, -, hG, hGf, hGP⟩ := hyp'
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  have hX : 0 < x / (1 - x) := div_pos hx.1 (sub_pos.mpr hx.2)
  have hY : 0 < y / (1 - y) := div_pos hy.1 (sub_pos.mpr hy.2)
  have hDP : aeval ![x / (1 - x), y / (1 - y)] (Dxy a b d B C) ≠ 0 := by
    rw [aeval_Dxy]
    exact (hessDet_pos ha hΔ hX hY).ne'
  have hs2 : G ∣ sigma2 a b d B C r := dvd_sigma2_of_point hG hGP hDP hGf g2
  have hs3 : G ∣ sigma3 a b d B C r := dvd_sigma3_of_point hG hGP hDP hGf g3
  by_cases hb : b = 0
  · subst hb
    have ha1 : a ≠ 1 := fun h => hdec ⟨rfl, Or.inl h⟩
    have hd1 : d ≠ 1 := fun h => hdec ⟨rfl, Or.inr h⟩
    exact (zero_all ha hd0 ha1 hd1 hG hGf hs2 hw hh).elim
  by_cases h22 : degreeOf 0 G = 2 ∧ degreeOf 1 G = 2
  · exact bound_of_loci ha hΔ hx hy hN1 hN2 hG hGP hw hh
      (not_dvd_bil_of_deg (Or.inl h22.1.ge))
      (core22 a b d B C r G ha hΔ hdec hG hGf g2 h22.1 h22.2)
  by_cases hh0 : degreeOf 1 G = 0
  · exact (axis_case ha hΔ hb hG hGf hs2 hs3 hw hh0 hX hGP).elim
  by_cases hw0 : degreeOf 0 G = 0
  · exact (axis_y_case ha hΔ hb hG hGf hs2 hs3 hw0 hh hY hGP).elim
  by_cases h11 : degreeOf 0 G = 1 ∧ degreeOf 1 G = 1
  · exact hbil a b d B C r x y G hyp hb g2 g3 g4 h11.1 h11.2
  have hthin : (degreeOf 0 G = 2 ∧ degreeOf 1 G = 1) ∨ (degreeOf 0 G = 1 ∧ degreeOf 1 G = 2) := by
    omega
  exact bound_of_loci ha hΔ hx hy hN1 hN2 hG hGP hw hh
    (not_dvd_bil_of_deg (by omega))
    (thin_loci ha hΔ hb hG hGf hs2 hthin)

end NahmDR.D24
