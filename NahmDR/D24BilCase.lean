import NahmDR.D24BilGen
import NahmDR.D24Common

/-!
# Common components of degree `(1, 1)`: the reduction to the endpoint family

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. Let `G` be an irreducible common component of `f_r`, `σ₂`, `σ₃` of degree `(1, 1)`
through the Nahm point, `b ≠ 0`. Then the parameters lie on one of the five loci, where `G` is not
the Nahm relation and the bound follows (`bil_not_dvd_loci`, `bound_of_loci_rel`), or in one of the
two endpoint families `a = 1`, `d = 1 + b²` and `d = 1`, `a = 1 + b²` (`bil_cases`).

`caseBil_of_endpoint : BilEndpoint → CaseBil` and
`initial_bound_of_endpoint : BilEndpoint → InitialBoundStatement`.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-- **The bound on the five loci**, for a component that does not divide the Nahm relation of
the locus. -/
theorem bound_of_loci_rel {a b d : ℚ} {x y : ℝ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN1 : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN2 : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ))
    (hG : Irreducible G) (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0)
    (hw : degreeOf 0 G ≤ 2) (hh : degreeOf 1 G ≤ 2)
    (hnd : ∀ k0 k1 k2 k3 : ℚ,
      ((a = d ∧ k0 = 0 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 0) ∨
        (b = a ∧ d = a + 1 ∧ k0 = -1 ∧ k1 = -1 ∧ k2 = 1 ∧ k3 = 0) ∨
        (b = d ∧ a = d + 1 ∧ k0 = -1 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 0) ∨
        (a = 1 ∧ b = -1 ∧ k0 = 0 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 1) ∨
        (d = 1 ∧ b = -1 ∧ k0 = 0 ∧ k1 = -1 ∧ k2 = 1 ∧ k3 = 1)) →
      bil k0 k1 k2 k3 ≠ 0 → ¬ G ∣ bil k0 k1 k2 k3)
    (hloci : a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨
      (d = 1 ∧ b = -1)) : Bound24 x y := by
  rcases hloci with had | ⟨hb, hd⟩ | ⟨hb, ha'⟩ | ⟨ha1, hb⟩ | ⟨hd1, hb⟩
  · have hxy := nahm_diag ha hΔ had hx hy hN1 hN2
    refine bound_of_bil_of_not_dvd (c0 := 0) (c1 := 1) (c2 := -1) (c3 := 0) hx hy ?_ hG hGP
      (hnd 0 1 (-1) 0 (Or.inl ⟨had, rfl, rfl, rfl, rfl⟩) (bil_ne_zero 1 0 (by norm_num))) hw hh
    rw [hxy]
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  · have hrel := nahm_stepY hb hd hx hy hN1 hN2
    refine bound_of_bil_of_not_dvd (c0 := -1) (c1 := -1) (c2 := 1) (c3 := 0) hx hy ?_ hG hGP
      (hnd (-1) (-1) 1 0 (Or.inr (Or.inl ⟨hb, hd, rfl, rfl, rfl, rfl⟩))
        (bil_ne_zero 0 0 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · have hrel := nahm_stepX hb ha' hx hy hN1 hN2
    refine bound_of_bil_of_not_dvd (c0 := -1) (c1 := 1) (c2 := -1) (c3 := 0) hx hy ?_ hG hGP
      (hnd (-1) 1 (-1) 0 (Or.inr (Or.inr (Or.inl ⟨hb, ha', rfl, rfl, rfl, rfl⟩)))
        (bil_ne_zero 0 0 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · have hrel := nahm_a1 ha1 hb hx hy hN1
    refine bound_of_bil_of_not_dvd (c0 := 0) (c1 := 1) (c2 := -1) (c3 := 1) hx hy ?_ hG hGP
      (hnd 0 1 (-1) 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, hb, rfl, rfl, rfl, rfl⟩))))
        (bil_ne_zero 1 0 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel
  · have hrel := nahm_d1 hd1 hb hx hy hN2
    refine bound_of_bil_of_not_dvd (c0 := 0) (c1 := -1) (c2 := 1) (c3 := 1) hx hy ?_ hG hGP
      (hnd 0 (-1) 1 1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd1, hb, rfl, rfl, rfl, rfl⟩))))
        (bil_ne_zero 0 1 (by norm_num))) hw hh
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    linear_combination hrel

/-- **A common component of degree `(1, 1)`** (`b ≠ 0`): the five loci or one of the two endpoint
families. -/
theorem bil_cases {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hG : Irreducible G) (hGf : G ∣ fr a b d B Cq r)
    (hG2 : G ∣ sigma2 a b d B Cq r) (hG3 : G ∣ sigma3 a b d B Cq r) (hw : degreeOf 0 G = 1)
    (hh : degreeOf 1 G = 1) :
    (a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1)) ∨
      (a = 1 ∧ d = 1 + b ^ 2) ∨ (d = 1 ∧ a = 1 + b ^ 2) := by
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  by_cases hd1 : d = 1
  · by_cases ha1 : a = 1
    · exact Or.inl (Or.inl (ha1.trans hd1.symm))
    · have hΔ' : 0 < d * a - b ^ 2 := by
        rw [mul_comm]
        exact hΔ
      have hGf' : rename (Equiv.swap (0 : Fin 2) 1) G ∣ fr d b a Cq B r := by
        rw [← rename_fr a b d B Cq r]
        exact map_dvd _ hGf
      have hG2' : rename (Equiv.swap (0 : Fin 2) 1) G ∣ sigma2 d b a Cq B r := by
        rw [← rename_sigma2 a b d B Cq r]
        exact map_dvd _ hG2
      have hG3' : rename (Equiv.swap (0 : Fin 2) 1) G ∣ sigma3 d b a Cq B r := by
        rw [← rename_sigma3 a b d B Cq r]
        exact map_dvd _ hG3
      have hw' : degreeOf 0 (rename (Equiv.swap (0 : Fin 2) 1) G) = 1 := by
        rw [degreeOf_zero_rename_swap]
        exact hh
      have hh' : degreeOf 1 (rename (Equiv.swap (0 : Fin 2) 1) G) = 1 := by
        rw [degreeOf_one_rename_swap]
        exact hw
      rcases bil_generic hd0 hΔ' hb ha1 (irreducible_rename_swap hG) hGf' hG2' hG3' hw' hh' with
        (h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rcases bil_generic ha hΔ hb hd1 hG hGf hG2 hG3 hw hh with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **The endpoint family of the case of degree `(1, 1)`**: for `a = 1`, `d = 1 + b²` and
`b ∉ {0, 1, -1}` there is no common component of `f_r`, `σ₂`, `σ₃` of degree `(1, 1)`. -/
def BilEndpoint : Prop :=
  ∀ (b B C r : ℚ) (G : MvPolynomial (Fin 2) ℚ), b ≠ 0 → b ≠ 1 → b ≠ -1 → Irreducible G →
    G ∣ fr 1 b (1 + b ^ 2) B C r → G ∣ sigma2 1 b (1 + b ^ 2) B C r →
    G ∣ sigma3 1 b (1 + b ^ 2) B C r → degreeOf 0 G = 1 → degreeOf 1 G = 1 → False

/-- **The case of degree `(1, 1)`**, up to the endpoint family. -/
theorem caseBil_of_endpoint (hE : BilEndpoint) : CaseBil := by
  unfold CaseBil
  intro a b d B C r x y G hyp hb g2 g3 _ hw hh
  have hyp' := hyp
  unfold CaseHyp at hyp'
  obtain ⟨ha, hΔ, -, hx, hy, hN1, hN2, -, -, -, -, hG, hGf, hGP⟩ := hyp'
  have hX : 0 < x / (1 - x) := div_pos hx.1 (sub_pos.mpr hx.2)
  have hY : 0 < y / (1 - y) := div_pos hy.1 (sub_pos.mpr hy.2)
  have hDP : aeval ![x / (1 - x), y / (1 - y)] (Dxy a b d B C) ≠ 0 := by
    rw [aeval_Dxy]
    exact (hessDet_pos ha hΔ hX hY).ne'
  have hs2 : G ∣ sigma2 a b d B C r := dvd_sigma2_of_point hG hGP hDP hGf g2
  have hs3 : G ∣ sigma3 a b d B C r := dvd_sigma3_of_point hG hGP hDP hGf g3
  have hloci : (a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨
      (d = 1 ∧ b = -1)) → Bound24 x y := fun hl =>
    bound_of_loci_rel ha hΔ hx hy hN1 hN2 hG hGP (by omega) (by omega)
      (fun k0 k1 k2 k3 hloc hne => bil_not_dvd_loci ha hΔ hb hG hGf hs2 hs3 hw hh hloc hne) hl
  rcases bil_cases ha hΔ hb hG hGf hs2 hs3 hw hh with hl | ⟨ha1, hd⟩ | ⟨hd1, ha'⟩
  · exact hloci hl
  · subst ha1
    subst hd
    by_cases hb1 : b = 1
    · subst hb1
      exact hloci (Or.inr (Or.inl ⟨rfl, by norm_num⟩))
    · by_cases hbm : b = -1
      · exact hloci (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hbm⟩))))
      · exact (hE b B C r G hb hb1 hbm hG hGf hs2 hs3 hw hh).elim
  · subst hd1
    subst ha'
    by_cases hb1 : b = 1
    · subst hb1
      exact hloci (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩)))
    · by_cases hbm : b = -1
      · exact hloci (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hbm⟩))))
      · refine (hE b C B r (rename (Equiv.swap (0 : Fin 2) 1) G) hb hb1 hbm
          (irreducible_rename_swap hG) ?_ ?_ ?_ ?_ ?_).elim
        · rw [← rename_fr (1 + b ^ 2) b 1 B C r]
          exact map_dvd _ hGf
        · rw [← rename_sigma2 (1 + b ^ 2) b 1 B C r]
          exact map_dvd _ hs2
        · rw [← rename_sigma3 (1 + b ^ 2) b 1 B C r]
          exact map_dvd _ hs3
        · rw [degreeOf_zero_rename_swap]
          exact hh
        · rw [degreeOf_one_rename_swap]
          exact hw

/-- **Theorem 4.1** (`InitialBoundStatement`), up to the endpoint family of the case of degree
`(1, 1)`. -/
theorem initial_bound_of_endpoint (hE : BilEndpoint) : InitialBoundStatement :=
  initial_bound_of_common (caseCommon_of_bil (caseBil_of_endpoint hE))

end NahmDR.D24
