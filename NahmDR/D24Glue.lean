import NahmDR.D24Chart

/-!
# The chart: bijectivity, degrees, irreducibility, coprime coefficients

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, the common components of low degree. The chart `chi a b d : ℚ[X, Y] → ℚ[κ][μ]` is the
substitution `X = -a - b κ`, `Y = -d - b μ`; for `b ≠ 0` it is an isomorphism with inverse
`κ = -(X + a) / b`, `μ = -(Y + d) / b`.

* `chi_bijective`, `irreducible_chi`, `degreeOf_one_le_natDegree_chi`, `degreeOf_zero_le_of_chi`,
  `chi_eval_real`;
* `dvd_con_of_C_dvd`, `con_layout1`, `coprime_layout1`, `coprime_layout2`;
* the three layouts of an irreducible `G`: `axis_chart` (degree `0` in `Y`), `layout1_chart`
  (degree `1` in `Y`), `layout2_chart` (degree `1` in `X` and `2` in `Y`).

The proofs were written and compiled by ChatGPT (Lean 4.24.0, Mathlib `f897ebcf`) from the
statements.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-! ## The chart is an isomorphism for b ≠ 0 -/

private abbrev glue_var (c b : ℚ) (i : Fin 2) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C (-b⁻¹) * (MvPolynomial.X i + MvPolynomial.C c)

private abbrev glue_inv (a b d : ℚ) : ℚ[X][X] →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aevalTower (aeval (glue_var a b 0)) (glue_var d b 1)

private theorem glue_C (a b d r : ℚ) : chi a b d (MvPolynomial.C r) = C (C r) :=
  (chi a b d).commutes r

private theorem glue_X0 (a b d : ℚ) :
    chi a b d (MvPolynomial.X 0) = -C (C a) - C (C b) * C X := by
  simp [chi, linX]

private theorem glue_X1 (a b d : ℚ) :
    chi a b d (MvPolynomial.X 1) = -C (C d) - C (C b) * X := by
  simp [chi, linX, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul]

private theorem glue_cancel {A : Type*} [CommRing A] (f : ℚ →+* A) (z : A) (c : ℚ)
    {b : ℚ} (hb : b ≠ 0) :
    (-f c - f b * (f (-b⁻¹) * (z + f c)) = z) ∧
      f (-b⁻¹) * ((-f c - f b * z) + f c) = z := by
  rw [map_neg]
  constructor
  · rw [← mul_assoc, mul_neg, ← map_mul, mul_inv_cancel₀ hb, map_one]
    ring
  · rw [show -f c - f b * z + f c = -(f b * z) by ring, neg_mul_neg, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul]

private theorem glue_left {a b d : ℚ} (hb : b ≠ 0) :
    (glue_inv a b d).comp (chi a b d) = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change glue_inv a b d (chi a b d (MvPolynomial.X 0)) = MvPolynomial.X 0
    simp only [glue_X0, glue_inv, map_sub, map_neg, map_mul, aevalTower_C,
      aeval_X, aeval_C]
    exact (glue_cancel MvPolynomial.C _ a hb).1
  · change glue_inv a b d (chi a b d (MvPolynomial.X 1)) = MvPolynomial.X 1
    simp only [glue_X1, glue_inv, map_sub, map_neg, map_mul, aevalTower_C,
      aevalTower_X, aeval_C]
    exact (glue_cancel MvPolynomial.C _ d hb).1

theorem chi_bijective {a b d : ℚ} (hb : b ≠ 0) : Function.Bijective (chi a b d) := by
  have hr : (chi a b d).comp (glue_inv a b d) = AlgHom.id _ _ := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change chi a b d (glue_inv a b d (C X)) = C X
      rw [glue_inv, aevalTower_C, aeval_X]
      simp only [glue_var, map_mul, map_add, glue_X0, glue_C]
      exact (glue_cancel (C.comp C) _ a hb).2
    · change chi a b d (glue_inv a b d X) = X
      rw [glue_inv, aevalTower_X]
      simp only [glue_var, map_mul, map_add, glue_X1, glue_C]
      exact (glue_cancel (C.comp C) _ d hb).2
  exact ⟨Function.LeftInverse.injective (fun p => DFunLike.congr_fun (glue_left hb) p),
    Function.RightInverse.surjective (fun p => DFunLike.congr_fun hr p)⟩

theorem irreducible_chi {a b d : ℚ} (hb : b ≠ 0) {G : MvPolynomial (Fin 2) ℚ}
    (hG : Irreducible G) : Irreducible (chi a b d G) := by
  exact hG.map (AlgEquiv.ofBijective (chi a b d) (chi_bijective hb))

private theorem glue_degree_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R[X] →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) (P : R[X]) (i : Fin 2) {u v : ℕ}
    (hc : ∀ j, MvPolynomial.degreeOf i (F (C (P.coeff j))) ≤ u)
    (hx : MvPolynomial.degreeOf i (F X) ≤ v) :
    MvPolynomial.degreeOf i (F P) ≤ u + P.natDegree * v := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun j hj => ?_)
  rw [map_mul, map_pow]
  refine (MvPolynomial.degreeOf_mul_le ..).trans (Nat.add_le_add (hc j) ?_)
  exact (MvPolynomial.degreeOf_pow_le ..).trans
    (Nat.mul_le_mul (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx)

private theorem glue_degree_var (c b : ℚ) (i k : Fin 2) :
    MvPolynomial.degreeOf i (glue_var c b k) ≤ if i = k then 1 else 0 := by
  refine (MvPolynomial.degreeOf_C_mul_le ..).trans ((MvPolynomial.degreeOf_add_le ..).trans ?_)
  simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C, Nat.max_zero, le_refl]

private theorem glue_degree_inner (P : ℚ[X]) (a b : ℚ) (i : Fin 2) :
    MvPolynomial.degreeOf i (aeval (glue_var a b 0) P) ≤
      P.natDegree * (if i = 0 then 1 else 0) := by
  simpa only [zero_add] using glue_degree_eval (aeval (glue_var a b 0)) P i
    (u := 0) (fun j => by simp [MvPolynomial.algebraMap_eq])
    (by rw [aeval_X]; exact glue_degree_var a b i 0)

/-- The degree in Y is at most the degree in mu (equality with natDegree_chi_le). -/
theorem degreeOf_one_le_natDegree_chi {a b d : ℚ} (hb : b ≠ 0) (G : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.degreeOf 1 G ≤ (chi a b d G).natDegree := by
  let P := chi a b d G
  have e : glue_inv a b d P = G := DFunLike.congr_fun (glue_left hb) G
  conv_lhs => rw [← e]
  have hx := glue_degree_var d b 1 1
  have he := glue_degree_eval (glue_inv a b d) P 1 (u := 0) (v := 1)
    (fun j => by simpa using glue_degree_inner (P.coeff j) a b 1) (by simpa using hx)
  simpa only [zero_add, mul_one] using he

/-- The degree in X is at most the largest degree in kappa of the coefficients. -/
theorem degreeOf_zero_le_of_chi {a b d : ℚ} (hb : b ≠ 0) (G : MvPolynomial (Fin 2) ℚ) {n : ℕ}
    (h : ∀ j, ((chi a b d G).coeff j).natDegree ≤ n) : MvPolynomial.degreeOf 0 G ≤ n := by
  let P := chi a b d G
  have e : glue_inv a b d P = G := DFunLike.congr_fun (glue_left hb) G
  rw [← e]
  have hc (j : ℕ) : MvPolynomial.degreeOf 0 (glue_inv a b d (C (P.coeff j))) ≤ n := by
    rw [glue_inv, aevalTower_C]
    exact (show _ ≤ (P.coeff j).natDegree by
      simpa using glue_degree_inner (P.coeff j) a b 0).trans (h j)
  have he := glue_degree_eval (glue_inv a b d) P 0 (v := 0) hc
    (by simpa using glue_degree_var d b 0 1)
  simpa only [mul_zero, add_zero] using he

/-- Values at real points. -/
theorem chi_eval_real (a b d : ℚ) (G : MvPolynomial (Fin 2) ℚ) (κ μ : ℝ) :
    eval₂ (eval₂RingHom (algebraMap ℚ ℝ) κ) μ (chi a b d G) =
      MvPolynomial.aeval ![-(a : ℝ) - b * κ, -(d : ℝ) - b * μ] G := by
  let f : ℚ[X][X] →ₐ[ℚ] ℝ := aevalTower (aeval κ) μ
  have e : f.comp (chi a b d) =
      MvPolynomial.aeval ![-(a : ℝ) - b * κ, -(d : ℝ) - b * μ] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, glue_X0, glue_X1, aevalTower_C, aevalTower_X]
  exact DFunLike.congr_fun e G

/-! ## Polynomials in Q[kappa][mu] -/

theorem dvd_con_of_C_dvd {g : ℚ[X]} {P : ℚ[X][X]} (h : C g ∣ P) (N : ℕ) :
    g ∣ con0 N P ∧ g ∣ con1 N P := by
  have hc := (C_dvd_iff_dvd_coeff g P).mp h
  rw [con0, con1_eq_sum]
  exact ⟨Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hc _) _,
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hc _) _) _⟩

theorem con_layout1 {P : ℚ[X][X]} (hd : P.natDegree ≤ 1) :
    con0 1 P = X * P.coeff 0 + P.coeff 1 ∧ con1 1 P = P.coeff 1 := by
  simp [con0, con1_eq_sum, Finset.sum_range_succ, mul_comm, add_comm]

/-- An irreducible polynomial of degree 1 in mu has coprime coefficients. -/
theorem coprime_layout1 {P : ℚ[X][X]} (hP : Irreducible P) (hd : P.natDegree = 1) :
    IsCoprime (P.coeff 0) (P.coeff 1) := by
  apply isRelPrime_iff_isCoprime.mp
  intro g h0 h1
  apply hP.isPrimitive (by omega) g
  apply (C_dvd_iff_dvd_coeff g P).mpr
  intro j
  rcases j with _ | _ | j
  · exact h0
  · exact h1
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero g

private theorem glue_swap_coeff (P : ℚ[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial l c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : l = i <;> by_cases hj : k = j <;> simp [coeff_monomial, hi, hj]

private theorem glue_row {P : ℚ[X][X]} (hd : P.natDegree ≤ 2) (i : ℕ) :
    (Bivariate.swap P).coeff i = C ((P.coeff 0).coeff i) + C ((P.coeff 1).coeff i) * X +
      C ((P.coeff 2).coeff i) * X ^ 2 := by
  have h : ((Bivariate.swap P).coeff i).natDegree < 3 := by
    apply Nat.lt_succ_of_le
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [glue_swap_coeff, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj), coeff_zero]
  conv_lhs => rw [as_sum_range_C_mul_X_pow' _ h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, glue_swap_coeff]

/-- An irreducible polynomial kappa A(mu) + B(mu) with A ≠ 0 has A, B coprime. -/
theorem coprime_layout2 {P : ℚ[X][X]} (hP : Irreducible P) (hd : P.natDegree ≤ 2)
    (hc : ∀ j, (P.coeff j).natDegree ≤ 1) (hk : ∃ j, (P.coeff j).coeff 1 ≠ 0) :
    IsCoprime
      (C ((P.coeff 0).coeff 1) + C ((P.coeff 1).coeff 1) * X +
        C ((P.coeff 2).coeff 1) * X ^ 2 : ℚ[X])
      (C ((P.coeff 0).coeff 0) + C ((P.coeff 1).coeff 0) * X +
        C ((P.coeff 2).coeff 0) * X ^ 2) := by
  have hs : (Bivariate.swap P).natDegree = 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      ext j
      rw [glue_swap_coeff, coeff_eq_zero_of_natDegree_lt ((hc j).trans_lt hi), coeff_zero]
    · obtain ⟨j, hj⟩ := hk
      intro hz
      apply hj
      rw [← glue_swap_coeff, hz, coeff_zero]
  simpa only [glue_row hd] using (coprime_layout1 (hP.map Bivariate.swap) hs).symm

/-! ## The three layouts of an irreducible G -/

/-- Degree 0 in Y: the chart image is a constant C g with g irreducible, and a real zero (x, y)
of G gives the real root -(a + x) / b of g. -/
theorem axis_chart {a b d : ℚ} (hb : b ≠ 0) {G : MvPolynomial (Fin 2) ℚ} (hG : Irreducible G)
    (hh : MvPolynomial.degreeOf 1 G = 0) :
    ∃ g : ℚ[X], Irreducible g ∧ chi a b d G = C g ∧
      g.natDegree ≤ MvPolynomial.degreeOf 0 G ∧
      ∀ x y : ℝ, MvPolynomial.aeval ![x, y] G = 0 → aeval (-((a : ℝ) + x) / b) g = 0 := by
  let P := chi a b d G
  have e : P = C (P.coeff 0) := eq_C_of_natDegree_le_zero (hh ▸ natDegree_chi_le a b d G)
  have hir : Irreducible P := irreducible_chi hb hG
  rw [e] at hir
  refine ⟨P.coeff 0, ?_, e, natDegree_coeff_chi_le a b d G 0, ?_⟩
  · refine ⟨fun hu => hir.not_isUnit (hu.map C), fun {f g} hfg => ?_⟩
    have he : C (P.coeff 0) = C f * C g := by rw [hfg, map_mul]
    exact (hir.isUnit_or_isUnit he).imp isUnit_C.mp isUnit_C.mp
  · intro x y hxy
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hx : -(a : ℝ) - b * (-((a : ℝ) + x) / b) = x := by field_simp; ring
    have hy : -(d : ℝ) - b * (-((d : ℝ) + y) / b) = y := by field_simp; ring
    have he := chi_eval_real a b d G (-((a : ℝ) + x) / b) (-((d : ℝ) + y) / b)
    rw [hx, hy, hxy, ← show P = chi a b d G from rfl, e, eval₂_C] at he
    exact he

/-- Degree 1 in Y. -/
theorem layout1_chart {a b d : ℚ} (hb : b ≠ 0) {G : MvPolynomial (Fin 2) ℚ}
    (hG : Irreducible G) (hh : MvPolynomial.degreeOf 1 G = 1) :
    IsCoprime ((chi a b d G).coeff 0) ((chi a b d G).coeff 1) ∧
      con0 1 (chi a b d G) = X * (chi a b d G).coeff 0 + (chi a b d G).coeff 1 ∧
      con1 1 (chi a b d G) = (chi a b d G).coeff 1 := by
  have hd := le_antisymm (natDegree_chi_le a b d G) (degreeOf_one_le_natDegree_chi hb G)
  rw [hh] at hd
  exact ⟨coprime_layout1 (irreducible_chi hb hG) hd, con_layout1 hd.le⟩

/-- Degree 1 in X and 2 in Y. -/
theorem layout2_chart {a b d : ℚ} (hb : b ≠ 0) {G : MvPolynomial (Fin 2) ℚ}
    (hG : Irreducible G) (hw : MvPolynomial.degreeOf 0 G = 1)
    (hh : MvPolynomial.degreeOf 1 G = 2) :
    (chi a b d G).natDegree ≤ 2 ∧ (∀ j, ((chi a b d G).coeff j).natDegree ≤ 1) ∧
      (chi a b d G).coeff 2 ≠ 0 ∧
      IsCoprime
        (C (((chi a b d G).coeff 0).coeff 1) + C (((chi a b d G).coeff 1).coeff 1) * X +
          C (((chi a b d G).coeff 2).coeff 1) * X ^ 2 : ℚ[X])
        (C (((chi a b d G).coeff 0).coeff 0) + C (((chi a b d G).coeff 1).coeff 0) * X +
          C (((chi a b d G).coeff 2).coeff 0) * X ^ 2) := by
  let P := chi a b d G
  have hd : P.natDegree = 2 :=
    (le_antisymm (natDegree_chi_le a b d G) (degreeOf_one_le_natDegree_chi hb G)).trans hh
  have hc (j : ℕ) : (P.coeff j).natDegree ≤ 1 := hw ▸ natDegree_coeff_chi_le a b d G j
  have hir : Irreducible P := irreducible_chi hb hG
  refine ⟨hd.le, hc, ?_, coprime_layout2 hir hd.le hc ?_⟩
  · change P.coeff 2 ≠ 0
    rw [← hd, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    exact hir.ne_zero
  · by_contra! hz
    have hn := degreeOf_zero_le_of_chi (a := a) (d := d) hb G (n := 0) fun j => by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      obtain rfl | hi := (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hi)).eq_or_lt
      · exact hz j
      · exact coeff_eq_zero_of_natDegree_lt ((hc j).trans_lt hi)
    omega

end NahmDR.D24
