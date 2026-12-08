import NahmDR.D24Endpoint

/-!
# The decoupled case b = 0 for a component of any degree (w, h) with w, h ≤ 2

Mathlib-only. PG, PL, PJ are the images of G, L = f_r / G and J = sigma_2 / G in Q[S][T]
(S = X + a is the inner variable, T = Y + d the outer one); the coefficient of S^i T^j of P is
(P.coeff j).coeff i. At b = 0 one has f_r = cd S^3 + ca T^3 + (terms of order at least 4), with no
mixed terms of order at most 3, and sigma_2 = s11 S T + (terms of order at least 3).

Proof idea (lowest homogeneous forms): the form of lowest order of PG * PL is cd S^3 + ca T^3
and that of PG * PJ is s11 S T. The lowest form of PG divides both, so it is a constant: PG has a
nonzero constant term. Then PL has order 3 with lowest form proportional to cd S^3 + ca T^3, so
its degree in S and its degree in T are at least 3, which forces w = h = 0.
A direct coefficient argument: if the constant term of PG is nonzero, the coefficients of PL of
order at most 2 vanish successively and the coefficients of S^3 and of T^3 of PL are nonzero,
contradicting the degree bounds 3 - w and 3 - h unless w = h = 0. If the constant term of PG
vanishes, the coefficients of order at most 2 of PG * PJ and of order at most 3 of PG * PL give
a contradiction with s11 ≠ 0, ca ≠ 0, cd ≠ 0.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

-- The two degree bounds add to three, so each factor attains its bound.
private theorem axis_monomials {P L : ℚ[X]} {c : ℚ} {n m : ℕ} (hn : n + m = 3)
    (hP : P.natDegree ≤ n) (hL : L.natDegree ≤ m) (he : P * L = C c * X ^ 3) (hc : c ≠ 0) :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ P = C a * X ^ n ∧ L = C b * X ^ m := by
  have nz : P * L ≠ 0 := he ▸ mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 3 X_ne_zero)
  obtain ⟨p0, l0⟩ := mul_ne_zero_iff.mp nz
  have deg := congrArg natDegree he
  rw [natDegree_mul p0 l0, natDegree_C_mul_X_pow 3 c hc] at deg
  have shape (f : ℚ[X]) (k : ℕ) (hk : f.natDegree = k) (hd : f ∣ P * L) :
      f = C f.leadingCoeff * X ^ k := by
    rw [he, hc.isUnit.map C |>.dvd_mul_left] at hd
    obtain ⟨i, _, hi⟩ := (dvd_prime_pow prime_X 3).mp hd
    have di := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hi)
    rw [hk, natDegree_X_pow] at di
    subst i
    exact eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_pow k) hi.dvd'
      (by rw [hk, natDegree_X_pow])
  exact ⟨_, _, leadingCoeff_ne_zero.mpr p0, leadingCoeff_ne_zero.mpr l0,
    shape P n (by omega) (dvd_mul_right P L), shape L m (by omega) (dvd_mul_left L P)⟩

private theorem coeff_at_zero (P : ℚ[X][X]) (j : ℕ) :
    (P.map (evalRingHom 0)).coeff j = (P.coeff j).coeff 0 := by
  rw [coeff_map, coe_evalRingHom, coeff_zero_eq_eval_zero]

/-- The decoupled case for all degrees (w, h) ≠ (0, 0) with w, h ≤ 2. -/
theorem zero_case_all {PG PL PJ : ℚ[X][X]} {ca cd s11 : ℚ} {w h : ℕ} (hw : w ≤ 2) (hh : h ≤ 2)
    (hpos : 0 < w + h)
    (hG : PG.natDegree ≤ h) (hGc : ∀ j, (PG.coeff j).natDegree ≤ w)
    (hL : PL.natDegree ≤ 3 - h) (hLc : ∀ j, (PL.coeff j).natDegree ≤ 3 - w)
    (h1 : (PG * PL).coeff 0 = C cd * X ^ 3)
    (h2 : (PG * PL).map (evalRingHom 0) = C ca * X ^ 3)
    (hF : ∀ i j : ℕ, i + j ≤ 3 → 0 < i → 0 < j → ((PG * PL).coeff j).coeff i = 0)
    (hS : ∀ i j : ℕ, i + j ≤ 2 → ¬ (i = 1 ∧ j = 1) → ((PG * PJ).coeff j).coeff i = 0)
    (h4 : ((PG * PJ).coeff 1).coeff 1 = s11)
    (hca : ca ≠ 0) (hcd : cd ≠ 0) (hs : s11 ≠ 0) : False := by
  rw [mul_coeff_zero] at h1
  rw [Polynomial.map_mul] at h2
  obtain ⟨a, b, ha, hb, gx, lx⟩ := axis_monomials (by omega) (hGc 0) (hLc 0) h1 hcd
  obtain ⟨u, v, hu, hv, gy, ly⟩ := axis_monomials (by omega)
    (natDegree_map_le.trans hG) (natDegree_map_le.trans hL) h2 hca
  have gY (j : ℕ) : (PG.coeff j).coeff 0 = if j = h then u else 0 := by
    rw [← coeff_at_zero, gy, coeff_C_mul_X_pow]
  have lY (j : ℕ) : (PL.coeff j).coeff 0 = if j = 3 - h then v else 0 := by
    rw [← coeff_at_zero, ly, coeff_C_mul_X_pow]
  have origin := gY 0
  rw [gx, coeff_C_mul_X_pow] at origin
  -- On each axis, multiplying by the monomial from PG shifts the coefficients of PJ.
  have jX (i : ℕ) (hi : i + w ≤ 2) : (PJ.coeff 0).coeff i = 0 := by
    have e := hS (i + w) 0 (by omega) (by omega)
    rw [mul_coeff_zero, gx, mul_assoc, coeff_C_mul, coeff_X_pow_mul] at e
    exact (mul_eq_zero.mp e).resolve_left ha
  have jY (j : ℕ) (hj : j + h ≤ 2) : (PJ.coeff j).coeff 0 = 0 := by
    have e := hS 0 (j + h) (by omega) (by omega)
    rw [← coeff_at_zero, Polynomial.map_mul, gy, mul_assoc, coeff_C_mul, coeff_X_pow_mul,
      coeff_at_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hu
  have j00 := jX 0 (by omega)
  have j10 : w ≤ 1 → (PJ.coeff 0).coeff 1 = 0 := fun hw' => jX 1 (by omega)
  have j01 : h ≤ 1 → (PJ.coeff 1).coeff 0 = 0 := fun hh' => jY 1 (by omega)
  have mixed := hF 1 1 (by decide) (by decide) (by decide)
  simp only [mul_coeff_one, coeff_add, gx, lx, coeff_C_mul_X_pow, gY, lY, j00,
    mul_zero, add_zero] at mixed h4
  -- A zero degree is detected at the origin. For positive degrees the mixed coefficient
  -- of PG * PL rules out unequal degrees, and that of PG * PJ rules out equal degrees.
  interval_cases w <;> interval_cases h <;> norm_num at origin mixed h4 hpos <;> grind

end NahmDR.D24
