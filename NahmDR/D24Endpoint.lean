import NahmDR.D24Roots

/-!
# The determinant conic: the endpoint family, and the decoupled case

Mathlib-only statements for the case of a component of degree (2, 2).

Endpoint family: a = 1, d = 1 + b^2 (b not in {0, 1, -1}). The cubic along the conic is
Q = b X (b X + 1) ((1 + b^2) X + 1 + b), with the simple rational roots 0, -1/b and
k3 = -(1 + b)/(1 + b^2), and p = (b X + 1)(b X) vanishes at the first two.
PG, PL are the images of G and of the cofactor L = f_r / G in Q[kappa][mu]
(kappa = inner variable, mu = outer variable); w = kappa mu - 1 is C X * X - 1.

Mathematical outline of endpoint_master.
(E1) h3 at k3 gives g0(k3) ≠ 0 (p(k3) ≠ 0, Q'(k3) ≠ 0), so (X - k3)^2 divides l0 = con0 1 PL,
     l0 = C lam * (X - C k3)^2, and g0 = con0 2 PG = C c' * (X * (C b * X + 1))^2 with c' ≠ 0.
     In h2 the right side and g0 * l1 are divisible by X^2 (b X + 1), and l0 is coprime to it,
     so g1 = con1 2 PG = C nu * (X^2 * (C b * X + 1)) (g1 has degree at most 3, natDegree_con1_le').
(E2) From the two shapes and the degree bounds: PG.coeff 2 = C eta * X^2,
     PG.coeff 1 = C nu * X * (C b * X + 1) - C (2 * eta) * X,
     PG.coeff 0 = C c' * (C b * X + 1)^2 - C nu * (C b * X + 1) + C eta, that is
     PG = eta w^2 + nu (b kappa + 1) w + c' (b kappa + 1)^2.
(E3) With u = C (b^2) - C T * (C b * X + 1) and v = C (b^2) * X one has X * u - v = -T X (b X + 1),
     hence hom2 2 u v PG = (X (b X + 1))^2 * C (eta T^2 - nu b^2 T + c' b^4) =: (...)^2 * C (m T),
     and by hom2_mul and hpen, after cancelling (X (b X + 1))^2:
       C A0 + C A1 * X + C A2 * X^2 = C (m T) * (PL.coeff 1 * u + PL.coeff 0 * v).
     Evaluate at 0 and at -1/b (times b^2) and take the coefficient of X^2:
       A0 = m(T) * l10 * (b^2 - T),  A0 b^2 - A1 b + A2 = m(T) * const,  A2 = m(T) * (c0 + c1 T).
(E4) The three identities contradict endpoint_arith for every choice of the coefficients of m.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-- The homogenized evaluation: the sum over j of P_j u^j v^(N-j) (so con0 N = hom2 N 1 X). -/
def hom2 (N : ℕ) (u v : ℚ[X]) (P : ℚ[X][X]) : ℚ[X] :=
  ∑ i ∈ Finset.range (N + 1), P.coeff (N - i) * u ^ (N - i) * v ^ i

private theorem comp_degree {P : ℚ[X][X]} {N : ℕ} (h : P.natDegree ≤ N) (u : ℚ[X]) :
    (P.comp (C u * X)).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (h.trans_lt hi), zero_mul]

private theorem hom2_reflect {P : ℚ[X][X]} {N : ℕ} (h : P.natDegree ≤ N) (u v : ℚ[X]) :
    hom2 N u v P = (reflect N (P.comp (C u * X))).eval v := by
  have hd : (reflect N (P.comp (C u * X))).natDegree < N + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_reflect, revAt_eq_self_of_lt hi]
    exact coeff_eq_zero_of_natDegree_lt ((comp_degree h u).trans_lt hi)
  rw [hom2, eval_eq_sum_range' hd]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_reflect, revAt_le (Finset.mem_range_succ_iff.mp hi), comp_C_mul_X_coeff]

theorem hom2_mul {M N : ℕ} {u v : ℚ[X]} {P Q : ℚ[X][X]} (hP : P.natDegree ≤ M)
    (hQ : Q.natDegree ≤ N) : hom2 (M + N) u v (P * Q) = hom2 M u v P * hom2 N u v Q := by
  rw [hom2_reflect (natDegree_mul_le_of_le hP hQ), mul_comp,
    reflect_mul _ _ (comp_degree hP u) (comp_degree hQ u), eval_mul,
    hom2_reflect hP, hom2_reflect hQ]

/-- The term j = 0 does not contribute to con1. -/
theorem natDegree_con1_le' {N D : ℕ} {P : ℚ[X][X]} (hN : 1 ≤ N)
    (hc : ∀ j, (P.coeff j).natDegree ≤ D) : (con1 N P).natDegree ≤ D + N - 1 := by
  rw [con1_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' := Finset.mem_range_succ_iff.mp hi
  rcases eq_or_lt_of_le hi' with rfl | hlt
  · simp
  · have hd : (((N - i : ℕ) : ℚ[X]) * P.coeff (N - i)).natDegree ≤ D := by
      simpa only [zero_add] using natDegree_mul_le_of_le (natDegree_natCast (N - i)).le (hc (N - i))
    exact (natDegree_mul_le_of_le hd (natDegree_X_pow_le i)).trans (by omega)

/-- The three endpoint coefficient identities are incompatible for b outside {0, 1, -1}.
Comparing coefficients of E0 and Einf determines B and C - b B.
The first three coefficients of E2 then give a nonzero multiple of 3 b^4 - 4 b^2 + 3. -/
theorem endpoint_arith {b B C r m2 m1 m0 lam0 lamI mu0 mu1 : ℚ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbm : b ≠ -1)
    (h0 : ∀ T : ℚ, (12 * (C - b * B) ^ 2 - 1) * T ^ 2 +
      b ^ 2 * (b - 1) * (12 * (C - b * B) - 3 * b + 1) * T + 5 * b ^ 4 * (b - 1) ^ 2 =
        (m2 * T ^ 2 + m1 * T + m0) * lam0)
    (hI : ∀ T : ℚ, (b ^ 2 - T) * ((12 * B ^ 2 - 1) * T ^ 2 -
      b ^ 2 * (b + 1) * (12 * B + 3 * b + 1) * T + 5 * b ^ 4 * (b + 1) ^ 2) =
        (m2 * T ^ 2 + m1 * T + m0) * (lamI * (b ^ 2 - T)))
    (h2 : ∀ T : ℚ, (2 - 24 * r) * T ^ 3 + (12 * C ^ 2 + 12 * C * b ^ 2 + 3 * b ^ 4 - 1) * T ^ 2 -
      b ^ 2 * (12 * C * (b ^ 2 + 1) + 8 * b ^ 4 + 9 * b ^ 2 + 1) * T + 5 * b ^ 4 * (b ^ 2 + 1) ^ 2 =
        (m2 * T ^ 2 + m1 * T + m0) * (mu0 + mu1 * T)) : False := by
  let D := C - b * B
  let a0 := 5 * b ^ 4 * (b - 1) ^ 2
  let a1 := b ^ 2 * (b - 1) * (12 * D - 3 * b + 1)
  let a2 := 12 * D ^ 2 - 1
  let i0 := 5 * b ^ 4 * (b + 1) ^ 2
  let i1 := b ^ 2 * (b + 1) * (12 * B + 3 * b + 1)
  let i2 := 12 * B ^ 2 - 1
  let z0 := 5 * b ^ 4 * (b ^ 2 + 1) ^ 2
  let z1 := b ^ 2 * (12 * C * (b ^ 2 + 1) + 8 * b ^ 4 + 9 * b ^ 2 + 1)
  let z2 := 12 * C ^ 2 + 12 * C * b ^ 2 + 3 * b ^ 4 - 1
  change ∀ t : ℚ, a2 * t ^ 2 + a1 * t + a0 = _ at h0
  change ∀ t : ℚ, (b ^ 2 - t) * (i2 * t ^ 2 - i1 * t + i0) = _ at hI
  change ∀ t : ℚ, (2 - 24 * r) * t ^ 3 + z2 * t ^ 2 - z1 * t + z0 = _ at h2
  have A0 : a0 = m0 * lam0 := by linear_combination h0 0
  have A1 : a1 = m1 * lam0 := by linear_combination (h0 1 - h0 (-1)) / 2
  have A2 : a2 = m2 * lam0 := by linear_combination (h0 1 + h0 (-1)) / 2 - h0 0
  have I0 : i0 = m0 * lamI := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb0)
    linear_combination hI 0
  have I2 : i2 = m2 * lamI := by
    linear_combination (3 * hI 1 + hI (-1) - 3 * hI 0 - hI 2) / 6
  have I1 : -i1 = m1 * lamI := by
    linear_combination b ^ 2 * I2 - (hI 1 + hI (-1)) / 2 + hI 0
  have Z0 : z0 = m0 * mu0 := by linear_combination h2 0
  have Z1 : -z1 = m1 * mu0 + m0 * mu1 := by
    linear_combination h2 1 - h2 (-1) / 3 - h2 0 / 2 - h2 2 / 6
  have Z2 : z2 = m2 * mu0 + m1 * mu1 := by
    linear_combination (h2 1 + h2 (-1)) / 2 - h2 0
  have eq1 : a1 * i0 = (-i1) * a0 := by rw [A1, I0, I1, A0]; ring
  have eq2 : a2 * i0 = i2 * a0 := by rw [A2, I0, I2, A0]; ring
  dsimp only [a0, a1, a2, i0, i1, i2] at eq1 eq2
  have bm : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have bp : b + 1 ≠ 0 := by intro h; apply hbm; linarith
  let u := D * (b + 1)
  let v := B * (b - 1)
  have hs : 3 * (u + v) = b := by
    apply mul_left_cancel₀ (show 20 * b ^ 6 * (b - 1) * (b + 1) ≠ 0 by positivity)
    dsimp only [u, v]
    linear_combination eq1
  have ht : 3 * (u ^ 2 - v ^ 2) = b := by
    apply mul_left_cancel₀ (show 20 * b ^ 4 ≠ 0 by positivity)
    dsimp only [u, v]
    linear_combination eq2
  have hd : u - v = 1 := by
    apply mul_left_cancel₀ hb0
    linear_combination ht - (u - v) * hs
  have hD : D = (b + 3) / (6 * (b + 1)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) bp)).2
    change 3 * (D * (b + 1) + v) = b at hs
    change D * (b + 1) - v = 1 at hd
    linear_combination hs + 3 * hd
  have hB : B = (b - 3) / (6 * (b - 1)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) bm)).2
    change 3 * (u + B * (b - 1)) = b at hs
    change u - B * (b - 1) = 1 at hd
    linear_combination hs - 3 * hd
  have hC : C = D + b * B := by dsimp only [D]; ring
  let K := a0 ^ 2 * z2 - z0 * a0 * a2 - ((-z1) * a0 - z0 * a1) * a1
  have hK : K = 0 := by
    dsimp only [K]
    rw [A0, A1, A2, Z0, Z1, Z2]
    ring
  have cert : K = 20 * b ^ 9 * (b - 1) ^ 3 * (3 * b ^ 4 - 4 * b ^ 2 + 3) / (3 * (b + 1)) := by
    dsimp only [K, a0, a1, a2, z0, z1, z2]
    rw [hC, hD, hB]
    field_simp
    ring
  have pos : 0 < 3 * b ^ 4 - 4 * b ^ 2 + 3 := by
    nlinarith only [sq_nonneg (b ^ 2 - 1), sq_nonneg (b ^ 2)]
  rw [hK] at cert
  exact (by positivity : 20 * b ^ 9 * (b - 1) ^ 3 * (3 * b ^ 4 - 4 * b ^ 2 + 3) /
    (3 * (b + 1)) ≠ 0) cert.symm

private theorem constant_multiple {f g : ℚ[X]} (h : f ∣ g) (hd : g.natDegree ≤ f.natDegree) :
    ∃ a : ℚ, g = C a * f := by
  obtain ⟨r, rfl⟩ := h
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  rw [natDegree_mul hf hr] at hd
  exact ⟨r.coeff 0, (mul_comm f r).trans
    (congrArg (· * f) (eq_C_of_natDegree_eq_zero (by omega)))⟩

private theorem coprime_at {f : ℚ[X]} {k : ℚ} (h : f.eval k ≠ 0) :
    IsCoprime (X - C k) f :=
  (irreducible_X_sub_C k).coprime_iff_not_dvd.mpr fun d => h (dvd_iff_isRoot.mp d)

private theorem pencil_quadratic {P : ℚ[X][X]} {S : ℚ[X]} {b c ν : ℚ}
    (gc : con0 2 P = C c * (X * S) ^ 2) (gv : con1 2 P = C ν * (X ^ 2 * S))
    (hd : (P.coeff 2).natDegree ≤ 2) :
    ∃ η : ℚ, ∀ t : ℚ, hom2 2 (C (b ^ 2) - C t * S) (C (b ^ 2) * X) P =
      (X * S) ^ 2 * C (η * t ^ 2 - ν * b ^ 2 * t + c * b ^ 4) := by
  have e0 : P.coeff 2 + P.coeff 1 * X + P.coeff 0 * X ^ 2 = C c * (X * S) ^ 2 := by
    simpa [con0, Finset.sum_range_succ] using gc
  have e1 : 2 * P.coeff 2 + P.coeff 1 * X = C ν * (X ^ 2 * S) := by
    simpa [con1_eq_sum, Finset.sum_range_succ] using gv
  have d2 : X ^ 2 ∣ P.coeff 2 := by
    refine ⟨C ν * S - C c * S ^ 2 + P.coeff 0, ?_⟩
    linear_combination e1 - e0
  obtain ⟨η, he⟩ := constant_multiple d2 (by simpa only [natDegree_X_pow] using hd)
  refine ⟨η, fun t => ?_⟩
  simp only [hom2, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd,
    pow_zero, pow_one, zero_add, mul_one, map_add, map_sub, map_mul, map_pow]
  linear_combination (C b) ^ 4 * e0 - (C b) ^ 2 * C t * S * e1 + (C t) ^ 2 * S ^ 2 * he

private theorem scale_identity {x y m z s : ℚ} (hs : s ≠ 0) (hx : x = s * y) (h : x = m * z) :
    y = m * (z / s) := by
  rw [← mul_div_assoc, eq_div_iff hs]
  linear_combination h - hx

/-- The endpoint family is impossible: the conic identities force the three
coefficient identities excluded by endpoint_arith. -/
theorem endpoint_master {PG PL : ℚ[X][X]} {j0 p e J' U : ℚ[X]} {b Bq Cq r c0 c1 c2 c3 : ℚ}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm : b ≠ -1)
    (hc0 : c0 = 0) (hc1 : c1 = b * (1 + b)) (hc2 : c2 = b * (1 + b + 2 * b ^ 2))
    (hc3 : c3 = b ^ 2 * (1 + b ^ 2)) (hp : p = (C b * X + 1) * (C b * X))
    (hPG : PG.natDegree ≤ 2) (hPGc : ∀ j, (PG.coeff j).natDegree ≤ 2)
    (hPL : PL.natDegree ≤ 1) (hPLc : ∀ j, (PL.coeff j).natDegree ≤ 1)
    (h1 : con0 2 PG * con0 1 PL = C (-5 / 24 * b ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h2 : con1 2 PG * con0 1 PL + con0 2 PG * con1 1 PL =
      C (b ^ 3 / 8) * X * p * cub1 c1 c2 c3 - C (b ^ 3 / 24) * cub c0 c1 c2 c3 * (X * J'))
    (h3 : con0 2 PG * j0 =
      C (-5 / 21) * (C (7 * b / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
        cub c0 c1 c2 c3 * U)
    (hpen : ∀ T : ℚ, ∃ A0 A1 A2 : ℚ,
      hom2 3 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X) (PG * PL) =
        (X * (C b * X + 1)) ^ 2 * (C A0 + C A1 * X + C A2 * X ^ 2) ∧
      A0 = -(b ^ 5 / 24) * ((b ^ 2 - T) * ((12 * Bq ^ 2 - 1) * T ^ 2 -
        b ^ 2 * (b + 1) * (12 * Bq + 3 * b + 1) * T + 5 * b ^ 4 * (b + 1) ^ 2)) ∧
      A0 * b ^ 2 - A1 * b + A2 = -(b ^ 7 / 24) * ((12 * (Cq - b * Bq) ^ 2 - 1) * T ^ 2 +
        b ^ 2 * (b - 1) * (12 * (Cq - b * Bq) - 3 * b + 1) * T + 5 * b ^ 4 * (b - 1) ^ 2) ∧
      A2 = -(b ^ 7 / 24) * ((2 - 24 * r) * T ^ 3 +
        (12 * Cq ^ 2 + 12 * Cq * b ^ 2 + 3 * b ^ 4 - 1) * T ^ 2 -
        b ^ 2 * (12 * Cq * (b ^ 2 + 1) + 8 * b ^ 4 + 9 * b ^ 2 + 1) * T +
        5 * b ^ 4 * (b ^ 2 + 1) ^ 2)) :
    False := by
  subst c0
  subst c1
  subst c2
  subst c3
  let S : ℚ[X] := C b * X + 1
  let k := -(1 + b) / (1 + b ^ 2)
  let L : ℚ[X] := X - C k
  let Q := cub 0 (b * (1 + b)) (b * (1 + b + 2 * b ^ 2)) (b ^ 2 * (1 + b ^ 2))
  let Q' := cub1 (b * (1 + b)) (b * (1 + b + 2 * b ^ 2)) (b ^ 2 * (1 + b ^ 2))
  change _ = C (-5 / 24 * b ^ 3) * Q ^ 2 at h1
  change _ = C (b ^ 3 / 8) * X * p * Q' - C (b ^ 3 / 24) * Q * (X * J') at h2
  change _ = C (-5 / 21) * (C (7 * b / 10) * (p * Q' - e * Q)) ^ 2 + Q * U at h3
  have den : 1 + b ^ 2 ≠ 0 := by positivity
  have hk : (1 + b ^ 2) * k = -(1 + b) := by dsimp [k]; field_simp
  have kn : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; apply hbm; linarith
  have sk : S.eval k ≠ 0 := by
    simp only [S, eval_add, eval_mul, eval_C, eval_X, eval_one]
    intro hz
    apply hb1
    linear_combination b * hk - (1 + b ^ 2) * hz
  have fac : Q = C (b * (1 + b ^ 2)) * (X * S) * L := by
    apply Polynomial.funext
    intro x
    simp only [Q, cub, L, S, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_one]
    linear_combination b * x * (b * x + 1) * hk
  have dq : Q'.eval k = b * (1 + b ^ 2) * k * S.eval k := by
    simp only [Q', cub1, S, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]
    linear_combination b * (2 * b * k + 1) * hk
  have qk : Q.eval k = 0 := by simp [fac, L]
  have pk : p.eval k ≠ 0 := by
    rw [hp, eval_mul, eval_mul, eval_C, eval_X]
    exact mul_ne_zero sk (mul_ne_zero hb0 kn)
  have gn : (con0 2 PG).eval k ≠ 0 := by
    intro hz
    have he := congrArg (fun f : ℚ[X] => f.eval k) h3
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, qk, hz, dq, zero_mul,
      mul_zero, sub_zero, add_zero] at he
    exact (by positivity : (-5 / 21 : ℚ) * (7 * b / 10 *
      (p.eval k * (b * (1 + b ^ 2) * k * S.eval k))) ^ 2 ≠ 0) he.symm
  have dl : L ^ 2 ∣ con0 1 PL := (coprime_at gn).pow_left.dvd_of_dvd_mul_left (by
    rw [h1, fac, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  obtain ⟨a, ha⟩ := constant_multiple dl (by
    simpa only [L, natDegree_pow, natDegree_X_sub_C] using natDegree_con0_le (N := 1) hPLc)
  have sdeg : S.natDegree = 1 := by
    exact natDegree_linear (b := (1 : ℚ)) hb0
  have sn : S ≠ 0 := by intro hs; simp [hs] at sdeg
  have xn : (X * S : ℚ[X]) ≠ 0 := mul_ne_zero X_ne_zero sn
  have qn : Q ≠ 0 := by
    rw [fac]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hb0 den)) xn) (X_sub_C_ne_zero k)
  have an : a ≠ 0 := by
    intro hz
    have h := h1
    rw [ha, hz, C_0, zero_mul, mul_zero] at h
    exact mul_ne_zero (C_ne_zero.mpr (by positivity)) (pow_ne_zero 2 qn) h.symm
  have cp : IsCoprime ((X * S) ^ 2) (con0 1 PL) := by
    rw [ha, isCoprime_mul_unit_left_right (isUnit_C.mpr an.isUnit)]
    apply IsCoprime.pow_left
    apply IsCoprime.pow_right
    exact (coprime_at (by simpa only [eval_mul, eval_X] using mul_ne_zero kn sk)).symm
  have dg : (X * S) ^ 2 ∣ con0 2 PG := cp.dvd_of_dvd_mul_right (by
    rw [h1, fac]
    exact ⟨C (-5 / 24 * b ^ 3) * C (b * (1 + b ^ 2)) ^ 2 * L ^ 2, by ring⟩)
  obtain ⟨c, gc⟩ := constant_multiple dg (by
    simpa only [natDegree_pow, natDegree_mul X_ne_zero sn, natDegree_X, sdeg] using
      natDegree_con0_le (N := 2) hPGc)
  have dd : X ^ 2 * S ∣ (X * S) ^ 2 := ⟨S, by ring⟩
  have d1 : X ^ 2 * S ∣ con1 2 PG * con0 1 PL := by
    rw [← add_sub_cancel_right (con1 2 PG * con0 1 PL) (con0 2 PG * con1 1 PL), h2]
    apply dvd_sub
    · rw [hp, fac]
      apply dvd_sub
      · exact ⟨C (b ^ 3 / 8) * C b * Q', by dsimp [S]; ring⟩
      · exact ⟨C (b ^ 3 / 24) * C (b * (1 + b ^ 2)) * L * J', by ring⟩
    · exact dvd_mul_of_dvd_left (dd.trans dg) _
  have dg1 := (cp.of_isCoprime_of_dvd_left dd).dvd_of_dvd_mul_right d1
  obtain ⟨ν, gv⟩ := constant_multiple dg1 (by
    simpa only [natDegree_mul (pow_ne_zero 2 X_ne_zero) sn, natDegree_X_pow, sdeg] using
      natDegree_con1_le' (N := 2) (by decide) hPGc)
  obtain ⟨η, hg⟩ := pencil_quadratic (b := b) gc gv (hPGc 2)
  let m (t : ℚ) := η * t ^ 2 - ν * b ^ 2 * t + c * b ^ 4
  let n0 := C (b ^ 2) * (PL.coeff 1 + X * PL.coeff 0)
  let n1 := -(S * PL.coeff 1)
  choose A0 A1 A2 E EI E0 E2 using hpen
  have pencil (t : ℚ) :
      C (A0 t) + C (A1 t) * X + C (A2 t) * X ^ 2 = C (m t) * (n0 + C t * n1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 xn)
    calc
      _ = hom2 (2 + 1) (C (b ^ 2) - C t * S) (C (b ^ 2) * X) (PG * PL) := (E t).symm
      _ = _ := by
        rw [hom2_mul hPG hPL, hg]
        simp only [hom2, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
          Nat.reduceAdd, pow_zero, pow_one, mul_one, zero_add, n0, n1, m]
        ring
  have at0 (t : ℚ) : A0 t = m t * ((PL.coeff 1).eval 0 * (b ^ 2 - t)) := by
    have he := congrArg (fun f : ℚ[X] => f.eval 0) (pencil t)
    simp only [n0, n1, S, eval_add, eval_mul, eval_neg, eval_pow, eval_X, eval_C, eval_one,
      zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, one_mul, zero_add, add_zero] at he
    linear_combination he
  let y := -b⁻¹
  have sy : S.eval y = 0 := by simp [S, y, hb0]
  have atY (t : ℚ) : A0 t * b ^ 2 - A1 t * b + A2 t = m t * (b ^ 2 * n0.eval y) := by
    have he := congrArg (fun f : ℚ[X] => f.eval y) (pencil t)
    simp only [n1, eval_add, eval_mul, eval_neg, eval_pow, eval_X, eval_C, sy,
      zero_mul, neg_zero, mul_zero, add_zero] at he
    linear_combination (norm := (dsimp only [y]; field_simp; ring)) b ^ 2 * he
  have at2 (t : ℚ) : A2 t = m t * (n0.coeff 2 + n1.coeff 2 * t) := by
    have he := congrArg (fun f : ℚ[X] => f.coeff 2) (pencil t)
    norm_num only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, mul_zero, mul_one,
      zero_add, add_zero, if_true, if_false] at he
    linear_combination he
  let s := -(b ^ 7 / 24)
  let d := -(b ^ 5 / 24)
  have ns : s ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 7 hb0) (by norm_num))
  have nd : d ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 5 hb0) (by norm_num))
  apply endpoint_arith (B := Bq) (C := Cq) (r := r) (m2 := η) (m1 := -(ν * b ^ 2))
    (m0 := c * b ^ 4) (lam0 := b ^ 2 * n0.eval y / s) (lamI := (PL.coeff 1).eval 0 / d)
    (mu0 := n0.coeff 2 / s) (mu1 := n1.coeff 2 / s) hb0 hb1 hbm
  · intro t
    convert scale_identity ns (E0 t) (atY t) using 1
    dsimp only [m]
    ring
  · intro t
    convert scale_identity nd (EI t) (at0 t) using 1
    dsimp only [m]
    ring
  · intro t
    convert scale_identity ns (E2 t) (at2 t) using 1
    dsimp only [m]
    ring

/-- The decoupled case b = 0 (PG, PL, PJ are the images of G, L = f_r / G and J = sigma_2 / G in
Q[S][T], S = X + a, T = Y + d): on the axis T = 0 the product PG * PL is cd S^3 and on the axis
S = 0 it is ca T^3, so PG.coeff 0 = gamma S^2 (axis_factor) and the coefficient of S^0 T^1 of PG
vanishes (axis_factor after Polynomial.map (evalRingHom 0)). Then the coefficient of S^2 of
(PG * PJ).coeff 0 is gamma times the constant term of PJ, which therefore vanishes, and the
coefficient of S^1 T^1 of PG * PJ vanishes (Polynomial.mul_coeff_one), contradicting h4. -/
theorem zero_case {PG PL PJ : ℚ[X][X]} {ca cd s11 : ℚ} (hG : PG.natDegree ≤ 2)
    (hL : PL.natDegree ≤ 1) (hG0 : (PG.coeff 0).natDegree ≤ 2) (hL0 : (PL.coeff 0).natDegree ≤ 1)
    (h1 : (PG * PL).coeff 0 = C cd * X ^ 3)
    (h2 : (PG * PL).map (evalRingHom 0) = C ca * X ^ 3)
    (h3 : ((PG * PJ).coeff 0).coeff 2 = 0) (h4 : ((PG * PJ).coeff 1).coeff 1 = s11)
    (hca : ca ≠ 0) (hcd : cd ≠ 0) (hs : s11 ≠ 0) : False := by
  rw [mul_coeff_zero] at h1
  obtain ⟨γ, hγ, hG0'⟩ := axis_factor hG0 hL0 h1 hcd
  rw [Polynomial.map_mul] at h2
  obtain ⟨δ, _, hG'⟩ := axis_factor (natDegree_map_le.trans hG) (natDegree_map_le.trans hL) h2 hca
  have h10 := congrArg (fun f : ℚ[X] => f.coeff 1) hG'
  simp only [coeff_map, coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_C_mul,
    coeff_X_pow, if_neg (by decide : ¬ 1 = 2), mul_zero] at h10
  have hJ : (PJ.coeff 0).coeff 0 = 0 := by
    rw [mul_coeff_zero, hG0', mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at h3
    exact (mul_eq_zero.mp (by simpa using h3 : γ * (PJ.coeff 0).coeff 0 = 0)).resolve_left hγ
  apply hs
  rw [← h4, mul_coeff_one, coeff_add, mul_coeff_one, mul_coeff_one, hG0', hJ]
  simp [coeff_C_mul, coeff_X_pow, h10]

end NahmDR.D24
