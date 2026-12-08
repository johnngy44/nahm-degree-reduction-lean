import NahmDR.D24Conic

/-!
# The determinant conic: roots of the cubic

Mathlib-only lemmas for the case of a component of degree (2, 2) (Section 4 of arXiv:2611.12868).
Notation: Q = cub c0 c1 c2 c3 is the cubic along the conic, Q' = cub1, Q'' = cub2,
g0, g1 (degree at most 4) and l0, l1 (degree at most 2), j0, j1 (degree at most 4) are the terms
of order 0 and 1 of the three factors along the conic.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-- The cubic c3 X^3 + c2 X^2 + c1 X + c0. -/
def cub (c0 c1 c2 c3 : ℚ) : ℚ[X] := C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0

/-- Its derivative. -/
def cub1 (c1 c2 c3 : ℚ) : ℚ[X] := C (3 * c3) * X ^ 2 + C (2 * c2) * X + C c1

/-- Its second derivative. -/
def cub2 (c2 c3 : ℚ) : ℚ[X] := C (6 * c3) * X + C (2 * c2)

private theorem coeff_product (f g : ℚ[X]) (n : ℕ) :
    (f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) n

private theorem coeff_sq (f : ℚ[X]) (n : ℕ) : (f ^ 2).coeff n = (f * f).coeff n := by rw [sq]

private theorem coeff_cube (f : ℚ[X]) (n : ℕ) :
    (f ^ 3).coeff n = (f ^ 2 * f).coeff n := by rw [pow_succ]

-- Expand only the finite convolution at the requested index.
local macro "read_coeff " n:num " from " h:term " using " "["
    rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    have eqn := congrArg (fun f : ℚ[X] => f.coeff $n) $h
    norm_num only [↓coeff_C_mul, ↓coeff_add, ↓coeff_sub, ↓coeff_neg, ↓coeff_X_pow,
      ↓coeff_C, ↓coeff_X, ↓coeff_sq, ↓coeff_cube, ↓coeff_product,
      ↓Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd,
      if_true, if_false, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
      $rules,*] at eqn
    linear_combination eqn))

set_option maxHeartbeats 1600000 in

/-- A repeated root k of the cubic with p(k) ≠ 0 and k ≠ 0 is impossible.
Double root (q2 = 3 c3 k + c2 ≠ 0): the coefficient of s in h2 at X = s + k is (β^3/4) k p(k) q2
and the coefficient of s^2 in h3 is -(7/40) β^2 p(k)^2 q2^2; use conic_coeffs, double_root_arith.
Triple root (q2 = 0): F2 = (3 β^3/8) k p(k) c3, P4 = -(7/40) β^2 p(k)^2 c3^2,
R0 = -(1/8) β^2 c3 k p(k)^3; use triple_root_arith with c = -5/24 β^3. -/
theorem conic_repeated_root {g0 g1 l0 l1 j0 j1 p e J0 U1 U2 V1 V2 V3 : ℚ[X]}
    {c0 c1 c2 c3 β k : ℚ}
    (hg0 : g0.natDegree ≤ 4) (hg1 : g1.natDegree ≤ 4) (hl0 : l0.natDegree ≤ 2)
    (hl1 : l1.natDegree ≤ 2) (hj0 : j0.natDegree ≤ 4) (hj1 : j1.natDegree ≤ 4)
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h2 : g1 * l0 + g0 * l1 =
      C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 - C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0)
    (h3 : g0 * j0 =
      C (-5 / 21) * (C (7 * β / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
        cub c0 c1 c2 c3 * (C (7 / 48 * β ^ 2) * p ^ 2 * cub2 c2 c3 + U1 * cub c0 c1 c2 c3 +
          U2 * cub1 c1 c2 c3))
    (h4 : g1 * j0 + g0 * j1 = -(C (1 / 8 * β ^ 2 * c3) * X * p ^ 3) + V1 * cub c0 c1 c2 c3 +
      V2 * cub1 c1 c2 c3 + V3 * cub2 c2 c3)
    (hβ : β ≠ 0) (hc3 : c3 ≠ 0) (hk : k ≠ 0) (hp : p.eval k ≠ 0)
    (hQ : c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0 = 0)
    (hQ1 : 3 * c3 * k ^ 2 + 2 * c2 * k + c1 = 0) : False := by
  let q := 3 * c3 * k + c2
  have t0 : taylor k (cub c0 c1 c2 c3) = C q * X ^ 2 + C c3 * X ^ 3 := by
    apply Polynomial.funext
    intro x
    simp only [taylor_eval, cub, eval_add, eval_mul, eval_C, eval_X, eval_pow, q]
    linear_combination hQ + x * hQ1
  have t1 : taylor k (cub1 c1 c2 c3) = C (2 * q) * X + C (3 * c3) * X ^ 2 := by
    apply Polynomial.funext
    intro x
    simp only [taylor_eval, cub1, eval_add, eval_mul, eval_C, eval_X, eval_pow, q]
    linear_combination hQ1
  have t2 : taylor k (cub2 c2 c3) = C (2 * q) + C (6 * c3) * X := by
    apply Polynomial.funext
    intro x
    simp only [taylor_eval, cub2, eval_add, eval_mul, eval_C, eval_X, q]
    ring
  have E := congrArg (taylor k) h1
  have F := congrArg (taylor k) h2
  have P := congrArg (taylor k) h3
  have R := congrArg (taylor k) h4
  simp only [map_add, map_neg, map_sub, taylor_mul, taylor_pow, taylor_C, taylor_X,
    t0, t1, t2] at E F P R
  have highG (n : ℕ) (hn : 4 < n) : (taylor k g0).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact hg0.trans_lt hn)
  have highL (n : ℕ) (hn : 2 < n) : (taylor k l0).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact hl0.trans_lt hn)
  let A := (taylor k g0).coeff
  let B := (taylor k g1).coeff
  let L := (taylor k l0).coeff
  let M := (taylor k l1).coeff
  let I := (taylor k j0).coeff
  let J := (taylor k j1).coeff
  have hc : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hβ)
  by_cases hz : q = 0
  · simp only [hz, mul_zero, C_0, zero_mul, zero_add] at E F P R
    apply triple_root_arith (A0 := A 0) (A1 := A 1) (A2 := A 2) (A3 := A 3) (A4 := A 4)
      (B0 := B 0) (B1 := B 1) (B2 := B 2) (L0 := L 0) (L1 := L 1) (L2 := L 2)
      (M0 := M 0) (M1 := M 1) (M2 := M 2) (I0 := I 0) (I1 := I 1) (I2 := I 2)
      (I3 := I 3) (I4 := I 4) (J0 := J 0) (q3 := c3) (c := -5 / 24 * β ^ 3)
      (F2 := 3 / 8 * β ^ 3 * k * p.eval k * c3)
      (P4 := -7 / 40 * β ^ 2 * p.eval k ^ 2 * c3 ^ 2)
      (R0 := -(1 / 8 * β ^ 2 * c3 * k * p.eval k ^ 3))
    · read_coeff 0 from E using []
    · read_coeff 1 from E using []
    · read_coeff 2 from E using []
    · read_coeff 3 from E using [highL]
    · read_coeff 4 from E using [highL]
    · read_coeff 5 from E using [highL, highG]
    · read_coeff 6 from E using [highL, highG]
    · read_coeff 2 from F using [taylor_coeff_zero k p]
    · read_coeff 4 from P using [taylor_coeff_zero k p]
    · read_coeff 0 from R using [taylor_coeff_zero k p]
    · exact hc
    · exact hc3
    · intro he
      have hn : β ^ 5 * k * p.eval k ^ 3 * c3 ^ 3 ≠ 0 := by positivity
      apply hn
      linear_combination (-120 / 11) * he
  · apply double_root_arith (A0 := A 0) (A1 := A 1) (A2 := A 2) (A3 := A 3) (A4 := A 4)
      (B0 := B 0) (B1 := B 1) (L0 := L 0) (L1 := L 1) (L2 := L 2)
      (M0 := M 0) (M1 := M 1) (I0 := I 0) (I1 := I 1) (I2 := I 2)
      (c := -5 / 24 * β ^ 3) (q2 := q) (F1 := 1 / 4 * β ^ 3 * k * p.eval k * q)
      (P2 := -7 / 40 * β ^ 2 * p.eval k ^ 2 * q ^ 2)
    · read_coeff 0 from E using []
    · read_coeff 1 from E using []
    · read_coeff 2 from E using []
    · read_coeff 3 from E using [highL]
    · read_coeff 4 from E using [highL]
    · read_coeff 1 from F using [taylor_coeff_zero k p]
    · read_coeff 2 from P using [taylor_coeff_zero k p]
    · exact hc
    · exact hz
    · positivity
    · positivity

/-- If the cubic is squarefree then p divides it. Sketch: Q is coprime to Q' (cubic_isCoprime).
Let h = gcd g0 Q and Q = h m. Then m is coprime to g0 / h and to h, m^2 divides l0, so
deg m ≤ 1 and deg h ≥ 2. Also h divides g0 j0, hence (p Q')^2, hence p^2, hence p (h is
squarefree); as deg p ≤ 2 ≤ deg h, p is a constant multiple of h. -/
theorem conic_squarefree {g0 l0 j0 p e U : ℚ[X]} {c0 c1 c2 c3 β : ℚ}
    (hl0 : l0.natDegree ≤ 2) (hp : p.natDegree ≤ 2) (hp0 : p ≠ 0)
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h3 : g0 * j0 =
      C (-5 / 21) * (C (7 * β / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
        cub c0 c1 c2 c3 * U)
    (hβ : β ≠ 0) (hc3 : c3 ≠ 0) (hd : disc3 c0 c1 c2 c3 ≠ 0) : p ∣ cub c0 c1 c2 c3 := by
  let Q := cub c0 c1 c2 c3
  let Q' := cub1 c1 c2 c3
  have degQ : Q.natDegree = 3 := natDegree_cubic hc3
  have nQ : Q ≠ 0 := fun hz => by simp [hz] at degQ
  have cop : IsCoprime Q Q' := cubic_isCoprime hd
  have der : Q.derivative = Q' := by
    simp only [Q, Q', cub, cub1, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
      derivative_C, Nat.cast_ofNat, Nat.reduceSub, pow_one, add_zero, mul_comm c3 3, mul_comm c2 2]
  have sep : Q.Separable := by
    change IsCoprime Q Q.derivative
    rwa [der]
  let H := gcd g0 Q
  let m := Q / H
  have hH : H ∣ Q := gcd_dvd_right _ _
  have hG : H ∣ g0 := gcd_dvd_left _ _
  have nH := ne_zero_of_dvd_ne_zero nQ hH
  have hm : H * m = Q := EuclideanDomain.mul_div_cancel' nH hH
  have hgm : H * (g0 / H) = g0 := EuclideanDomain.mul_div_cancel' nH hG
  have cp : IsCoprime m H :=
    (IsRelPrime.of_squarefree_mul (hm ▸ sep.squarefree)).symm.isCoprime
  have cm : IsCoprime m g0 := hgm ▸ cp.mul_right (isCoprime_div_gcd_div_gcd nQ).symm
  have mQ : m ∣ Q := hm ▸ dvd_mul_left m H
  have m2 : m ^ 2 ∣ l0 := cm.pow_left.dvd_of_dvd_mul_left (by
    rw [h1]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd mQ 2) _)
  have nL : l0 ≠ 0 := by
    intro hz
    have hn : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 := by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hβ)
    exact mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero 2 nQ) (by simpa [hz, Q] using h1.symm)
  have dm := (natDegree_le_of_dvd m2 nL).trans hl0
  rw [natDegree_pow] at dm
  have dh := congrArg natDegree hm
  rw [natDegree_mul nH (right_div_gcd_ne_zero nQ), degQ] at dh
  change H.natDegree + m.natDegree = 3 at dh
  have u : IsUnit (C (-5 / 21 : ℚ)) := isUnit_C.mpr (by norm_num : (-5 / 21 : ℚ) ≠ 0).isUnit
  have v : IsUnit (C (7 * β / 10) : ℚ[X]) := isUnit_C.mpr (by
    exact (div_ne_zero (mul_ne_zero (by norm_num) hβ) (by norm_num)).isUnit)
  have hdv := hG.trans (dvd_mul_right g0 j0)
  rw [h3, dvd_add_left (dvd_mul_of_dvd_left hH U)] at hdv
  have hsub := v.dvd_mul_left.mp ((sep.squarefree.squarefree_of_dvd hH).isRadical 2 _
    (u.dvd_mul_left.mp hdv))
  change H ∣ p * Q' - e * Q at hsub
  have hprod : H ∣ p * Q' := by
    simpa only [sub_add_cancel] using dvd_add hsub (dvd_mul_of_dvd_right hH e)
  have hHp := (cop.of_isCoprime_of_dvd_left hH).dvd_of_dvd_mul_right hprod
  exact (associated_of_dvd_of_natDegree_le hHp hp0 (by omega)).dvd'.trans hH

/-- A repeated root of the cubic at a grid point (p(k) = 0) only on the five loci. -/
theorem grid_repeated_root {a b d k : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0)
    (hd1 : d ≠ 1)
    (hQ : d * (d - 1) * k ^ 3 + b * (2 * d - 1 + b) * k ^ 2 + b * (2 * a - 1 + b) * k +
      a * (a - 1) = 0)
    (hQ1 : 3 * (d * (d - 1)) * k ^ 2 + 2 * (b * (2 * d - 1 + b)) * k + b * (2 * a - 1 + b) = 0)
    (hp : (a + b * k) * (a + b * k - 1) = 0) :
    a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨
      (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1) := by
  rcases mul_eq_zero.mp hp with h | h
  · have hf : k * (b + d * k) * (b + (d - 1) * k) = 0 := by
      linear_combination hQ - (a + b * k - 1) * h
    rcases mul_eq_zero.mp hf with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h' <;> grind
    · grind
  · have hf : k * (b + d * k) * (b + (d - 1) * k) = 0 := by
      linear_combination hQ - (a + b * k) * h
    rcases mul_eq_zero.mp hf with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h' <;> grind
    · grind

/-- Both grid points on the conic are roots of the cubic only if a = d or (a = 1, d = 1 + b^2). -/
theorem grid_simple_roots {a b d k1 k2 : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0)
    (hd1 : d ≠ 1) (hk1 : a + b * k1 = 0) (hk2 : a + b * k2 = 1)
    (h1 : d * (d - 1) * k1 ^ 3 + b * (2 * d - 1 + b) * k1 ^ 2 + b * (2 * a - 1 + b) * k1 +
      a * (a - 1) = 0)
    (h2 : d * (d - 1) * k2 ^ 3 + b * (2 * d - 1 + b) * k2 ^ 2 + b * (2 * a - 1 + b) * k2 +
      a * (a - 1) = 0) :
    a = d ∨ (a = 1 ∧ d = 1 + b ^ 2) := by
  have f1 : k1 * (b + d * k1) * (b + (d - 1) * k1) = 0 := by
    linear_combination h1 - (a + b * k1 - 1) * hk1
  have f2 : k2 * (b + d * k2) * (b + (d - 1) * k2) = 0 := by
    linear_combination h2 - (a + b * k2) * hk2
  have hdet := hΔ.ne'
  rcases mul_eq_zero.mp f1 with h | h
  · rcases mul_eq_zero.mp h with h | h <;> grind
  · rcases mul_eq_zero.mp f2 with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h' <;> grind
    · grind

/-- A factorization of c X^3 into factors of degree at most 2 and 1. -/
theorem axis_factor {P L : ℚ[X]} {c : ℚ} (hP : P.natDegree ≤ 2) (hL : L.natDegree ≤ 1)
    (h : P * L = C c * X ^ 3) (hc : c ≠ 0) : ∃ γ : ℚ, γ ≠ 0 ∧ P = C γ * X ^ 2 := by
  have hn : P * L ≠ 0 := h ▸ mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  obtain ⟨hp, hl⟩ := mul_ne_zero_iff.mp hn
  have hd := congrArg natDegree h
  rw [natDegree_mul hp hl, natDegree_C_mul_X_pow 3 c hc] at hd
  have hu : IsUnit (C c : ℚ[X]) := isUnit_C.mpr hc.isUnit
  have hv : P ∣ X ^ 3 := hu.dvd_mul_left.mp (h ▸ dvd_mul_right P L)
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow prime_X 3).mp hv
  have he := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hi)
  rw [natDegree_X_pow] at he
  obtain rfl : i = 2 := by omega
  exact ⟨P.leadingCoeff, leadingCoeff_ne_zero.mpr hp,
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_pow 2) hi.dvd'
      (by simpa only [natDegree_X_pow] using hP)⟩

end NahmDR.D24
