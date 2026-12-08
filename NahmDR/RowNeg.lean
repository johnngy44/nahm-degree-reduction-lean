import NahmDR.Recip

/-!
# Row `E1b.neg->n.pole`: `v₇(h) < 0`, after the reciprocity a shift pole

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 2.2 (i),
Table 6, row "reciprocity, then Section 11" with a shift pole: `[K : ℚ] ≤ 2`.

The canonical datum has `h = M/N` with `7 ∤ M` and `N = 7ˢ N₀`, `s ≥ 1`, and `τ = n/d` with
`d = 7ᵗ d₀`. The reciprocity (`Recip.lean`) sends it to

`h* = N/M`, `τ* = (N²d + M²d - nN²)/(M²d)`, `x* = y/(y - 1)`, `y* = x/(x - 1)`,

so `v₇(h*) > 0`. The row assumes that `τ*` is `7`-integral, `τ* = n*/(M²d₀)` (`hns`), and that
a transformed shift has a pole (`hk`). Then `UProd.finrank_le_two_pole_all` applies to the
transformed datum:

* the first squared Nahm equation is the original one (`e1_aux`);
* the second one holds after taking a `7ᵗ`-th root (`star_E2`): the quotient `S` of its two
  sides satisfies `S^(7ᵗ) = E₁^{NM(d - n)} E₂^{-M²} = 1`, and `K` has no `7`-torsion (`htors`;
  in Theorem 2.2 the field `K` is real);
* `ℚ(x*, y*) = ℚ(x, y)` (`adjoin_star`);
* `D* ≠ 0`, `λ₁* = κ - λ₁ ∈ ℚ` and `λ₂* = λ₃* = λ₄* = 0` (`Recip.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Recip

namespace NahmDR.RowNeg

section Units

variable {K : Type*} [Field K]

/-! ## Roots of unity of order `7ᵗ` -/

theorem root_one (htors : ∀ z : K, z ^ 7 = 1 → z = 1) :
    ∀ (t : ℕ) (z : K), z ^ 7 ^ t = 1 → z = 1
  | 0, z, h => by
    rw [pow_zero, pow_one] at h
    exact h
  | t + 1, z, h => by
    refine root_one htors t z (htors _ ?_)
    rw [← pow_mul, ← pow_succ]
    exact h

/-! ## Monomials in four units -/

/-- `aⁱ bʲ cᵏ eˡ`. -/
def mon4 (a b c e : K) (i j k l : ℤ) : K := a ^ i * b ^ j * c ^ k * e ^ l

theorem mon4_congr (a b c e : K) {i j k l i' j' k' l' : ℤ} (hi : i = i') (hj : j = j')
    (hk : k = k') (hl : l = l') : mon4 a b c e i j k l = mon4 a b c e i' j' k' l' := by
  rw [hi, hj, hk, hl]

theorem mon4_mul {a b c e : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (i j k l i' j' k' l' : ℤ) :
    mon4 a b c e i j k l * mon4 a b c e i' j' k' l' =
      mon4 a b c e (i + i') (j + j') (k + k') (l + l') := by
  unfold mon4
  rw [zpow_add₀ ha, zpow_add₀ hb, zpow_add₀ hc, zpow_add₀ he]
  ring

theorem mon4_zpow (a b c e : K) (i j k l m : ℤ) :
    mon4 a b c e i j k l ^ m = mon4 a b c e (i * m) (j * m) (k * m) (l * m) := by
  unfold mon4
  rw [mul_zpow, mul_zpow, mul_zpow, zpow_mul, zpow_mul, zpow_mul, zpow_mul]

theorem aux_cancel {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : v * (u * v)⁻¹ * u = 1 := by
  rw [mul_right_comm, mul_comm v u, mul_inv_cancel₀ (mul_ne_zero hu hv)]

theorem mon4_inv_pow (a c e b : K) (p : ℕ) :
    b⁻¹ ^ p = mon4 a b c e 0 (-(p : ℤ)) 0 0 := by
  unfold mon4
  rw [zpow_zero a, zpow_zero c, zpow_zero e, one_mul, mul_one, mul_one, zpow_neg b,
    zpow_natCast b p, inv_pow]

theorem mon4_T2 (a b : K) {c e : K} {q : ℕ} (hq : Even q) :
    (-(c * e⁻¹)) ^ q = mon4 a b c e 0 0 (q : ℤ) (-(q : ℤ)) := by
  rw [hq.neg_pow, mul_pow, inv_pow]
  unfold mon4
  rw [zpow_zero a, zpow_zero b, one_mul, one_mul, zpow_natCast c q, zpow_neg e,
    zpow_natCast e q]

theorem mon4_T3 {a b : K} (c e : K) {r : ℤ} (hr : Even r) :
    (-(a * b⁻¹)) ^ r = mon4 a b c e r (-r) 0 0 := by
  rw [hr.neg_zpow, mul_zpow, inv_zpow]
  unfold mon4
  rw [zpow_zero c, zpow_zero e, mul_one, mul_one, zpow_neg b]

/-! ## The transformed squared Nahm equations -/

/-- The first equation: it is the original one. -/
theorem e1_aux {a b c e : K} (hb : b ≠ 0) {m n : ℕ} (E : b ^ n * c ^ m = a ^ n) :
    e⁻¹ ^ m * (a * b⁻¹) ^ n = (c * e⁻¹) ^ m := by
  have hu : b ^ n * (b ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n hb)
  rw [mul_pow, mul_pow, inv_pow, inv_pow, ← E]
  linear_combination ((e ^ m)⁻¹ * c ^ m) * hu

/-- **The second equation**, after a `7ᵗ`-th root. Here `a = x`, `b = 1 - x`, `c = y`,
`e = 1 - y`. -/
theorem star_E2 {a b c e : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (htors : ∀ z : K, z ^ 7 = 1 → z = 1) {N M d d0 t : ℕ} {n ns : ℤ}
    (E1 : b ^ (2 * N) * c ^ (2 * M) = a ^ (2 * N))
    (E2 : e ^ (2 * N * d) * a ^ (2 * M * d) = c ^ (2 * n * N))
    (hd : d = 7 ^ t * d0)
    (hns : ns * 7 ^ t = (N : ℤ) ^ 2 * d + (M : ℤ) ^ 2 * d - n * (N : ℤ) ^ 2) :
    b⁻¹ ^ (2 * M * (M ^ 2 * d0)) * (-(c * e⁻¹)) ^ (2 * N * (M ^ 2 * d0)) =
      (-(a * b⁻¹)) ^ (2 * ns * (M : ℤ)) := by
  have hdz : (d : ℤ) = 7 ^ t * (d0 : ℤ) := by exact_mod_cast hd
  -- the two equations as monomials
  have m1 : mon4 a b c e (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ) ((2 * M : ℕ) : ℤ) 0 = 1 := by
    unfold mon4
    rw [zpow_zero e, mul_one, zpow_neg a, zpow_natCast a (2 * N), zpow_natCast b (2 * N),
      zpow_natCast c (2 * M), mul_assoc, E1]
    exact inv_mul_cancel₀ (pow_ne_zero _ ha)
  have m2 : mon4 a b c e ((2 * M * d : ℕ) : ℤ) 0 (-(2 * n * (N : ℤ)))
      ((2 * N * d : ℕ) : ℤ) = 1 := by
    unfold mon4
    rw [zpow_zero b, mul_one, zpow_neg c, zpow_natCast a (2 * M * d),
      zpow_natCast e (2 * N * d), ← E2]
    exact aux_cancel (pow_ne_zero _ he) (pow_ne_zero _ ha)
  -- the quotient of the two sides
  obtain ⟨S, hS⟩ : ∃ S : K, S = mon4 a b c e (-(2 * ns * (M : ℤ)))
      (2 * ns * (M : ℤ) - 2 * (M : ℤ) * ((M : ℤ) ^ 2 * (d0 : ℤ)))
      (2 * (N : ℤ) * ((M : ℤ) ^ 2 * (d0 : ℤ)))
      (-(2 * (N : ℤ) * ((M : ℤ) ^ 2 * (d0 : ℤ)))) := ⟨_, rfl⟩
  have key : S ^ ((7 ^ t : ℕ) : ℤ) =
      mon4 a b c e (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ) ((2 * M : ℕ) : ℤ) 0 ^
          ((N : ℤ) * (M : ℤ) * ((d : ℤ) - n)) *
        mon4 a b c e ((2 * M * d : ℕ) : ℤ) 0 (-(2 * n * (N : ℤ))) ((2 * N * d : ℕ) : ℤ) ^
          (-((M : ℤ) ^ 2)) := by
    rw [hS, mon4_zpow, mon4_zpow, mon4_zpow, mon4_mul ha hb hc he]
    refine mon4_congr a b c e ?_ ?_ ?_ ?_
    · push_cast
      linear_combination (-2 * (M : ℤ)) * hns
    · push_cast
      linear_combination (2 * (M : ℤ)) * hns + (2 * (M : ℤ) ^ 3) * hdz
    · push_cast
      linear_combination (-2 * (N : ℤ) * (M : ℤ) ^ 2) * hdz
    · push_cast
      linear_combination (2 * (N : ℤ) * (M : ℤ) ^ 2) * hdz
  rw [m1, m2, one_zpow, one_zpow, mul_one, zpow_natCast] at key
  have hS1 : S = 1 := root_one htors t S key
  -- the three factors as monomials
  have hq : Even (2 * N * (M ^ 2 * d0)) := ⟨N * (M ^ 2 * d0), by ring⟩
  have hr : Even (2 * ns * (M : ℤ)) := ⟨ns * (M : ℤ), by ring⟩
  have h1 : mon4 a b c e (2 * ns * (M : ℤ)) (-(2 * ns * (M : ℤ))) 0 0 =
      mon4 a b c e (2 * ns * (M : ℤ)) (-(2 * ns * (M : ℤ))) 0 0 * S := by
    rw [hS1, mul_one]
  rw [mon4_inv_pow a c e b (2 * M * (M ^ 2 * d0)), mon4_T2 a b hq, mon4_T3 c e hr,
    mon4_mul ha hb hc he, h1, hS, mon4_mul ha hb hc he]
  refine mon4_congr a b c e ?_ ?_ ?_ ?_
  · push_cast <;> ring
  · push_cast <;> ring
  · push_cast <;> ring
  · push_cast <;> ring

/-! ## The transformed point -/

theorem star_eq (z : K) : z / (z - 1) = -(z * (1 - z)⁻¹) := by
  have e : z - 1 = -(1 - z) := by ring
  rw [div_eq_mul_inv, e, inv_neg, mul_neg]

theorem star_one_sub {z : K} (hz : z ≠ 1) : 1 - z / (z - 1) = (1 - z)⁻¹ := by
  have hw : (1 - z) * (1 - z)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hz.symm)
  rw [star_eq]
  linear_combination (-1 : K) * hw

/-- `x*/(1 - x*) = -y` for `x* = y/(y - 1)`. -/
theorem star_X {z : K} (hz : z ≠ 1) : z / (z - 1) / (1 - z / (z - 1)) = -z := by
  have hw : (1 - z) * (1 - z)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hz.symm)
  rw [star_one_sub hz, star_eq, div_eq_mul_inv, inv_inv]
  linear_combination (-z) * hw

theorem star_ne_one {z : K} (hz : z ≠ 1) : z / (z - 1) ≠ 1 := by
  intro h
  rw [div_eq_iff (sub_ne_zero.mpr hz), one_mul] at h
  have h0 : (1 : K) = 0 := by linear_combination h
  exact one_ne_zero h0

end Units

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **`ℚ(x*, y*) = ℚ(x, y)`.** -/
theorem adjoin_star {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) :
    Algebra.adjoin ℚ {y / (y - 1), x / (x - 1)} = ⊤ := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ K,
      A = Algebra.adjoin ℚ {y / (y - 1), x / (x - 1)} := ⟨_, rfl⟩
  rw [← hA]
  have hxs : y / (y - 1) ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hys : x / (x - 1) ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key : ∀ z : K, z ≠ 1 → z / (z - 1) ∈ A → z ∈ A := by
    intro z hz hmem
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have h1 : z / (z - 1) - 1 ∈ A := sub_mem hmem (one_mem A)
    have h2 : (z / (z - 1) - 1)⁻¹ ∈ A :=
      A.inv_mem_of_algebraic (x := ⟨z / (z - 1) - 1, h1⟩) (IsAlgebraic.of_finite ℚ _)
    have h3 : z / (z - 1) * (z / (z - 1) - 1)⁻¹ ∈ A := mul_mem hmem h2
    have hw : (z - 1) * (z - 1)⁻¹ = 1 := mul_inv_cancel₀ hz1
    have e1 : z / (z - 1) - 1 = (z - 1)⁻¹ := by
      rw [div_eq_mul_inv]
      linear_combination hw
    have e : z / (z - 1) * (z / (z - 1) - 1)⁻¹ = z := by
      rw [e1, inv_inv, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hz1, mul_one]
    rw [e] at h3
    exact h3
  rw [eq_top_iff, ← hgen]
  refine Algebra.adjoin_le ?_
  intro z hz
  rcases Set.mem_insert_iff.mp hz with h | h
  · rw [h]
    exact key x hx1 hys
  · rw [Set.mem_singleton_iff.mp h]
    exact key y hy1 hxs

/-- **Theorem 2.2 (i), row `E1b.neg->n.pole`: `[K : ℚ] ≤ 2`.** The canonical datum has
`h = M/N` with `v₇(h) < 0`; the transformed `τ* = n*/(M²d₀)` is `7`-integral and a transformed
shift has a pole. -/
theorem finrank_le_two_neg_pole {s t N0 N M d0 d : ℕ} {n ns : ℤ} (hs : 1 ≤ s)
    (hN0 : Nat.Coprime 7 N0) (hM7 : Nat.Coprime 7 M) (hN : N = 7 ^ s * N0) (hNpos : 0 < N)
    (hMpos : 0 < M) (hd0 : 0 < d0) (hd07 : Nat.Coprime 7 d0) (hd : d = 7 ^ t * d0)
    (hns : ns * 7 ^ t = (N : ℤ) ^ 2 * d + (M : ℤ) ^ 2 * d - n * (N : ℤ) ^ 2)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq : ℚ) (hhq : hq = M / N) (hτq : τq = n / d)
    (hsz τsz : ℤ_[7]) (hhs : (hsz : ℚ_[7]) = ((hq⁻¹ : ℚ) : ℚ_[7]))
    (hτs : (τsz : ℚ_[7]) = ((tauS hq τq : ℚ) : ℚ_[7]))
    (hMN : (M : ℤ_[7]) * hsz = N)
    {x y X : K} (htors : ∀ z : K, z ^ 7 = 1 → z = 1)
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hk : 1 < max ‖((BS hq Bq : ℚ) : ℚ_[7])‖ ‖((CS hq τq Bq Cq : ℚ) : ℚ_[7])‖) :
    Module.finrank ℚ K ≤ 2 := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  -- the transformed denominator `M² d₀`
  have hds : 0 < M ^ 2 * d0 := Nat.mul_pos (pow_pos hMpos 2) hd0
  have hds7 : Nat.Coprime 7 (M ^ 2 * d0) := by
    rw [pow_two]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hM7 hM7) hd07
  have hdz : (d : ℤ) = 7 ^ t * (d0 : ℤ) := by exact_mod_cast hd
  have hNz : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hMz : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  -- the rational data
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.mul_pos (pow_pos (by norm_num) t) hd0
  have hdq0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hq0 : hq ≠ 0 := by
    rw [hhq]
    exact div_ne_zero hMq hNq
  have e1 : hq * N = M := (eq_div_iff hNq).mp hhq
  have eh : hq⁻¹ * M = N := by
    rw [← e1, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  have et : τq * d = n := (eq_div_iff hdq0).mp hτq
  have hnsq : (ns : ℚ) * 7 ^ t = (N : ℚ) ^ 2 * d + (M : ℚ) ^ 2 * d - n * (N : ℚ) ^ 2 := by
    exact_mod_cast hns
  have hdq : (d : ℚ) = 7 ^ t * (d0 : ℚ) := by exact_mod_cast hd
  have hP : (7 : ℚ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
  -- the data in `K`
  have hhK : (hq : K) ≠ 0 := Rat.cast_ne_zero.mpr hq0
  have hX' : 1 + X = (1 - x)⁻¹ := by
    have hw : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
    rw [hX, div_eq_mul_inv]
    linear_combination (-1 : K) * hw
  have hY' : 1 + y / (1 - y) = (1 - y)⁻¹ := by
    have hw : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ h1y
    rw [div_eq_mul_inv]
    linear_combination (-1 : K) * hw
  have hEN : Even (2 * N) := ⟨N, by ring⟩
  have hEM : Even (2 * M) := ⟨M, by ring⟩
  refine UProd.finrank_le_two_pole_all (s := s) (M0 := N0) (N := M) (M := N)
    (d := M ^ 2 * d0) (n := ns) (x := y / (y - 1)) (y := x / (x - 1)) (X := -y) hs hN0 hM7 hN
    hds hds7 ?_ ?_ (hq⁻¹) (tauS hq τq) (BS hq Bq) (CS hq τq Bq Cq) (kappa hq τq Bq Cq - rq) ?_
    hsz τsz hhs hτs hMN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hk
  · -- `τ* ≠ 1`
    intro h
    push_cast at h
    have key : (N : ℤ) ^ 2 * ((d : ℤ) - n) = 0 := by
      linear_combination (-1 : ℤ) * hns + (7 : ℤ) ^ t * h - (M : ℤ) ^ 2 * hdz
    rcases mul_eq_zero.mp key with h1 | h1
    · exact pow_ne_zero 2 hNz h1
    · exact hτ1 (sub_eq_zero.mp h1).symm
  · -- `τ* ≠ h*²`
    intro h
    push_cast at h
    have h1 : ns = (N : ℤ) ^ 2 * (d0 : ℤ) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hMz)
      linear_combination h
    apply hτh
    linear_combination hns - (7 : ℤ) ^ t * h1 + (N : ℤ) ^ 2 * hdz
  · -- `τ* = n*/(M² d₀)`
    refine (eq_div_iff ?_).mpr ?_
    · exact Nat.cast_ne_zero.mpr hds.ne'
    · push_cast
      apply mul_left_cancel₀ hP
      unfold tauS
      linear_combination (-1 : ℚ) * hnsq + (-(M : ℚ) ^ 2 - (hq⁻¹ * M) ^ 2 * (1 - τq)) * hdq +
        (((d : ℚ) - n) * (hq⁻¹ * M + N)) * eh - (hq⁻¹ * M) ^ 2 * et
  · exact adjoin_star hx1 hy1 hgen
  · exact div_ne_zero hy0 (sub_ne_zero.mpr hy1)
  · exact div_ne_zero hx0 (sub_ne_zero.mpr hx1)
  · exact star_ne_one hy1
  · exact star_ne_one hx1
  · exact (star_X hy1).symm
  · -- the first equation
    rw [star_one_sub hy1, star_eq x, star_eq y, hEN.neg_pow, hEM.neg_pow]
    exact e1_aux h1x E1
  · -- the second equation
    rw [star_one_sub hx1, star_eq y, star_eq x]
    exact star_E2 hx0 h1x hy0 h1y htors E1 E2 hd hns
  · -- `D* ≠ 0`
    rw [Rat.cast_inv, cast_tauS, star_X hx1]
    exact hessDet_recip_ne h1x h1y hhK hX' hY' hdet
  · -- `λ₁* = κ - r`
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1,
      lam_recip_one h1x h1y hhK hX' hY' hdet, hlam1, Rat.cast_sub, cast_kappa]
  · rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip h1x h1y hhK hX' hY' hdet (Or.inl rfl) hlam2
  · rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip h1x h1y hhK hX' hY' hdet (Or.inr (Or.inl rfl)) hlam3
  · rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip h1x h1y hhK hX' hY' hdet (Or.inr (Or.inr rfl)) hlam4

end NahmDR.RowNeg
