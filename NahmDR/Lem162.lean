import NahmDR.Per24
import NahmDR.Unit22

/-!
# Lemma 16.2: one additional power of seven

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16.4,
Lemma 16.2 (local arithmetic improvement): "Let `e = a + b` and `f = d - a`. At a place above
seven in this family, normalize `v(7) = 1`. If `e, f` are not both zero, then
`v(G) ≥ 1 + min{v(e), v(e + f)}`. If `e = f = 0`, then `G = 0` in characteristic zero."

Here a place is a point `(x, y)` of `ℂ₇²` with `x, 1 - x, y, 1 - y` units, satisfying the Nahm
equations `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` (`7 ∤ m`, `a = α/m`, `b = β/m`,
`d = δ/m`), with the determinant `D = (a + X)(d + Y) - b²` a unit (`X = x/(1 - x)`,
`Y = y/(1 - y)`), and with `x`, `y` roots of integer polynomials that are nonzero modulo `7`
(`IntRoot`; true for the images of the elements of a number field, `exists_int_poly`).
Put `S = (1 - x)(1 - y)` and `G = XY + X + Y`; then `G S = 1 - S` (`G_mul_S`).

* `lemma162`: if `‖G‖ < 1` and `7^j` divides `α + β = m e` and `β + δ = m (e + f)`, then
  `‖G‖ ≤ 7^{-(j+1)}`.
* `lemma162_zero`: if `‖G‖ < 1` and `α + β = β + δ = 0`, then `G = 0`.

**Proof.** The paper proves that the local field is unramified (Hensel's lemma at the unit
Jacobian) and uses `1 + 7O`. The formal proof avoids the maximal unramified subfield:

1. *Frobenius periods* (`frob_common`): the residue of `x` is a root of the reduction of an
   integer polynomial, which is nonzero; with it every seventh-power iterate is a root, so
   `x^{7^f} ≡ x` modulo the open disc for some `f ≥ 1` (`exists_period'`, the nonmonic form of
   `Per24.exists_period`). The same `f` serves `y`.
2. *An approximate solution* (`frob_eqn`): `1 - x^q ≡ (1 - x)^q` modulo `7` for `q = 7^f`
   (`one_sub_frobq`), so `(x^q, y^q)` solves the Nahm equations modulo `7`.
3. *Closeness* (`approx_close`, the quantitative form of `Unit22.unit_unique`): an approximate
   solution in the residue disc of an exact solution with a unit determinant is as close to it
   as its error, since the linear part of the equations has determinant `m² D`. Hence
   `x^q ≡ x` and `y^q ≡ y` modulo `7`: `x^N, y^N ∈ 1 + 7O` for `N = q - 1`, prime to `7`.
4. *Powers*: `S^{mN} = (x^N)^{α+β} (y^N)^{β+δ}` is within `7^{-(j+1)}` of `1` (`pow7_iter'`,
   `zpow_close`), and raising a unit congruent to `1` to an exponent prime to `7` keeps its
   distance to `1` (`pow_cop_close`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.ProdExtra
  NahmDR.Unit22 NahmDR.Res22

namespace NahmDR.Lem162

/-! ## The unit disc -/

theorem d_mul {u v : C7} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u * v‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ hu (norm_nonneg _) hv

theorem d_pow {u : C7} (hu : ‖u‖ ≤ 1) (i : ℕ) : ‖u ^ i‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hu

theorem d_three : ‖(3 : C7)‖ ≤ 1 := by exact_mod_cast norm_nat_le 3

theorem d_five : ‖(5 : C7)‖ ≤ 1 := by exact_mod_cast norm_nat_le 5

theorem zpow_npow_comm (z : C7) (k : ℤ) (n : ℕ) : (z ^ k) ^ n = (z ^ n) ^ k := by
  calc (z ^ k) ^ n = (z ^ k) ^ (n : ℤ) := (zpow_natCast _ n).symm
    _ = z ^ (k * n) := (zpow_mul z k n).symm
    _ = z ^ ((n : ℤ) * k) := by rw [mul_comm k (n : ℤ)]
    _ = (z ^ (n : ℤ)) ^ k := zpow_mul z n k
    _ = (z ^ n) ^ k := by rw [zpow_natCast]

/-- `A ≡ B` gives `Aⁿ ≡ Bⁿ`, in the unit disc. -/
theorem pow_sub_disc {A B : C7} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {ε : ℝ} (h : ‖A - B‖ ≤ ε)
    (n : ℕ) : ‖A ^ n - B ^ n‖ ≤ ε := by
  obtain ⟨AO, rfl⟩ : ∃ AO : O7, (AO : C7) = A := ⟨oc A hA, rfl⟩
  obtain ⟨BO, rfl⟩ : ∃ BO : O7, (BO : C7) = B := ⟨oc B hB, rfl⟩
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow AO BO n
  have e : (AO : C7) ^ n - (BO : C7) ^ n = ((AO : C7) - (BO : C7)) * (c : C7) := by
    have h' := congrArg (fun z : O7 => (z : C7)) hc
    push_cast at h'
    exact h'
  rw [e, norm_mul]
  calc ‖(AO : C7) - (BO : C7)‖ * ‖(c : C7)‖ ≤ ε * 1 :=
        mul_le_mul h (mem_O7.mp c.2) (norm_nonneg _) ((norm_nonneg _).trans h)
    _ = ε := mul_one ε

/-! ## The Frobenius congruences -/

/-- `(u + v)⁷ ≡ u⁷ + v⁷` modulo `7`. -/
theorem frob_add7 {u v : C7} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖(u + v) ^ 7 - (u ^ 7 + v ^ 7)‖ ≤ 7⁻¹ := by
  have e : (u + v) ^ 7 - (u ^ 7 + v ^ 7) = 7 * (u ^ 6 * v + 3 * (u ^ 5 * v ^ 2) +
      5 * (u ^ 4 * v ^ 3) + 5 * (u ^ 3 * v ^ 4) + 3 * (u ^ 2 * v ^ 5) + u * v ^ 6) := by ring
  rw [e]
  refine norm_seven_mul_le _ ?_
  exact nle_add (nle_add (nle_add (nle_add (nle_add (d_mul (d_pow hu 6) hv)
    (d_mul d_three (d_mul (d_pow hu 5) (d_pow hv 2))))
    (d_mul d_five (d_mul (d_pow hu 4) (d_pow hv 3))))
    (d_mul d_five (d_mul (d_pow hu 3) (d_pow hv 4))))
    (d_mul d_three (d_mul (d_pow hu 2) (d_pow hv 5)))) (d_mul hu (d_pow hv 6))

/-- `(u + v)^{7^f} ≡ u^{7^f} + v^{7^f}` modulo `7`. -/
theorem frob_powq {u v : C7} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∀ f : ℕ, ‖(u + v) ^ 7 ^ f - (u ^ 7 ^ f + v ^ 7 ^ f)‖ ≤ 7⁻¹
  | 0 => by
    rw [pow_zero, pow_one, pow_one, pow_one, sub_self, norm_zero]
    norm_num
  | f + 1 => by
    have pu := d_pow hu (7 ^ f)
    have pv := d_pow hv (7 ^ f)
    have puv := d_pow (nle_add hu hv) (7 ^ f)
    have h1 := pow_sub_disc puv (nle_add pu pv) (frob_powq hu hv f) 7
    have h2 := frob_add7 pu pv
    have e : (u + v) ^ 7 ^ (f + 1) - (u ^ 7 ^ (f + 1) + v ^ 7 ^ (f + 1)) =
        (((u + v) ^ 7 ^ f) ^ 7 - (u ^ 7 ^ f + v ^ 7 ^ f) ^ 7) +
        ((u ^ 7 ^ f + v ^ 7 ^ f) ^ 7 - ((u ^ 7 ^ f) ^ 7 + (v ^ 7 ^ f) ^ 7)) := by
      rw [pow_succ (7 : ℕ) f, pow_mul, pow_mul, pow_mul]
      ring
    rw [e]
    exact nle_add h1 h2

/-- `1 - x^{7^f} ≡ (1 - x)^{7^f}` modulo `7`. -/
theorem one_sub_frobq {x : C7} (hx : ‖x‖ ≤ 1) (f : ℕ) :
    ‖(1 - x ^ 7 ^ f) - (1 - x) ^ 7 ^ f‖ ≤ 7⁻¹ := by
  have h := frob_powq (u := 1) (v := -x) (le_of_eq norm_one) (by rw [norm_neg]; exact hx) f
  have h7 : Odd (7 : ℕ) := ⟨3, by norm_num⟩
  have hodd : Odd (7 ^ f) := h7.pow
  rw [one_pow, hodd.neg_pow, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  rw [norm_sub_rev]
  exact h

/-- **The Frobenius image of a solution solves the equation modulo `7`.** -/
theorem frob_eqn {m : ℕ} {α β : ℤ} {z u w : C7} (hz : ‖z‖ ≤ 1)
    (E : (1 - z) ^ m = u ^ α * w ^ β) (f : ℕ) :
    ‖(1 - z ^ 7 ^ f) ^ m - (u ^ 7 ^ f) ^ α * (w ^ 7 ^ f) ^ β‖ ≤ 7⁻¹ := by
  have h1 : ‖1 - z ^ 7 ^ f‖ ≤ 1 := nsub_le (le_of_eq norm_one) (d_pow hz _)
  have h1z : ‖1 - z‖ ≤ 1 := nsub_le (le_of_eq norm_one) hz
  have h3 := pow_sub_disc h1 (d_pow h1z _) (one_sub_frobq hz f) m
  have e : ((1 - z) ^ 7 ^ f) ^ m = (u ^ 7 ^ f) ^ α * (w ^ 7 ^ f) ^ β := by
    rw [← pow_mul, mul_comm (7 ^ f) m, pow_mul, E, mul_pow, zpow_npow_comm, zpow_npow_comm]
  rw [e] at h3
  exact h3

/-! ## Closeness of an approximate solution -/

/-- Cramer's rule with a unit determinant and small right-hand sides. -/
theorem cramer_mu {A Bc Dd s t : C7} {μ : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖Bc‖ ≤ 1)
    (hD : ‖Dd‖ ≤ 1) (hΔ : ‖A * Dd - Bc ^ 2‖ = 1) (h1 : ‖A * s + Bc * t‖ ≤ μ)
    (h2 : ‖Dd * t + Bc * s‖ ≤ μ) : ‖s‖ ≤ μ ∧ ‖t‖ ≤ μ := by
  have es : (A * Dd - Bc ^ 2) * s = Dd * (A * s + Bc * t) - Bc * (Dd * t + Bc * s) := by ring
  have et : (A * Dd - Bc ^ 2) * t = A * (Dd * t + Bc * s) - Bc * (A * s + Bc * t) := by ring
  have ns : ‖s‖ = ‖(A * Dd - Bc ^ 2) * s‖ := by rw [norm_mul, hΔ, one_mul]
  have nt : ‖t‖ = ‖(A * Dd - Bc ^ 2) * t‖ := by rw [norm_mul, hΔ, one_mul]
  have b1 : ∀ c z : C7, ‖c‖ ≤ 1 → ‖z‖ ≤ μ → ‖c * z‖ ≤ μ := by
    intro c z hc hz
    rw [norm_mul]
    calc ‖c‖ * ‖z‖ ≤ 1 * μ := mul_le_mul hc hz (norm_nonneg _) zero_le_one
      _ = μ := one_mul μ
  refine ⟨?_, ?_⟩
  · rw [ns, es]
    exact nsub_le (b1 _ _ hD h1) (b1 _ _ hB h2)
  · rw [nt, et]
    exact nsub_le (b1 _ _ hA h2) (b1 _ _ hB h1)

/-- The linear part of one approximate Nahm equation between two nearby points. -/
theorem lin_mu {m : ℕ} {p q : ℤ} {X s t : C7} {ε η : ℝ} (hX : ‖X‖ ≤ 1) (hs : ‖s‖ ≤ ε)
    (ht : ‖t‖ ≤ ε) (hε : ε < 1)
    (h : ‖(1 + -(X * s)) ^ m - (1 + s) ^ p * (1 + t) ^ q‖ ≤ η) :
    ‖((p : C7) + m * X) * s + (q : C7) * t‖ ≤ max (ε ^ 2) η := by
  have hXs : ‖-(X * s)‖ ≤ ε := by
    rw [norm_neg]
    calc ‖X * s‖ ≤ 1 * ε := nmul_le hX hs
      _ = ε := one_mul ε
  obtain ⟨S, hS, eS⟩ := binom_zpow (lt_of_le_of_lt hXs hε) (m : ℤ)
  rw [zpow_natCast, Int.cast_natCast] at eS
  obtain ⟨R, hR, eR⟩ := two_zpow hs ht hε p q
  obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q = (1 + s) ^ p * (1 + t) ^ q := ⟨_, rfl⟩
  rw [← hQ] at eR h
  obtain ⟨P, hP⟩ : ∃ P : C7, P = (1 + -(X * s)) ^ m := ⟨_, rfl⟩
  rw [← hP] at eS h
  have e : ((p : C7) + m * X) * s + (q : C7) * t = -(X * s) * -(X * s) * S - R - (P - Q) := by
    linear_combination eS - eR
  rw [e]
  have n1 : ‖-(X * s) * -(X * s) * S‖ ≤ max (ε ^ 2) η := by
    calc ‖-(X * s) * -(X * s) * S‖ ≤ ε * ε * 1 := nmul_le (nmul_le hXs hXs) hS
      _ = ε ^ 2 := by ring
      _ ≤ max (ε ^ 2) η := le_max_left _ _
  have n2 : ‖R‖ ≤ max (ε ^ 2) η := hR.trans (le_max_left _ _)
  have n3 : ‖P - Q‖ ≤ max (ε ^ 2) η := h.trans (le_max_right _ _)
  exact nsub_le (nsub_le n1 n2) n3

/-- **An approximate solution near an exact determinant-unit solution is as close to it as
its error** (the quantitative form of `Unit22.unit_unique`). -/
theorem approx_close {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d x y x' y' X Y : C7}
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (hx : ‖x‖ = 1) (h1x : ‖1 - x‖ = 1) (hy : ‖y‖ = 1) (h1y : ‖1 - y‖ = 1)
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ) {η : ℝ}
    (hη : 0 ≤ η) (E1' : ‖(1 - x') ^ m - x' ^ α * y' ^ β‖ ≤ η)
    (E2' : ‖(1 - y') ^ m - x' ^ β * y' ^ δ‖ ≤ η)
    (hD : ‖hessDet a b d X Y‖ = 1) (hxx : ‖x' - x‖ < 1) (hyy : ‖y' - y‖ < 1) :
    ‖x' - x‖ ≤ η ∧ ‖y' - y‖ ≤ η := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have nX : ‖X‖ = 1 := by
    have e := congrArg norm hXx
    rwa [norm_mul, h1x, mul_one, hx] at e
  have nY : ‖Y‖ = 1 := by
    have e := congrArg norm hYy
    rwa [norm_mul, h1y, mul_one, hy] at e
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  -- the deviations
  obtain ⟨s, hs⟩ : ∃ s : C7, s = (x' - x) / x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : C7, t = (y' - y) / y := ⟨_, rfl⟩
  have hsx : s * x = x' - x := by
    rw [hs]
    exact div_mul_cancel₀ _ hx0
  have hty : t * y = y' - y := by
    rw [ht]
    exact div_mul_cancel₀ _ hy0
  have ns : ‖s‖ = ‖x' - x‖ := by rw [hs, norm_div, hx, div_one]
  have nt : ‖t‖ = ‖y' - y‖ := by rw [ht, norm_div, hy, div_one]
  have ex' : x' = x * (1 + s) := by linear_combination (-1 : C7) * hsx
  have ey' : y' = y * (1 + t) := by linear_combination (-1 : C7) * hty
  have e1x : 1 - x' = (1 - x) * (1 + -(X * s)) := by linear_combination hsx + s * hXx
  have e1y : 1 - y' = (1 - y) * (1 + -(Y * t)) := by linear_combination hty + t * hYy
  -- the equations between the deviations, with their errors
  have k1 : ‖(1 + -(X * s)) ^ m - (1 + s) ^ α * (1 + t) ^ β‖ ≤ η := by
    have h2 : x' ^ α * y' ^ β = (1 - x) ^ m * ((1 + s) ^ α * (1 + t) ^ β) := by
      rw [ex', ey', mul_zpow, mul_zpow, E1]
      ring
    have e : (1 - x') ^ m - x' ^ α * y' ^ β =
        (1 - x) ^ m * ((1 + -(X * s)) ^ m - (1 + s) ^ α * (1 + t) ^ β) := by
      rw [h2, e1x, mul_pow, mul_sub]
    rw [e, norm_mul, norm_pow, h1x, one_pow, one_mul] at E1'
    exact E1'
  have k2 : ‖(1 + -(Y * t)) ^ m - (1 + t) ^ δ * (1 + s) ^ β‖ ≤ η := by
    have h2 : x' ^ β * y' ^ δ = (1 - y) ^ m * ((1 + t) ^ δ * (1 + s) ^ β) := by
      rw [ex', ey', mul_zpow, mul_zpow, E2]
      ring
    have e : (1 - y') ^ m - x' ^ β * y' ^ δ =
        (1 - y) ^ m * ((1 + -(Y * t)) ^ m - (1 + t) ^ δ * (1 + s) ^ β) := by
      rw [h2, e1y, mul_pow, mul_sub]
    rw [e, norm_mul, norm_pow, h1y, one_pow, one_mul] at E2'
    exact E2'
  -- the size of the deviations
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = max ‖s‖ ‖t‖ := ⟨_, rfl⟩
  have hsε : ‖s‖ ≤ ε := by
    rw [hεdef]
    exact le_max_left _ _
  have htε : ‖t‖ ≤ ε := by
    rw [hεdef]
    exact le_max_right _ _
  have hε1 : ε < 1 := by
    rw [hεdef]
    refine max_lt ?_ ?_
    · rw [ns]
      exact hxx
    · rw [nt]
      exact hyy
  have l1 := lin_mu (m := m) nX.le hsε htε hε1 k1
  have l2 := lin_mu (m := m) nY.le htε hsε hε1 k2
  -- the determinant
  have hmX : ‖(m : C7) * X‖ ≤ 1 := le_of_eq (by rw [norm_mul, nm, nX, mul_one])
  have hmY : ‖(m : C7) * Y‖ ≤ 1 := le_of_eq (by rw [norm_mul, nm, nY, mul_one])
  have hA : ‖(α : C7) + m * X‖ ≤ 1 := nle_add (norm_int_le α) hmX
  have hDd : ‖(δ : C7) + m * Y‖ ≤ 1 := nle_add (norm_int_le δ) hmY
  have eΔ : ((α : C7) + m * X) * ((δ : C7) + m * Y) - (β : C7) ^ 2 =
      (m : C7) ^ 2 * hessDet a b d X Y := by
    rw [← ha, ← hb, ← hd, hessDet]
    ring
  have hΔ : ‖((α : C7) + m * X) * ((δ : C7) + m * Y) - (β : C7) ^ 2‖ = 1 := by
    rw [eΔ, norm_mul, norm_pow, nm, one_pow, one_mul]
    exact hD
  obtain ⟨cs, ct⟩ := cramer_mu hA (norm_int_le β) hDd hΔ l1 l2
  have hεle : ε ≤ max (ε ^ 2) η := by
    have h := max_le cs ct
    rwa [← hεdef] at h
  have hεη : ε ≤ η := by
    rcases le_max_iff.mp hεle with h | h
    · by_contra hne
      have hpos : 0 < ε := lt_of_le_of_lt hη (not_le.mp hne)
      have hlt : ε ^ 2 < ε := by
        calc ε ^ 2 = ε * ε := sq ε
          _ < ε * 1 := mul_lt_mul_of_pos_left hε1 hpos
          _ = ε := mul_one ε
      exact absurd h (not_le.mpr hlt)
    · exact h
  refine ⟨?_, ?_⟩
  · rw [← ns]
    exact hsε.trans hεη
  · rw [← nt]
    exact htε.trans hεη

/-! ## Powers near `1` -/

/-- An exponent prime to `7` keeps the distance of a unit to `1`. -/
theorem pow_cop_close {w : C7} (hw : ‖w - 1‖ < 1) {k : ℕ} (hk : Nat.Coprime 7 k) :
    ‖w ^ k - 1‖ = ‖w - 1‖ := by
  obtain ⟨S, hS, e⟩ := binom_zpow hw (k : ℤ)
  rw [zpow_natCast, Int.cast_natCast] at e
  have ew : 1 + (w - 1) = w := by ring
  rw [ew] at e
  have e2 : w ^ k - 1 = (w - 1) * ((k : C7) + (w - 1) * S) := by
    rw [e]
    ring
  have nk : ‖(k : C7)‖ = 1 := C7.norm_natCast_eq_one hk
  have ntS : ‖(w - 1) * S‖ < ‖(k : C7)‖ := by
    rw [nk, norm_mul]
    calc ‖w - 1‖ * ‖S‖ ≤ ‖w - 1‖ * 1 := mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = ‖w - 1‖ := mul_one _
      _ < 1 := hw
  rw [e2, norm_mul, nadd_of_lt ntS, nk, mul_one]

/-- The seventh power gains a factor `7⁻¹`. -/
theorem pow7_step {u : C7} {ε : ℝ} (hu : ‖u - 1‖ ≤ ε) (hε : ε ≤ 7⁻¹) :
    ‖u ^ 7 - 1‖ ≤ ε * 7⁻¹ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hu
  have ht1 : ‖u - 1‖ ≤ 1 := hu.trans (hε.trans (by norm_num))
  have e : u ^ 7 - 1 = 7 * ((u - 1) * (1 + 3 * (u - 1) + 5 * (u - 1) ^ 2 + 5 * (u - 1) ^ 3 +
      3 * (u - 1) ^ 4 + (u - 1) ^ 5)) + (u - 1) ^ 7 := by ring
  rw [e]
  have hw : ‖1 + 3 * (u - 1) + 5 * (u - 1) ^ 2 + 5 * (u - 1) ^ 3 + 3 * (u - 1) ^ 4 +
      (u - 1) ^ 5‖ ≤ 1 :=
    nle_add (nle_add (nle_add (nle_add (nle_add (le_of_eq norm_one) (d_mul d_three ht1))
      (d_mul d_five (d_pow ht1 2))) (d_mul d_five (d_pow ht1 3))) (d_mul d_three (d_pow ht1 4)))
      (d_pow ht1 5)
  refine nle_add ?_ ?_
  · rw [norm_mul, norm_mul, C7.norm_seven]
    have h := mul_le_mul hu hw (norm_nonneg _) hε0
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 7⁻¹)).trans
      (le_of_eq (by ring))
  · rw [norm_pow]
    calc ‖u - 1‖ ^ 7 ≤ ε ^ 7 := pow_le_pow_left₀ (norm_nonneg _) hu 7
      _ = ε * ε ^ 6 := by ring
      _ ≤ ε * 7⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hε0
        calc ε ^ 6 ≤ (7⁻¹ : ℝ) ^ 6 := pow_le_pow_left₀ hε0 hε 6
          _ ≤ 7⁻¹ := by norm_num

/-- `u ∈ 1 + 7O` gives `u^{7^j} ∈ 1 + 7^{j+1}O`. -/
theorem pow7_iter' {u : C7} (hu : ‖u - 1‖ ≤ 7⁻¹) : ∀ j : ℕ, ‖u ^ 7 ^ j - 1‖ ≤ 7⁻¹ ^ (j + 1)
  | 0 => by
    rw [pow_zero, pow_one, zero_add, pow_one]
    exact hu
  | j + 1 => by
    have hle : (7⁻¹ : ℝ) ^ (j + 1) ≤ 7⁻¹ :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have h := pow7_step (pow7_iter' hu j) hle
    rw [pow_succ (7 : ℕ) j, pow_mul]
    rw [← pow_succ] at h
    exact h

/-- Integer powers keep a unit within `ε` of `1`. -/
theorem zpow_close {w : C7} {ε : ℝ} (hw : ‖w - 1‖ ≤ ε) (hε : ε < 1) (k : ℤ) :
    ‖w ^ k - 1‖ ≤ ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hw
  obtain ⟨S, hS, e⟩ := binom_zpow (lt_of_le_of_lt hw hε) k
  have ew : 1 + (w - 1) = w := by ring
  rw [ew] at e
  have e2 : w ^ k - 1 = (k : C7) * (w - 1) + (w - 1) ^ 2 * S := by
    rw [e]
    ring
  rw [e2]
  refine nle_add ?_ ?_
  · calc ‖(k : C7) * (w - 1)‖ ≤ 1 * ε := nmul_le (norm_int_le k) hw
      _ = ε := one_mul ε
  · calc ‖(w - 1) ^ 2 * S‖ ≤ ε ^ 2 * 1 :=
          nmul_le (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2) hS
      _ ≤ ε := by nlinarith

theorem mul_close1 {u v : C7} {ε : ℝ} (hu : ‖u - 1‖ ≤ ε) (hv : ‖v - 1‖ ≤ ε) (hε : ε ≤ 1) :
    ‖u * v - 1‖ ≤ ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hu
  have e : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by ring
  rw [e]
  refine nle_add (nle_add ?_ hu) hv
  calc ‖(u - 1) * (v - 1)‖ ≤ ε * ε := nmul_le hu hv
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε hε0
    _ = ε := mul_one ε

/-! ## `G` and `S` -/

/-- `G S = 1 - S` for `G = XY + X + Y`, `S = (1 - x)(1 - y)`. -/
theorem G_mul_S {x y X Y : C7} (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) :
    (X * Y + X + Y) * ((1 - x) * (1 - y)) = -((1 - x) * (1 - y) - 1) := by
  linear_combination ((1 + Y) * (1 - y)) * hXx + hYy

theorem norm_G_S {x y X Y : C7} (h1x : ‖1 - x‖ = 1) (h1y : ‖1 - y‖ = 1)
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) :
    ‖X * Y + X + Y‖ = ‖(1 - x) * (1 - y) - 1‖ := by
  have h := congrArg norm (G_mul_S hXx hYy)
  rw [norm_mul, norm_mul, h1x, h1y, mul_one, mul_one, norm_neg] at h
  exact h

/-! ## Frobenius periods -/

/-- `x` is a root of an integer polynomial that is nonzero modulo `7`. -/
def IntRoot (x : C7) : Prop :=
  ∃ P : Polynomial ℤ, P.map (Int.castRingHom (ZMod 7)) ≠ 0 ∧ Polynomial.aeval x P = 0

/-- **A period** of a root of an integer polynomial that is nonzero modulo `7`, in a domain of
characteristic seven (`Per24.exists_period` without monicity). -/
theorem exists_period' {R : Type*} [CommRing R] [IsDomain R] [CharP R 7] {P : Polynomial ℤ}
    (hP : P.map (Int.castRingHom (ZMod 7)) ≠ 0) {ξ : R}
    (h : P.eval₂ (Int.castRingHom R) ξ = 0) : ∃ f : ℕ, ξ ^ 7 ^ (f + 1) = ξ := by
  classical
  have hq0 : P.map (Int.castRingHom R) ≠ 0 := by
    intro hz
    apply hP
    ext n
    have h1 := congrArg (fun q => Polynomial.coeff q n) hz
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1 ⊢
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (CharP.intCast_eq_zero_iff R 7 _).mp h1
  have hroot : ∀ j ∈ Finset.range ((P.map (Int.castRingHom R)).natDegree + 1),
      (fun j : ℕ => ξ ^ 7 ^ j) j ∈ (P.map (Int.castRingHom R)).roots.toFinset := by
    intro j _
    show ξ ^ 7 ^ j ∈ (P.map (Int.castRingHom R)).roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def,
      Polynomial.eval_map]
    exact Per24.eval_pow7_iter P h j
  have hcard : (P.map (Int.castRingHom R)).roots.toFinset.card <
      (Finset.range ((P.map (Int.castRingHom R)).natDegree + 1)).card := by
    rw [Finset.card_range]
    calc (P.map (Int.castRingHom R)).roots.toFinset.card
        ≤ Multiset.card (P.map (Int.castRingHom R)).roots := Multiset.toFinset_card_le _
      _ ≤ (P.map (Int.castRingHom R)).natDegree := Polynomial.card_roots' _
      _ < (P.map (Int.castRingHom R)).natDegree + 1 := lt_add_one _
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hroot
  have heq' : ξ ^ 7 ^ i = ξ ^ 7 ^ j := heq
  have key : ∀ i j : ℕ, i < j → ξ ^ 7 ^ i = ξ ^ 7 ^ j → ∃ f : ℕ, ξ ^ 7 ^ (f + 1) = ξ := by
    intro i j hlt he
    obtain ⟨f, hf⟩ : ∃ f : ℕ, j = f + 1 + i := ⟨j - i - 1, by omega⟩
    have e : (ξ ^ 7 ^ (f + 1)) ^ 7 ^ i = ξ ^ 7 ^ j := by
      rw [← pow_mul, ← pow_add, ← hf]
    exact ⟨f, Per24.pow7_iter_inj i (e.trans he.symm)⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hlt heq'
  · exact key j i hgt heq'.symm

/-- The residue of a root of an integer polynomial that is nonzero modulo `7` has a period. -/
theorem disc_period {w : C7} (hle : ‖w‖ ≤ 1) (hw : IntRoot w) :
    ∃ f : ℕ, res (oc w hle) ^ 7 ^ (f + 1) = res (oc w hle) := by
  obtain ⟨p, hp, hev⟩ := hw
  rw [Polynomial.aeval_def] at hev
  have hc : O7.subtype.comp (Int.castRingHom O7) = algebraMap ℤ C7 := RingHom.ext_int _ _
  have h2 : O7.subtype (p.eval₂ (Int.castRingHom O7) (oc w hle)) =
      p.eval₂ (O7.subtype.comp (Int.castRingHom O7)) (O7.subtype (oc w hle)) :=
    Polynomial.hom_eval₂ _ _ _ _
  rw [hc] at h2
  have h3 : O7.subtype (p.eval₂ (Int.castRingHom O7) (oc w hle)) = 0 := h2.trans hev
  have h3' : ‖((p.eval₂ (Int.castRingHom O7) (oc w hle) : O7) : C7)‖ < 1 := by
    have e : ((p.eval₂ (Int.castRingHom O7) (oc w hle) : O7) : C7) = 0 := h3
    rw [e, norm_zero]
    exact zero_lt_one
  have hc2 : res.comp (Int.castRingHom O7) = Int.castRingHom k7 := RingHom.ext_int _ _
  have h4 : res (p.eval₂ (Int.castRingHom O7) (oc w hle)) =
      p.eval₂ (res.comp (Int.castRingHom O7)) (res (oc w hle)) :=
    Polynomial.hom_eval₂ _ _ _ _
  rw [hc2, res_small h3'] at h4
  exact exists_period' hp h4.symm

/-- **A common Frobenius period**: `x^{7^f} ≡ x` and `y^{7^f} ≡ y` modulo the open disc. -/
theorem frob_common {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (Px : IntRoot x)
    (Py : IntRoot y) : ∃ f : ℕ, 1 ≤ f ∧ ‖x ^ 7 ^ f - x‖ < 1 ∧ ‖y ^ 7 ^ f - y‖ < 1 := by
  obtain ⟨f1, h1⟩ := disc_period hx Px
  obtain ⟨f2, h2⟩ := disc_period hy Py
  have mult : ∀ {ξ : k7} {n : ℕ}, ξ ^ 7 ^ n = ξ → ∀ k : ℕ, ξ ^ 7 ^ (n * k) = ξ := by
    intro ξ n hn k
    induction k with
    | zero => rw [mul_zero, pow_zero, pow_one]
    | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hn]
  have close : ∀ {w : C7} (hw : ‖w‖ ≤ 1) {N : ℕ}, res (oc w hw) ^ 7 ^ N = res (oc w hw) →
      ‖w ^ 7 ^ N - w‖ < 1 := by
    intro w hw N h
    have h5 : res (oc w hw ^ 7 ^ N) = res (oc w hw) := by
      rw [RingHom.map_pow res]
      exact h
    have h6 := res_eq.mp h5
    simp only [SubmonoidClass.coe_pow, coe_oc] at h6
    exact h6
  refine ⟨(f1 + 1) * (f2 + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_, ?_⟩
  · exact close hx (mult h1 (f2 + 1))
  · rw [Nat.mul_comm (f1 + 1) (f2 + 1)]
    exact close hy (mult h2 (f1 + 1))

/-! ## Lemma 16.2 -/

/-- **Lemma 16.2.** At a determinant-unit place whose residue lies on `G = XY + X + Y = 0`, if
`7^j` divides `α + β = m(a + b)` and `β + δ = m(b + d)`, then `v(G) ≥ j + 1`. -/
theorem lemma162 {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d x y X Y : C7}
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (hx : ‖x‖ = 1) (h1x : ‖1 - x‖ = 1) (hy : ‖y‖ = 1) (h1y : ‖1 - y‖ = 1)
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet a b d X Y‖ = 1) (Px : IntRoot x) (Py : IntRoot y)
    (hG : ‖X * Y + X + Y‖ < 1) {j : ℕ} (he : (7 : ℤ) ^ j ∣ α + β)
    (hf : (7 : ℤ) ^ j ∣ β + δ) : ‖X * Y + X + Y‖ ≤ 7⁻¹ ^ (j + 1) := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  rw [norm_G_S h1x h1y hXx hYy] at hG ⊢
  -- (1) a common Frobenius period
  obtain ⟨f, hf1, cx, cy⟩ := frob_common hx.le hy.le Px Py
  -- (2) `(x^q, y^q)` solves the equations modulo `7`
  have e1 := frob_eqn hx.le E1 f
  have E2' : (1 - y) ^ m = y ^ δ * x ^ β := by rw [E2, mul_comm]
  have e2 := frob_eqn hy.le E2' f
  rw [mul_comm ((y ^ 7 ^ f) ^ δ)] at e2
  -- (3) hence it is congruent to `(x, y)` modulo `7`
  obtain ⟨cx', cy'⟩ := approx_close hm ha hb hd hx h1x hy h1y hXx hYy E1 E2 (by norm_num) e1
    e2 hD cx cy
  -- (4) `x^N, y^N ∈ 1 + 7O` with `N = 7^f - 1` prime to `7`
  obtain ⟨N, hq⟩ : ∃ N : ℕ, 7 ^ f = N + 1 :=
    ⟨7 ^ f - 1, by have := pow_pos (by norm_num : 0 < 7) f; omega⟩
  have hN : Nat.Coprime 7 N := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_seven]
    intro h7
    have h7' : 7 ∣ 7 ^ f := dvd_pow_self 7 (by omega)
    omega
  have uxN : ‖x ^ N - 1‖ ≤ 7⁻¹ := by
    have e : x ^ 7 ^ f - x = x * (x ^ N - 1) := by
      rw [hq, pow_succ]
      ring
    rw [e, norm_mul, hx, one_mul] at cx'
    exact cx'
  have uyN : ‖y ^ N - 1‖ ≤ 7⁻¹ := by
    have e : y ^ 7 ^ f - y = y * (y ^ N - 1) := by
      rw [hq, pow_succ]
      ring
    rw [e, norm_mul, hy, one_mul] at cy'
    exact cy'
  -- (5) `S^{mN} = (x^N)^{α+β} (y^N)^{β+δ}`
  have hS : ((1 - x) * (1 - y)) ^ m = x ^ (α + β) * y ^ (β + δ) := by
    rw [mul_pow, E1, E2, zpow_add₀ hx0, zpow_add₀ hy0]
    ring
  have hSN : ((1 - x) * (1 - y)) ^ (m * N) = (x ^ N) ^ (α + β) * (y ^ N) ^ (β + δ) := by
    rw [pow_mul, hS, mul_pow, zpow_npow_comm, zpow_npow_comm]
  have hlt : (7⁻¹ : ℝ) ^ (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h7j : ((7 : ℤ) ^ j) = ((7 ^ j : ℕ) : ℤ) := by norm_cast
  obtain ⟨k1, hk1⟩ := he
  obtain ⟨k2, hk2⟩ := hf
  have hx7 : ‖(x ^ N) ^ (α + β) - 1‖ ≤ 7⁻¹ ^ (j + 1) := by
    rw [hk1, zpow_mul, h7j, zpow_natCast]
    exact zpow_close (pow7_iter' uxN j) hlt k1
  have hy7 : ‖(y ^ N) ^ (β + δ) - 1‖ ≤ 7⁻¹ ^ (j + 1) := by
    rw [hk2, zpow_mul, h7j, zpow_natCast]
    exact zpow_close (pow7_iter' uyN j) hlt k2
  have hSN1 : ‖((1 - x) * (1 - y)) ^ (m * N) - 1‖ ≤ 7⁻¹ ^ (j + 1) := by
    rw [hSN]
    exact mul_close1 hx7 hy7 hlt.le
  rw [pow_cop_close hG (Nat.Coprime.mul_right hm hN)] at hSN1
  exact hSN1

/-- **Lemma 16.2, the exact case.** If both row sums vanish, `G = 0`. -/
theorem lemma162_zero {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {x y X Y : C7}
    (hx : ‖x‖ = 1) (h1x : ‖1 - x‖ = 1) (hy : ‖y‖ = 1) (h1y : ‖1 - y‖ = 1)
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hG : ‖X * Y + X + Y‖ < 1) (he : α + β = 0) (hf : β + δ = 0) : X * Y + X + Y = 0 := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  rw [norm_G_S h1x h1y hXx hYy] at hG
  have hS : ((1 - x) * (1 - y)) ^ m = 1 := by
    rw [mul_pow, E1, E2]
    calc x ^ α * y ^ β * (x ^ β * y ^ δ) = x ^ (α + β) * y ^ (β + δ) := by
          rw [zpow_add₀ hx0, zpow_add₀ hy0]
          ring
      _ = 1 := by rw [he, hf, zpow_zero, zpow_zero, one_mul]
  have h := pow_cop_close hG hm
  rw [hS, sub_self, norm_zero] at h
  have hS1 : (1 - x) * (1 - y) = 1 := sub_eq_zero.mp (norm_eq_zero.mp h.symm)
  have e := G_mul_S hXx hYy
  rw [hS1, sub_self, neg_zero, mul_one] at e
  exact e

/-! ## The polynomials from the number field -/

/-- **The images of the elements of a number field are roots of integer polynomials that are
nonzero modulo `7`** (clear the denominators of the minimal polynomial and take the primitive
part). -/
theorem exists_int_poly {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (τ : K →+* C7) (w : K) : IntRoot (τ w) := by
  classical
  have hint : IsIntegral ℚ w := Algebra.IsIntegral.isIntegral w
  have hp0 : minpoly ℚ w ≠ 0 := minpoly.ne_zero hint
  have hpw : Polynomial.aeval w (minpoly ℚ w) = 0 := minpoly.aeval ℚ w
  have hτ : Polynomial.eval₂ (algebraMap ℚ C7) (τ w) (minpoly ℚ w) = 0 := by
    have h : τ ((minpoly ℚ w).eval₂ (algebraMap ℚ K) w) =
        (minpoly ℚ w).eval₂ (τ.comp (algebraMap ℚ K)) (τ w) := Polynomial.hom_eval₂ _ _ _ _
    rw [RingHom.ext_rat (τ.comp (algebraMap ℚ K)) (algebraMap ℚ C7)] at h
    rw [← h, ← Polynomial.aeval_def, hpw, map_zero]
  -- clear the denominators
  obtain ⟨P0, hP0⟩ : ∃ P0 : Polynomial ℤ,
      P0 = IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ w) := ⟨_, rfl⟩
  have hP00 : P0 ≠ 0 := by
    rw [hP0, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hp0
  have hP0τ : Polynomial.aeval (τ w) P0 = 0 := by
    have h := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors ℤ)
      (algebraMap ℚ C7) (minpoly ℚ w) hτ
    rw [RingHom.ext_int ((algebraMap ℚ C7).comp (algebraMap ℤ ℚ)) (algebraMap ℤ C7)] at h
    rw [Polynomial.aeval_def, hP0]
    exact h
  -- the primitive part
  refine ⟨P0.primPart, ?_, ?_⟩
  · intro hz
    have hprim := Polynomial.isPrimitive_primPart P0
    have h7 : Polynomial.C (7 : ℤ) ∣ P0.primPart := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have h1 := congrArg (fun q => Polynomial.coeff q i) hz
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h1
      exact_mod_cast h2
    have hu := hprim 7 h7
    rw [Int.isUnit_iff] at hu
    omega
  · have e := Polynomial.eq_C_content_mul_primPart P0
    have hc0 : P0.content ≠ 0 := by
      rw [Ne, Polynomial.content_eq_zero_iff]
      exact hP00
    have hc : (P0.content : C7) ≠ 0 := by exact_mod_cast hc0
    rw [e, map_mul, Polynomial.aeval_C, eq_intCast] at hP0τ
    exact (mul_eq_zero.mp hP0τ).resolve_left hc

end NahmDR.Lem162
