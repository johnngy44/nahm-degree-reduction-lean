import NahmDR.TPoleCount

/-!
# The balanced case `A = E`: certificates and exponent bounds (Section 11.28)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.28 and the
balanced Gauss inequalities of Section 11.24 (minimum margin `1/8`).

In the balanced case `s + 2 v(K) = A`, with `A ≤ 0`, `A ≤ 2 v(J)` and `s = v₇(h) ≥ 2`, every
monomial `co · vⁱ Uᵘ hˡ τᵈ Jʲ Kᵏ Rᵠ` of `24·Fpole` has Gauss valuation at least

  `iρ - dT + A + (2l - k - 2q) + q (v(R) + s - A)`        (`exponent_ge_bal`),

the integer `2l - k - 2q ≥ 0` being the excess of the monomial over the balanced level `A`. The
269 error monomials satisfy `24 (2l - k - 2q + 3 - d) + 7 (i - 5) > 0` (`Ecert_okB`, checked by
`native_decide`; the minimum is `3`, the margin `1/8` of the paper), hence lie strictly above the
quintic level `A + 5ρ - 3T` (`exponent_gt_bal`).

The file also records the leading monomials of the constant and linear coefficients:
the only error monomials of `v`-degree `0` on the balanced level are `12 J² U²` and `-U²`
(`Ecert_lead0`), and those of bidegree `(v, τ) = (1, 1)` are `-12 h K² τ v U³`, `36 J² τ v U²`,
`-3 τ v U²` (`Ecert_lead1`). They give `a₀ ≡ 12J² - 1` and `a₁ ≡ 3τ(12J² - 1 - 4hK²)`, the
coefficients `a_{0,0}` and `a_{1,1}` of Proposition 11.20.
-/

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Depth11

namespace NahmDR.Shift11

deriving instance DecidableEq for PMono

/-! ## Certificates -/

/-- The balanced exponent condition: `24 (k + 2q + d) + 35 < 24 (2l + 3) + 7 i`. -/
def PMono.okB (m : PMono) : Bool :=
  decide (24 * (m.k + 2 * m.q + m.d) + 35 < 24 * (2 * m.l + 3) + 7 * m.i)

/-- An `R`-monomial has `τ`-degree strictly below its `v`-degree. -/
def PMono.okR (m : PMono) : Bool :=
  decide (m.q = 0) || (decide (1 ≤ m.i) && decide (m.d < m.i))

/-- Constant monomials on the balanced level. -/
def PMono.lead0 (m : PMono) : Bool :=
  decide (m.i = 0) && decide (2 * m.l = m.k) && decide (m.q = 0)

/-- Monomials of bidegree `(v, τ) = (1, 1)` on the balanced level. -/
def PMono.lead1 (m : PMono) : Bool :=
  decide (m.i = 1) && decide (m.d = 1) && decide (2 * m.l = m.k) && decide (m.q = 0)

/-- `12 J² U²`. -/
abbrev lm01 : PMono := ⟨12, 0, 2, 0, 0, 2, 0, 0⟩
/-- `-U²`. -/
abbrev lm02 : PMono := ⟨-1, 0, 2, 0, 0, 0, 0, 0⟩
/-- `-12 h K² τ v U³`. -/
abbrev lm11 : PMono := ⟨-12, 1, 3, 1, 1, 0, 2, 0⟩
/-- `36 J² τ v U²`. -/
abbrev lm12 : PMono := ⟨36, 1, 2, 0, 1, 2, 0, 0⟩
/-- `-3 τ v U²`. -/
abbrev lm13 : PMono := ⟨-3, 1, 2, 0, 1, 0, 0, 0⟩

theorem Ecert_okB : Ecert.all PMono.okB = true := by native_decide

theorem Ecert_okR : Ecert.all PMono.okR = true := by native_decide

theorem Ecert_lead0 : Ecert.filter PMono.lead0 = [lm01, lm02] := by native_decide

theorem Ecert_lead1 : Ecert.filter PMono.lead1 = [lm11, lm12, lm13] := by native_decide

/-! ## Unpacking the Boolean conditions -/

theorem PMono.ok_cases (m : PMono) (hm : m.ok = true) :
    m.d ≤ 3 ∧ m.d ≤ m.i ∧
      ((m.q = 0 ∧ m.k ≤ 2 * m.l ∧ m.k + m.d ≤ 2 * m.l + 2 ∧ m.j + m.k ≤ 2) ∨
        (m.q = 1 ∧ m.j = 0 ∧ m.k = 0 ∧ 1 ≤ m.l ∧ m.d ≤ 2)) := by
  by_cases hq0 : m.q = 0
  · rw [PMono.ok, hq0, if_pos rfl, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at hm
    exact ⟨of_decide_eq_true hm.1, of_decide_eq_true hm.2.1.1.1,
      Or.inl ⟨hq0, of_decide_eq_true hm.2.1.1.2, of_decide_eq_true hm.2.1.2,
        of_decide_eq_true hm.2.2⟩⟩
  · rw [PMono.ok, if_neg hq0, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
    obtain ⟨hd3b, ⟨⟨⟨⟨hq1b, hjb⟩, hkb⟩, hlb⟩, hdib⟩, hd2b⟩ := hm
    exact ⟨of_decide_eq_true hd3b, of_decide_eq_true hdib,
      Or.inr ⟨of_decide_eq_true hq1b, of_decide_eq_true hjb, of_decide_eq_true hkb,
        of_decide_eq_true hlb, of_decide_eq_true hd2b⟩⟩

theorem PMono.okB_lt (m : PMono) (hm : m.okB = true) :
    24 * (m.k + 2 * m.q + m.d) + 35 < 24 * (2 * m.l + 3) + 7 * m.i := by
  rw [PMono.okB] at hm
  exact of_decide_eq_true hm

theorem PMono.okR_cases (m : PMono) (hm : m.okR = true) : m.q = 0 ∨ (1 ≤ m.i ∧ m.d < m.i) := by
  rw [PMono.okR, Bool.or_eq_true, Bool.and_eq_true] at hm
  rcases hm with h | ⟨h1, h2⟩
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

theorem PMono.lead0_of (m : PMono) (h1 : m.i = 0) (h2 : 2 * m.l = m.k) (h3 : m.q = 0) :
    m.lead0 = true := by
  rw [PMono.lead0, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩

theorem PMono.lead1_of (m : PMono) (h1 : m.i = 1) (hd : m.d = 1) (h2 : 2 * m.l = m.k)
    (h3 : m.q = 0) : m.lead1 = true := by
  rw [PMono.lead1, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨⟨decide_eq_true h1, decide_eq_true hd⟩, decide_eq_true h2⟩, decide_eq_true h3⟩

/-- The excess `2l - k - 2q` is a natural number. -/
theorem PMono.excess_nonneg (m : PMono) (hm : m.ok = true) : m.k + 2 * m.q ≤ 2 * m.l := by
  obtain ⟨-, -, h | h⟩ := m.ok_cases hm
  · obtain ⟨hq, hk, -, -⟩ := h
    omega
  · obtain ⟨hq, -, hk, hl, -⟩ := h
    omega

theorem PMono.q_le_one (m : PMono) (hm : m.ok = true) : m.q ≤ 1 := by
  obtain ⟨-, -, h | h⟩ := m.ok_cases hm
  · obtain ⟨hq, -, -, -⟩ := h
    omega
  · obtain ⟨hq, -, -, -, -⟩ := h
    omega

/-! ## Exponent bounds in the balanced case -/

/-- **The balanced weight bound.** With `s ≥ 2`, `A ≤ 0`, `A ≤ 2b` and `s + 2c = A`, the Gauss
valuation of a monomial is at least `iρ - dT + A + (2l - k - 2q) + q (c_R + s - A)`. -/
theorem exponent_ge_bal (m : PMono) (hm : m.ok = true) {s T b c cR A : ℝ} (hs : 2 ≤ s)
    (hA0 : A ≤ 0) (hAb : A ≤ 2 * b) (hc : s + 2 * c = A) :
    (m.i : ℝ) * (7 / 24) - m.d * T + A + (2 * m.l - m.k - 2 * m.q) + m.q * (cR + s - A) ≤
      (m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR := by
  have hj0 : (0 : ℝ) ≤ m.j := Nat.cast_nonneg _
  obtain ⟨-, -, h | h⟩ := m.ok_cases hm
  · obtain ⟨hq, hk2l, -, hjk⟩ := h
    have hqr : (m.q : ℝ) = 0 := by rw [hq]; norm_num
    have hk2l' : (m.k : ℝ) ≤ 2 * m.l := by exact_mod_cast hk2l
    have hjk' : (m.j : ℝ) + m.k ≤ 2 := by exact_mod_cast hjk
    have g1 : (0 : ℝ) ≤ (2 * m.l - m.k) * (s - 2) := mul_nonneg (by linarith) (by linarith)
    have g2 : (0 : ℝ) ≤ m.j * (2 * b - A) := mul_nonneg hj0 (by linarith)
    have g3 : (0 : ℝ) ≤ (2 - m.j - m.k) * (-A) := mul_nonneg (by linarith) (by linarith)
    have hkc : (m.k : ℝ) * c = m.k * (A - s) / 2 := by
      rw [show c = (A - s) / 2 by linarith]
      ring
    rw [hqr]
    linarith [g1, g2, g3, hkc]
  · obtain ⟨hq, hj, hk, hl, -⟩ := h
    have hqr : (m.q : ℝ) = 1 := by rw [hq]; norm_num
    have hjr : (m.j : ℝ) = 0 := by rw [hj]; norm_num
    have hkr : (m.k : ℝ) = 0 := by rw [hk]; norm_num
    have hl' : (1 : ℝ) ≤ m.l := by exact_mod_cast hl
    have g : (0 : ℝ) ≤ (m.l - 1) * (s - 2) := mul_nonneg (by linarith) (by linarith)
    rw [hqr, hjr, hkr]
    linarith [g]

/-- The same bound without the `R`-correction, when `v(R) + s ≥ A`. -/
theorem exponent_ge_bal0 (m : PMono) (hm : m.ok = true) {s T b c cR A : ℝ} (hs : 2 ≤ s)
    (hA0 : A ≤ 0) (hAb : A ≤ 2 * b) (hc : s + 2 * c = A) (hRA : A ≤ cR + s) :
    (m.i : ℝ) * (7 / 24) - m.d * T + A + (2 * m.l - m.k - 2 * m.q) ≤
      (m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR := by
  have h1 := exponent_ge_bal m hm (T := T) (cR := cR) hs hA0 hAb hc
  have hqnn : (0 : ℝ) ≤ (m.q : ℝ) * (cR + s - A) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

/-- **The error monomials lie above the quintic level.** With `T ≥ 1`, an error monomial has Gauss
valuation strictly above `A + 5ρ - 3T + q (c_R + s - A)`. -/
theorem exponent_gt_bal (m : PMono) (hm : m.ok = true) (hB : m.okB = true) {s T b c cR A : ℝ}
    (hs : 2 ≤ s) (hT : 1 ≤ T) (hA0 : A ≤ 0) (hAb : A ≤ 2 * b) (hc : s + 2 * c = A) :
    A + 5 * (7 / 24) - 3 * T + m.q * (cR + s - A) <
      (m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR := by
  refine lt_of_lt_of_le ?_ (exponent_ge_bal m hm hs hA0 hAb hc)
  have hB' : 24 * ((m.k : ℝ) + 2 * m.q + m.d) + 35 < 24 * (2 * (m.l : ℝ) + 3) + 7 * m.i := by
    exact_mod_cast m.okB_lt hB
  have hd3 : (m.d : ℝ) ≤ 3 := by exact_mod_cast (m.ok_cases hm).1
  have g : (0 : ℝ) ≤ (3 - m.d) * (T - 1) := mul_nonneg (by linarith) (by linarith)
  linarith [g]

/-- A constant monomial off the balanced level lies strictly above `A`. -/
theorem exponent_gt_lead0 (m : PMono) (hm : m.ok = true) (hR : m.okR = true) (hi : m.i = 0)
    (hl : m.lead0 = false) {s T b c cR A : ℝ} (hs : 2 ≤ s) (hA0 : A ≤ 0) (hAb : A ≤ 2 * b)
    (hc : s + 2 * c = A) :
    A < (m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR := by
  obtain ⟨-, hdi, hcase⟩ := m.ok_cases hm
  have hd0 : m.d = 0 := by omega
  have hq0 : m.q = 0 := by
    rcases m.okR_cases hR with h | ⟨h, -⟩
    · exact h
    · omega
  have hk2l : m.k ≤ 2 * m.l := by
    rcases hcase with ⟨-, h, -, -⟩ | ⟨h, -, -, -, -⟩
    · exact h
    · omega
  have hne : 2 * m.l ≠ m.k := fun h2 => Bool.eq_false_iff.mp hl (m.lead0_of hi h2 hq0)
  have he : m.k + 1 ≤ 2 * m.l := by omega
  have h1 := exponent_ge_bal m hm (T := T) (cR := cR) hs hA0 hAb hc
  have hir : (m.i : ℝ) = 0 := by rw [hi]; norm_num
  have hdr : (m.d : ℝ) = 0 := by rw [hd0]; norm_num
  have hqr : (m.q : ℝ) = 0 := by rw [hq0]; norm_num
  have her : (m.k : ℝ) + 1 ≤ 2 * m.l := by exact_mod_cast he
  rw [hdr, hqr] at h1 ⊢
  linarith

/-- A monomial of `v`-degree `1` off the leading list lies strictly above `A + ρ - T`. -/
theorem exponent_gt_lead1 (m : PMono) (hm : m.ok = true) (hR : m.okR = true) (hi : m.i = 1)
    (hl : m.lead1 = false) {s T b c cR A : ℝ} (hs : 2 ≤ s) (hT : 1 ≤ T) (hA0 : A ≤ 0)
    (hAb : A ≤ 2 * b) (hc : s + 2 * c = A) (hRA : A ≤ cR + s) :
    A + 7 / 24 - T <
      (m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR := by
  obtain ⟨-, hdi, hcase⟩ := m.ok_cases hm
  have h1 := exponent_ge_bal0 m hm (T := T) (cR := cR) hs hA0 hAb hc hRA
  have hir : (m.i : ℝ) = 1 := by rw [hi]; norm_num
  have he : (m.k : ℝ) + 2 * m.q ≤ 2 * m.l := by exact_mod_cast m.excess_nonneg hm
  rcases Nat.eq_zero_or_pos m.d with hd0 | hdpos
  · have hdr : (m.d : ℝ) = 0 := by rw [hd0]; norm_num
    rw [hdr] at h1 ⊢
    linarith
  · have hd1 : m.d = 1 := by omega
    have hq0 : m.q = 0 := by
      rcases m.okR_cases hR with h | ⟨-, h⟩
      · exact h
      · omega
    have hk2l : m.k ≤ 2 * m.l := by
      rcases hcase with ⟨-, h, -, -⟩ | ⟨h, -, -, -, -⟩
      · exact h
      · omega
    have hne : 2 * m.l ≠ m.k := fun h2 => Bool.eq_false_iff.mp hl (m.lead1_of hi hd1 h2 hq0)
    have he1 : m.k + 1 ≤ 2 * m.l := by omega
    have her : (m.k : ℝ) + 1 ≤ 2 * m.l := by exact_mod_cast he1
    have hdr : (m.d : ℝ) = 1 := by rw [hd1]; norm_num
    have hqr : (m.q : ℝ) = 0 := by rw [hq0]; norm_num
    rw [hdr, hqr] at h1 ⊢
    linarith

/-! ## Splitting a monomial sum along a Boolean predicate -/

/-- If the terms outside a predicate are below `M`, the sum differs from the sum over the predicate
by less than `M`. -/
theorem norm_sum_sub_filter_lt (L : List PMono) (p : PMono → Bool) (f : PMono → C7) {M : ℝ}
    (hM : 0 < M) (h : ∀ m ∈ L, p m = false → ‖f m‖ < M) :
    ‖(L.map f).sum - ((L.filter p).map f).sum‖ < M := by
  induction L with
  | nil => simpa using hM
  | cons m L ih =>
    have ih' := ih fun m' hm' => h m' (by simp [hm'])
    cases hp : p m with
    | true =>
      rw [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        add_sub_add_left_eq_sub]
      exact ih'
    | false =>
      rw [List.filter_cons_of_neg (Bool.eq_false_iff.mp hp), List.map_cons, List.sum_cons,
        add_sub_assoc]
      exact ultra_add_lt (h m (by simp) hp) ih'

/-! ## The scalars of the leading monomials -/

theorem tp_kappa_pm4 (hp : ℤ_[7]) (τ J K R : C7) :
    kappa hp τ J K R tpm4 = 12 * ιC hp * τ ^ 3 * K ^ 2 := by
  show ((12 : ℤ) : C7) * ιC hp ^ 1 * τ ^ 3 * J ^ 0 * K ^ 2 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_lm01 (hp : ℤ_[7]) (τ J K R : C7) : kappa hp τ J K R lm01 = 12 * J ^ 2 := by
  show ((12 : ℤ) : C7) * ιC hp ^ 0 * τ ^ 0 * J ^ 2 * K ^ 0 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_lm02 (hp : ℤ_[7]) (τ J K R : C7) : kappa hp τ J K R lm02 = -1 := by
  show ((-1 : ℤ) : C7) * ιC hp ^ 0 * τ ^ 0 * J ^ 0 * K ^ 0 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_lm11 (hp : ℤ_[7]) (τ J K R : C7) :
    kappa hp τ J K R lm11 = -(12 * ιC hp * τ * K ^ 2) := by
  show ((-12 : ℤ) : C7) * ιC hp ^ 1 * τ ^ 1 * J ^ 0 * K ^ 2 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_lm12 (hp : ℤ_[7]) (τ J K R : C7) : kappa hp τ J K R lm12 = 36 * τ * J ^ 2 := by
  show ((36 : ℤ) : C7) * ιC hp ^ 0 * τ ^ 1 * J ^ 2 * K ^ 0 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_lm13 (hp : ℤ_[7]) (τ J K R : C7) : kappa hp τ J K R lm13 = -(3 * τ) := by
  show ((-3 : ℤ) : C7) * ιC hp ^ 0 * τ ^ 1 * J ^ 0 * K ^ 0 * R ^ 0 = _
  push_cast
  ring

end NahmDR.Shift11
