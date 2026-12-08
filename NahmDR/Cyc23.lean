import NahmDR.Ndc23
import NahmDR.Cap23
import NahmDR.Unit22

/-!
# Section 23.9: cyclotomic removal and the norm table

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9,
"Cyclotomic removal and the norm argument".

* `cyc_removal`: over a residue pair `(c₁, c₂)` with `cᵢ ∈ {2, 4}` the sixfold Nahm equations
  have the exact solution `(ξ₁, ξ₂)`, `ξᵢ = ωᵢ/(1 + ωᵢ)`, `ωᵢ² + ωᵢ + 1 = 0`; it is not a point of
  the field (`x² - x + 1 ≠ 0`), so a residue disc with cap `N` (`Pₙ` a unit, `Cap23.soft_cap`)
  holds at most `N - 1` points of the field.
* `unit_not_cyc`: a determinant-unit point is not over a cyclotomic pair (Hensel uniqueness,
  `Unit22.unit_unique`, for the sixfold equations).
* `nu_two`, `nu_one`: the table of `ν(z) = (z², (1 + z)²)`: two distinct residue pairs with
  `ν(P)^{n₁} ν(Q)^{n₂} = 1` have `3 ∣ n₁, n₂`, or `n₁ ≡ n₂ ≢ 0` and `P, Q` coordinatewise
  opposite cyclotomic pairs (`Opp`); one pair has `3 ∣ n`.
* `config_le_four`: the configuration count of Lemma 23.9: places over at most one
  determinant-unit pair, one fold pair and one critical pair, with the norm relations, the
  caps, the removals and the exclusion of the Theorem 23.4 configuration, number at most four.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.R2 NahmDR.Lemma223

namespace NahmDR.Cyc23

/-! ## The cyclotomic point -/

theorem exists_omega1 {c : ℕ} (hc : c = 2 ∨ c = 4) :
    ∃ ω : ℤ_[7], ω ^ 2 + ω + 1 = 0 ∧ ‖ιC ω - (c : C7)‖ < 1 := by
  rcases hc with rfl | rfl
  · obtain ⟨ω, hω, h1, -⟩ := Ndc23.exists_omega (c := 2) (cf := 4) (Or.inl ⟨rfl, rfl⟩)
    exact ⟨ω, hω, h1⟩
  · obtain ⟨ω, hω, h1, -⟩ := Ndc23.exists_omega (c := 4) (cf := 2) (Or.inr ⟨rfl, rfl⟩)
    exact ⟨ω, hω, h1⟩

theorem zpow_six {z : C7} (k : ℤ) : (z ^ k) ^ 6 = z ^ (6 * k) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, Nat.cast_ofNat]

/-- The sixfold Nahm equation. -/
theorem six_pow_eq {m : ℕ} {α β : ℤ} {z x y : C7} (E : (1 - z) ^ m = x ^ α * y ^ β) :
    (1 - z) ^ (6 * m) = x ^ (6 * α) * y ^ (6 * β) := by
  rw [pow_mul', E, mul_pow, zpow_six, zpow_six]

/-- The cyclotomic point solves the sixfold equations of every matrix. -/
theorem cyc_eq {ω ω' : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) (hω' : ω' ^ 2 + ω' + 1 = 0) (m : ℕ)
    (α β : ℤ) : (1 - xiC ω) ^ (6 * m) = xiC ω ^ (6 * α) * xiC ω' ^ (6 * β) := by
  rw [pow_mul, one_sub_xiC_pow_six hω, one_pow, zpow_six_mul (xiC_pow_six hω),
    zpow_six_mul (xiC_pow_six hω'), one_mul]

theorem norm_one_sub_xiC {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) : ‖1 - xiC ω‖ = 1 := by
  rw [one_sub_xiC hω, norm_neg, norm_w hω]

theorem w_mul_xiC {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) : ιC ω * (1 - xiC ω) = xiC ω := by
  rw [one_sub_xiC hω, xiC_eq hω]
  ring

/-- A point whose `X` is congruent to `c` lies in the disc of `ξ`. -/
theorem disc_of_X {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) {c : ℕ} (hωc : ‖ιC ω - (c : C7)‖ < 1)
    {x : C7} (u1x : ‖1 - x‖ = 1) (hX : ‖x / (1 - x) - (c : C7)‖ < 1) : ‖x - xiC ω‖ < 1 := by
  have h1x : (1 : C7) - x ≠ 0 := Ndc23.ne_zero_of_norm_one u1x
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have h1X : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have u1X : ‖1 + x / (1 - x)‖ = 1 := by
    have e := congrArg norm h1X
    rw [norm_mul, u1x, mul_one, norm_one] at e
    exact e
  exact Ndc23.near_xi hω hXx u1X (Ndc23.csub_near hX hωc)

/-- **Cyclotomic removal.** -/
theorem cyc_removal {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {a b d : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {c1 c2 : ℕ} (hc1 : c1 = 2 ∨ c1 = 4) (hc2 : c2 = 2 ∨ c2 = 4) (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 / (1 - p.1) - (c1 : C7)‖ < 1 ∧ ‖p.2 / (1 - p.2) - (c2 : C7)‖ < 1 ∧
      p.1 ^ 2 - p.1 + 1 ≠ 0)
    {N : ℕ} (hN : 1 ≤ N)
    (hP : ∀ X Y : C7, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖X - (c1 : C7)‖ < 1 → ‖Y - (c2 : C7)‖ < 1 →
      ‖Cap23.Pg N a b d X Y‖ = 1) :
    S.card + 1 ≤ N := by
  classical
  obtain ⟨w1, hw1, rw1⟩ := exists_omega1 hc1
  obtain ⟨w2, hw2, rw2⟩ := exists_omega1 hc2
  have hnot : (xiC w1, xiC w2) ∉ S := by
    intro h
    exact (hS _ h).2.2.2.2.2.2.2.2 (Ndc23.xiC_cyc hw1)
  have hm6 : Nat.Coprime 7 (6 * m) := Nat.Coprime.mul_right (by norm_num) hm
  have hβ6 : ‖((6 * β : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_mul, norm_mul, hβ, mul_one]
    have e : ((6 : ℤ) : C7) = 6 := by norm_num
    rw [e]
    exact norm_six_C7
  have ha6 : a * ((6 * m : ℕ) : C7) = ((6 * α : ℤ) : C7) := by
    push_cast
    rw [← ha]
    ring
  have hb6 : b * ((6 * m : ℕ) : C7) = ((6 * β : ℤ) : C7) := by
    push_cast
    rw [← hb]
    ring
  have hd6 : d * ((6 * m : ℕ) : C7) = ((6 * δ : ℤ) : C7) := by
    push_cast
    rw [← hd]
    ring
  have hS' : ∀ p ∈ insert (xiC w1, xiC w2) S, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧
      ‖1 - p.2‖ = 1 ∧ (1 - p.1) ^ (6 * m) = p.1 ^ (6 * α) * p.2 ^ (6 * β) ∧
      (1 - p.2) ^ (6 * m) = p.1 ^ (6 * β) * p.2 ^ (6 * δ) ∧ ‖p.1 - xiC w1‖ < 1 ∧
      ‖p.2 - xiC w2‖ < 1 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · refine ⟨Ndc23.norm_xiC hw1, norm_one_sub_xiC hw1, Ndc23.norm_xiC hw2,
        norm_one_sub_xiC hw2, cyc_eq hw1 hw2 m α β, ?_, ?_, ?_⟩
      · show (1 - xiC w2) ^ (6 * m) = xiC w1 ^ (6 * β) * xiC w2 ^ (6 * δ)
        rw [cyc_eq hw2 hw1 m δ β, mul_comm]
      · show ‖xiC w1 - xiC w1‖ < 1
        rw [sub_self, norm_zero]
        exact zero_lt_one
      · show ‖xiC w2 - xiC w2‖ < 1
        rw [sub_self, norm_zero]
        exact zero_lt_one
    · obtain ⟨n1, n2, n3, n4, E1, E2, r1, r2, -⟩ := hS p hp
      exact ⟨n1, n2, n3, n4, six_pow_eq E1, six_pow_eq E2, disc_of_X hw1 rw1 n2 r1,
        disc_of_X hw2 rw2 n4 r2⟩
  have hPw : ‖Cap23.Pg N a b d (ιC w1) (ιC w2)‖ = 1 :=
    hP _ _ (le_of_eq (norm_w hw1)) (le_of_eq (norm_w hw2)) rw1 rw2
  have hc := Cap23.soft_cap hm6 hβ6 ha6 hb6 hd6 (insert (xiC w1, xiC w2) S) (xiC w1) (xiC w2)
    (Finset.mem_insert_self _ _) hS' (w_mul_xiC hw1) (w_mul_xiC hw2) hN hPw
  rw [Finset.card_insert_of_notMem hnot] at hc
  exact hc

/-! ## Determinant-unit points -/

theorem norm_hess_near {a b d X Y X' Y' : C7} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1)
    (iX : ‖X‖ ≤ 1) (iY : ‖Y‖ ≤ 1) (hX : ‖X' - X‖ < 1) (hY : ‖Y' - Y‖ < 1) :
    ‖hessDet a b d X' Y' - hessDet a b d X Y‖ < 1 := by
  have e : hessDet a b d X' Y' - hessDet a b d X Y =
      (X' - X) * (d + Y') + (a + X) * (Y' - Y) := by
    unfold hessDet
    ring
  have iY' : ‖Y'‖ ≤ 1 := by
    have e2 : Y' = Y + (Y' - Y) := by ring
    rw [e2]
    exact nle_add2 iY hY.le
  rw [e]
  exact nlt_add2 (Ndc23.nlt_mul_le hX (nle_add2 id iY')) (Ndc23.nle_mul_lt (nle_add2 ia iX) hY)

/-- **A determinant-unit point is not over a cyclotomic pair** (Hensel uniqueness for the
sixfold equations, `Unit22.unit_unique`, against the cyclotomic point). -/
theorem unit_not_cyc {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d : C7}
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) {x y X Y : C7}
    (ux : ‖x‖ = 1) (u1x : ‖1 - x‖ = 1) (uy : ‖y‖ = 1) (u1y : ‖1 - y‖ = 1)
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet a b d X Y‖ = 1) {c1 c2 : ℕ} (hc1 : c1 = 2 ∨ c1 = 4) (hc2 : c2 = 2 ∨ c2 = 4)
    (rX : ‖X - (c1 : C7)‖ < 1) (rY : ‖Y - (c2 : C7)‖ < 1) (hcyc : x ^ 2 - x + 1 ≠ 0) :
    False := by
  obtain ⟨w1, hw1, rw1⟩ := exists_omega1 hc1
  obtain ⟨w2, hw2, rw2⟩ := exists_omega1 hc2
  have hm6 : Nat.Coprime 7 (6 * m) := Nat.Coprime.mul_right (by norm_num) hm
  have ha6 : a * ((6 * m : ℕ) : C7) = ((6 * α : ℤ) : C7) := by
    push_cast
    rw [← ha]
    ring
  have hb6 : b * ((6 * m : ℕ) : C7) = ((6 * β : ℤ) : C7) := by
    push_cast
    rw [← hb]
    ring
  have hd6 : d * ((6 * m : ℕ) : C7) = ((6 * δ : ℤ) : C7) := by
    push_cast
    rw [← hd]
    ring
  have u1X : ‖1 + X‖ = 1 := by
    have e : (1 + X) * (1 - x) = 1 := by linear_combination hXx
    have e2 := congrArg norm e
    rw [norm_mul, u1x, mul_one, norm_one] at e2
    exact e2
  have u1Y : ‖1 + Y‖ = 1 := by
    have e : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
    have e2 := congrArg norm e
    rw [norm_mul, u1y, mul_one, norm_one] at e2
    exact e2
  have px : ‖x - xiC w1‖ < 1 := Ndc23.near_xi hw1 hXx u1X (Ndc23.csub_near rX rw1)
  have py : ‖y - xiC w2‖ < 1 := Ndc23.near_xi hw2 hYy u1Y (Ndc23.csub_near rY rw2)
  have hxx : ‖xiC w1 - x‖ < 1 := by
    rw [norm_sub_rev]
    exact px
  have hyy : ‖xiC w2 - y‖ < 1 := by
    rw [norm_sub_rev]
    exact py
  have E2c : (1 - xiC w2) ^ (6 * m) = xiC w1 ^ (6 * β) * xiC w2 ^ (6 * δ) := by
    rw [cyc_eq hw2 hw1 m δ β, mul_comm]
  obtain ⟨e1, -⟩ := Unit22.unit_unique hm6 ha6 hb6 hd6 ux u1x uy u1y hXx hYy (six_pow_eq E1)
    (six_pow_eq E2) (cyc_eq hw1 hw2 m α β) E2c hD hxx hyy
  exact hcyc (by rw [← e1]; exact Ndc23.xiC_cyc hw1)

/-! ## The norm table -/

/-- Nonzero letters `X, 1 + X, Y, 1 + Y`. -/
abbrev LetOK (P : ZMod 7 × ZMod 7) : Prop := P.1 ≠ 0 ∧ 1 + P.1 ≠ 0 ∧ P.2 ≠ 0 ∧ 1 + P.2 ≠ 0

/-- Coordinatewise opposite cyclotomic pairs. -/
abbrev Opp (P Q : ZMod 7 × ZMod 7) : Prop :=
  P.1 + Q.1 = 6 ∧ (P.1 = 2 ∨ P.1 = 4) ∧ P.2 + Q.2 = 6 ∧ (P.2 = 2 ∨ P.2 = 4)

/-- A cyclotomic pair. -/
abbrev Cyc (P : ZMod 7 × ZMod 7) : Prop := (P.1 = 2 ∨ P.1 = 4) ∧ (P.2 = 2 ∨ P.2 = 4)

/-- The two-point table as a Boolean check. -/
def nuTwoChk (p1 p2 q1 q2 : ZMod 7) (k1 k2 : ℕ) : Bool :=
  decide (p1 = 0) || decide (1 + p1 = 0) || decide (p2 = 0) || decide (1 + p2 = 0) ||
  decide (q1 = 0) || decide (1 + q1 = 0) || decide (q2 = 0) || decide (1 + q2 = 0) ||
  decide (p1 = q1 ∧ p2 = q2) ||
  decide (p1 ^ (2 * k1) * q1 ^ (2 * k2) ≠ 1) ||
  decide ((1 + p1) ^ (2 * k1) * (1 + q1) ^ (2 * k2) ≠ 1) ||
  decide (p2 ^ (2 * k1) * q2 ^ (2 * k2) ≠ 1) ||
  decide ((1 + p2) ^ (2 * k1) * (1 + q2) ^ (2 * k2) ≠ 1) ||
  decide (k1 = 0 ∧ k2 = 0) ||
  decide (k1 = k2 ∧ k1 ≠ 0 ∧ p1 + q1 = 6 ∧ (p1 = 2 ∨ p1 = 4) ∧ p2 + q2 = 6 ∧
    (p2 = 2 ∨ p2 = 4))

theorem nuTwoChk_all : ∀ p1 p2 q1 q2 : ZMod 7, ∀ k1 k2 : Fin 3,
    nuTwoChk p1 p2 q1 q2 k1.val k2.val = true := by
  native_decide

theorem nu_one_fin : ∀ z : ZMod 7, ∀ k : Fin 3, z ≠ 0 → 1 + z ≠ 0 → z ^ (2 * k.val) = 1 →
    (1 + z) ^ (2 * k.val) = 1 → k.val = 0 := by
  native_decide

theorem fermat_six : ∀ w : ZMod 7, w ≠ 0 → w ^ 6 = 1 := by
  native_decide

theorem pow_two_mod {z : ZMod 7} (hz : z ≠ 0) (n : ℕ) : z ^ (2 * n) = z ^ (2 * (n % 3)) := by
  have h6 := fermat_six z hz
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [mul_add, pow_add, show 2 * (3 * (n / 3)) = 6 * (n / 3) by ring, pow_mul, h6, one_pow,
    one_mul]

/-- **The two-point norm table.** -/
theorem nu_two {P Q : ZMod 7 × ZMod 7} (hP : LetOK P) (hQ : LetOK Q) (hPQ : P ≠ Q) {n1 n2 : ℕ}
    (e1 : P.1 ^ (2 * n1) * Q.1 ^ (2 * n2) = 1)
    (e2 : (1 + P.1) ^ (2 * n1) * (1 + Q.1) ^ (2 * n2) = 1)
    (e3 : P.2 ^ (2 * n1) * Q.2 ^ (2 * n2) = 1)
    (e4 : (1 + P.2) ^ (2 * n1) * (1 + Q.2) ^ (2 * n2) = 1) :
    (n1 % 3 = 0 ∧ n2 % 3 = 0) ∨ (n1 % 3 = n2 % 3 ∧ n1 % 3 ≠ 0 ∧ Opp P Q) := by
  obtain ⟨p1, p2, p3, p4⟩ := hP
  obtain ⟨q1, q2, q3, q4⟩ := hQ
  rw [pow_two_mod p1, pow_two_mod q1] at e1
  rw [pow_two_mod p2, pow_two_mod q2] at e2
  rw [pow_two_mod p3, pow_two_mod q3] at e3
  rw [pow_two_mod p4, pow_two_mod q4] at e4
  have h := nuTwoChk_all P.1 P.2 Q.1 Q.2 ⟨n1 % 3, Nat.mod_lt _ (by norm_num)⟩
    ⟨n2 % 3, Nat.mod_lt _ (by norm_num)⟩
  simp only [nuTwoChk, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd h p1
  · exact absurd h p2
  · exact absurd h p3
  · exact absurd h p4
  · exact absurd h q1
  · exact absurd h q2
  · exact absurd h q3
  · exact absurd h q4
  · exact absurd (Prod.ext h.1 h.2) hPQ
  · exact absurd e1 h
  · exact absurd e2 h
  · exact absurd e3 h
  · exact absurd e4 h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, h.2.1, h.2.2⟩

/-- **The one-point norm table.** -/
theorem nu_one {z : ZMod 7} (hz : z ≠ 0) (hz1 : 1 + z ≠ 0) {n : ℕ} (e1 : z ^ (2 * n) = 1)
    (e2 : (1 + z) ^ (2 * n) = 1) : n % 3 = 0 := by
  rw [pow_two_mod hz] at e1
  rw [pow_two_mod hz1] at e2
  exact nu_one_fin z ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩ hz hz1 e1 e2

/-! ## The configuration count -/

theorem prod_two {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ZMod 7) (A B : Finset ι)
    (hcov : ∀ i, i ∈ A ∨ i ∈ B) (hdis : Disjoint A B) {p q : ZMod 7}
    (hA : ∀ i ∈ A, g i = p) (hB : ∀ i ∈ B, g i = q) :
    ∏ i, g i = p ^ A.card * q ^ B.card := by
  have huniv : (Finset.univ : Finset ι) = A ∪ B := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    exact hcov i
  rw [huniv, Finset.prod_union hdis, Finset.prod_congr rfl hA, Finset.prod_congr rfl hB,
    Finset.prod_const, Finset.prod_const]

theorem sq_pm {z : ZMod 7} (h : z = 1 ∨ z = -1) : z ^ 2 = 1 := by
  rcases h with rfl | rfl
  · ring
  · ring

theorem two_norm {p q z : ZMod 7} {nA nB : ℕ} (hz : z = p ^ nA * q ^ nB) (h : z = 1 ∨ z = -1) :
    p ^ (2 * nA) * q ^ (2 * nB) = 1 := by
  have h2 := sq_pm h
  rw [hz, mul_pow, ← pow_mul, ← pow_mul, mul_comm nA, mul_comm nB] at h2
  exact h2

set_option maxHeartbeats 1000000 in
/-- **The configuration count of Lemma 23.9.** -/
theorem config_le_four {ι : Type*} [Fintype ι] [DecidableEq ι] (pt : ι → ZMod 7 × ZMod 7)
    (hlet : ∀ i, LetOK (pt i))
    (n1 : (∏ i, (pt i).1) = 1 ∨ (∏ i, (pt i).1) = -1)
    (n2 : (∏ i, (1 + (pt i).1)) = 1 ∨ (∏ i, (1 + (pt i).1)) = -1)
    (n3 : (∏ i, (pt i).2) = 1 ∨ (∏ i, (pt i).2) = -1)
    (n4 : (∏ i, (1 + (pt i).2)) = 1 ∨ (∏ i, (1 + (pt i).2)) = -1)
    (U F Cs : Finset ι) (hcov : ∀ i, i ∈ U ∨ i ∈ F ∨ i ∈ Cs)
    (hU1 : U.card ≤ 1) (hUF : U.Nonempty → F = ∅)
    (hFpt : ∀ i ∈ F, ∀ j ∈ F, pt i = pt j) (hF2 : F.card ≤ 2)
    (hCpt : ∀ i ∈ Cs, ∀ j ∈ Cs, pt i = pt j) {capc : ℕ} (hCcap : Cs.card ≤ capc)
    (hcap5 : capc ≤ 5)
    (hUC : ∀ i ∈ U, ∀ j ∈ Cs, pt i ≠ pt j) (hFC : ∀ i ∈ F, ∀ j ∈ Cs, pt i ≠ pt j)
    (hUcyc : ∀ i ∈ U, ¬Cyc (pt i))
    (hrem : ∀ i ∈ F, ∀ j ∈ Cs, Opp (pt i) (pt j) → Cs.card + 1 ≤ capc)
    (hT : ∀ i ∈ F, ∀ j ∈ Cs, U = ∅ → F.card = 1 → Cs.card = 4 → Opp (pt i) (pt j) → False) :
    Fintype.card ι ≤ 4 := by
  classical
  by_contra hcon
  have h5 : 5 ≤ Fintype.card ι := by omega
  have hcard : Fintype.card ι ≤ U.card + F.card + Cs.card := by
    have hsub : (Finset.univ : Finset ι) ⊆ U ∪ F ∪ Cs := by
      intro i _
      rcases hcov i with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    have h2 := Finset.card_union_le (U ∪ F) Cs
    have h3 := Finset.card_union_le U F
    omega
  -- disjointness
  have dUC : Disjoint U Cs := by
    rw [Finset.disjoint_left]
    intro i hU hC
    exact hUC i hU i hC rfl
  have dFC : Disjoint F Cs := by
    rw [Finset.disjoint_left]
    intro i hF hC
    exact hFC i hF i hC rfl
  -- the critical class
  by_cases hCe : Cs = ∅
  · exfalso
    rw [hCe, Finset.card_empty] at hcard
    by_cases hU : U.Nonempty
    · rw [hUF hU, Finset.card_empty] at hcard
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      rw [hU, Finset.card_empty] at hcard
      omega
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hCe
  have hCj : ∀ j ∈ Cs, pt j = pt j0 := fun j hj => hCpt j hj j0 hj0
  by_cases hU : U.Nonempty
  · -- a determinant-unit place and the critical class
    obtain ⟨u, hu⟩ := hU
    have hF0 : F = ∅ := hUF ⟨u, hu⟩
    have hUu : ∀ i ∈ U, i = u := fun i hi => Finset.card_le_one.mp hU1 i hi u hu
    have hcov' : ∀ i, i ∈ ({u} : Finset ι) ∨ i ∈ Cs := by
      intro i
      rcases hcov i with h | h | h
      · exact Or.inl (Finset.mem_singleton.mpr (hUu i h))
      · rw [hF0] at h
        simp at h
      · exact Or.inr h
    have hdis : Disjoint ({u} : Finset ι) Cs := by
      rw [Finset.disjoint_singleton_left]
      intro h
      exact hUC u hu u h rfl
    have hu1 : ∀ i ∈ ({u} : Finset ι), pt i = pt u := fun i hi => by
      rw [Finset.mem_singleton.mp hi]
    have g1 := two_norm (prod_two (fun i => (pt i).1) _ _ hcov' hdis
      (fun i hi => congrArg Prod.fst (hu1 i hi)) (fun i hi => congrArg Prod.fst (hCj i hi))) n1
    have g2 := two_norm (prod_two (fun i => 1 + (pt i).1) _ _ hcov' hdis
      (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.1) (hu1 i hi))
      (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.1) (hCj i hi))) n2
    have g3 := two_norm (prod_two (fun i => (pt i).2) _ _ hcov' hdis
      (fun i hi => congrArg Prod.snd (hu1 i hi)) (fun i hi => congrArg Prod.snd (hCj i hi))) n3
    have g4 := two_norm (prod_two (fun i => 1 + (pt i).2) _ _ hcov' hdis
      (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.2) (hu1 i hi))
      (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.2) (hCj i hi))) n4
    rw [Finset.card_singleton] at g1 g2 g3 g4
    rcases nu_two (hlet u) (hlet j0) (hUC u hu j0 hj0) g1 g2 g3 g4 with h | ⟨-, -, hopp⟩
    · omega
    · exact hUcyc u hu ⟨hopp.2.1, hopp.2.2.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    rw [hU, Finset.card_empty] at hcard
    by_cases hF : F.Nonempty
    · -- a fold class and the critical class
      obtain ⟨f, hf⟩ := hF
      have hFf : ∀ i ∈ F, pt i = pt f := fun i hi => hFpt i hi f hf
      have hcov' : ∀ i, i ∈ F ∨ i ∈ Cs := by
        intro i
        rcases hcov i with h | h | h
        · rw [hU] at h
          simp at h
        · exact Or.inl h
        · exact Or.inr h
      have g1 := two_norm (prod_two (fun i => (pt i).1) _ _ hcov' dFC
        (fun i hi => congrArg Prod.fst (hFf i hi)) (fun i hi => congrArg Prod.fst (hCj i hi))) n1
      have g2 := two_norm (prod_two (fun i => 1 + (pt i).1) _ _ hcov' dFC
        (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.1) (hFf i hi))
        (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.1) (hCj i hi))) n2
      have g3 := two_norm (prod_two (fun i => (pt i).2) _ _ hcov' dFC
        (fun i hi => congrArg Prod.snd (hFf i hi)) (fun i hi => congrArg Prod.snd (hCj i hi))) n3
      have g4 := two_norm (prod_two (fun i => 1 + (pt i).2) _ _ hcov' dFC
        (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.2) (hFf i hi))
        (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.2) (hCj i hi))) n4
      have hF1 : 1 ≤ F.card := Finset.card_pos.mpr ⟨f, hf⟩
      rcases nu_two (hlet f) (hlet j0) (hFC f hf j0 hj0) g1 g2 g3 g4 with h | ⟨hmod, -, hopp⟩
      · omega
      · have hr := hrem f hf j0 hj0 hopp
        have hF1' : F.card = 1 := by omega
        have hC4 : Cs.card = 4 := by omega
        exact hT f hf j0 hj0 hU hF1' hC4 hopp
    · -- only the critical class
      rw [Finset.not_nonempty_iff_eq_empty] at hF
      rw [hF, Finset.card_empty] at hcard
      have hcov' : ∀ i, i ∈ Cs ∨ i ∈ (∅ : Finset ι) := by
        intro i
        rcases hcov i with h | h | h
        · rw [hU] at h
          simp at h
        · rw [hF] at h
          simp at h
        · exact Or.inl h
      have g1 := two_norm (q := 1) (prod_two (fun i => (pt i).1) _ _ hcov'
        (Finset.disjoint_empty_right Cs) (fun i hi => congrArg Prod.fst (hCj i hi))
        (fun i hi => by simp at hi)) n1
      have g2 := two_norm (q := 1) (prod_two (fun i => 1 + (pt i).1) _ _ hcov'
        (Finset.disjoint_empty_right Cs)
        (fun i hi => congrArg (fun P : ZMod 7 × ZMod 7 => 1 + P.1) (hCj i hi))
        (fun i hi => by simp at hi)) n2
      rw [one_pow, mul_one] at g1 g2
      have h3 := nu_one (hlet j0).1 (hlet j0).2.1 g1 g2
      omega
