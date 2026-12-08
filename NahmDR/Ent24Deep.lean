import NahmDR.Seg24
import NahmDR.BP24Deep
import NahmDR.BP24Asm
import NahmDR.Ent24Excl

/-!
# The entry table for a shift pole: the deep row

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.6
("Combining arithmetic with the cusp equation" and "Deep-entry conclusion").

The matrix is `(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ = 7^{-(k+1)}` and
`(p, q, g) ≡ (α, β, γ)`, one of the `57` directions; `τ = 1/C` is small and `τB` is integral.
A place is *deep* if `‖D‖ < ‖t‖`, `D = (tp + X)(tg + Y) − (1 + tq)²`. Put `h = tp + X` and

  `F = (2H + 1)α + (H − H²)β − (H³ + 2H²)γ`,  `L = α − 2βH + γH²`,  `M = γH − β`.

* `deep_cusp`: `F(h) ≡ 0` at every deep place. At a soft point (`Z = bτB − h` small) this is
  Theorem 24.1 (`Soft24.soft_point_reduction`); at the other points (`Z` a unit) it is the
  support calculation of Section 24.6 (`Seg24.nonsoft_deep`).
* `deep_det`: `D = (XY − 1) + t L₀ + t²(pg − q²)` with `L₀ = pY + gX − 2q`, `X L₀ ≡ L(X)`.
  Hence either `‖XY − 1‖ = ‖t‖` and `L(X)` is a unit, or `‖XY − 1‖ < ‖t‖` and `L(X) ≡ 0`.
* `deep_frob`: if `‖XY − 1‖ = ‖t‖`, then `‖x + y − 1‖ = ‖t‖` and Lemma 24.3
  (`Frob24.frob_restriction_val`, with Lemma 24.2 for the two units `x^A y^B`, `x^B y^D`) gives
  `y(py − qx)⁷ − x(qy − gx)⁷ ≡ 0`, that is `N(H) = (α − βH)⁷ − H(β − γH)⁷ = 0` for the residue
  `H` of `X`.
* The algebra over the residue ring (a domain of characteristic `7`): `alg_core` uses
  `4((2H + 1)N − F) ≡ H(H + 1)(H³ + 4H + 6)(H³ + 3H² + 6)M` and the resultants of `F` with the
  two cubics, which are prime to `7` for all `57` directions (`dirChk_ok`). So `F(H) = N(H) = 0`
  forces `M(H) = L(H) = 0`; `alg_cusp` is `F = (2H + 1)L − 3H(H + 1)M`; and `alg_dir`:
  `M(H) = L(H) = 0` with `H ≠ 0, −1` leaves the five rank-one directions `rk5`.
* `deep_row` (at a point of `ℂ₇²`) and `deep_row_emb` (at an embedding of a number field of
  degree at most `41`): a deep place exists only for the five rank-one directions
  `(H², H, 1)`, `H = 1, …, 5`, and there `gX ≡ q` and `‖x + y − 1‖ < ‖t‖` (the first case of
  `deep_det` contradicts Lemma 24.3: this is the deep-entry conclusion of Section 24.6).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

/-! ## The finite check of the `57` directions -/

/-- The resultant of `F` and `H³ + 4H + 6`, modulo `7`. -/
def r1n (a b c : ℕ) : ℕ :=
  4 * a ^ 3 + 2 * a ^ 2 * c + 2 * a * b ^ 2 + 2 * a * b * c + 4 * b ^ 3 + b ^ 2 * c +
    3 * b * c ^ 2 + 4 * c ^ 3

/-- The resultant of `F` and `H³ + 3H² + 6`, modulo `7`. -/
def r2n (a b c : ℕ) : ℕ :=
  3 * a ^ 3 + 4 * a ^ 2 * b + 6 * a * b ^ 2 + 5 * a * b * c + 5 * a * c ^ 2 + 3 * b ^ 3 +
    5 * b ^ 2 * c + 3 * c ^ 3

/-- The five rank-one directions `(H², H, 1)`, `H = 1, …, 5`, normalized as in `dirs57`:
`H = 1, 4, 5, 2, 3`. -/
def rk5 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (1, 2, 4), (1, 3, 2), (1, 4, 2), (1, 5, 4)]

/-- The check of one direction. -/
def dirOne (d : ℕ × ℕ × ℕ) : Bool :=
  decide (r1n d.1 d.2.1 d.2.2 % 7 ≠ 0) && decide (r2n d.1 d.2.1 d.2.2 % 7 ≠ 0) &&
    decide (¬(d.1 % 7 = 0 ∧ d.2.1 % 7 = 0 ∧ d.2.2 % 7 = 0)) &&
    decide ((d.1 * d.2.2 + 6 * (d.2.1 * d.2.1)) % 7 = 0 → d.2.2 % 7 ≠ 0 → d.2.1 % 7 ≠ 0 →
      (d.2.1 + d.2.2) % 7 ≠ 0 → d ∈ rk5)

/-- The check of all directions. -/
def dirChk : Bool := dirs57.all dirOne

theorem dirChk_ok : dirChk = true := by native_decide

theorem dir_facts {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57) :
    r1n α β γ % 7 ≠ 0 ∧ r2n α β γ % 7 ≠ 0 ∧ ¬(α % 7 = 0 ∧ β % 7 = 0 ∧ γ % 7 = 0) ∧
      ((α * γ + 6 * (β * β)) % 7 = 0 → γ % 7 ≠ 0 → β % 7 ≠ 0 → (β + γ) % 7 ≠ 0 →
        (α, β, γ) ∈ rk5) := by
  have h := dirChk_ok
  unfold dirChk at h
  have h1 : dirOne (α, β, γ) = true := List.all_eq_true.mp h (α, β, γ) hd
  unfold dirOne at h1
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  exact ⟨of_decide_eq_true a1, of_decide_eq_true a2, of_decide_eq_true a3,
    of_decide_eq_true a4⟩

/-- Fermat's congruence for the prime `7`. -/
theorem nat_pow7 (n : ℕ) : n ^ 7 % 7 = n % 7 := by
  have key : ∀ r : ℕ, r < 7 → r ^ 7 % 7 = r := by decide
  rw [Nat.pow_mod]
  exact key (n % 7) (Nat.mod_lt n (by norm_num))

/-! ## The algebra over a domain of characteristic seven -/

section Alg

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

theorem cast_pow7 (n : ℕ) : (n : R) ^ 7 = (n : R) := by
  have e0 : ((n ^ 7 : ℕ) : R) = (n : R) ^ 7 := Nat.cast_pow n 7
  rw [← e0, ← cast_mod7 (R := R) (n ^ 7), nat_pow7 n, cast_mod7 (R := R) n]

set_option maxHeartbeats 1000000 in
/-- **`F(H) = N(H) = 0` forces `M(H) = L(H) = 0`**, for elements `A, B, C` fixed by the seventh
power map whose two resultants `r1`, `r2` do not vanish, and `H ≠ 0, −1`. -/
theorem alg_core {A B C H r1 r2 : R} (h7 : (7 : R) = 0) (eA : A ^ 7 = A) (eB : B ^ 7 = B)
    (eC : C ^ 7 = C) (h0 : H ≠ 0) (h1 : 1 + H ≠ 0)
    (e1 : r1 =
      4 * A ^ 3 + 2 * A ^ 2 * C + 2 * A * B ^ 2 + 2 * A * B * C + 4 * B ^ 3 + B ^ 2 * C +
      3 * B * C ^ 2 + 4 * C ^ 3)
    (u1 : r1 ≠ 0)
    (e2 : r2 =
      3 * A ^ 3 + 4 * A ^ 2 * B + 6 * A * B ^ 2 + 5 * A * B * C + 5 * A * C ^ 2 + 3 * B ^ 3 +
      5 * B ^ 2 * C + 3 * C ^ 3)
    (u2 : r2 ≠ 0)
    (hF : (2 * H + 1) * A + (H - H ^ 2) * B - (H ^ 3 + 2 * H ^ 2) * C = 0)
    (hN : (A - B * H) ^ 7 - H * (B - C * H) ^ 7 = 0) :
    C * H - B = 0 ∧ A - 2 * B * H + C * H ^ 2 = 0 := by
  -- the Frobenius form
  have hN' : A - B * (H ^ 7 + H) + C * H ^ 8 = 0 := by
    linear_combination hN - eA + (H ^ 7 + H) * eB - H ^ 8 * eC +
      (A * B * H * (A - B * H) * (A ^ 2 - A * B * H + B ^ 2 * H ^ 2) ^ 2 -
        H * (B * C * H * (B - C * H) * (B ^ 2 - B * C * H + C ^ 2 * H ^ 2) ^ 2)) * h7
  -- the product
  have hP : H * (H + 1) * (H ^ 3 + 4 * H + 6) * (H ^ 3 + 3 * H ^ 2 + 6) * (C * H - B) = 0 := by
    linear_combination 4 * (2 * H + 1) * hN' - 4 * hF -
      (C * H ^ 9 - B * H ^ 8 - C * H ^ 7 + B * H ^ 6 - 4 * C * H ^ 6 + 4 * B * H ^ 5 -
        6 * C * H ^ 5 + 6 * B * H ^ 4 - 6 * C * H ^ 4 + 6 * B * H ^ 3 - 8 * C * H ^ 3 +
        8 * B * H ^ 2 - 4 * C * H ^ 2 + 4 * B * H) * h7
  -- the two cubics do not vanish
  have nc1 : H ^ 3 + 4 * H + 6 ≠ 0 := by
    intro hc
    apply u1
    rw [e1]
    linear_combination
      (4 * A ^ 2 * H ^ 2 + 5 * A * B * H ^ 2 + 18 * A * C * H ^ 2 + 5 * B ^ 2 * H ^ 2 +
        30 * B * C * H ^ 2 + 44 * C ^ 2 * H ^ 2 - 2 * A ^ 2 * H - A * B * H - 16 * A * C * H -
        6 * B ^ 2 * H - 30 * B * C * H - 48 * C ^ 2 * H + 17 * A ^ 2 + 12 * A * B + 68 * A * C +
        14 * B ^ 2 + 108 * B * C + 212 * C ^ 2) * hF +
      (4 * A ^ 2 * C * H ^ 2 + 5 * A * B * C * H ^ 2 + 18 * A * C ^ 2 * H ^ 2 +
        5 * B ^ 2 * C * H ^ 2 + 30 * B * C ^ 2 * H ^ 2 + 44 * C ^ 3 * H ^ 2 + 4 * A ^ 2 * B * H +
        6 * A ^ 2 * C * H + 5 * A * B ^ 2 * H + 27 * A * B * C * H + 20 * A * C ^ 2 * H +
        5 * B ^ 3 * H + 34 * B ^ 2 * C * H + 74 * B * C ^ 2 * H + 40 * C ^ 3 * H - 8 * A ^ 3 -
        16 * A ^ 2 * B - 39 * A ^ 2 * C - 16 * A * B ^ 2 - 104 * A * B * C - 124 * A * C ^ 2 -
        11 * B ^ 3 - 78 * B ^ 2 * C - 164 * B * C ^ 2 - 60 * C ^ 3) * hc -
      (-5 * A ^ 3 - 12 * A ^ 2 * B - 24 * A ^ 2 * C - 12 * A * B ^ 2 - 74 * A * B * C -
        76 * A * C ^ 2 - 10 * B ^ 3 - 67 * B ^ 2 * C - 141 * B * C ^ 2 - 52 * C ^ 3) * h7
  have nc2 : H ^ 3 + 3 * H ^ 2 + 6 ≠ 0 := by
    intro hc
    apply u2
    rw [e2]
    linear_combination
      (4 * A ^ 2 * H ^ 2 + 11 * A * B * H ^ 2 - 7 * A * C * H ^ 2 + 4 * B ^ 2 * H ^ 2 +
        3 * B * C * H ^ 2 - 6 * C ^ 2 * H ^ 2 + 10 * A ^ 2 * H + 29 * A * B * H - 30 * A * C * H +
        6 * B ^ 2 * H - 3 * B * C * H - 6 * C ^ 2 * H - 5 * A ^ 2 - 24 * A * B - 3 * A * C -
        24 * B ^ 2 - 30 * B * C + 72 * C ^ 2) * hF +
      (4 * A ^ 2 * C * H ^ 2 + 11 * A * B * C * H ^ 2 - 7 * A * C ^ 2 * H ^ 2 +
        4 * B ^ 2 * C * H ^ 2 + 3 * B * C ^ 2 * H ^ 2 - 6 * C ^ 3 * H ^ 2 + 4 * A ^ 2 * B * H +
        6 * A ^ 2 * C * H + 11 * A * B ^ 2 * H + 11 * A * B * C * H - 23 * A * C ^ 2 * H +
        4 * B ^ 3 * H + 5 * B ^ 2 * C * H - 12 * B * C ^ 2 * H - 8 * A ^ 3 - 28 * A ^ 2 * B +
        11 * A ^ 2 * C - 23 * A * B ^ 2 - 28 * A * B * C + 18 * A * C ^ 2 - 10 * B ^ 3 -
        33 * B ^ 2 * C + 60 * C ^ 3) * hc -
      (-8 * A ^ 3 - 28 * A ^ 2 * B + 9 * A ^ 2 * C - 24 * A * B ^ 2 - 29 * A * B * C +
        25 * A * C ^ 2 - 9 * B ^ 3 - 29 * B ^ 2 * C + 51 * C ^ 3) * h7
  have hM : C * H - B = 0 := by
    rcases mul_eq_zero.mp hP with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h h0
          · exact absurd ((add_comm 1 H).trans h) h1
        · exact absurd h nc1
      · exact absurd h nc2
    · exact h
  refine ⟨hM, ?_⟩
  linear_combination hN' - (H ^ 7 - H) * hM

/-- **`F(H) = N(H) = 0` forces `M(H) = L(H) = 0`** for the `57` directions. -/
theorem alg_frob {a b c : ℕ} (hd : (a, b, c) ∈ dirs57) {H : R} (h0 : H ≠ 0) (h1 : 1 + H ≠ 0)
    (hF : (2 * H + 1) * (a : R) + (H - H ^ 2) * (b : R) - (H ^ 3 + 2 * H ^ 2) * (c : R) = 0)
    (hN : ((a : R) - (b : R) * H) ^ 7 - H * ((b : R) - (c : R) * H) ^ 7 = 0) :
    (c : R) * H - (b : R) = 0 ∧ (a : R) - 2 * (b : R) * H + (c : R) * H ^ 2 = 0 := by
  obtain ⟨hr1, hr2, -, -⟩ := dir_facts hd
  have e1 : ((r1n a b c : ℕ) : R) =
      4 * (a : R) ^ 3 + 2 * (a : R) ^ 2 * (c : R) + 2 * (a : R) * (b : R) ^ 2 +
      2 * (a : R) * (b : R) * (c : R) + 4 * (b : R) ^ 3 + (b : R) ^ 2 * (c : R) +
      3 * (b : R) * (c : R) ^ 2 + 4 * (c : R) ^ 3 := by
    unfold r1n
    push_cast
    ring
  have e2 : ((r2n a b c : ℕ) : R) =
      3 * (a : R) ^ 3 + 4 * (a : R) ^ 2 * (b : R) + 6 * (a : R) * (b : R) ^ 2 +
      5 * (a : R) * (b : R) * (c : R) + 5 * (a : R) * (c : R) ^ 2 + 3 * (b : R) ^ 3 +
      5 * (b : R) ^ 2 * (c : R) + 3 * (c : R) ^ 3 := by
    unfold r2n
    push_cast
    ring
  exact alg_core (seven_eq_zero (R := R)) (cast_pow7 (R := R) a) (cast_pow7 (R := R) b)
    (cast_pow7 (R := R) c) h0 h1 e1
    (cast_ne_zero_of (R := R) hr1) e2 (cast_ne_zero_of (R := R) hr2) hF hN

/-- **`F(H) = L(H) = 0` forces `M(H) = 0`**: `F = (2H + 1)L − 3H(H + 1)M`. -/
theorem alg_cusp {A B C H : R} (h7 : (7 : R) = 0) (h0 : H ≠ 0) (h1 : 1 + H ≠ 0)
    (hF : (2 * H + 1) * A + (H - H ^ 2) * B - (H ^ 3 + 2 * H ^ 2) * C = 0)
    (hL : A - 2 * B * H + C * H ^ 2 = 0) : C * H - B = 0 := by
  have hP : H * (H + 1) * (C * H - B) = 0 := by
    linear_combination 5 * (2 * H + 1) * hL - 5 * hF - 2 * H * (H + 1) * (C * H - B) * h7
  rcases mul_eq_zero.mp hP with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h h0
    · exact absurd ((add_comm 1 H).trans h) h1
  · exact h

/-- **`M(H) = L(H) = 0` with `H ≠ 0, −1`**: the direction is one of the five rank-one
directions. -/
theorem alg_dir {a b c : ℕ} (hd : (a, b, c) ∈ dirs57) {H : R} (h0 : H ≠ 0) (h1 : 1 + H ≠ 0)
    (hM : (c : R) * H - (b : R) = 0)
    (hL : (a : R) - 2 * (b : R) * H + (c : R) * H ^ 2 = 0) : (a, b, c) ∈ rk5 := by
  obtain ⟨-, -, hnz, hcl⟩ := dir_facts hd
  have h7 : (7 : R) = 0 := seven_eq_zero (R := R)
  have k1 : (a * c + 6 * (b * b)) % 7 = 0 := by
    refine cast_mod_zero (R := R) ?_
    push_cast
    linear_combination (c : R) * hL - ((c : R) * H - (b : R)) * hM + (b : R) ^ 2 * h7
  have k2 : c % 7 ≠ 0 := by
    intro hc
    have c0 : (c : R) = 0 := (CharP.cast_eq_zero_iff R 7 c).mpr (Nat.dvd_of_mod_eq_zero hc)
    have b0 : (b : R) = 0 := by linear_combination H * c0 - hM
    have a0 : (a : R) = 0 := by linear_combination hL + 2 * H * b0 - H ^ 2 * c0
    exact hnz ⟨cast_mod_zero (R := R) a0, cast_mod_zero (R := R) b0, hc⟩
  have cne : (c : R) ≠ 0 := cast_ne_zero_of (R := R) k2
  have k3 : b % 7 ≠ 0 := by
    intro hb
    have b0 : (b : R) = 0 := (CharP.cast_eq_zero_iff R 7 b).mpr (Nat.dvd_of_mod_eq_zero hb)
    have e : (c : R) * H = 0 := by linear_combination hM + b0
    rcases mul_eq_zero.mp e with h | h
    · exact cne h
    · exact h0 h
  have k4 : (b + c) % 7 ≠ 0 := by
    intro hbc
    have s0 : ((b + c : ℕ) : R) = 0 :=
      (CharP.cast_eq_zero_iff R 7 (b + c)).mpr (Nat.dvd_of_mod_eq_zero hbc)
    rw [Nat.cast_add] at s0
    have e : (c : R) * (1 + H) = 0 := by linear_combination hM + s0
    rcases mul_eq_zero.mp e with h | h
    · exact cne h
    · exact h1 h
  exact hcl k1 k2 k3 k4

end Alg

/-! ## Residues -/

/-- The residue of an element congruent to a natural number. -/
theorem res_nat {z : O7} {n : ℕ} (h : ‖(z : C7) - (n : C7)‖ < 1) : res z = (n : k7) := by
  have e : res z = res (n : O7) := by
    rw [res_eq, coe_natCast]
    exact h
  rw [e, map_natCast]

/-- The cusp form in the residue ring. -/
theorem t_cusp {hO pO qO gO : O7}
    (h : ‖(2 * (hO : C7) + 1) * (pO : C7) + ((hO : C7) - (hO : C7) ^ 2) * (qO : C7) -
      ((hO : C7) ^ 3 + 2 * (hO : C7) ^ 2) * (gO : C7)‖ < 1) :
    (2 * res hO + 1) * res pO + (res hO - res hO ^ 2) * res qO -
      (res hO ^ 3 + 2 * res hO ^ 2) * res gO = 0 := by
  have e : (((hO + hO + 1) * pO + (hO - hO ^ 2) * qO -
      (hO ^ 3 + (hO ^ 2 + hO ^ 2)) * gO : O7) : C7) =
      ((hO : C7) + (hO : C7) + 1) * (pO : C7) + ((hO : C7) - (hO : C7) ^ 2) * (qO : C7) -
        ((hO : C7) ^ 3 + ((hO : C7) ^ 2 + (hO : C7) ^ 2)) * (gO : C7) := by
    rfl
  have e2 : ((hO : C7) + (hO : C7) + 1) * (pO : C7) + ((hO : C7) - (hO : C7) ^ 2) * (qO : C7) -
      ((hO : C7) ^ 3 + ((hO : C7) ^ 2 + (hO : C7) ^ 2)) * (gO : C7) =
      (2 * (hO : C7) + 1) * (pO : C7) + ((hO : C7) - (hO : C7) ^ 2) * (qO : C7) -
        ((hO : C7) ^ 3 + 2 * (hO : C7) ^ 2) * (gO : C7) := by ring
  have hz : res ((hO + hO + 1) * pO + (hO - hO ^ 2) * qO -
      (hO ^ 3 + (hO ^ 2 + hO ^ 2)) * gO) = 0 :=
    Res22.res_small (lt_of_eq_of_lt (congrArg norm (e.trans e2)) h)
  repeat
    first
      | rw [RingHom.map_sub res] at hz
      | rw [RingHom.map_add res] at hz
      | rw [RingHom.map_mul res] at hz
      | rw [RingHom.map_pow res] at hz
      | rw [RingHom.map_one res] at hz
  linear_combination hz

/-- The form of Lemma 24.3 in the residue ring. -/
theorem t_frob {xO yO pO qO gO : O7}
    (h : ‖(yO : C7) * ((pO : C7) * (yO : C7) - (qO : C7) * (xO : C7)) ^ 7 -
      (xO : C7) * ((qO : C7) * (yO : C7) - (gO : C7) * (xO : C7)) ^ 7‖ < 1) :
    res yO * (res pO * res yO - res qO * res xO) ^ 7 -
      res xO * (res qO * res yO - res gO * res xO) ^ 7 = 0 := by
  have e : ((yO * (pO * yO - qO * xO) ^ 7 - xO * (qO * yO - gO * xO) ^ 7 : O7) : C7) =
      (yO : C7) * ((pO : C7) * (yO : C7) - (qO : C7) * (xO : C7)) ^ 7 -
        (xO : C7) * ((qO : C7) * (yO : C7) - (gO : C7) * (xO : C7)) ^ 7 := by
    rfl
  have hz : res (yO * (pO * yO - qO * xO) ^ 7 - xO * (qO * yO - gO * xO) ^ 7) = 0 :=
    Res22.res_small (lt_of_eq_of_lt (congrArg norm e) h)
  repeat
    first
      | rw [RingHom.map_sub res] at hz
      | rw [RingHom.map_mul res] at hz
      | rw [RingHom.map_pow res] at hz
  linear_combination hz

/-- The quadratic form `L` in the residue ring. -/
theorem t_quad {XO pO qO gO : O7}
    (h : ‖(pO : C7) - 2 * (qO : C7) * (XO : C7) + (gO : C7) * (XO : C7) ^ 2‖ < 1) :
    res pO - 2 * res qO * res XO + res gO * res XO ^ 2 = 0 := by
  have e : ((pO - (qO * XO + qO * XO) + gO * XO ^ 2 : O7) : C7) =
      (pO : C7) - ((qO : C7) * (XO : C7) + (qO : C7) * (XO : C7)) +
        (gO : C7) * (XO : C7) ^ 2 := by
    rfl
  have e2 : (pO : C7) - ((qO : C7) * (XO : C7) + (qO : C7) * (XO : C7)) +
      (gO : C7) * (XO : C7) ^ 2 =
      (pO : C7) - 2 * (qO : C7) * (XO : C7) + (gO : C7) * (XO : C7) ^ 2 := by ring
  have hz : res (pO - (qO * XO + qO * XO) + gO * XO ^ 2) = 0 :=
    Res22.res_small (lt_of_eq_of_lt (congrArg norm (e.trans e2)) h)
  repeat
    first
      | rw [RingHom.map_sub res] at hz
      | rw [RingHom.map_add res] at hz
      | rw [RingHom.map_mul res] at hz
      | rw [RingHom.map_pow res] at hz
  linear_combination hz

/-- The quadratic form `L` in the residue ring, when it is a unit. -/
theorem t_quad_unit {XO pO qO gO : O7}
    (h : ‖(pO : C7) - 2 * (qO : C7) * (XO : C7) + (gO : C7) * (XO : C7) ^ 2‖ = 1) :
    res pO - 2 * res qO * res XO + res gO * res XO ^ 2 ≠ 0 := by
  have e : ((pO - (qO * XO + qO * XO) + gO * XO ^ 2 : O7) : C7) =
      (pO : C7) - ((qO : C7) * (XO : C7) + (qO : C7) * (XO : C7)) +
        (gO : C7) * (XO : C7) ^ 2 := by
    rfl
  have e2 : (pO : C7) - ((qO : C7) * (XO : C7) + (qO : C7) * (XO : C7)) +
      (gO : C7) * (XO : C7) ^ 2 =
      (pO : C7) - 2 * (qO : C7) * (XO : C7) + (gO : C7) * (XO : C7) ^ 2 := by ring
  have hz : res (pO - (qO * XO + qO * XO) + gO * XO ^ 2) ≠ 0 :=
    res_unit ((congrArg norm (e.trans e2)).trans h)
  repeat
    first
      | rw [RingHom.map_sub res] at hz
      | rw [RingHom.map_add res] at hz
      | rw [RingHom.map_mul res] at hz
      | rw [RingHom.map_pow res] at hz
  intro h0
  apply hz
  linear_combination h0

/-- From the residue ring back to `ℂ₇`: `M ≡ 0`. -/
theorem t_back {XO qO gO : O7} (h : res gO * res XO - res qO = 0) :
    ‖(gO : C7) * (XO : C7) - (qO : C7)‖ < 1 := by
  have hz : res (gO * XO - qO) = 0 := by
    rw [RingHom.map_sub res, RingHom.map_mul res]
    exact h
  have h2 : ‖((gO * XO - qO : O7) : C7)‖ < 1 := res_eq_zero.mp hz
  have e : ((gO * XO - qO : O7) : C7) = (gO : C7) * (XO : C7) - (qO : C7) := rfl
  rw [e] at h2
  exact h2

/-! ## A deep place -/

section Place

variable {t p q g B C X Y τ : C7}

set_option maxHeartbeats 1000000 in
/-- **The cusp equation at a deep place** (Theorem 24.1 at the soft points, and the support
calculation of Section 24.6 at the other points): `F(h) ≡ 0` for `h = tp + X`. -/
theorem deep_cusp (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1)
    (ig : ‖g‖ ≤ 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1) (iB : ‖τ * B‖ ≤ 1) (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hD0 : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0)
    (hdeep : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < ‖t‖) :
    ‖(2 * (t * p + X) + 1) * p + ((t * p + X) - (t * p + X) ^ 2) * q -
      ((t * p + X) ^ 3 + 2 * (t * p + X) ^ 2) * g‖ < 1 := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * p) (1 + t * q) (t * g) X Y := ⟨_, rfl⟩
  rw [← hDd] at hD0 hdeep
  have sa : ‖t * p‖ < 1 := lt_of_le_of_lt (Frob24.mul_small le_rfl ip) ht
  -- `h = a + X`
  have hh : ‖t * p + X‖ = 1 := by
    refine Cen22.unit_of_cong hX ?_
    have e : t * p + X - X = t * p := by ring
    rw [e]
    exact sa
  have hh1 : ‖1 + (t * p + X)‖ = 1 := by
    refine Cen22.unit_of_cong hX1 ?_
    have e : 1 + (t * p + X) - (1 + X) = t * p := by ring
    rw [e]
    exact sa
  have hh0 : t * p + X ≠ 0 := Val7.ne_zero_of_unit hh
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hC
  -- `Z = b τB − h` is integral
  have iZ : ‖(1 + t * q) * (τ * B) - (t * p + X)‖ ≤ 1 := by
    have ib : ‖1 + t * q‖ ≤ 1 := Cubic22.i_add Cubic22.i_one (Cubic22.i_mul ht.le iq)
    exact Cubic22.i_sub (Cubic22.i_mul ib iB) hh.le
  have hXe : X = t * p + X - t * p := by ring
  have hYe : Y = ((1 + t * q) ^ 2 + D) * (t * p + X)⁻¹ - t * g := by
    have e : (1 + t * q) ^ 2 + D = (t * p + X) * (t * g + Y) := by
      rw [hDd]
      unfold hessDet
      ring
    have e2 : ((1 + t * q) ^ 2 + D) * (t * p + X)⁻¹ = t * g + Y := by
      rw [e, mul_comm, ← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
    rw [e2]
    ring
  have hBe : B * ((1 + t * q) * τ) =
      ((1 + t * q) * (τ * B) - (t * p + X)) + (t * p + X) * 1 := by
    ring
  have hCe : C * τ = 1 := by
    rw [mul_comm]
    exact hC
  have ha : ‖t * p‖ ≤ ‖t‖ := Frob24.mul_small le_rfl ip
  have hb : ‖1 + t * q - 1‖ ≤ ‖t‖ := by
    have e : 1 + t * q - 1 = t * q := by ring
    rw [e]
    exact Frob24.mul_small le_rfl iq
  have hd : ‖t * g‖ ≤ ‖t‖ := Frob24.mul_small le_rfl ig
  -- `‖F‖ < ‖t‖`
  have hFv : ‖Fv (t * p) (1 + t * q) (t * g) (t * p + X)‖ < ‖t‖ := by
    rcases lt_or_eq_of_le iZ with hZ | hZ
    · exact (soft_point_reduction htpos ht ha hb hd hh hh1 norm_one hD0 (lt_trans hdeep ht) hτ0
        hτ hZ hXe hYe hBe hCe hΨ).2
    · have hΨ2 : ∀ j ∈ [2, 3], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0 := by
        intro j hj
        have hj' : j = 2 ∨ j = 3 := by simpa using hj
        refine hΨ j ?_
        rcases hj' with rfl | rfl <;> simp
      exact Seg24.nonsoft_deep htpos ht ha hb hd hh norm_one hD0 hdeep hτ0 hτ hZ hXe hYe hBe
        hCe hΨ2
  have key : Fv (t * p) (1 + t * q) (t * g) (t * p + X) =
      t * ((2 * (t * p + X) + 1) * p + ((t * p + X) - (t * p + X) ^ 2) * q -
        ((t * p + X) ^ 3 + 2 * (t * p + X) ^ 2) * g) := by
    unfold Fv
    ring
  rw [key, norm_mul] at hFv
  have h2 : ‖t‖ * ‖(2 * (t * p + X) + 1) * p + ((t * p + X) - (t * p + X) ^ 2) * q -
      ((t * p + X) ^ 3 + 2 * (t * p + X) ^ 2) * g‖ < ‖t‖ * 1 := by
    rw [mul_one]
    exact hFv
  exact lt_of_mul_lt_mul_left h2 (norm_nonneg t)

/-- **The determinant at a deep place**: `D = (XY − 1) + t L₀ + t²(pg − q²)` with
`L₀ = pY + gX − 2q` and `X L₀ ≡ p − 2qX + gX²`. So `XY ≡ 1`, and either `‖XY − 1‖ = ‖t‖` and
`p − 2qX + gX²` is a unit, or `‖XY − 1‖ < ‖t‖` and `p − 2qX + gX² ≡ 0`. -/
theorem deep_det (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hdeep : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < ‖t‖) :
    ‖X * Y - 1‖ < 1 ∧ ((‖X * Y - 1‖ = ‖t‖ ∧ ‖p - 2 * q * X + g * X ^ 2‖ = 1) ∨
      (‖X * Y - 1‖ < ‖t‖ ∧ ‖p - 2 * q * X + g * X ^ 2‖ < 1)) := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  obtain ⟨L0, hL0⟩ : ∃ L0 : C7, L0 = p * Y + g * X - 2 * q := ⟨_, rfl⟩
  have hdet : hessDet (t * p) (1 + t * q) (t * g) X Y =
      (X * Y - 1) + t * L0 + t ^ 2 * (p * g - q ^ 2) := by
    rw [hL0]
    unfold hessDet
    ring
  have nc : ‖p * g - q ^ 2‖ ≤ 1 := Cubic22.i_sub (Cubic22.i_mul ip ig) (Cubic22.i_pow iq 2)
  have nL : ‖L0‖ ≤ 1 := by
    rw [hL0]
    exact Cubic22.i_sub (Cubic22.i_add (Cubic22.i_mul ip hY.le) (Cubic22.i_mul ig hX.le))
      (Cubic22.i_mul Cubic22.n2 iq)
  have nt2 : ‖t ^ 2 * (p * g - q ^ 2)‖ < ‖t‖ := by
    refine lt_of_le_of_lt (Frob24.mul_small le_rfl nc) ?_
    rw [norm_pow, pow_two]
    calc ‖t‖ * ‖t‖ < 1 * ‖t‖ := mul_lt_mul_of_pos_right ht htpos
      _ = ‖t‖ := one_mul _
  have eXY : X * Y - 1 = hessDet (t * p) (1 + t * q) (t * g) X Y - t * L0 -
      t ^ 2 * (p * g - q ^ 2) := by
    rw [hdet]
    ring
  have hXY1 : ‖X * Y - 1‖ < 1 := by
    rw [eXY]
    exact Frob24.lt_sub (Frob24.lt_sub (lt_trans hdeep ht)
      (lt_of_le_of_lt (Frob24.mul_small le_rfl nL) ht)) (lt_trans nt2 ht)
  have eL : p - 2 * q * X + g * X ^ 2 = X * L0 - p * (X * Y - 1) := by
    rw [hL0]
    ring
  have npXY : ‖p * (X * Y - 1)‖ < 1 :=
    lt_of_le_of_lt (Frob24.small_mul ip le_rfl) hXY1
  refine ⟨hXY1, ?_⟩
  rcases lt_or_eq_of_le nL with hL | hL
  · right
    refine ⟨?_, ?_⟩
    · have ntL : ‖t * L0‖ < ‖t‖ := by
        rw [norm_mul]
        calc ‖t‖ * ‖L0‖ < ‖t‖ * 1 := mul_lt_mul_of_pos_left hL htpos
          _ = ‖t‖ := mul_one _
      rw [eXY]
      exact Frob24.lt_sub (Frob24.lt_sub hdeep ntL) nt2
    · rw [eL]
      exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.small_mul hX.le le_rfl) hL) npXY
  · left
    refine ⟨?_, ?_⟩
    · have ntL : ‖-(t * L0)‖ = ‖t‖ := by rw [norm_neg, norm_mul, hL, mul_one]
      have hlt : ‖(X * Y - 1) - -(t * L0)‖ < ‖-(t * L0)‖ := by
        have e : (X * Y - 1) - -(t * L0) =
            hessDet (t * p) (1 + t * q) (t * g) X Y - t ^ 2 * (p * g - q ^ 2) := by
          rw [hdet]
          ring
        rw [e, ntL]
        exact Frob24.lt_sub hdeep nt2
      rw [UCensus.norm_eq_of_sub_lt hlt, ntL]
    · have nXL : ‖X * L0‖ = 1 := by rw [norm_mul, hX, hL, mul_one]
      have hlt2 : ‖(p - 2 * q * X + g * X ^ 2) - X * L0‖ < ‖X * L0‖ := by
        have e2 : (p - 2 * q * X + g * X ^ 2) - X * L0 = -(p * (X * Y - 1)) := by
          rw [eL]
          ring
        rw [e2, norm_neg, nXL]
        exact npXY
      rw [UCensus.norm_eq_of_sub_lt hlt2, nXL]

set_option maxHeartbeats 1000000 in
/-- **Lemma 24.3 at a deep place with `‖XY − 1‖ = ‖t‖`.** Here `‖x + y − 1‖ = ‖t‖`, the
exponents are `ea = A 7^{k+1}`, `eb − m = B 7^{k+1}`, `ed = D 7^{k+1}` with
`(A, B, D) = c (p, q, g)` for a unit `c`, the units `x^A y^B`, `x^B y^D` have
`v(W − 1) = 1/7` (Lemma 24.2), and Lemma 24.3 gives `y(py − qx)⁷ − x(qy − gx)⁷ ≡ 0`. -/
theorem deep_frob (ht0 : t ≠ 0) {k : ℕ} (ht : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1)) (ip : ‖p‖ ≤ 1)
    (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hY1 : ‖1 + Y‖ = 1) (hσ : ‖X * Y - 1‖ = ‖t‖) {x y : C7} (hXx : X * (1 - x) = x)
    (hYy : Y * (1 - y) = y) {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb ed : ℤ}
    (hea : t * p * (m : C7) = (ea : C7)) (heb : (1 + t * q) * (m : C7) = (eb : C7))
    (hed : t * g * (m : C7) = (ed : C7)) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ))
    {f : ℕ} (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) :
    ‖y * (p * y - q * x) ^ 7 - x * (q * y - g * x) ^ 7‖ < 1 := by
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  -- the units
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have u1x : ‖1 - x‖ = 1 := by
    have h := congrArg norm h1X
    rw [norm_mul, hX1, one_mul, norm_one] at h
    exact h
  have u1y : ‖1 - y‖ = 1 := by
    have h := congrArg norm h1Y
    rw [norm_mul, hY1, one_mul, norm_one] at h
    exact h
  have ux : ‖x‖ = 1 := by
    have h := congrArg norm hXx
    rw [norm_mul, hX, u1x, mul_one] at h
    exact h.symm
  have uy : ‖y‖ = 1 := by
    have h := congrArg norm hYy
    rw [norm_mul, hY, u1y, mul_one] at h
    exact h.symm
  have hx0 : x ≠ 0 := Val7.ne_zero_of_unit ux
  have hy0 : y ≠ 0 := Val7.ne_zero_of_unit uy
  -- `‖σ‖ = ‖t‖`
  have hsXY : x + y - 1 = (X * Y - 1) * ((1 - x) * (1 - y)) := by
    linear_combination (-(Y * (1 - y))) * hXx - x * hYy
  have u11 : ‖(1 - x) * (1 - y)‖ = 1 := by rw [norm_mul, u1x, u1y, one_mul]
  have ns : ‖x + y - 1‖ = ‖t‖ := by rw [hsXY, BPDeep.mul_unit u11, hσ]
  have hs : ‖x + y - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) := ns.trans ht
  have hs1 : ‖x + y - 1‖ < 1 := by
    rw [hs]
    exact hlt1
  -- the integers
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have nα : ‖(ea : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [← hea, ← ht]
    exact Frob24.mul_small (Frob24.mul_small le_rfl ip) um.le
  obtain ⟨A, hA⟩ := BPDeep.int_div nα
  have hβC : ((eb - (m : ℤ) : ℤ) : C7) = t * q * (m : C7) := by
    rw [Int.cast_sub, Int.cast_natCast, ← heb]
    ring
  have nβ : ‖((eb - (m : ℤ) : ℤ) : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [hβC, ← ht]
    exact Frob24.mul_small (Frob24.mul_small le_rfl iq) um.le
  obtain ⟨Bi, hBi⟩ := BPDeep.int_div nβ
  have nδ : ‖(ed : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [← hed, ← ht]
    exact Frob24.mul_small (Frob24.mul_small le_rfl ig) um.le
  obtain ⟨Di, hDi⟩ := BPDeep.int_div nδ
  -- the unit `c = t m / 7^{k+1}`
  have h7 : (7 : C7) ^ (k + 1) ≠ 0 := Val7.seven_pow_ne_zero (k + 1)
  obtain ⟨c, hc⟩ : ∃ c : C7, c * (7 : C7) ^ (k + 1) = t * (m : C7) :=
    ⟨t * (m : C7) / (7 : C7) ^ (k + 1), div_mul_cancel₀ _ h7⟩
  have uc : ‖c‖ = 1 := by
    have e := congrArg norm hc
    rw [norm_mul, norm_mul, Val7.norm_seven_pow, ht, um, mul_one] at e
    have e' : ‖c‖ * (7⁻¹ : ℝ) ^ (k + 1) = 1 * (7⁻¹ : ℝ) ^ (k + 1) := by
      rw [one_mul]
      exact e
    exact mul_right_cancel₀ hpos.ne' e'
  have hAc : (A : C7) = c * p := by
    have e : (A : C7) * (7 : C7) ^ (k + 1) = c * p * (7 : C7) ^ (k + 1) := by
      rw [← Val7.cast_factor, ← hA, ← hea]
      linear_combination (-p) * hc
    exact mul_right_cancel₀ h7 e
  have hBc : (Bi : C7) = c * q := by
    have e : (Bi : C7) * (7 : C7) ^ (k + 1) = c * q * (7 : C7) ^ (k + 1) := by
      rw [← Val7.cast_factor, ← hBi, hβC]
      linear_combination (-q) * hc
    exact mul_right_cancel₀ h7 e
  have hDc : (Di : C7) = c * g := by
    have e : (Di : C7) * (7 : C7) ^ (k + 1) = c * g * (7 : C7) ^ (k + 1) := by
      rw [← Val7.cast_factor, ← hDi, ← hed]
      linear_combination (-g) * hc
    exact mul_right_cancel₀ h7 e
  -- the units `W₁`, `W₂`
  have e1 := BPDeep.W1_pow hy0 E1 hA hBi
  have e2 := BPDeep.W2_pow hx0 E2 hBi hDi
  have hU1 : ‖(1 - (x + y - 1) / y) ^ m - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) :=
    (BPDeep.norm_U hm hs1 uy).trans hs
  have hU2 : ‖(1 - (x + y - 1) / x) ^ m - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) :=
    (BPDeep.norm_U hm hs1 ux).trans hs
  have uW1 : ‖x ^ A * y ^ Bi‖ = 1 := by
    rw [norm_mul, Frob24.unit_zpow ux A, Frob24.unit_zpow uy Bi, one_mul]
  have uW2 : ‖x ^ Bi * y ^ Di‖ = 1 := by
    rw [norm_mul, Frob24.unit_zpow ux Bi, Frob24.unit_zpow uy Di, one_mul]
  obtain ⟨w1, v1⟩ := BPDeep.val_seventh uW1 e1 hU1 (hden A Bi)
  obtain ⟨w2, v2⟩ := BPDeep.val_seventh uW2 e2 hU2 (hden Bi Di)
  -- Lemma 24.3
  have hF := Frob24.frob_restriction_val ux uy k hs A Bi Di e1 e2 w1 w2 v1 v2 f hper
  rw [hAc, hBc, hDc] at hF
  have hE : y * (c * p * y - c * q * x) ^ 7 - x * (c * q * y - c * g * x) ^ 7 =
      c ^ 7 * (y * (p * y - q * x) ^ 7 - x * (q * y - g * x) ^ 7) := by ring
  rw [hE, BPDeep.unit_mul (Frob24.unit_pow uc 7)] at hF
  exact hF

set_option maxHeartbeats 2000000 in
/-- **The deep row at a point of `ℂ₇²`.** For the matrix `(tp, 1 + tq; 1 + tq, tg)` with
`‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of the `57` directions, a pole of `C` with
`B/C` integral, a solution `(x, y)` of the Nahm equations with `X, 1 + X, Y, 1 + Y` units and
`Ψ₂ = Ψ₃ = Ψ₄ = 0`: if `0 < ‖D‖ < ‖t‖`, then `(α, β, γ)` is one of the five rank-one
directions, `gX ≡ q` and `‖x + y − 1‖ < ‖t‖` (the deep-entry conclusion: the case
`‖x + y − 1‖ = ‖t‖` needs a unit `L(X)`, and Lemma 24.3 gives `L(X) ≡ 0`). -/
theorem deep_row {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57) (ht0 : t ≠ 0) {k : ℕ}
    (ht : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖p - (α : C7)‖ < 1) (hβ : ‖q - (β : C7)‖ < 1)
    (hγ : ‖g - (γ : C7)‖ < 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1) (iB : ‖τ * B‖ ≤ 1)
    (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hD0 : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0)
    (hdeep : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < ‖t‖) {x y : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) {m : ℕ} (hm : Nat.Coprime 7 m)
    {ea eb ed : ℤ} (hea : t * p * (m : C7) = (ea : C7))
    (heb : (1 + t * q) * (m : C7) = (eb : C7)) (hed : t * g * (m : C7) = (ed : C7))
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ))
    {f : ℕ} (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) :
    (α, β, γ) ∈ rk5 ∧ ‖g * X - q‖ < 1 ∧ ‖x + y - 1‖ < ‖t‖ := by
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htlt : ‖t‖ < 1 := by
    rw [ht]
    exact hlt1
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hα
  have iq : ‖q‖ ≤ 1 := Cen22.int_of_cong hβ
  have ig : ‖g‖ ≤ 1 := Cen22.int_of_cong hγ
  -- the cusp equation and the determinant
  have hcusp := deep_cusp ht0 htlt ip iq ig hC hτ iB hX hX1 hΨ hD0 hdeep
  obtain ⟨hXY1, hdich⟩ := deep_det ht0 htlt ip iq ig hX hY hdeep
  -- the residues
  have sa : ‖t * p‖ < 1 := lt_of_le_of_lt (Frob24.mul_small le_rfl ip) htlt
  have hh : ‖t * p + X‖ = 1 := by
    refine Cen22.unit_of_cong hX ?_
    have e : t * p + X - X = t * p := by ring
    rw [e]
    exact sa
  have hsub : ‖t * p + X - X‖ < 1 := by
    have e : t * p + X - X = t * p := by ring
    rw [e]
    exact sa
  obtain ⟨H, hHd⟩ : ∃ H : k7, H = res (oc X hX.le) := ⟨_, rfl⟩
  have rh : res (oc (t * p + X) hh.le) = H := by
    rw [hHd]
    exact res_eq.mpr hsub
  have rp : res (oc p ip) = (α : k7) := res_nat (z := oc p ip) hα
  have rq : res (oc q iq) = (β : k7) := res_nat (z := oc q iq) hβ
  have rg : res (oc g ig) = (γ : k7) := res_nat (z := oc g ig) hγ
  have H0 : H ≠ 0 := by
    rw [hHd]
    exact res_unit (z := oc X hX.le) hX
  have H1 : 1 + H ≠ 0 := by
    rw [hHd, ← res_one_add hX.le hX1.le]
    exact res_unit (z := oc (1 + X) hX1.le) hX1
  have hFk : (2 * H + 1) * (α : k7) + (H - H ^ 2) * (β : k7) -
      (H ^ 3 + 2 * H ^ 2) * (γ : k7) = 0 := by
    have h := t_cusp (hO := oc (t * p + X) hh.le) (pO := oc p ip) (qO := oc q iq)
      (gO := oc g ig) hcusp
    rw [rh, rp, rq, rg] at h
    exact h
  -- the units `x`, `1 − x`, `y`, `1 − y`
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have u1x : ‖1 - x‖ = 1 := by
    have h := congrArg norm h1X
    rw [norm_mul, hX1, one_mul, norm_one] at h
    exact h
  have u1y : ‖1 - y‖ = 1 := by
    have h := congrArg norm h1Y
    rw [norm_mul, hY1, one_mul, norm_one] at h
    exact h
  have ux : ‖x‖ = 1 := by
    have h := congrArg norm hXx
    rw [norm_mul, hX, u1x, mul_one] at h
    exact h.symm
  have uy : ‖y‖ = 1 := by
    have h := congrArg norm hYy
    rw [norm_mul, hY, u1y, mul_one] at h
    exact h.symm
  have hsXY : x + y - 1 = (X * Y - 1) * ((1 - x) * (1 - y)) := by
    linear_combination (-(Y * (1 - y))) * hXx - x * hYy
  have u11 : ‖(1 - x) * (1 - y)‖ = 1 := by rw [norm_mul, u1x, u1y, one_mul]
  have nsXY : ‖x + y - 1‖ = ‖X * Y - 1‖ := by rw [hsXY, BPDeep.mul_unit u11]
  have hs1 : ‖x + y - 1‖ < 1 := by
    rw [nsXY]
    exact hXY1
  have hML : ((γ : k7) * H - (β : k7) = 0 ∧
      (α : k7) - 2 * (β : k7) * H + (γ : k7) * H ^ 2 = 0) ∧ ‖X * Y - 1‖ < ‖t‖ := by
    rcases hdich with ⟨hσ, hLu⟩ | ⟨hσs, hLs⟩
    · -- `‖XY − 1‖ = ‖t‖`: Lemma 24.3
      have hfr := deep_frob ht0 ht ip iq ig hX hX1 hY hY1 hσ hXx hYy hm hea heb hed E1 E2 hden
        hper
      obtain ⟨xb, hxb⟩ : ∃ xb : k7, xb = res (oc x ux.le) := ⟨_, rfl⟩
      obtain ⟨yb, hyb⟩ : ∃ yb : k7, yb = res (oc y uy.le) := ⟨_, rfl⟩
      have hk : yb * ((α : k7) * yb - (β : k7) * xb) ^ 7 -
          xb * ((β : k7) * yb - (γ : k7) * xb) ^ 7 = 0 := by
        have h := t_frob (xO := oc x ux.le) (yO := oc y uy.le) (pO := oc p ip) (qO := oc q iq)
          (gO := oc g ig) hfr
        rw [rp, rq, rg, ← hxb, ← hyb] at h
        exact h
      -- `ȳ = 1 − x̄`
      have ry : xb + yb - 1 = 0 := by
        have hz : res (oc x ux.le + oc y uy.le - 1) = 0 := Res22.res_small hs1
        rw [RingHom.map_sub res, RingHom.map_add res, RingHom.map_one res, ← hxb, ← hyb] at hz
        exact hz
      -- `H (1 − x̄) = x̄`
      have rX : H * (1 - xb) = xb := by
        have e : oc X hX.le * (1 - oc x ux.le) = oc x ux.le := oc_ext hXx
        have h := congrArg res e
        rw [RingHom.map_mul res, RingHom.map_sub res, RingHom.map_one res, ← hHd, ← hxb] at h
        exact h
      have rv : 1 - xb ≠ 0 := by
        have hz : res (1 - oc x ux.le) ≠ 0 := res_unit u1x
        rw [RingHom.map_sub res, RingHom.map_one res, ← hxb] at hz
        exact hz
      obtain ⟨v, hv⟩ : ∃ v : k7, v = 1 - xb := ⟨_, rfl⟩
      rw [← hv] at rX rv
      have hy' : yb = v := by
        rw [hv]
        linear_combination ry
      have hx' : xb = H * v := rX.symm
      have hN : ((α : k7) - (β : k7) * H) ^ 7 - H * ((β : k7) - (γ : k7) * H) ^ 7 = 0 := by
        rw [hy', hx'] at hk
        have e8 : v ^ 8 * (((α : k7) - (β : k7) * H) ^ 7 -
            H * ((β : k7) - (γ : k7) * H) ^ 7) = 0 := by
          linear_combination hk
        rcases mul_eq_zero.mp e8 with h | h
        · exact absurd h (pow_ne_zero 8 rv)
        · exact h
      -- `L(H) = 0`, but `L(X)` is a unit
      have hL' := (alg_frob hd H0 H1 hFk hN).2
      have hne := t_quad_unit (XO := oc X hX.le) (pO := oc p ip) (qO := oc q iq)
        (gO := oc g ig) hLu
      rw [rp, rq, rg, ← hHd] at hne
      exact absurd hL' hne
    · -- `L(H) = 0`
      have hLk : (α : k7) - 2 * (β : k7) * H + (γ : k7) * H ^ 2 = 0 := by
        have h := t_quad (XO := oc X hX.le) (pO := oc p ip) (qO := oc q iq) (gO := oc g ig) hLs
        rw [rp, rq, rg, ← hHd] at h
        exact h
      exact ⟨⟨alg_cusp (seven_eq_zero (R := k7)) H0 H1 hFk hLk, hLk⟩, hσs⟩
  obtain ⟨⟨hM, hL⟩, hσs⟩ := hML
  refine ⟨alg_dir hd H0 H1 hM hL, ?_, ?_⟩
  · refine t_back (XO := oc X hX.le) (qO := oc q iq) (gO := oc g ig) ?_
    rw [rq, rg, ← hHd]
    exact hM
  · rw [nsXY]
    exact hσs

end Place

/-! ## The statement at an embedding of a number field -/

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **The deep row** (Section 24.6). Let `K` be a number field of degree at most `41`, and
`(x, y) ∈ K²` a solution of the Nahm equations of the matrix `(tp, 1 + tq; 1 + tq, tg)`
(`ea = tpm`, `eb = (1 + tq)m`, `ed = tgm`, `m` prime to `7`) with `X, 1 + X, Y, 1 + Y` global
units, `D ≠ 0` and `λ₂ = λ₃ = λ₄ = 0`, for rational `t, p, q, g, B, C` with
`‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of the `57` directions, a pole of `C` and `B/C`
integral. If an embedding `σ : K → ℚ̄₇` is deep, `‖D‖ < ‖t‖`, then `(α, β, γ)` is one of the
five rank-one directions `(H², H, 1)`, `H = 1, …, 5`, and at `σ`: `gX ≡ q` and
`‖x + y − 1‖ < ‖t‖`. -/
theorem deep_row_emb {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) (hC0 : Cq ≠ 0) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (hτ : ‖(Cq : C7)⁻¹‖ < 1) (iB : ‖(Cq : C7)⁻¹ * (Bq : C7)‖ ≤ 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hdeep : ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖) :
    (α, β, γ) ∈ rk5 ∧ ‖(gq : C7) * emb σ (x / (1 - x)) - (qq : C7)‖ < 1 ∧
      ‖emb σ x + emb σ y - 1‖ < ‖(tq : C7)‖ := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
  have s1 : ∀ z : K, emb σ (1 + z) = 1 + emb σ z :=
    fun z => by rw [map_add (emb σ), map_one (emb σ)]
  have bX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    rw [← s1]
    exact aX1
  have bY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    rw [← s1]
    exact aY1
  have eXx : emb σ (x / (1 - x)) * (1 - emb σ x) = emb σ x := by
    have e := congrArg (emb σ) hXx
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  have eYy : emb σ (y / (1 - y)) * (1 - emb σ y) = emb σ y := by
    have e := congrArg (emb σ) hYy
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  -- the equations at the embedding
  have hD : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y))) =
      hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ)]
    simp only [map_mul, map_add, map_one, map_ratCast]
  have hPsi : ∀ j ∈ [2, 3, 4],
      Psi ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7)) (Bq : C7)
        (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) j = 0 := by
    intro j hj
    have h := congrArg (emb σ) (hl j hj)
    rw [map_lam (emb σ), map_zero (emb σ)] at h
    simp only [map_mul, map_add, map_one, map_ratCast] at h
    unfold Psi
    rw [h, mul_zero]
  -- the rational data
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  have hC : (Cq : C7)⁻¹ * (Cq : C7) = 1 := inv_mul_cancel₀ hCC
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have ht0 : (tq : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ht
    exact absurd ht hpos.ne
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  have hedC : (tq : C7) * (gq : C7) * (m : C7) = (ed : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hD0' : hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) ≠ 0 := by
    rw [← hD]
    exact (map_ne_zero (emb σ)).mpr hD0
  have hdeep' : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ < ‖(tq : C7)‖ := by
    rw [← hD]
    exact hdeep
  have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
    have e := congrArg (emb σ) E1
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  have E2c : (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed := by
    have e := congrArg (emb σ) E2
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  -- denominators of valuations
  have hden : ∀ N1 N2 : ℤ, emb σ x ^ N1 * emb σ y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (emb σ x ^ N1 * emb σ y ^ N2 - 1) = (N : ℝ) := by
    intro N1 N2 h0
    have e : emb σ (x ^ N1 * y ^ N2 - 1) = emb σ x ^ N1 * emb σ y ^ N2 - 1 := by
      simp only [map_sub, map_mul, map_one, map_zpow₀]
    have hw : x ^ N1 * y ^ N2 - 1 ≠ 0 := by
      intro h
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := Ram24.val_denom_emb σ hw
    rw [e] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  -- the period of the residue of `x`
  have uX1 : 1 + x / (1 - x) ≠ 0 ∧ IsIntegral ℤ (1 + x / (1 - x)) ∧
      IsIntegral ℤ (1 + x / (1 - x))⁻¹ := gX1
  have hinv : (1 + x / (1 - x))⁻¹ = 1 - x :=
    mul_left_cancel₀ uX1.1 ((mul_inv_cancel₀ uX1.1).trans h1X1.symm)
  have hi1 : IsIntegral ℤ (1 - x) := by
    rw [← hinv]
    exact uX1.2.2
  have hxi : IsIntegral ℤ x := by
    have e : x = 1 - (1 - x) := by ring
    rw [e]
    exact IsIntegral.sub isIntegral_one hi1
  obtain ⟨f, hper⟩ := Per24.period_emb σ hxi
  exact deep_row hd ht0 ht hα hβ hγ hC hτ iB aX bX1 aY bY1 hPsi hD0' hdeep' eXx eYy hm heaC
    hebC hedC E1c E2c hden hper

end Field

end NahmDR.Ent24
