import NahmDR.BP24Red
import NahmDR.FP24Census

/-!
# The five flat pairs: the census at a residue

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14. The census of `FP24Census.lean` (`censusChkF_ok`), read in a domain of characteristic `7`
(the residue ring of the unit disc), as in `BP24Red.lean` for the boundary pairs.

* `wedges_zero`: where the four reduced rows `n̄ᵢ(x) w + L̄ᵢ(η)(x) = 0` have a common solution
  `w`, the six wedges of the direction `η` vanish at `x`.
* `census_root`: if the six wedges of a direction vanish at `x ≠ 0, −1, c`, then `x` is a root of
  the support of the direction.
* `colN0_eq`, `colN0_ne`: the normal derivative is `n̄₀ = 3 x (x − c)⁴`; it does not vanish at
  `x ≠ 0, c`.
-/

namespace NahmDR.FP

open NahmDR.BP

theorem mem_five {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) :
    z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  rcases List.mem_cons.mp hz with h | hz
  · exact Or.inl h
  rcases List.mem_cons.mp hz with h | hz
  · exact Or.inr (Or.inl h)
  rcases List.mem_cons.mp hz with h | hz
  · exact Or.inr (Or.inr (Or.inl h))
  rcases List.mem_cons.mp hz with h | hz
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hz))))

section Fev

variable {R : Type*} [CommRing R] [CharP R 7]

theorem cast_linXc (c : ℕ) : (((7 - c % 7) % 7 : ℕ) : R) = -(c : R) := by
  have h : c % 7 ≤ 7 := (Nat.mod_lt c (by norm_num)).le
  have h7 : ((7 : ℕ) : R) = 0 := CharP.cast_eq_zero R 7
  rw [cast_mod7 (7 - c % 7), Nat.cast_sub h, cast_mod7 c, h7, zero_sub]

theorem fev_linXc (c : ℕ) (x : R) : fev (linXc c) x = x - (c : R) := by
  show fev [(7 - c % 7) % 7, 1] x = _
  rw [fev_cons, fev_cons, fev_nil, cast_linXc, Nat.cast_one]
  ring

theorem fev_fpowXc (c : ℕ) (x : R) : ∀ b : ℕ, fev (fpowXc c b) x = (x - (c : R)) ^ b
  | 0 => by
    show fev [1] x = _
    rw [fev_cons, fev_nil, Nat.cast_one, pow_zero]
    ring
  | b + 1 => by
    show fev (fmul (linXc c) (fpowXc c b)) x = _
    rw [fev_fmul, fev_fpowXc c x b, fev_linXc, pow_succ]
    ring

/-- **The wedges vanish** where the reduced rows have a common solution `w`. -/
theorem wedges_zero {z : ℕ} {η : List ℕ} {x w : R}
    (hrow : ∀ i, i < 4 → fev (colNF z i) x * w + fev (rowLF z i η) x = 0) :
    ∀ W ∈ wedgesF z η, fev W x = 0 := by
  have key : ∀ i j, i < 4 → j < 4 → fev (fsub (fmul (colNF z i) (rowLF z j η))
      (fmul (colNF z j) (rowLF z i η))) x = 0 := by
    intro i j hi hj
    rw [fev_fsub, fev_fmul, fev_fmul]
    linear_combination (fev (colNF z i) x) * hrow j hj - (fev (colNF z j) x) * hrow i hi
  have hp : ∀ ij ∈ pairsB, ij.1 < 4 ∧ ij.2 < 4 := by decide
  intro W hW
  unfold wedgesF at hW
  obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hW
  exact key ij.1 ij.2 (hp ij hij).1 (hp ij hij).2

/-- **The normal derivative** `n̄₀ = 3 x (x − c)⁴`. -/
theorem colN0_eq {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) (x : R) :
    fev (colNF z 0) x = 3 * (x * (x - (z : R)) ^ 4) := by
  have h7 : (7 : R) = 0 := seven_eq_zero
  rcases mem_five hz with rfl | rfl | rfl | rfl | rfl
  · have e : colNF 1 0 = [0, 3, 2, 4, 2, 3] := by native_decide
    rw [e]
    simp only [fev_cons, fev_nil, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one]
    linear_combination (2 * x ^ 2 - 2 * x ^ 3 + 2 * x ^ 4) * h7
  · have e : colNF 2 0 = [0, 6, 2, 2, 4, 3] := by native_decide
    rw [e]
    simp only [fev_cons, fev_nil, Nat.cast_zero, Nat.cast_ofNat]
    linear_combination (-6 * x + 14 * x ^ 2 - 10 * x ^ 3 + 4 * x ^ 4) * h7
  · have e : colNF 3 0 = [0, 5, 5, 1, 6, 3] := by native_decide
    rw [e]
    simp only [fev_cons, fev_nil, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one]
    linear_combination (-34 * x + 47 * x ^ 2 - 23 * x ^ 3 + 6 * x ^ 4) * h7
  · have e : colNF 4 0 = [0, 5, 2, 1, 1, 3] := by native_decide
    rw [e]
    simp only [fev_cons, fev_nil, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one]
    linear_combination (-109 * x + 110 * x ^ 2 - 41 * x ^ 3 + 7 * x ^ 4) * h7
  · have e : colNF 5 0 = [0, 6, 5, 2, 3, 3] := by native_decide
    rw [e]
    simp only [fev_cons, fev_nil, Nat.cast_zero, Nat.cast_ofNat]
    linear_combination (-267 * x + 215 * x ^ 2 - 64 * x ^ 3 + 9 * x ^ 4) * h7

end Fev

/-! ## The census at a residue -/

section Census

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

/-- **The census at a residue.** If the six wedges of a direction vanish at `x ≠ 0, −1, c`, then
`x` is a root of the support of the direction. -/
theorem census_root {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {η : List ℕ} (hη : η ∈ dirsB) {x : R}
    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hxz : x - (z : R) ≠ 0)
    (hW : ∀ W ∈ wedgesF z η, fev W x = 0) : fev (suppOfF z η).1.2.2.2 x = 0 := by
  have hc := censusChkF_ok
  unfold censusChkF at hc
  have hz' := List.all_eq_true.mp hc z hz
  simp only [Bool.and_eq_true] at hz'
  have hok := List.all_eq_true.mp hz'.1.2 η hη
  unfold suppOfF at hok ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  dsimp only
  obtain ⟨⟨⟨h1, -⟩, h3⟩, -⟩ := hok
  have e1 := congrArg (fun p => fev p x) h1
  have e3 := congrArg (fun p => fev p x) h3
  simp only [fev_fnorm, fev_fmul, fev_xpow, fev_fpowX1, fev_fpowXc] at e1 e3
  rw [fev_combo_zero x _ _ hW] at e1
  rw [← e1] at e3
  rcases mul_eq_zero.mp e3 with h | h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hx0
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (pow_eq_zero_iff'.mp h').1 hx1
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd (pow_eq_zero_iff'.mp h'').1 hxz
      · exact h''

/-- **The normal derivative `n̄₀` does not vanish** at `x ≠ 0, c`. -/
theorem colN0_ne {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {x : R} (hx0 : x ≠ 0)
    (hxz : x - (z : R) ≠ 0) : fev (colNF z 0) x ≠ 0 := by
  rw [colN0_eq hz]
  exact mul_ne_zero BP.three_ne_zero' (mul_ne_zero hx0 (pow_ne_zero _ hxz))

end Census

end NahmDR.FP
