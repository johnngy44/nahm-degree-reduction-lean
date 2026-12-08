import NahmDR.BP24Census

/-!
# The boundary pairs: the census at a residue

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18. The
census of `BP24Census.lean` is a computation with lists of coefficients modulo `7`. Here such a
list is evaluated in any domain of characteristic `7` (`fev`; the residue ring `k7` is one), the
list operations are shown to be the ring operations, and the census becomes a statement about
roots:

* `wedges_zero`: if the reduced rows `n̄ᵢ w + L̄ᵢ(η)` vanish at `x` for `i = 0, …, 3`, so do the six
  wedges;
* `census_root`: if the wedges vanish at `x ≠ 0, −1`, then `x` is a root of the support `S_η`;
* `colN0_ne`: the normal derivative `n̄₀` (`3x`, resp. `3x(1 + x)⁴`) does not vanish at
  `x ≠ 0, −1`.
-/

noncomputable section

namespace NahmDR.BP

section Fev

variable {R : Type*} [CommRing R] [CharP R 7]

/-- A list of coefficients modulo `7`, evaluated at `x`. -/
def fev (p : List ℕ) (x : R) : R := p.foldr (fun (a : ℕ) (acc : R) => (a : R) + x * acc) 0

theorem fev_nil (x : R) : fev [] x = 0 := rfl

theorem fev_cons (a : ℕ) (p : List ℕ) (x : R) : fev (a :: p) x = (a : R) + x * fev p x := rfl

theorem seven_eq_zero : (7 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 7

theorem cast_mod7 (n : ℕ) : ((n % 7 : ℕ) : R) = (n : R) := by
  conv_rhs => rw [← Nat.mod_add_div n 7]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, seven_eq_zero, zero_mul, add_zero]

theorem fev_append (x : R) : ∀ A B : List ℕ, fev (A ++ B) x = fev A x + x ^ A.length * fev B x
  | [], B => by simp [fev_nil]
  | a :: A, B => by
    rw [List.cons_append, fev_cons, fev_cons, fev_append x A B, List.length_cons, pow_succ]
    ring

theorem fev_replicate0 (x : R) : ∀ k : ℕ, fev (List.replicate k 0) x = 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, fev_cons, fev_replicate0 x k, Nat.cast_zero]; ring

theorem fnorm_spec (p : List ℕ) : ∃ k, p = fnorm p ++ List.replicate k 0 := by
  obtain ⟨T, hT⟩ : ∃ T, T = p.reverse.takeWhile (· == 0) := ⟨_, rfl⟩
  have hz : T = List.replicate T.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    rw [hT] at hb
    have := List.mem_takeWhile_imp hb
    simpa using this
  have h : T ++ p.reverse.dropWhile (· == 0) = p.reverse := by
    rw [hT]
    simp
  refine ⟨T.length, ?_⟩
  unfold fnorm
  calc p = p.reverse.reverse := (List.reverse_reverse p).symm
    _ = (T ++ p.reverse.dropWhile (· == 0)).reverse := by rw [h]
    _ = (p.reverse.dropWhile (· == 0)).reverse ++ T.reverse := by rw [List.reverse_append]
    _ = _ := by
      conv_lhs => rw [hz]
      rw [List.reverse_replicate]

theorem fev_fnorm (p : List ℕ) (x : R) : fev (fnorm p) x = fev p x := by
  obtain ⟨k, hk⟩ := fnorm_spec p
  calc fev (fnorm p) x = fev (fnorm p) x + x ^ (fnorm p).length * fev (List.replicate k 0) x := by
        rw [fev_replicate0, mul_zero, add_zero]
    _ = fev (fnorm p ++ List.replicate k 0) x := (fev_append x _ _).symm
    _ = fev p x := by rw [← hk]

theorem fev_faddAux (x : R) : ∀ p q : List ℕ, fev (faddAux p q) x = fev p x + fev q x
  | [], q => by
    cases q <;> simp [faddAux, fev_nil]
  | a :: p, [] => by
    show fev (a :: p) x = fev (a :: p) x + fev [] x
    rw [fev_nil, add_zero]
  | a :: p, b :: q => by
    show fev (((a + b) % 7) :: faddAux p q) x = _
    rw [fev_cons, fev_cons, fev_cons, fev_faddAux x p q, cast_mod7, Nat.cast_add]
    ring

theorem fev_fadd (p q : List ℕ) (x : R) : fev (fadd p q) x = fev p x + fev q x := by
  rw [fadd, fev_fnorm, fev_faddAux]

theorem fev_map_scale (c : ℕ) (x : R) :
    ∀ p : List ℕ, fev (p.map fun a => (c * a) % 7) x = (c : R) * fev p x
  | [] => by simp [fev_nil]
  | a :: p => by
    rw [List.map_cons, fev_cons, fev_cons, fev_map_scale c x p, cast_mod7, Nat.cast_mul]
    ring

theorem fev_fscale (c : ℕ) (p : List ℕ) (x : R) : fev (fscale c p) x = (c : R) * fev p x := by
  rw [fscale, fev_fnorm, fev_map_scale]

theorem fev_fneg (x : R) : ∀ p : List ℕ, fev (fneg p) x = -fev p x
  | [] => by simp [fneg, fev_nil]
  | a :: p => by
    have ih := fev_fneg x p
    unfold fneg at ih ⊢
    rw [List.map_cons, fev_cons, fev_cons, ih, cast_mod7,
      Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt a (by norm_num))), cast_mod7, Nat.cast_ofNat,
      seven_eq_zero]
    ring

theorem fev_fsub (p q : List ℕ) (x : R) : fev (fsub p q) x = fev p x - fev q x := by
  rw [fsub, fev_fadd, fev_fneg]
  ring

theorem fev_fmul (x : R) : ∀ p q : List ℕ, fev (fmul p q) x = fev p x * fev q x
  | [], q => by
    show fev [] x = fev [] x * fev q x
    rw [fev_nil, zero_mul]
  | a :: p, q => by
    show fev (fadd (fscale a q) (fnorm (0 :: fmul p q))) x = _
    rw [fev_fadd, fev_fscale, fev_fnorm, fev_cons, fev_fmul x p q, fev_cons, Nat.cast_zero]
    ring

theorem fev_combo_zero (x : R) : ∀ (c W : List (List ℕ)), (∀ w ∈ W, fev w x = 0) →
    fev (combo c W) x = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => by unfold combo; simp [fev_nil]
  | a :: c, w :: W, h => by
    have ih := fev_combo_zero x c W fun v hv => h v (List.mem_cons_of_mem _ hv)
    unfold combo at ih ⊢
    rw [List.zipWith_cons_cons, List.foldr_cons, fev_fadd, fev_fmul, ih,
      h w (by simp), mul_zero, add_zero]

theorem fev_xpow (a : ℕ) (x : R) : fev (List.replicate a 0 ++ [1]) x = x ^ a := by
  rw [fev_append, fev_replicate0, List.length_replicate, fev_cons, fev_nil, Nat.cast_one]
  ring

theorem fev_fpowX1 (x : R) : ∀ b : ℕ, fev (fpowX1 b) x = (1 + x) ^ b
  | 0 => by
    show fev [1] x = _
    rw [fev_cons, fev_nil, Nat.cast_one, pow_zero]
    ring
  | b + 1 => by
    show fev (fmul [1, 1] (fpowX1 b)) x = _
    rw [fev_fmul, fev_fpowX1 x b, fev_cons, fev_cons, fev_nil, Nat.cast_one, pow_succ]
    ring

end Fev

/-! ## The census at a residue -/

section Census

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

/-- **The wedges vanish** where the reduced rows have a common solution `w`. -/
theorem wedges_zero {z : ℕ} {η : List ℕ} {x w : R}
    (hrow : ∀ i, i < 4 → fev (colN z i) x * w + fev (rowL z i η) x = 0) :
    ∀ W ∈ wedges z η, fev W x = 0 := by
  have key : ∀ i j, i < 4 → j < 4 → fev (fsub (fmul (colN z i) (rowL z j η))
      (fmul (colN z j) (rowL z i η))) x = 0 := by
    intro i j hi hj
    rw [fev_fsub, fev_fmul, fev_fmul]
    linear_combination (fev (colN z i) x) * hrow j hj - (fev (colN z j) x) * hrow i hi
  have hp : ∀ ij ∈ pairsB, ij.1 < 4 ∧ ij.2 < 4 := by decide
  intro W hW
  unfold wedges at hW
  obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hW
  exact key ij.1 ij.2 (hp ij hij).1 (hp ij hij).2

/-- **The census at a residue.** If the six wedges of a direction vanish at `x ≠ 0, −1`, then
`x` is a root of the support of the direction. -/
theorem census_root {z : ℕ} (hz : z = 0 ∨ z = 1) {η : List ℕ} (hη : η ∈ dirsB) {x : R}
    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hW : ∀ W ∈ wedges z η, fev W x = 0) :
    fev (suppOf z η).1.2.2 x = 0 := by
  have hc := censusChk_ok
  unfold censusChk at hc
  simp only [Bool.and_eq_true] at hc
  have hz' := List.all_eq_true.mp hc.2 z (by rcases hz with rfl | rfl <;> simp)
  simp only [Bool.and_eq_true] at hz'
  have hok := List.all_eq_true.mp hz'.1.2 η hη
  unfold suppOf at hok ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  dsimp only
  obtain ⟨⟨⟨h1, -⟩, h3⟩, -⟩ := hok
  have e1 := congrArg (fun p => fev p x) h1
  have e3 := congrArg (fun p => fev p x) h3
  simp only [fev_fnorm, fev_fmul, fev_xpow, fev_fpowX1] at e1 e3
  rw [fev_combo_zero x _ _ hW] at e1
  rw [← e1] at e3
  rcases mul_eq_zero.mp e3 with h | h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hx0
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (pow_eq_zero_iff'.mp h').1 hx1
    · exact h'

theorem three_ne_zero' : (3 : R) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : R) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff R 7] at h'
  norm_num at h'

/-- **The normal derivative `n̄₀` does not vanish** at `x ≠ 0, −1`. -/
theorem colN0_ne {z : ℕ} (hz : z = 0 ∨ z = 1) {x : R} (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    fev (colN z 0) x ≠ 0 := by
  rcases hz with rfl | rfl
  · have e : colN 0 0 = [0, 3] := by native_decide
    rw [e, fev_cons, fev_cons, fev_nil, Nat.cast_zero, Nat.cast_ofNat]
    intro h
    have : (3 : R) * x = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h3 | h3
    · exact three_ne_zero' h3
    · exact hx0 h3
  · have e : colN 1 0 = [0, 3, 5, 4, 5, 3] := by native_decide
    rw [e]
    simp only [fev_cons, fev_nil, Nat.cast_zero, Nat.cast_ofNat]
    intro h
    have h7 : (7 : R) = 0 := seven_eq_zero
    have : (3 : R) * (x * (1 + x) ^ 4) = 0 := by
      linear_combination h + (x ^ 2 + 2 * x ^ 3 + x ^ 4) * h7
    rcases mul_eq_zero.mp this with h3 | h3
    · exact three_ne_zero' h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact hx0 h4
      · exact hx1 (pow_eq_zero_iff'.mp h4).1

end Census

end NahmDR.BP
