import NahmDR.BP24Asm
import NahmDR.FP24Red

/-!
# The five flat pairs: the roots of the supports, and the kernels

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.14
("every gcd is a product of distinct linear factors over `𝔽₇`") and Section 24.20 (the kernels),
read in a domain of characteristic `7` (the residue ring of the unit disc).

* `rootChkF_ok` (compiled, one evaluation of the census): every support `S_η` is a nonzero
  constant, linear with a root in `𝔽₇`, or quadratic with nonzero discriminant and two roots in
  `𝔽₇`.
* `root_nat`: a root of a support is the image of a natural number `n < 7`. So the residue of
  `X` at a place of a flat pair is in `𝔽₇`.
* `ker_cases`, `kerAt_of_rows`: if the four rows `L̄ᵢ(η)` vanish at `n ≠ 0, −1, c`, then
  `(c, n) = (2, 4)` or `(4, 2)` (`kerChkF_ok`).
-/

namespace NahmDR

namespace FP

open BP

/-- Every support is a nonzero constant, linear with a root in `𝔽₇`, or quadratic with nonzero
discriminant and two roots in `𝔽₇`. -/
def rootChkF : Bool :=
  [1, 2, 3, 4, 5].all fun c => dirsB.all fun η =>
    let S := (suppOfF c η).1.2.2.2
    (S == [S.getD 0 0] && S.getD 0 0 % 7 != 0) ||
      (S == [S.getD 0 0, S.getD 1 0] && S.getD 1 0 % 7 != 0 &&
        (List.range 7).any fun r => feval S r == 0) ||
      (S == [S.getD 0 0, S.getD 1 0, S.getD 2 0] &&
        (S.getD 1 0 * S.getD 1 0 + 3 * (S.getD 0 0 * S.getD 2 0)) % 7 != 0 &&
        (List.range 7).any fun r => (List.range 7).any fun r' =>
          r != r' && feval S r == 0 && feval S r' == 0)

theorem rootChkF_ok : rootChkF = true := by
  native_decide

end FP

end NahmDR

namespace NahmDR.FP

open NahmDR.BP

set_option linter.unusedSectionVars false

section Roots

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

/-- The value modulo `7` at a natural number, in the ring. -/
theorem cast_feval (n : ℕ) : ∀ p : List ℕ, ((feval p n : ℕ) : R) = fev p (n : R)
  | [] => by
    show ((0 : ℕ) : R) = fev [] (n : R)
    rw [Nat.cast_zero, fev_nil]
  | a :: p => by
    show (((a + n * feval p n) % 7 : ℕ) : R) = fev (a :: p) (n : R)
    rw [cast_mod7, Nat.cast_add, Nat.cast_mul, cast_feval n p, fev_cons]

theorem feval_lt (p : List ℕ) (n : ℕ) : feval p n < 7 := by
  cases p with
  | nil =>
    show (0 : ℕ) < 7
    norm_num
  | cons a p =>
    show (a + n * feval p n) % 7 < 7
    exact Nat.mod_lt _ (by norm_num)

theorem feval_eq_zero {p : List ℕ} {n : ℕ} (h : fev p (n : R) = 0) : feval p n = 0 := by
  rw [← cast_feval] at h
  have h1 := cast_mod_zero h
  have h2 := feval_lt p n
  omega

/-- Natural numbers below `7` are distinct in the ring. -/
theorem cast_inj_lt {a b : ℕ} (ha : a < 7) (hb : b < 7) (h : (a : R) = (b : R)) : a = b := by
  rcases le_total a b with hab | hab
  · have e : ((b - a : ℕ) : R) = 0 := by rw [Nat.cast_sub hab, h, sub_self]
    have h1 := cast_mod_zero e
    omega
  · have e : ((a - b : ℕ) : R) = 0 := by rw [Nat.cast_sub hab, h, sub_self]
    have h1 := cast_mod_zero e
    omega

/-- **A root of a support is in `𝔽₇`.** -/
theorem root_nat {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {η : List ℕ} (hη : η ∈ dirsB) {x : R}
    (hS : fev (suppOfF z η).1.2.2.2 x = 0) : ∃ n : ℕ, n < 7 ∧ x = (n : R) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp rootChkF_ok z hz) η hη
  dsimp only at h
  generalize (suppOfF z η).1.2.2.2 = S at h hS
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with (⟨e, h0⟩ | ⟨⟨e, h1⟩, hany⟩) | ⟨⟨e, hd⟩, hany⟩
  · -- a nonzero constant has no root
    exfalso
    generalize S.getD 0 0 = s0 at e h0
    subst e
    rw [fev1] at hS
    exact cast_ne_zero_of h0 hS
  · -- linear: the root in `𝔽₇`
    generalize S.getD 0 0 = s0 at e
    generalize S.getD 1 0 = s1 at e h1
    subst e
    obtain ⟨r, hr, hr0⟩ := List.any_eq_true.mp hany
    have hr7 : r < 7 := List.mem_range.mp hr
    have hr1 : feval [s0, s1] r = 0 := eq_of_beq hr0
    have hroot : fev [s0, s1] (r : R) = 0 := by
      rw [← cast_feval, hr1, Nat.cast_zero]
    exact ⟨r, hr7, lin_root_unique h1 hS hroot⟩
  · -- quadratic: the two roots in `𝔽₇`
    generalize S.getD 0 0 = s0 at e hd
    generalize S.getD 1 0 = s1 at e hd
    generalize S.getD 2 0 = s2 at e hd
    subst e
    obtain ⟨r, hr, hany'⟩ := List.any_eq_true.mp hany
    obtain ⟨r', hr', hrr⟩ := List.any_eq_true.mp hany'
    have hr7 : r < 7 := List.mem_range.mp hr
    have hr7' : r' < 7 := List.mem_range.mp hr'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrr
    obtain ⟨⟨hne, f0⟩, f0'⟩ := hrr
    have hroot : fev [s0, s1, s2] (r : R) = 0 := by
      rw [← cast_feval, f0, Nat.cast_zero]
    have hroot' : fev [s0, s1, s2] (r' : R) = 0 := by
      rw [← cast_feval, f0', Nat.cast_zero]
    have hcne : (r : R) ≠ (r' : R) := fun hc => hne (cast_inj_lt hr7 hr7' hc)
    by_contra hcon
    have hx1 : (r : R) ≠ x := fun hc => hcon ⟨r, hr7, hc.symm⟩
    have hx2 : (r' : R) ≠ x := fun hc => hcon ⟨r', hr7', hc.symm⟩
    exact quad_three hd hroot hroot' hS hcne hx1 hx2

/-- The four rows vanish at `n` in the ring: the kernel condition of the check. -/
theorem kerAt_of_rows {z : ℕ} {η : List ℕ} {n : ℕ}
    (h : ∀ i, i < 4 → fev (rowLF z i η) (n : R) = 0) : kerAt z n η = true := by
  unfold kerAt
  refine List.all_eq_true.mpr fun i hi => ?_
  have e := feval_eq_zero (R := R) (h i (List.mem_range.mp hi))
  exact beq_iff_eq.mpr e

end Roots

/-- **The kernels of Section 24.20**: the rows `L̄ᵢ(η)` vanish at `n ≠ 0, −1, c` only for
`(c, n) = (2, 4)` and `(4, 2)`. -/
theorem ker_cases {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {η : List ℕ} (hη : η ∈ dirsB) {n : ℕ}
    (hn : n < 7) (h0 : n ≠ 0) (h6 : n ≠ 6) (hnz : n ≠ z) (hk : kerAt z n η = true) :
    (z = 2 ∧ n = 4) ∨ (z = 4 ∧ n = 2) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp kerChkF_ok z hz) n (List.mem_range.mpr hn)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact absurd h h0
  · exact absurd h h6
  · exact absurd h hnz
  · have h2 := List.all_eq_true.mp h η hη
    simp only [hk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2
    rcases h2 with ⟨⟨a, b⟩, -⟩ | ⟨⟨a, b⟩, -⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩

end NahmDR.FP
