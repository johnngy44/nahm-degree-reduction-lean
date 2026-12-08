import NahmDR.FPoly

/-!
# Bivariate polynomials over `𝔽₇` and their values (the determinant-unit census)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13.
The determinant-unit census eliminates `Y` from the reduced equations of a fibre. This file
provides the arithmetic and its semantics.

* `ftr` (trim), `fmodBy` (a remainder: whatever multiples of `q` are subtracted, the difference is
  a multiple of `q`, `fmodBy_spec`), `ev1 φ x p` (the value at `x` in a ring `K` with
  `φ : 𝔽₇ → K`).
* `BP = List FP`: polynomials in `Y` with coefficients in `𝔽₇[X]` (`[c₀, c₁, …]`, `cⱼ` the
  coefficient of `Yʲ`), with `badd`, `bscale`, `bsub`, `bshift`, `bmul`, `bpow`, `bred` (the
  coefficients modulo `m`), `btr` (trim); their values `ev2 φ x y` (`ev2_badd`, …,
  `ev2_bred`: at a root `x` of `m` the reduction does not change the value).
* `fib φ x A ∈ K[Y]`: the polynomial `A(x, Y)`, for counting roots.
-/

namespace NahmDR

namespace BPoly

open Polynomial FPoly

/-! ## Univariate helpers -/

/-- Drop the trailing zero coefficients. -/
def ftr : FP → FP
  | [] => []
  | a :: l =>
    let t := ftr l
    if t = [] ∧ a = 0 then [] else a :: t

/-- Leading coefficient of the trimmed list. -/
def flc (p : FP) : ZMod 7 := (ftr p).getLastD 0

theorem toPoly_ftr : ∀ p : FP, toPoly (ftr p) = toPoly p
  | [] => rfl
  | a :: l => by
    have ih := toPoly_ftr l
    simp only [ftr]
    split_ifs with h
    · rw [toPoly_cons, h.2, ← ih, h.1]
      simp
    · rw [toPoly_cons, toPoly_cons, ih]

theorem toPoly_fshift (k : ℕ) (p : FP) : toPoly (fshift k p) = X ^ k * toPoly p := by
  induction k with
  | zero => simp [fshift]
  | succ k ih =>
    have e : fshift (k + 1) p = 0 :: fshift k p := rfl
    rw [e, toPoly_cons, ih, map_zero, zero_add, pow_succ]
    ring

/-- A remainder of `p` modulo `q` (the leading terms are cancelled while possible). -/
def fmodBy (q : FP) : ℕ → FP → FP
  | 0, p => ftr p
  | n + 1, p =>
    let p' := ftr p
    let q' := ftr q
    if q'.length = 0 ∨ p'.length < q'.length then p'
    else fmodBy q n (fsub p' (fshift (p'.length - q'.length)
      (fsmul (flc p' * finv (flc q')) q')))

/-- `p mod q`. -/
def fmd (p q : FP) : FP := fmodBy q (p.length + 1) p

theorem fmodBy_spec (q : FP) : ∀ (n : ℕ) (p : FP),
    ∃ Q : (ZMod 7)[X], toPoly p = toPoly q * Q + toPoly (fmodBy q n p)
  | 0, p => ⟨0, by rw [fmodBy, toPoly_ftr]; ring⟩
  | n + 1, p => by
    simp only [fmodBy]
    split_ifs with h
    · exact ⟨0, by rw [toPoly_ftr]; ring⟩
    · obtain ⟨Q, hQ⟩ := fmodBy_spec q n (fsub (ftr p) (fshift ((ftr p).length - (ftr q).length)
        (fsmul (flc (ftr p) * finv (flc (ftr q))) (ftr q))))
      refine ⟨Q + X ^ ((ftr p).length - (ftr q).length) *
        C (flc (ftr p) * finv (flc (ftr q))), ?_⟩
      rw [toPoly_fsub, toPoly_fshift, toPoly_fsmul, toPoly_ftr, toPoly_ftr] at hQ
      linear_combination hQ

theorem fmd_spec (p q : FP) : ∃ Q : (ZMod 7)[X], toPoly p = toPoly q * Q + toPoly (fmd p q) :=
  fmodBy_spec q _ p

/-- `q` divides `p` when the remainder vanishes. -/
theorem dvd_of_fmd {p q : FP} (h : fzero (fmd p q) = true) : toPoly q ∣ toPoly p := by
  obtain ⟨Q, hQ⟩ := fmd_spec p q
  rw [toPoly_eq_zero_of_fzero _ h, add_zero] at hQ
  exact ⟨Q, hQ⟩

/-! ## Values of univariate polynomials -/

section Eval

variable {K : Type*} [CommRing K] (φ : ZMod 7 →+* K) (x : K)

/-- The value `p(x)`. -/
noncomputable def ev1 (p : FP) : K := (toPoly p).eval₂ φ x

@[simp] theorem ev1_nil : ev1 φ x [] = 0 := by simp [ev1]

theorem ev1_cons (a : ZMod 7) (l : FP) : ev1 φ x (a :: l) = φ a + x * ev1 φ x l := by
  simp only [ev1, toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]

theorem ev1_fadd (p q : FP) : ev1 φ x (fadd p q) = ev1 φ x p + ev1 φ x q := by
  simp only [ev1, toPoly_fadd, eval₂_add]

theorem ev1_fsmul (c : ZMod 7) (p : FP) : ev1 φ x (fsmul c p) = φ c * ev1 φ x p := by
  simp only [ev1, toPoly_fsmul, eval₂_mul, eval₂_C]

theorem ev1_fsub (p q : FP) : ev1 φ x (fsub p q) = ev1 φ x p - ev1 φ x q := by
  simp only [ev1, toPoly_fsub, eval₂_sub]

theorem ev1_fmul (p q : FP) : ev1 φ x (fmul p q) = ev1 φ x p * ev1 φ x q := by
  simp only [ev1, toPoly_fmul, eval₂_mul]

theorem ev1_fpow (p : FP) (k : ℕ) : ev1 φ x (fpow p k) = ev1 φ x p ^ k := by
  simp only [ev1, toPoly_fpow, eval₂_pow]

theorem ev1_ftr (p : FP) : ev1 φ x (ftr p) = ev1 φ x p := by
  simp only [ev1, toPoly_ftr]

theorem ev1_fshift (k : ℕ) (p : FP) : ev1 φ x (fshift k p) = x ^ k * ev1 φ x p := by
  simp only [ev1, toPoly_fshift, eval₂_mul, eval₂_X_pow]

theorem ev1_of_fzero {p : FP} (h : fzero p = true) : ev1 φ x p = 0 := by
  rw [ev1, toPoly_eq_zero_of_fzero p h, eval₂_zero]

theorem ev1_of_feq {p q : FP} (h : feq p q = true) : ev1 φ x p = ev1 φ x q := by
  rw [ev1, ev1, toPoly_eq_of_feq h]

/-- At a root of `q`, a remainder modulo `q` has the same value. -/
theorem ev1_fmodBy {q : FP} (hq : ev1 φ x q = 0) (n : ℕ) (p : FP) :
    ev1 φ x (fmodBy q n p) = ev1 φ x p := by
  obtain ⟨Q, hQ⟩ := fmodBy_spec q n p
  have e := congrArg (fun P => P.eval₂ φ x) hQ
  simp only [eval₂_add, eval₂_mul] at e
  rw [ev1] at hq
  rw [ev1, ev1, e, hq, zero_mul, zero_add]

theorem ev1_fmd {q : FP} (hq : ev1 φ x q = 0) (p : FP) : ev1 φ x (fmd p q) = ev1 φ x p :=
  ev1_fmodBy φ x hq _ p

/-- A multiple of `q` vanishes at a root of `q`. -/
theorem ev1_zero_of_fmd {p q : FP} (h : fzero (fmd p q) = true) (hq : ev1 φ x q = 0) :
    ev1 φ x p = 0 := by
  rw [← ev1_fmd φ x hq p, ev1_of_fzero φ x h]

end Eval

/-! ## Bivariate polynomials -/

/-- `[c₀, c₁, …]` stands for `∑ cⱼ(X) Yʲ`. -/
abbrev BP := List FP

def badd : BP → BP → BP
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => fadd a b :: badd A B

def bscale (c : FP) : BP → BP
  | [] => []
  | a :: A => fmul c a :: bscale c A

def bsub (A B : BP) : BP := badd A (bscale [-1] B)

def bshift (k : ℕ) (A : BP) : BP := List.replicate k [] ++ A

def bmul : BP → BP → BP
  | [], _ => []
  | a :: A, B => badd (bscale a B) ([] :: bmul A B)

def bpow (A : BP) : ℕ → BP
  | 0 => [[1]]
  | k + 1 => bmul (bpow A k) A

/-- The coefficients modulo `m`. -/
def bred (m : FP) (A : BP) : BP := A.map fun c => fmd c m

/-- Drop the trailing zero coefficients. -/
def btr : BP → BP
  | [] => []
  | a :: l =>
    let t := btr l
    if t = [] ∧ fzero a = true then [] else a :: t

/-- All coefficients vanish. -/
def bzero (A : BP) : Bool := A.all fzero

/-- `∂/∂Y`. -/
def bderiv : BP → BP
  | [] => []
  | _ :: l => (List.range l.length).zipWith (fun k c => fsmul ((k + 1 : ℕ) : ZMod 7) c) l

section Eval2

variable {K : Type*} [CommRing K] (φ : ZMod 7 →+* K) (x y : K)

/-- The value `A(x, y)`. -/
noncomputable def ev2 : BP → K
  | [] => 0
  | c :: l => ev1 φ x c + y * ev2 l

@[simp] theorem ev2_nil : ev2 φ x y [] = 0 := rfl

theorem ev2_cons (c : FP) (l : BP) : ev2 φ x y (c :: l) = ev1 φ x c + y * ev2 φ x y l := rfl

theorem ev2_badd (A B : BP) : ev2 φ x y (badd A B) = ev2 φ x y A + ev2 φ x y B := by
  induction A generalizing B with
  | nil => simp [badd]
  | cons a A ih =>
    cases B with
    | nil => simp [badd]
    | cons b B =>
      simp only [badd, ev2_cons, ev1_fadd, ih]
      ring

theorem ev2_bscale (c : FP) (A : BP) : ev2 φ x y (bscale c A) = ev1 φ x c * ev2 φ x y A := by
  induction A with
  | nil => simp [bscale]
  | cons a A ih =>
    simp only [bscale, ev2_cons, ev1_fmul, ih]
    ring

theorem ev1_neg_one : ev1 φ x [-1] = -1 := by
  rw [ev1_cons, ev1_nil, map_neg, map_one]
  ring

theorem ev2_bsub (A B : BP) : ev2 φ x y (bsub A B) = ev2 φ x y A - ev2 φ x y B := by
  rw [bsub, ev2_badd, ev2_bscale, ev1_neg_one]
  ring

theorem ev2_bshift (k : ℕ) (A : BP) : ev2 φ x y (bshift k A) = y ^ k * ev2 φ x y A := by
  induction k with
  | zero => simp [bshift]
  | succ k ih =>
    have e : bshift (k + 1) A = [] :: bshift k A := rfl
    rw [e, ev2_cons, ih, ev1_nil, pow_succ]
    ring

theorem ev2_bmul (A B : BP) : ev2 φ x y (bmul A B) = ev2 φ x y A * ev2 φ x y B := by
  induction A with
  | nil => simp [bmul]
  | cons a A ih =>
    simp only [bmul, ev2_badd, ev2_bscale, ev2_cons, ev1_nil, ih]
    ring

theorem ev2_bpow (A : BP) (k : ℕ) : ev2 φ x y (bpow A k) = ev2 φ x y A ^ k := by
  induction k with
  | zero =>
    simp only [bpow, ev2_cons, ev2_nil, pow_zero, mul_zero, add_zero]
    rw [ev1_cons, ev1_nil, map_one, mul_zero, add_zero]
  | succ k ih => rw [bpow, ev2_bmul, ih, pow_succ]

theorem ev2_bred {m : FP} (hm : ev1 φ x m = 0) (A : BP) : ev2 φ x y (bred m A) = ev2 φ x y A := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    simp only [bred, List.map_cons] at ih ⊢
    rw [ev2_cons, ev2_cons, ev1_fmd φ x hm, ih]

theorem ev2_btr (A : BP) : ev2 φ x y (btr A) = ev2 φ x y A := by
  induction A with
  | nil => rfl
  | cons a l ih =>
    simp only [btr]
    split_ifs with h
    · rw [ev2_cons, ← ih, h.1, ev1_of_fzero φ x h.2]
      simp
    · rw [ev2_cons, ev2_cons, ih]

theorem ev2_of_bzero {A : BP} (h : bzero A = true) : ev2 φ x y A = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [bzero, List.all_cons, Bool.and_eq_true] at h
    rw [ev2_cons, ev1_of_fzero φ x h.1, ih h.2]
    ring

/-- The last coefficient. -/
theorem ev2_append_single (l : BP) (c : FP) :
    ev2 φ x y (l ++ [c]) = ev2 φ x y l + y ^ l.length * ev1 φ x c := by
  induction l with
  | nil => simp [ev2_cons]
  | cons a l ih =>
    rw [List.cons_append, ev2_cons, ev2_cons, ih, List.length_cons, pow_succ]
    ring

/-- Dropping a leading coefficient that vanishes at `x`. -/
theorem ev2_dropLast {A : BP} (hA : A ≠ []) (h0 : ev1 φ x (A.getLast hA) = 0) :
    ev2 φ x y A.dropLast = ev2 φ x y A := by
  conv_rhs => rw [← List.dropLast_append_getLast hA]
  rw [ev2_append_single, h0, mul_zero, add_zero]

end Eval2

/-! ## The polynomial `A(x, Y)` -/

section Fib

variable {K : Type*} [CommRing K] (φ : ZMod 7 →+* K) (x : K)

/-- `A(x, Y) ∈ K[Y]`. -/
noncomputable def fib : BP → K[X]
  | [] => 0
  | c :: l => C (ev1 φ x c) + X * fib l

theorem eval_fib (y : K) (A : BP) : (fib φ x A).eval y = ev2 φ x y A := by
  induction A with
  | nil => simp [fib]
  | cons c l ih =>
    simp only [fib, eval_add, eval_C, eval_mul, eval_X, ih, ev2_cons]

theorem coeff_fib (A : BP) (n : ℕ) : (fib φ x A).coeff n = ev1 φ x (A.getD n []) := by
  induction A generalizing n with
  | nil => simp [fib]
  | cons c l ih =>
    cases n with
    | zero => simp [fib]
    | succ n =>
      simp only [fib, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, ih, List.getD_cons_succ]

theorem natDegree_fib_le (A : BP) : (fib φ x A).natDegree ≤ A.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_fib, List.getD_eq_default _ _ (by omega), ev1_nil]

end Fib

end BPoly

end NahmDR
