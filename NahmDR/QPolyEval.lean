import NahmDR.QPoly

/-!
# Semantics of `QPoly`

`QPoly.eval v p` is the value of the polynomial `p` at the point `v : ℕ → R` (variable `i` takes
the value `v i`), in any commutative `ℚ`-algebra `R` (a field of characteristic zero, or
`MvPolynomial (Fin 2) F`, where the Gaussian variables live). This file proves that the computable
operations of `QPoly.lean` are addition, multiplication, scalar multiplication and powers of
polynomials:

  `eval v (add p q) = eval v p + eval v q`,   `eval v (mul p q) = eval v p * eval v q`, …

These hold for every term list, sorted or not: sortedness only makes the representation
canonical, which the final comparisons do not rely on (they test `sub p q = []`, and
`eval v (sub p q) = eval v p - eval v q`).
-/

namespace NahmDR

namespace QPoly

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The value of a monomial whose first exponent belongs to variable `i`. -/
def evalMonAux (v : ℕ → R) : ℕ → Mon → R
  | _, [] => 1
  | i, e :: es => v i ^ e * evalMonAux v (i + 1) es

/-- The value of a monomial at `v`. -/
def evalMon (v : ℕ → R) (m : Mon) : R := evalMonAux v 0 m

/-- The value of a polynomial at `v`. -/
def eval (v : ℕ → R) : QPoly → R
  | [] => 0
  | (m, c) :: p => algebraMap ℚ R c * evalMon v m + eval v p

theorem evalMonAux_mulMon (v : ℕ → R) (i : ℕ) (m m' : Mon) :
    evalMonAux v i (mulMon m m') = evalMonAux v i m * evalMonAux v i m' := by
  induction m generalizing i m' with
  | nil => simp [mulMon, evalMonAux]
  | cons a as ih =>
    cases m' with
    | nil => simp [mulMon, evalMonAux]
    | cons b bs =>
      simp only [mulMon, evalMonAux, ih, pow_add]
      ring

theorem evalMon_mulMon (v : ℕ → R) (m m' : Mon) :
    evalMon v (mulMon m m') = evalMon v m * evalMon v m' :=
  evalMonAux_mulMon v 0 m m'

@[simp] theorem eval_nil (v : ℕ → R) : eval v ([] : QPoly) = 0 := rfl

@[simp] theorem eval_cons (v : ℕ → R) (m : Mon) (c : ℚ) (p : QPoly) :
    eval v ((m, c) :: p) = algebraMap ℚ R c * evalMon v m + eval v p := rfl

theorem eval_append (v : ℕ → R) (p q : QPoly) : eval v (p ++ q) = eval v p + eval v q := by
  induction p with
  | nil => simp
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [List.cons_append, eval_cons, ih]
    ring

theorem eval_reverseAux (v : ℕ → R) (l r : QPoly) :
    eval v (l.reverseAux r) = eval v l + eval v r := by
  induction l generalizing r with
  | nil => simp [List.reverseAux]
  | cons t l ih =>
    obtain ⟨m, c⟩ := t
    simp only [List.reverseAux, ih, eval_cons]
    ring

theorem eval_mergeAux (v : ℕ → R) (n : ℕ) (acc p q : QPoly) :
    eval v (mergeAux n acc p q) = eval v acc + eval v p + eval v q := by
  induction n generalizing acc p q with
  | zero => simp only [mergeAux, eval_reverseAux, eval_append, add_assoc]
  | succ n ih =>
    match p, q with
    | [], q => simp only [mergeAux, eval_reverseAux, eval_nil, add_zero]
    | (m, c) :: p, [] => simp only [mergeAux, eval_reverseAux, eval_nil, add_zero]
    | (m, c) :: p, (m', c') :: q =>
      simp only [mergeAux]
      split
      · simp only [eval_cons, ih]
        ring
      · simp only [eval_cons, ih]
        ring
      · split_ifs with hm hc
        · have hM : evalMon v m' = evalMon v m := by rw [hm]
          rw [ih]
          simp only [eval_cons, hM]
          have hc' : algebraMap ℚ R c + algebraMap ℚ R c' = 0 := by rw [← map_add, hc, map_zero]
          linear_combination (-evalMon v m) * hc'
        · have hM : evalMon v m' = evalMon v m := by rw [hm]
          simp only [eval_cons, ih, map_add, hM]
          ring
        · simp only [eval_cons, ih]
          ring

theorem eval_add (v : ℕ → R) (p q : QPoly) : eval v (add p q) = eval v p + eval v q := by
  rw [add, eval_mergeAux, eval_nil, zero_add]

theorem eval_mulTerm (v : ℕ → R) (m : Mon) (c : ℚ) (q : QPoly) :
    eval v (mulTerm m c q) = algebraMap ℚ R c * evalMon v m * eval v q := by
  induction q with
  | nil => simp [mulTerm]
  | cons t q ih =>
    obtain ⟨m', c'⟩ := t
    simp only [mulTerm, List.map_cons, eval_cons] at ih ⊢
    rw [ih, evalMon_mulMon, map_mul]
    ring

theorem eval_mul (v : ℕ → R) (p q : QPoly) : eval v (mul p q) = eval v p * eval v q := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    have h : mul ((m, c) :: p) q = add (mulTerm m c q) (mul p q) := rfl
    rw [h, eval_add, eval_mulTerm, ih, eval_cons]
    ring

theorem eval_smul (v : ℕ → R) (c : ℚ) (p : QPoly) :
    eval v (smul c p) = algebraMap ℚ R c * eval v p := by
  unfold smul
  split_ifs with hc
  · simp [hc]
  · rw [eval_mulTerm]
    simp [evalMon, evalMonAux]

theorem eval_neg (v : ℕ → R) (p : QPoly) : eval v (neg p) = -eval v p := by
  rw [neg, eval_smul, map_neg, map_one, neg_one_mul]

theorem eval_sub (v : ℕ → R) (p q : QPoly) : eval v (sub p q) = eval v p - eval v q := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem evalMonAux_replicate_zero (v : ℕ → R) (i k : ℕ) (m : Mon) :
    evalMonAux v i (List.replicate k 0 ++ m) = evalMonAux v (i + k) m := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) = i + 1 + k by omega, ← ih]
    simp [List.replicate_succ, evalMonAux]

theorem evalMonAux_replicate (v : ℕ → R) (i k : ℕ) :
    evalMonAux v i (List.replicate k 0) = 1 := by
  have h := evalMonAux_replicate_zero v i k []
  rw [List.append_nil] at h
  rw [h]
  rfl

theorem eval_const (v : ℕ → R) (n : ℕ) (c : ℚ) : eval v (const n c) = algebraMap ℚ R c := by
  unfold const
  split_ifs with hc
  · simp [hc]
  · simp [evalMon, evalMonAux_replicate]

theorem eval_var (v : ℕ → R) (n i : ℕ) : eval v (var n i) = v i := by
  simp [var, evalMon, evalMonAux_replicate_zero, evalMonAux, evalMonAux_replicate]

theorem eval_pow (v : ℕ → R) (n : ℕ) (p : QPoly) (k : ℕ) :
    eval v (pow n p k) = eval v p ^ k := by
  induction k with
  | zero => simp [pow, eval_const]
  | succ k ih => rw [pow, eval_mul, ih, pow_succ]

end QPoly

end NahmDR
