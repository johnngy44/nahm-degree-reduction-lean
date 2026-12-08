import NahmDR.Soft24Approx
import NahmDR.BP24Defs

/-!
# Truncated computations with an explicit remainder

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.17–24.18. The equations of the boundary pairs vanish to order `2j` in the small quantities,
so a truncated computation cannot be bounded by the sizes of the terms it drops along the way:
the dropped intermediate terms are large and only their final combinations cancel. Instead a
truncated computation is shown to equal the exact value **plus a remainder**: a list of terms,
not merged, each of them a product of terms and so lying in the dropped set (`RawOK`). A bound
on the remainder is then a bound on single monomials, at one point or (`norm_eval_sub_raw`)
for the difference between two points.

* `Rep D v x A`: `x = eval v A + eval v R` for some remainder `R` whose terms are in the upward
  closed set `D` and `7`-integral.
* `rep_tmulK`: a product truncated by any keep-predicate whose rejected terms lie in `D`.
* `norm_evalMon_sub_le`: `|m(v) − m(v')| ≤ r · ∏ σₖ^{eₖ}` when `|vₖ|, |v'ₖ| ≤ σₖ ≤ 1` and
  `|vₖ − v'ₖ| ≤ σₖ r`.
-/

noncomputable section

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
open NahmDR.Deriv7

namespace NahmDR.BP

/-! ## Products without merging -/

/-- The raw product: all products of terms, not merged. -/
def rawMul (p q : QPoly) : QPoly := p.flatMap fun t => mulTerm t.1 t.2 q

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_rawMul (v : ℕ → R) (q : QPoly) :
    ∀ p : QPoly, eval v (rawMul p q) = eval v p * eval v q
  | [] => by simp [rawMul]
  | (m, c) :: p => by
    have e : rawMul ((m, c) :: p) q = mulTerm m c q ++ rawMul p q := by
      simp [rawMul, List.flatMap_cons]
    rw [e, eval_append, eval_mulTerm, eval_rawMul v q p, eval_cons]
    ring

/-- The product truncated by a keep-predicate `k`. -/
def tmulK (k : Mon × ℚ → Bool) (p q : QPoly) : QPoly :=
  TData.bsum 30 (p.map fun t => (mulTerm t.1 t.2 q).filter k)

/-- The terms that `tmulK` drops. -/
def dropK (k : Mon × ℚ → Bool) (p q : QPoly) : QPoly :=
  p.flatMap fun t => (mulTerm t.1 t.2 q).filter fun s => !k s

theorem eval_tmulK_add_dropK (v : ℕ → R) (k : Mon × ℚ → Bool) (q : QPoly) :
    ∀ p : QPoly, eval v (tmulK k p q) + eval v (dropK k p q) = eval v p * eval v q := by
  intro p
  have h1 : eval v (tmulK k p q) =
      (p.map fun t => eval v ((mulTerm t.1 t.2 q).filter k)).sum := by
    rw [tmulK, TData.eval_bsum, List.map_map]
    rfl
  rw [h1]
  clear h1
  induction p with
  | nil => simp [dropK]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    have e : dropK k ((m, c) :: p) q =
        (mulTerm m c q).filter (fun s => !k s) ++ dropK k p q := by
      simp [dropK, List.flatMap_cons]
    rw [e, eval_append, List.map_cons, List.sum_cons, eval_cons]
    have hs := Soft24.eval_filter_split v k (mulTerm m c q)
    rw [eval_mulTerm] at hs
    dsimp only
    linear_combination hs + ih

end Alg

/-! ## Remainders -/

/-- A `7`-integral rational. -/
def IntQ (c : ℚ) : Prop := ¬ 7 ∣ c.den

theorem intQ_mul {c c' : ℚ} (h : IntQ c) (h' : IntQ c') : IntQ (c * c') := by
  intro h7
  have hd : (c * c').den ∣ c.den * c'.den := Rat.mul_den_dvd c c'
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp (h7.trans hd) with h1 | h1
  · exact h h1
  · exact h' h1

theorem intQ_of_intOK {p : QPoly} (hp : intOK p = true) : ∀ t ∈ p, IntQ t.2 := by
  intro t ht
  have := List.all_eq_true.mp hp t ht
  simpa [IntQ] using this

/-- A remainder: all its terms lie in `D` and are `7`-integral. -/
def RawOK (D : Mon → Bool) (R : QPoly) : Prop := ∀ t ∈ R, D t.1 = true ∧ IntQ t.2

/-- `D` is upward closed. -/
def UpClosed (D : Mon → Bool) : Prop :=
  ∀ m m', D m = true → D (mulMon m m') = true ∧ D (mulMon m' m) = true

theorem rawOK_nil (D : Mon → Bool) : RawOK D [] := fun _ h => by simp at h

theorem rawOK_append {D : Mon → Bool} {R R' : QPoly} (h : RawOK D R) (h' : RawOK D R') :
    RawOK D (R ++ R') := by
  intro t ht
  rcases List.mem_append.mp ht with h1 | h1
  · exact h t h1
  · exact h' t h1

theorem mem_mulTerm {m : Mon} {c : ℚ} {q : QPoly} {s : Mon × ℚ} (hs : s ∈ mulTerm m c q) :
    ∃ t ∈ q, s = (mulMon m t.1, c * t.2) := by
  simp only [mulTerm, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨t, ht, rfl⟩

theorem mem_rawMul {p q : QPoly} {s : Mon × ℚ} (hs : s ∈ rawMul p q) :
    ∃ t ∈ p, ∃ t' ∈ q, s = (mulMon t.1 t'.1, t.2 * t'.2) := by
  simp only [rawMul, List.mem_flatMap] at hs
  obtain ⟨t, ht, hs⟩ := hs
  obtain ⟨t', ht', rfl⟩ := mem_mulTerm hs
  exact ⟨t, ht, t', ht', rfl⟩

/-- A remainder times anything integral is a remainder. -/
theorem rawOK_rawMul_left {D : Mon → Bool} (hD : UpClosed D) {R q : QPoly} (hR : RawOK D R)
    (hq : ∀ t ∈ q, IntQ t.2) : RawOK D (rawMul R q) := by
  intro s hs
  obtain ⟨t, ht, t', ht', rfl⟩ := mem_rawMul hs
  exact ⟨(hD t.1 t'.1 (hR t ht).1).1, intQ_mul (hR t ht).2 (hq t' ht')⟩

theorem rawOK_rawMul_right {D : Mon → Bool} (hD : UpClosed D) {p R : QPoly}
    (hp : ∀ t ∈ p, IntQ t.2) (hR : RawOK D R) : RawOK D (rawMul p R) := by
  intro s hs
  obtain ⟨t, ht, t', ht', rfl⟩ := mem_rawMul hs
  exact ⟨(hD t'.1 t.1 (hR t' ht').1).2, intQ_mul (hp t ht) (hR t' ht').2⟩

theorem rawOK_dropK {D : Mon → Bool} {k : Mon × ℚ → Bool} (hk : ∀ s, k s = false → D s.1 = true)
    {p q : QPoly} (hp : ∀ t ∈ p, IntQ t.2) (hq : ∀ t ∈ q, IntQ t.2) : RawOK D (dropK k p q) := by
  intro s hs
  simp only [dropK, List.mem_flatMap, List.mem_filter] at hs
  obtain ⟨t, ht, hs1, hs2⟩ := hs
  obtain ⟨t', ht', rfl⟩ := mem_mulTerm hs1
  refine ⟨hk _ (by simpa using hs2), intQ_mul (hp t ht) (hq t' ht')⟩

section Rep

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **`x` is the value of `A` plus a remainder in `D`.** -/
def Rep (D : Mon → Bool) (v : ℕ → R) (x : R) (A : QPoly) : Prop :=
  ∃ Rm : QPoly, RawOK D Rm ∧ x = eval v A + eval v Rm

theorem rep_exact (D : Mon → Bool) (v : ℕ → R) (A : QPoly) : Rep D v (eval v A) A :=
  ⟨[], rawOK_nil D, by simp⟩

theorem rep_congr {D : Mon → Bool} {v : ℕ → R} {x : R} {A A' : QPoly} (h : Rep D v x A)
    (e : eval v A = eval v A') : Rep D v x A' := by
  obtain ⟨Rm, hR, hx⟩ := h
  exact ⟨Rm, hR, by rw [hx, e]⟩

theorem rep_eq {D : Mon → Bool} {v : ℕ → R} {x x' : R} {A : QPoly} (h : Rep D v x A)
    (e : x = x') : Rep D v x' A := e ▸ h

theorem rep_add {D : Mon → Bool} {v : ℕ → R} {x y : R} {A B : QPoly} (hA : Rep D v x A)
    (hB : Rep D v y B) : Rep D v (x + y) (add A B) := by
  obtain ⟨R1, h1, e1⟩ := hA
  obtain ⟨R2, h2, e2⟩ := hB
  exact ⟨R1 ++ R2, rawOK_append h1 h2, by rw [eval_add, eval_append, e1, e2]; ring⟩

theorem rep_sub {D : Mon → Bool} {v : ℕ → R} {x y : R} {A B : QPoly} (hA : Rep D v x A)
    (hB : Rep D v y B) : Rep D v (x - y) (sub A B) := by
  obtain ⟨R1, h1, e1⟩ := hA
  obtain ⟨R2, h2, e2⟩ := hB
  refine ⟨R1 ++ neg R2, rawOK_append h1 ?_, by
    rw [eval_sub, eval_append, eval_neg, e1, e2]; ring⟩
  have e : neg R2 = mulTerm [] (-1) R2 := by simp [neg, smul]
  intro s hs
  rw [e] at hs
  obtain ⟨t, ht, rfl⟩ := mem_mulTerm hs
  have hm : mulMon [] t.1 = t.1 := by cases t.1 <;> rfl
  refine ⟨by rw [hm]; exact (h2 t ht).1, ?_⟩
  show ¬ 7 ∣ (-1 * t.2).den
  rw [neg_one_mul, Rat.neg_den]
  exact (h2 t ht).2

/-- **The truncated product.** -/
theorem rep_tmulK {D : Mon → Bool} (hD : UpClosed D) {k : Mon × ℚ → Bool}
    (hk : ∀ s, k s = false → D s.1 = true) {v : ℕ → R} {x y : R} {A B : QPoly}
    (hA : Rep D v x A) (hB : Rep D v y B) (iA : intOK A = true) (iB : intOK B = true) :
    Rep D v (x * y) (tmulK k A B) := by
  obtain ⟨R1, h1, e1⟩ := hA
  obtain ⟨R2, h2, e2⟩ := hB
  have iA' := intQ_of_intOK iA
  have iB' := intQ_of_intOK iB
  refine ⟨dropK k A B ++ (rawMul R1 B ++ (rawMul A R2 ++ rawMul R1 R2)),
    rawOK_append (rawOK_dropK hk iA' iB') (rawOK_append (rawOK_rawMul_left hD h1 iB')
      (rawOK_append (rawOK_rawMul_right hD iA' h2) (rawOK_rawMul_left hD h1
        fun t ht => (h2 t ht).2))), ?_⟩
  have hs := eval_tmulK_add_dropK v k B A
  rw [e1, e2, eval_append, eval_append, eval_append, eval_rawMul, eval_rawMul, eval_rawMul]
  linear_combination (-1 : R) * hs

end Rep

/-! ## Sizes of monomials -/

/-- `∏ σₖ^{eₖ}`, from the variable `i` on. -/
def sizeAux (σ : ℕ → ℝ) : ℕ → Mon → ℝ
  | _, [] => 1
  | i, e :: es => σ i ^ e * sizeAux σ (i + 1) es

def sizeMon (σ : ℕ → ℝ) (m : Mon) : ℝ := sizeAux σ 0 m

theorem sizeAux_nonneg {σ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ σ k) : ∀ (i : ℕ) (m : Mon), 0 ≤ sizeAux σ i m
  | _, [] => zero_le_one
  | i, e :: es => mul_nonneg (pow_nonneg (h0 i) e) (sizeAux_nonneg h0 (i + 1) es)

theorem norm_evalMonAux_le_size {w : ℕ → C7} {σ : ℕ → ℝ} (hw : ∀ k, ‖w k‖ ≤ σ k) :
    ∀ (i : ℕ) (m : Mon), ‖evalMonAux w i m‖ ≤ sizeAux σ i m
  | _, [] => by simp [evalMonAux, sizeAux]
  | i, e :: es => by
    rw [evalMonAux, sizeAux, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw i) e)
      (norm_evalMonAux_le_size hw (i + 1) es) (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (hw i)) e)

/-- `|aⁿ − bⁿ| ≤ σⁿ r` when `|a|, |b| ≤ σ` and `|a − b| ≤ σ r`, `n ≥ 1`. -/
theorem norm_pow_sub_pow_size {a b : C7} {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 0 ≤ r) (ha : ‖a‖ ≤ σ)
    (hb : ‖b‖ ≤ σ) (h : ‖a - b‖ ≤ σ * r) : ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ σ ^ n * r
  | 0 => by rw [pow_zero, pow_zero, sub_self, norm_zero, pow_zero, one_mul]; exact hr
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine Excl7.ultra_add_le ?_ ?_
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ n - b ^ n‖ ≤ σ * (σ ^ n * r) :=
            mul_le_mul ha (norm_pow_sub_pow_size hσ hr ha hb h n) (norm_nonneg _) hσ
        _ = σ ^ (n + 1) * r := by ring
    · rw [norm_mul, norm_pow]
      calc ‖a - b‖ * ‖b‖ ^ n ≤ (σ * r) * σ ^ n :=
            mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) hb n) (pow_nonneg (norm_nonneg _) n)
              (mul_nonneg hσ hr)
        _ = σ ^ (n + 1) * r := by ring

/-- **Two points, one monomial.** -/
theorem norm_evalMonAux_sub_size {w w' : ℕ → C7} {σ : ℕ → ℝ} {r : ℝ} (h0 : ∀ k, 0 ≤ σ k)
    (hr : 0 ≤ r) (hw : ∀ k, ‖w k‖ ≤ σ k) (hw' : ∀ k, ‖w' k‖ ≤ σ k)
    (hd : ∀ k, ‖w k - w' k‖ ≤ σ k * r) :
    ∀ (i : ℕ) (m : Mon), ‖evalMonAux w i m - evalMonAux w' i m‖ ≤ sizeAux σ i m * r
  | _, [] => by simp [evalMonAux, sizeAux, hr]
  | i, e :: es => by
    rw [evalMonAux, evalMonAux, sizeAux]
    have k : w i ^ e * evalMonAux w (i + 1) es - w' i ^ e * evalMonAux w' (i + 1) es =
        w i ^ e * (evalMonAux w (i + 1) es - evalMonAux w' (i + 1) es) +
          (w i ^ e - w' i ^ e) * evalMonAux w' (i + 1) es := by ring
    rw [k]
    refine Excl7.ultra_add_le ?_ ?_
    · rw [norm_mul, norm_pow]
      calc ‖w i‖ ^ e * ‖evalMonAux w (i + 1) es - evalMonAux w' (i + 1) es‖ ≤
            σ i ^ e * (sizeAux σ (i + 1) es * r) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw i) e)
            (norm_evalMonAux_sub_size h0 hr hw hw' hd (i + 1) es) (norm_nonneg _)
            (pow_nonneg (h0 i) e)
        _ = σ i ^ e * sizeAux σ (i + 1) es * r := by ring
    · rw [norm_mul]
      calc ‖w i ^ e - w' i ^ e‖ * ‖evalMonAux w' (i + 1) es‖ ≤
            (σ i ^ e * r) * sizeAux σ (i + 1) es :=
          mul_le_mul (norm_pow_sub_pow_size (h0 i) hr (hw i) (hw' i) (hd i) e)
            (norm_evalMonAux_le_size hw' (i + 1) es) (norm_nonneg _)
            (mul_nonneg (pow_nonneg (h0 i) e) hr)
        _ = σ i ^ e * sizeAux σ (i + 1) es * r := by ring

/-- **Two points, a remainder.** If every term either does not see the variables where the
points differ, or has size at most `ρ / r`, the remainder moves by at most `ρ`. -/
theorem norm_eval_sub_raw {w w' : ℕ → C7} {σ : ℕ → ℝ} {r ρ : ℝ} (h0 : ∀ k, 0 ≤ σ k)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hw : ∀ k, ‖w k‖ ≤ σ k) (hw' : ∀ k, ‖w' k‖ ≤ σ k)
    (hd : ∀ k, ‖w k - w' k‖ ≤ σ k * r) :
    ∀ Rm : QPoly, (∀ t ∈ Rm, IntQ t.2 ∧ ((∀ k, t.1.getD k 0 ≠ 0 → w k = w' k) ∨
      sizeMon σ t.1 * r ≤ ρ)) → ‖eval w Rm - eval w' Rm‖ ≤ ρ
  | [], _ => by simpa using hρ
  | (m, c) :: Rm, h => by
    rw [eval_cons, eval_cons]
    have k : algebraMap ℚ C7 c * evalMon w m + eval w Rm -
        (algebraMap ℚ C7 c * evalMon w' m + eval w' Rm) =
        algebraMap ℚ C7 c * (evalMon w m - evalMon w' m) + (eval w Rm - eval w' Rm) := by ring
    rw [k]
    refine Excl7.ultra_add_le ?_ (norm_eval_sub_raw h0 hr hρ hw hw' hd Rm
      fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨hc, hm⟩ := h (m, c) (by simp)
    have hc1 : ‖algebraMap ℚ C7 c‖ ≤ 1 := UTop.norm_coeff_le hc
    rw [norm_mul]
    rcases hm with hm | hm
    · have e : evalMon w m = evalMon w' m := by
        have := eval_congr (v := w) (v' := w') [(m, 1)] fun t ht k hk => by
          simp only [List.mem_singleton] at ht
          subst ht
          exact hm k hk
        simpa using this
      rw [e, sub_self, norm_zero, mul_zero]
      exact hρ
    · exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans
        ((norm_evalMonAux_sub_size h0 hr hw hw' hd 0 m).trans hm)

end NahmDR.BP
