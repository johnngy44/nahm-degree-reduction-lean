import NahmDR.Thm221
import NahmDR.Val7

/-!
# The norm on the unit places (Section 11.24, the two valid norms)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. In the
rows `E1b.n.tpole` the letters `X` and `y` are global units, and at a nonunit place their residues
are `-1` and `1`. So the product of the conjugates of `X` (of `y`) over the **unit** places is
congruent to `±1`.

* `prod_pm_one`: a product of elements congruent to `±1` is congruent to `±1`.
* `unit_part_prod`: for a global unit `z` and a set `S` of embeddings such that `σ z ≡ ±1`
  outside `S`, the product of `σ z` over `S` is congruent to `±1`.
* `quad_one`, `quad_two`: one or two points whose coordinate is a root, modulo the maximal
  ideal, of `X² + bX + c`, cannot have a coordinate product congruent to `±1`, when the six
  numbers `1 ± b + c`, `c ± 1`, `(c + 1)² - b²`, `(c - 1)² + b²` are units.
* `no_unit_of_quad`, `no_unit_53`, `no_unit_45`: hence a set of at most two such places with
  coordinate product `≡ ±1` is empty. This excludes the quadratic unit points of the eight fibres
  of `TPoleCen.normFib`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap

open NahmDR.Cubic22 (i_add i_sub i_mul i_pow i_one)

namespace NahmDR.TPoleNorm

/-! ## Congruences modulo the maximal ideal -/

/-- `‖A P + B‖ < 1` for small `A, B` and integral `P`. -/
theorem small_combo {A P B : C7} (hA : ‖A‖ < 1) (hP : ‖P‖ ≤ 1) (hB : ‖B‖ < 1) :
    ‖A * P + B‖ < 1 := by
  have h1 : ‖A * P‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hP) hA
  exact ultra_add_lt h1 hB

/-- `‖a w‖ < 1` for integral `a` and small `w`. -/
theorem small_mul_left {a w : C7} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ < 1) : ‖a * w‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hw

/-- An element congruent to `±1` is integral. -/
theorem le_one_of_pm {P : C7} (h : ‖P - 1‖ < 1 ∨ ‖P + 1‖ < 1) : ‖P‖ ≤ 1 := by
  rcases h with h | h
  · have e : P = (P - 1) + 1 := by ring
    rw [e]
    exact i_add h.le i_one
  · have e : P = (P + 1) + -1 := by ring
    have hm1 : ‖(-1 : C7)‖ ≤ 1 := by
      rw [norm_neg]
      exact i_one
    rw [e]
    exact i_add h.le hm1

/-- A product of elements congruent to `±1` is congruent to `±1`. -/
theorem prod_pm_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → C7) :
    (∀ i ∈ s, ‖f i - 1‖ < 1 ∨ ‖f i + 1‖ < 1) →
      ‖∏ i ∈ s, f i - 1‖ < 1 ∨ ‖∏ i ∈ s, f i + 1‖ < 1 := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    left
    rw [Finset.prod_empty, sub_self, norm_zero]
    exact zero_lt_one
  · intro a s ha ih h
    rw [Finset.prod_insert ha]
    have hu := h a (Finset.mem_insert_self a s)
    have hP := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have nP := le_one_of_pm hP
    obtain ⟨P, hPd⟩ : ∃ P : C7, P = ∏ i ∈ s, f i := ⟨_, rfl⟩
    rw [← hPd] at hP nP ⊢
    rcases hu with hu | hu
    · rcases hP with hP | hP
      · left
        have e : f a * P - 1 = (f a - 1) * P + (P - 1) := by ring
        rw [e]
        exact small_combo hu nP hP
      · right
        have e : f a * P + 1 = (f a - 1) * P + (P + 1) := by ring
        rw [e]
        exact small_combo hu nP hP
    · rcases hP with hP | hP
      · right
        have e : f a * P + 1 = (f a + 1) * P + -(P - 1) := by ring
        have hP' : ‖-(P - 1)‖ < 1 := by
          rw [norm_neg]
          exact hP
        rw [e]
        exact small_combo hu nP hP'
      · left
        have e : f a * P - 1 = (f a + 1) * P + -(P + 1) := by ring
        have hP' : ‖-(P + 1)‖ < 1 := by
          rw [norm_neg]
          exact hP
        rw [e]
        exact small_combo hu nP hP'

/-! ## The norm of a global unit on a set of places -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **The norm on the unit places.** If `z` is a global unit and `σ z ≡ ±1` at every embedding
outside `S`, then the product of `σ z` over the embeddings in `S` is congruent to `±1`. -/
theorem unit_part_prod {z : K} (gz : Thm221.IsGlobalUnit z)
    (S : Finset (K →ₐ[ℚ] PadicAlgCl 7))
    (hN : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, σ ∉ S → ‖emb σ z - 1‖ < 1 ∨ ‖emb σ z + 1‖ < 1) :
    ‖∏ σ ∈ S, emb σ z - 1‖ < 1 ∨ ‖∏ σ ∈ S, emb σ z + 1‖ < 1 := by
  classical
  obtain ⟨PU, hPU⟩ : ∃ P : C7, P = ∏ σ ∈ S, emb σ z := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ P : C7, P = ∏ σ ∈ Sᶜ, emb σ z := ⟨_, rfl⟩
  have hsplit : PU * PN = ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ z := by
    rw [hPU, hPN]
    exact Finset.prod_mul_prod_compl S fun σ => emb σ z
  have nPU : ‖PU‖ ≤ 1 := by
    have h1 : ‖PU‖ = 1 := by
      rw [hPU, norm_prod]
      exact Finset.prod_eq_one fun σ _ => Thm221.unit_norm_emb gz σ
    exact h1.le
  have hPN' : ‖PN - 1‖ < 1 ∨ ‖PN + 1‖ < 1 := by
    rw [hPN]
    exact prod_pm_one Sᶜ (fun σ => emb σ z) fun σ hσ => hN σ (Finset.mem_compl.mp hσ)
  rw [← hPU]
  have key : ∀ w : C7, ‖w‖ < 1 → ‖PU * w‖ < 1 := fun w hw => small_mul_left nPU hw
  rcases Thm221.unit_prod_emb gz with htot | htot
  · rw [htot] at hsplit
    rcases hPN' with h | h
    · left
      have e : PU - 1 = PU * -(PN - 1) := by linear_combination hsplit
      have h' : ‖-(PN - 1)‖ < 1 := by
        rw [norm_neg]
        exact h
      rw [e]
      exact key _ h'
    · right
      have e : PU + 1 = PU * (PN + 1) := by linear_combination (-1 : C7) * hsplit
      rw [e]
      exact key _ h
  · rw [htot] at hsplit
    rcases hPN' with h | h
    · right
      have e : PU + 1 = PU * -(PN - 1) := by linear_combination hsplit
      have h' : ‖-(PN - 1)‖ < 1 := by
        rw [norm_neg]
        exact h
      rw [e]
      exact key _ h'
    · left
      have e : PU - 1 = PU * (PN + 1) := by linear_combination (-1 : C7) * hsplit
      rw [e]
      exact key _ h

/-! ## Roots of a quadratic and the norm -/

/-- One root of `X² + bX + c` modulo the maximal ideal is not congruent to `±1`. -/
theorem quad_one {b c X : C7} (hb : ‖b‖ ≤ 1) (hX : ‖X‖ ≤ 1) (h1 : ‖1 + b + c‖ = 1)
    (h2 : ‖1 - b + c‖ = 1) (hm : ‖X ^ 2 + b * X + c‖ < 1)
    (hX1 : ‖X - 1‖ < 1 ∨ ‖X + 1‖ < 1) : False := by
  rcases hX1 with h | h
  · have e : 1 + b + c = (X - 1) * (-(X + 1 + b)) + (X ^ 2 + b * X + c) := by ring
    have hi : ‖-(X + 1 + b)‖ ≤ 1 := by
      rw [norm_neg]
      exact i_add (i_add hX i_one) hb
    have hlt : ‖1 + b + c‖ < 1 := by
      rw [e]
      exact small_combo h hi hm
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  · have e : 1 - b + c = (X + 1) * (-(X - 1 + b)) + (X ^ 2 + b * X + c) := by ring
    have hi : ‖-(X - 1 + b)‖ ≤ 1 := by
      rw [norm_neg]
      exact i_add (i_sub hX i_one) hb
    have hlt : ‖1 - b + c‖ < 1 := by
      rw [e]
      exact small_combo h hi hm
    rw [h2] at hlt
    exact lt_irrefl _ hlt

/-- Two roots of `X² + bX + c` modulo the maximal ideal do not have a product congruent to
`±1`. -/
theorem quad_two {b c X1 X2 : C7} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (n1 : ‖X1‖ ≤ 1)
    (n2 : ‖X2‖ ≤ 1) (h3 : ‖c - 1‖ = 1) (h4 : ‖c + 1‖ = 1) (h5 : ‖(c + 1) ^ 2 - b ^ 2‖ = 1)
    (h6 : ‖(c - 1) ^ 2 + b ^ 2‖ = 1) (hm1 : ‖X1 ^ 2 + b * X1 + c‖ < 1)
    (hm2 : ‖X2 ^ 2 + b * X2 + c‖ < 1) (hP : ‖X1 * X2 - 1‖ < 1 ∨ ‖X1 * X2 + 1‖ < 1) :
    False := by
  have hm2' : ‖-(X2 ^ 2 + b * X2 + c)‖ < 1 := by
    rw [norm_neg]
    exact hm2
  have hm1' : ‖-(X1 ^ 2 + b * X1 + c)‖ < 1 := by
    rw [norm_neg]
    exact hm1
  have hd : ‖(X1 - X2) * (X1 + X2 + b)‖ < 1 := by
    have e : (X1 - X2) * (X1 + X2 + b) =
        (X1 ^ 2 + b * X1 + c) + -(X2 ^ 2 + b * X2 + c) := by ring
    rw [e]
    exact ultra_add_lt hm1 hm2'
  have nd : ‖X1 - X2‖ ≤ 1 := i_sub n1 n2
  have nb2 : ‖b ^ 2‖ ≤ 1 := i_pow hb 2
  have nbX : ‖b * X1‖ ≤ 1 := i_mul hb n1
  rcases lt_or_eq_of_le nd with hlt | heq
  · -- the same residue
    rcases hP with h | h
    · have hsq : ‖X1 ^ 2 - 1‖ < 1 := by
        have e : X1 ^ 2 - 1 = (X1 - X2) * X1 + (X1 * X2 - 1) := by ring
        rw [e]
        exact small_combo hlt n1 h
      have hsq' : ‖-(X1 ^ 2 - 1)‖ < 1 := by
        rw [norm_neg]
        exact hsq
      have ht : ‖b * X1 + (c + 1)‖ < 1 := by
        have e : b * X1 + (c + 1) = (X1 ^ 2 + b * X1 + c) + -(X1 ^ 2 - 1) := by ring
        rw [e]
        exact ultra_add_lt hm1 hsq'
      have hi : ‖(c + 1) - b * X1‖ ≤ 1 := i_sub (i_add hc i_one) nbX
      have hfin : ‖(c + 1) ^ 2 - b ^ 2‖ < 1 := by
        have e : (c + 1) ^ 2 - b ^ 2 =
            (b * X1 + (c + 1)) * ((c + 1) - b * X1) + b ^ 2 * (X1 ^ 2 - 1) := by ring
        rw [e]
        exact small_combo ht hi (small_mul_left nb2 hsq)
      rw [h5] at hfin
      exact lt_irrefl _ hfin
    · have hsq : ‖X1 ^ 2 + 1‖ < 1 := by
        have e : X1 ^ 2 + 1 = (X1 - X2) * X1 + (X1 * X2 + 1) := by ring
        rw [e]
        exact small_combo hlt n1 h
      have hsq' : ‖-(X1 ^ 2 + 1)‖ < 1 := by
        rw [norm_neg]
        exact hsq
      have ht : ‖b * X1 + (c - 1)‖ < 1 := by
        have e : b * X1 + (c - 1) = (X1 ^ 2 + b * X1 + c) + -(X1 ^ 2 + 1) := by ring
        rw [e]
        exact ultra_add_lt hm1 hsq'
      have hi : ‖(c - 1) - b * X1‖ ≤ 1 := i_sub (i_sub hc i_one) nbX
      have hfin : ‖(c - 1) ^ 2 + b ^ 2‖ < 1 := by
        have e : (c - 1) ^ 2 + b ^ 2 =
            (b * X1 + (c - 1)) * ((c - 1) - b * X1) + b ^ 2 * (X1 ^ 2 + 1) := by ring
        rw [e]
        exact small_combo ht hi (small_mul_left nb2 hsq)
      rw [h6] at hfin
      exact lt_irrefl _ hfin
  · -- two different residues: their product is `c`
    have hs : ‖X1 + X2 + b‖ < 1 := by
      rw [norm_mul, heq, one_mul] at hd
      exact hd
    have hpc : ‖X1 * X2 - c‖ < 1 := by
      have e : X1 * X2 - c = (X1 + X2 + b) * X1 + -(X1 ^ 2 + b * X1 + c) := by ring
      rw [e]
      exact small_combo hs n1 hm1'
    have hpc' : ‖-(X1 * X2 - c)‖ < 1 := by
      rw [norm_neg]
      exact hpc
    rcases hP with h | h
    · have hlt : ‖c - 1‖ < 1 := by
        have e : c - 1 = (X1 * X2 - 1) + -(X1 * X2 - c) := by ring
        rw [e]
        exact ultra_add_lt h hpc'
      rw [h3] at hlt
      exact lt_irrefl _ hlt
    · have hlt : ‖c + 1‖ < 1 := by
        have e : c + 1 = (X1 * X2 + 1) + -(X1 * X2 - c) := by ring
        rw [e]
        exact ultra_add_lt h hpc'
      rw [h4] at hlt
      exact lt_irrefl _ hlt

/-! ## No unit place on a quadratic leaf -/

/-- **No unit place.** A set of at most two places whose coordinates are roots, modulo the
maximal ideal, of `X² + bX + c`, and whose coordinate product is congruent to `±1`, is empty. -/
theorem no_unit_of_quad {ι : Type*} [DecidableEq ι] (U : Finset ι) (f : ι → C7) {b c : C7}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (h1 : ‖1 + b + c‖ = 1) (h2 : ‖1 - b + c‖ = 1)
    (h3 : ‖c - 1‖ = 1) (h4 : ‖c + 1‖ = 1) (h5 : ‖(c + 1) ^ 2 - b ^ 2‖ = 1)
    (h6 : ‖(c - 1) ^ 2 + b ^ 2‖ = 1) (hf : ∀ i ∈ U, ‖f i‖ ≤ 1)
    (hroot : ∀ i ∈ U, ‖f i ^ 2 + b * f i + c‖ < 1) (hcard : U.card ≤ 2)
    (hprod : ‖∏ i ∈ U, f i - 1‖ < 1 ∨ ‖∏ i ∈ U, f i + 1‖ < 1) : U.card = 0 := by
  by_contra h0
  have hcases : U.card = 1 ∨ U.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    have mi : i ∈ U := by
      rw [hi]
      exact Finset.mem_singleton_self i
    rw [hi, Finset.prod_singleton] at hprod
    exact quad_one hb (hf i mi) h1 h2 (hroot i mi) hprod
  · obtain ⟨i, j, hij, hU⟩ := Finset.card_eq_two.mp hc2
    have mi : i ∈ U := by
      rw [hU]
      exact Finset.mem_insert_self _ _
    have mj : j ∈ U := by
      rw [hU]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hU, Finset.prod_pair hij] at hprod
    exact quad_two hb hc (hf i mi) (hf j mj) h3 h4 h5 h6 (hroot i mi) (hroot j mj) hprod

/-- The norm of a natural number prime to `7`. -/
theorem nat_unit {n : ℕ} (h : Nat.Coprime 7 n) : ‖((n : ℕ) : C7)‖ = 1 :=
  NahmDR.Branch7.C7.norm_natCast_eq_one h

/-- **No unit place on the leaf `X² + 5X + 3`** (the fibres `R̄ = 2` of `TPoleCen.normFib`). -/
theorem no_unit_53 {ι : Type*} [DecidableEq ι] (U : Finset ι) (f : ι → C7)
    (hf : ∀ i ∈ U, ‖f i‖ ≤ 1)
    (hroot : ∀ i ∈ U, ‖f i ^ 2 + ((5 : ℕ) : C7) * f i + ((3 : ℕ) : C7)‖ < 1)
    (hcard : U.card ≤ 2)
    (hprod : ‖∏ i ∈ U, f i - 1‖ < 1 ∨ ‖∏ i ∈ U, f i + 1‖ < 1) : U.card = 0 := by
  have hb : ‖((5 : ℕ) : C7)‖ ≤ 1 := (nat_unit (by norm_num)).le
  have hc : ‖((3 : ℕ) : C7)‖ ≤ 1 := (nat_unit (by norm_num)).le
  have h1 : ‖(1 : C7) + ((5 : ℕ) : C7) + ((3 : ℕ) : C7)‖ = 1 := by
    have e : (1 : C7) + ((5 : ℕ) : C7) + ((3 : ℕ) : C7) = ((9 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h2 : ‖(1 : C7) - ((5 : ℕ) : C7) + ((3 : ℕ) : C7)‖ = 1 := by
    have e : (1 : C7) - ((5 : ℕ) : C7) + ((3 : ℕ) : C7) = -((1 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e, norm_neg]
    exact nat_unit (by norm_num)
  have h3 : ‖((3 : ℕ) : C7) - 1‖ = 1 := by
    have e : ((3 : ℕ) : C7) - 1 = ((2 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h4 : ‖((3 : ℕ) : C7) + 1‖ = 1 := by
    have e : ((3 : ℕ) : C7) + 1 = ((4 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h5 : ‖(((3 : ℕ) : C7) + 1) ^ 2 - ((5 : ℕ) : C7) ^ 2‖ = 1 := by
    have e : (((3 : ℕ) : C7) + 1) ^ 2 - ((5 : ℕ) : C7) ^ 2 = -((9 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e, norm_neg]
    exact nat_unit (by norm_num)
  have h6 : ‖(((3 : ℕ) : C7) - 1) ^ 2 + ((5 : ℕ) : C7) ^ 2‖ = 1 := by
    have e : (((3 : ℕ) : C7) - 1) ^ 2 + ((5 : ℕ) : C7) ^ 2 = ((29 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  exact no_unit_of_quad U f hb hc h1 h2 h3 h4 h5 h6 hf hroot hcard hprod

/-- **No unit place on the leaf `X² + 4X + 5`** (the fibres `R̄ = 4` of `TPoleCen.normFib`). -/
theorem no_unit_45 {ι : Type*} [DecidableEq ι] (U : Finset ι) (f : ι → C7)
    (hf : ∀ i ∈ U, ‖f i‖ ≤ 1)
    (hroot : ∀ i ∈ U, ‖f i ^ 2 + ((4 : ℕ) : C7) * f i + ((5 : ℕ) : C7)‖ < 1)
    (hcard : U.card ≤ 2)
    (hprod : ‖∏ i ∈ U, f i - 1‖ < 1 ∨ ‖∏ i ∈ U, f i + 1‖ < 1) : U.card = 0 := by
  have hb : ‖((4 : ℕ) : C7)‖ ≤ 1 := (nat_unit (by norm_num)).le
  have hc : ‖((5 : ℕ) : C7)‖ ≤ 1 := (nat_unit (by norm_num)).le
  have h1 : ‖(1 : C7) + ((4 : ℕ) : C7) + ((5 : ℕ) : C7)‖ = 1 := by
    have e : (1 : C7) + ((4 : ℕ) : C7) + ((5 : ℕ) : C7) = ((10 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h2 : ‖(1 : C7) - ((4 : ℕ) : C7) + ((5 : ℕ) : C7)‖ = 1 := by
    have e : (1 : C7) - ((4 : ℕ) : C7) + ((5 : ℕ) : C7) = ((2 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h3 : ‖((5 : ℕ) : C7) - 1‖ = 1 := by
    have e : ((5 : ℕ) : C7) - 1 = ((4 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h4 : ‖((5 : ℕ) : C7) + 1‖ = 1 := by
    have e : ((5 : ℕ) : C7) + 1 = ((6 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h5 : ‖(((5 : ℕ) : C7) + 1) ^ 2 - ((4 : ℕ) : C7) ^ 2‖ = 1 := by
    have e : (((5 : ℕ) : C7) + 1) ^ 2 - ((4 : ℕ) : C7) ^ 2 = ((20 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  have h6 : ‖(((5 : ℕ) : C7) - 1) ^ 2 + ((4 : ℕ) : C7) ^ 2‖ = 1 := by
    have e : (((5 : ℕ) : C7) - 1) ^ 2 + ((4 : ℕ) : C7) ^ 2 = ((32 : ℕ) : C7) := by
      first | (push_cast; norm_num) | norm_num | push_cast
    rw [e]
    exact nat_unit (by norm_num)
  exact no_unit_of_quad U f hb hc h1 h2 h3 h4 h5 h6 hf hroot hcard hprod

end NahmDR.TPoleNorm
