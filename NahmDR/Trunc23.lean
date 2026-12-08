import NahmDR.Trunc23Defs

/-!
# Substitution to first order with two further small parameters

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8: the
mixed chart. As in `Trunc22.lean`, a polynomial is carried as a pair (order `0`, order `1`) in the
variables of a list `L` (the normal coordinates and the transverse coordinate). Two further
variables `θ` (index `it`) and `u` (index `iu`) are small but not of first order: the expansion
keeps every power of `θ` alone and every power of `u` alone (they cancel in the end, by the exact
families), and the product `θ u`; it discards the other products of `θ` and `u`, and all terms of
order `1` containing `θ` or `u`.

* `keep0 it iu m`: a term of order `0` is kept iff `θ` or `u` does not occur in it, or both occur
  to the first power.
* `keep1 it iu m`: a term of order `1` is kept iff neither `θ` nor `u` occurs in it.
* `hornerK`, `substVarK`, `substAllK`: Horner's rule on pairs as in `Trunc22`, filtering after every
  step. The flag says that every filtered polynomial was `7`-integral and that the parts of order
  `1` have positive order in `L` (checked when the code runs, not proved).
* `approx_substAllK`: at an integral point with `‖θ‖, ‖u‖ ≤ r ≤ 1`, the coordinates of `L` at most
  `ε ≤ 1`, and `ε² ≤ δ ≤ ε`, `ε r ≤ δ`, `‖θ‖ ‖u‖ r ≤ δ`, the value of the pair is within `δ` of the
  value of the exact chain of substitutions, which is never computed.
* `approx_startK`: the same for the first pair, made of the parts of order `0` and `1` of a
  polynomial.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Deriv7 NahmDR.FlatExtra NahmDR.Trunc22

namespace NahmDR.Trunc23

/-! ## Splitting by a filter -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_filt_add (v : ℕ → R) (k : Mon → Bool) :
    ∀ p : QPoly, eval v p = eval v (filt k p) + eval v (dropK k p)
  | [] => by simp [filt, dropK]
  | (m, c) :: p => by
    have ih := eval_filt_add v k p
    by_cases h : k m = true
    · have e1 : filt k ((m, c) :: p) = (m, c) :: filt k p := by simp [filt, h]
      have e2 : dropK k ((m, c) :: p) = dropK k p := by simp [dropK, h]
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring
    · have h' : k m = false := by simpa using h
      have e1 : filt k ((m, c) :: p) = filt k p := by simp [filt, h']
      have e2 : dropK k ((m, c) :: p) = (m, c) :: dropK k p := by simp [dropK, h']
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring

end Alg

/-! ## Bounds -/

/-- The discarded terms, each at most `δ`. -/
theorem norm_dropK_le {w : ℕ → C7} {δ : ℝ} (hδ0 : 0 ≤ δ) (k : Mon → Bool) (p : QPoly)
    (hp : intOK p = true) (hd : ∀ t ∈ p, k t.1 = false → ‖evalMon w t.1‖ ≤ δ) :
    ‖eval w (dropK k p)‖ ≤ δ := by
  refine Top5.norm_eval_le_of_terms hδ0 _ fun t ht => ?_
  have ht' : t ∈ p ∧ (!k t.1) = true := List.mem_filter.mp ht
  have h1 : decide (¬ 7 ∣ t.2.den) = true := List.all_eq_true.mp hp t ht'.1
  have hc := UTop.norm_coeff_le (of_decide_eq_true h1)
  have hk : k t.1 = false := by simpa using ht'.2
  have hm := hd t ht'.1 hk
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 1 * δ :=
        mul_le_mul hc hm (norm_nonneg _) zero_le_one
    _ = δ := one_mul δ

/-- **Filtering** changes the value by at most `δ`. -/
theorem norm_filt_sub_le {w : ℕ → C7} {δ : ℝ} (hδ0 : 0 ≤ δ) (k : Mon → Bool) (p : QPoly)
    (hp : intOK p = true) (hd : ∀ t ∈ p, k t.1 = false → ‖evalMon w t.1‖ ≤ δ) :
    ‖eval w p - eval w (filt k p)‖ ≤ δ := by
  have e : eval w p - eval w (filt k p) = eval w (dropK k p) := by
    rw [eval_filt_add w k p]
    ring
  rw [e]
  exact norm_dropK_le hδ0 k p hp hd

theorem norm_evalMon_le_one' {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (m : Mon) :
    ‖evalMon w m‖ ≤ 1 :=
  norm_evalMonAux_le_one hw m 0

/-- `xⁱ yˡ ≤ x y r` for `i, l ≥ 1`, `i + l ≥ 3`, `x, y ≤ r ≤ 1`. -/
theorem pow_pow_le {x y r : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ r) (hy : y ≤ r)
    (hr1 : r ≤ 1) {i l : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l) (h3 : 3 ≤ i + l) :
    x ^ i * y ^ l ≤ x * y * r := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have hr0 : 0 ≤ r := hx0.trans hx
  have hx1 : x ≤ 1 := hx.trans hr1
  have hy1 : y ≤ 1 := hy.trans hr1
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
  have e : x ^ (i' + 1) * y ^ (l' + 1) = x * y * (x ^ i' * y ^ l') := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hxy
  by_cases h0 : i' = 0
  · have hl' : l' ≠ 0 := by omega
    rw [h0, pow_zero, one_mul]
    exact (pow_le_of_le_one hy0 hy1 hl').trans hy
  · calc x ^ i' * y ^ l' ≤ r * 1 :=
          mul_le_mul ((pow_le_of_le_one hx0 hx1 h0).trans hx) (pow_le_one₀ hy0 hy1)
            (pow_nonneg hy0 _) hr0
      _ = r := mul_one r

/-- **A discarded term of order `0`** is at most `δ`. -/
theorem drop0_le {w : ℕ → C7} {r δ : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) {it iu : ℕ} (hne : it ≠ iu)
    (hr1 : r ≤ 1) (ht : ‖w it‖ ≤ r) (hu : ‖w iu‖ ≤ r) (htu : ‖w it‖ * ‖w iu‖ * r ≤ δ)
    (m : Mon) (hk : keep0 it iu m = false) : ‖evalMon w m‖ ≤ δ := by
  unfold keep0 at hk
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have hiu' : (m.set it 0).getD iu 0 = m.getD iu 0 := getD_set_ne m it iu 0 (Ne.symm hne)
  rw [evalMon_extract w m it, evalMon_extract w (m.set it 0) iu, hiu', norm_mul, norm_mul,
    norm_pow, norm_pow]
  have hm := norm_evalMon_le_one' hw ((m.set it 0).set iu 0)
  have hp : ‖w it‖ ^ m.getD it 0 * ‖w iu‖ ^ m.getD iu 0 ≤ ‖w it‖ * ‖w iu‖ * r := by
    refine pow_pow_le (norm_nonneg _) (norm_nonneg _) ht hu hr1 (by omega) (by omega) ?_
    rcases h3 with h | h <;> omega
  calc ‖w it‖ ^ m.getD it 0 * (‖w iu‖ ^ m.getD iu 0 * ‖evalMon w ((m.set it 0).set iu 0)‖) ≤
        ‖w it‖ ^ m.getD it 0 * (‖w iu‖ ^ m.getD iu 0 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
        exact mul_le_mul_of_nonneg_left hm (pow_nonneg (norm_nonneg _) _)
    _ = ‖w it‖ ^ m.getD it 0 * ‖w iu‖ ^ m.getD iu 0 := by ring
    _ ≤ ‖w it‖ * ‖w iu‖ * r := hp
    _ ≤ δ := htu

/-- One factor `xᵢ` with `‖xᵢ‖ ≤ r`, the rest of the monomial at most `ε`. -/
theorem one_factor_le {w : ℕ → C7} {ε r : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) {i : ℕ}
    (hiL : i ∉ L) (hi : ‖w i‖ ≤ r) (hr1 : r ≤ 1) (m : Mon) (hm : 1 ≤ m.getD i 0)
    (hs : 1 ≤ sdegL L m) : ‖evalMon w m‖ ≤ r * ε := by
  rw [evalMon_extract w m i, norm_mul, norm_pow]
  have h1 : ‖w i‖ ^ m.getD i 0 ≤ r :=
    (pow_le_of_le_one (norm_nonneg _) (hi.trans hr1) (by omega)).trans hi
  have h2 : ‖evalMon w (m.set i 0)‖ ≤ ε := by
    have h := norm_evalMon_le_sdeg hw hε0 L hnd hL (m.set i 0)
    rw [sdegL_set hiL] at h
    exact h.trans ((pow_le_pow_of_le_one hε0 hε1 hs).trans (le_of_eq (pow_one ε)))
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans hi)

/-- **A discarded term of order `1`** is at most `δ`. -/
theorem drop1_le {w : ℕ → C7} {ε r δ : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) {it iu : ℕ} (hitL : it ∉ L)
    (hiuL : iu ∉ L) (hr1 : r ≤ 1) (ht : ‖w it‖ ≤ r) (hu : ‖w iu‖ ≤ r) (hεr : r * ε ≤ δ)
    (m : Mon) (hk : keep1 it iu m = false) (hs : 1 ≤ sdegL L m) : ‖evalMon w m‖ ≤ δ := by
  unfold keep1 at hk
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hk
  rcases hk with h | h
  · exact (one_factor_le hw hε0 hε1 hnd hL hitL ht hr1 m (by omega) hs).trans hεr
  · exact (one_factor_le hw hε0 hε1 hnd hL hiuL hu hr1 m (by omega) hs).trans hεr

/-! ## Horner's rule on pairs -/

/-- `Trunc22.jet_step` with the error `δ ≥ ε²`. -/
theorem jet_stepD {x x0 x1 a b r1 r2 A B : C7} {ε δ : ℝ} (hε1 : ε ≤ 1) (hεδ : ε ^ 2 ≤ δ)
    (hx : ‖x‖ ≤ 1) (hx0 : ‖x0‖ ≤ 1) (hx1 : ‖x1‖ ≤ ε) (hxs : ‖x - (x0 + x1)‖ ≤ ε ^ 2)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ ε) (hr1 : ‖r1‖ ≤ 1) (hr2 : ‖r2‖ ≤ ε)
    (hr : ‖r1 + r2 - (A + B)‖ ≤ δ) :
    ‖a + x0 * r1‖ ≤ 1 ∧ ‖b + (x0 * r2 + x1 * r1)‖ ≤ ε ∧
      ‖a + x0 * r1 + (b + (x0 * r2 + x1 * r1)) - (a + x * A + (b + x * B))‖ ≤ δ := by
  have hε0 : 0 ≤ ε := (norm_nonneg x1).trans hx1
  have m1 : ‖x0 * r1‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖x0‖ * ‖r1‖ ≤ 1 * 1 := mul_le_mul hx0 hr1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have m2 : ‖x0 * r2‖ ≤ ε := by
    rw [norm_mul]
    calc ‖x0‖ * ‖r2‖ ≤ 1 * ε := mul_le_mul hx0 hr2 (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have m3 : ‖x1 * r1‖ ≤ ε := by
    rw [norm_mul]
    calc ‖x1‖ * ‖r1‖ ≤ ε * 1 := mul_le_mul hx1 hr1 (norm_nonneg _) hε0
      _ = ε := mul_one ε
  have m4 : ‖r1 + r2‖ ≤ 1 := nle_add hr1 (hr2.trans hε1)
  refine ⟨nle_add ha m1, nle_add hb (nle_add m2 m3), ?_⟩
  have e : a + x0 * r1 + (b + (x0 * r2 + x1 * r1)) - (a + x * A + (b + x * B)) =
      (-(x - (x0 + x1)) * (r1 + r2) + x * (r1 + r2 - (A + B))) + -(x1 * r2) := by ring
  rw [e]
  refine nle_add (nle_add ?_ ?_) ?_
  · rw [norm_mul, norm_neg]
    calc ‖x - (x0 + x1)‖ * ‖r1 + r2‖ ≤ ε ^ 2 * 1 :=
          mul_le_mul hxs m4 (norm_nonneg _) (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
      _ ≤ δ := hεδ
  · rw [norm_mul]
    calc ‖x‖ * ‖r1 + r2 - (A + B)‖ ≤ 1 * δ :=
          mul_le_mul hx hr (norm_nonneg _) zero_le_one
      _ = δ := one_mul _
  · rw [norm_neg, norm_mul]
    calc ‖x1‖ * ‖r2‖ ≤ ε * ε := mul_le_mul hx1 hr2 (norm_nonneg _) hε0
      _ = ε ^ 2 := (sq ε).symm
      _ ≤ δ := hεδ

/-- The hypotheses on the point and the bounds, shared by the statements below. -/
structure Bnd (w : ℕ → C7) (L : List ℕ) (it iu : ℕ) (ε δ r : ℝ) : Prop where
  hw : ∀ i, ‖w i‖ ≤ 1
  hε0 : 0 ≤ ε
  hε1 : ε ≤ 1
  hεδ : ε ^ 2 ≤ δ
  hδε : δ ≤ ε
  hnd : L.Nodup
  hL : ∀ i ∈ L, ‖w i‖ ≤ ε
  hitL : it ∉ L
  hiuL : iu ∉ L
  hne : it ≠ iu
  hr1 : r ≤ 1
  ht : ‖w it‖ ≤ r
  hu : ‖w iu‖ ≤ r
  htu : ‖w it‖ * ‖w iu‖ * r ≤ δ
  hεr : r * ε ≤ δ

theorem Bnd.hδ0 {w : ℕ → C7} {L : List ℕ} {it iu : ℕ} {ε δ r : ℝ}
    (h : Bnd w L it iu ε δ r) : 0 ≤ δ :=
  (sq_nonneg ε).trans h.hεδ

/-- **Filtering a pair.** -/
theorem filt_pair {w : ℕ → C7} {L : List ℕ} {it iu : ℕ} {ε δ r : ℝ}
    (hb : Bnd w L it iu ε δ r) (A B : QPoly) (hA : intOK A = true) (hB : intOK B = true)
    (hsB : smallL L B = true) :
    ‖eval w A - eval w (filt (keep0 it iu) A)‖ ≤ δ ∧
      ‖eval w B - eval w (filt (keep1 it iu) B)‖ ≤ δ := by
  refine ⟨norm_filt_sub_le hb.hδ0 _ A hA fun t _ hk =>
    drop0_le hb.hw hb.hne hb.hr1 hb.ht hb.hu hb.htu t.1 hk,
    norm_filt_sub_le hb.hδ0 _ B hB fun t ht hk => ?_⟩
  have hs : decide (1 ≤ sdegL L t.1) = true := List.all_eq_true.mp hsB t ht
  exact drop1_le hb.hw hb.hε0 hb.hε1 hb.hnd hb.hL hb.hitL hb.hiuL hb.hr1 hb.ht hb.hu hb.hεr t.1 hk
    (of_decide_eq_true hs)

/-- **Horner's rule on pairs with the filters.** The first component of the result is
integral, the second one is at most `ε`, and their sum is within `δ` of the two exact Horner
sums. -/
theorem approx_hornerK {w : ℕ → C7} {L : List ℕ} {it iu : ℕ} {ε δ r : ℝ}
    (hb : Bnd w L it iu ε δ r) {x : C7} (s0 s1 : QPoly)
    (hx : ‖x‖ ≤ 1) (hx0 : ‖eval w s0‖ ≤ 1) (hx1 : ‖eval w s1‖ ≤ ε)
    (hxs : ‖x - (eval w s0 + eval w s1)‖ ≤ ε ^ 2) :
    ∀ gs : List (QPoly × QPoly), (hornerK it iu L s0 s1 gs).2 = true →
      (∀ g ∈ gs, ‖eval w g.1‖ ≤ 1 ∧ ‖eval w g.2‖ ≤ ε) →
      ‖eval w (hornerK it iu L s0 s1 gs).1.1‖ ≤ 1 ∧
        ‖eval w (hornerK it iu L s0 s1 gs).1.2‖ ≤ ε ∧
        ‖eval w (hornerK it iu L s0 s1 gs).1.1 + eval w (hornerK it iu L s0 s1 gs).1.2 -
          (TData.hval x (gs.map fun g => eval w g.1) +
            TData.hval x (gs.map fun g => eval w g.2))‖ ≤ δ
  | [], _, _ => by
    have e1 : (hornerK it iu L s0 s1 []).1.1 = [] := rfl
    have e2 : (hornerK it iu L s0 s1 []).1.2 = [] := rfl
    have e3 : TData.hval x (([] : List (QPoly × QPoly)).map fun g => eval w g.1) = 0 := rfl
    have e4 : TData.hval x (([] : List (QPoly × QPoly)).map fun g => eval w g.2) = 0 := rfl
    rw [e1, e2, e3, e4, eval_nil, add_zero, sub_zero, norm_zero]
    exact ⟨zero_le_one, hb.hε0, hb.hδ0⟩
  | g :: gs, hfl, h => by
    obtain ⟨rr, hrr⟩ : ∃ rr, rr = hornerK it iu L s0 s1 gs := ⟨_, rfl⟩
    obtain ⟨A, hA'⟩ : ∃ A, A = add g.1 (mul s0 rr.1.1) := ⟨_, rfl⟩
    obtain ⟨B, hB'⟩ : ∃ B, B = add g.2 (add (mul s0 rr.1.2) (mul s1 rr.1.1)) := ⟨_, rfl⟩
    have eP1 : (hornerK it iu L s0 s1 (g :: gs)).1.1 = filt (keep0 it iu) A := by
      rw [hA', hrr]
      rfl
    have eP2 : (hornerK it iu L s0 s1 (g :: gs)).1.2 = filt (keep1 it iu) B := by
      rw [hB', hrr]
      rfl
    have eF : (hornerK it iu L s0 s1 (g :: gs)).2 =
        (rr.2 && intOK A && intOK B && smallL L B) := by
      rw [hA', hB', hrr]
      rfl
    rw [eF] at hfl
    simp only [Bool.and_eq_true] at hfl
    obtain ⟨⟨⟨hfl0, hA⟩, hB⟩, hsB⟩ := hfl
    rw [hrr] at hfl0
    obtain ⟨i1, i2, i3⟩ := approx_hornerK hb s0 s1 hx hx0 hx1 hxs gs hfl0
      (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    rw [← hrr] at i1 i2 i3
    obtain ⟨ha, hb'⟩ := h g (List.mem_cons.mpr (Or.inl rfl))
    have f1 : eval w A = eval w g.1 + eval w s0 * eval w rr.1.1 := by
      rw [hA', eval_add, eval_mul]
    have f2 : eval w B =
        eval w g.2 + (eval w s0 * eval w rr.1.2 + eval w s1 * eval w rr.1.1) := by
      rw [hB', eval_add, eval_add, eval_mul, eval_mul]
    obtain ⟨j1, j2, j3⟩ := jet_stepD hb.hε1 hb.hεδ hx hx0 hx1 hxs ha hb' i1 i2 i3
    rw [← f1] at j1
    rw [← f2] at j2
    rw [← f1, ← f2] at j3
    obtain ⟨k1, k2⟩ := filt_pair hb A B hA hB hsB
    have e3 : TData.hval x ((g :: gs).map fun g => eval w g.1) =
        eval w g.1 + x * TData.hval x (gs.map fun g => eval w g.1) := rfl
    have e4 : TData.hval x ((g :: gs).map fun g => eval w g.2) =
        eval w g.2 + x * TData.hval x (gs.map fun g => eval w g.2) := rfl
    rw [eP1, eP2, e3, e4]
    refine ⟨?_, ?_, ?_⟩
    · exact norm_le_one_of_approx (by rw [norm_sub_rev]; exact k1) j1 (hb.hδε.trans hb.hε1)
    · have e : eval w (filt (keep1 it iu) B) =
          eval w B + -(eval w B - eval w (filt (keep1 it iu) B)) := by ring
      rw [e]
      exact nle_add j2 (by rw [norm_neg]; exact k2.trans hb.hδε)
    · have e : eval w (filt (keep0 it iu) A) + eval w (filt (keep1 it iu) B) -
          (eval w g.1 + x * TData.hval x (gs.map fun g => eval w g.1) +
            (eval w g.2 + x * TData.hval x (gs.map fun g => eval w g.2))) =
          (eval w A + eval w B - (eval w g.1 + x * TData.hval x (gs.map fun g => eval w g.1) +
            (eval w g.2 + x * TData.hval x (gs.map fun g => eval w g.2)))) +
          -(eval w A - eval w (filt (keep0 it iu) A)) +
          -(eval w B - eval w (filt (keep1 it iu) B)) := by ring
      rw [e]
      exact nle_add (nle_add j3 (by rw [norm_neg]; exact k1)) (by rw [norm_neg]; exact k2)

/-- **Substitution of one variable in a pair, with the filters.** -/
theorem approx_substVarK {w : ℕ → C7} {L : List ℕ} {it iu : ℕ} {ε δ r : ℝ}
    (hb : Bnd w L it iu ε δ r) {i : ℕ} (hi : i ∉ L) (s : QPoly) (hs : intOK s = true)
    (p : QPoly × QPoly) (hp : pairOK L p = true)
    (hfl : (substVarK it iu L i (partL L 0 s) (partL L 1 s) p).2 = true) :
    ‖eval w (substVarK it iu L i (partL L 0 s) (partL L 1 s) p).1.1 +
        eval w (substVarK it iu L i (partL L 0 s) (partL L 1 s) p).1.2 -
      (eval w (substVar i s p.1) + eval w (substVar i s p.2))‖ ≤ δ := by
  obtain ⟨hxs, hx0, hx1⟩ := split_bounds hb.hw hb.hε0 hb.hε1 hb.hnd hb.hL s hs
  have hx : ‖eval w s‖ ≤ 1 := norm_eval_int hb.hw s hs
  have hp' : ((intOK p.1 && intOK p.2) && smallL L p.2) = true := hp
  rw [Bool.and_eq_true, Bool.and_eq_true] at hp'
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp'
  have hg : ∀ g ∈ groupsJ i p, ‖eval w g.1‖ ≤ 1 ∧ ‖eval w g.2‖ ≤ ε := by
    intro g hg
    unfold groupsJ at hg
    obtain ⟨k, _, e⟩ := List.mem_map.mp hg
    rw [← e]
    exact ⟨norm_eval_int hb.hw (groupAt i k p.1) (intOK_groupAt i k p.1 hp1),
      norm_small_le hb.hw hb.hε0 hb.hε1 hb.hnd hb.hL (groupAt i k p.2)
        (intOK_groupAt i k p.2 hp2) (smallL_groupAt hi k p.2 hp3)⟩
  have h := (approx_hornerK hb (partL L 0 s) (partL L 1 s) hx hx0 hx1 hxs (groupsJ i p) hfl
    hg).2.2
  rw [hval_groupsJ1 w i (eval w s) p, hval_groupsJ2 w i (eval w s) p] at h
  rw [eval_substVar, eval_substVar]
  exact h

/-- The bounds at the point after a chain of substitutions which leaves `L`, `θ`, `u` alone. -/
theorem Bnd.apply {w : ℕ → C7} {L : List ℕ} {it iu : ℕ} {ε δ r : ℝ}
    (hb : Bnd w L it iu ε δ r) {lo n : ℕ} (hout : ∀ i ∈ L, i < lo ∨ n ≤ i)
    (hot : it < lo ∨ n ≤ it) (hou : iu < lo ∨ n ≤ iu) (S : List (ℕ × QPoly))
    (hS : ∀ is ∈ S, (lo ≤ is.1 ∧ is.1 < n) ∧ intOK is.2 = true) :
    Bnd (applyAll w S) L it iu ε δ r := by
  have hS1 : ∀ is ∈ S, lo ≤ is.1 ∧ is.1 < n := fun is his => (hS is his).1
  have et : applyAll w S it = w it := UProd.applyAll_of_out w S hS1 it hot
  have eu : applyAll w S iu = w iu := UProd.applyAll_of_out w S hS1 iu hou
  refine ⟨norm_applyAll_le hb.hw S (fun is his => (hS is his).2), hb.hε0, hb.hε1, hb.hεδ,
    hb.hδε, hb.hnd, ?_, hb.hitL, hb.hiuL, hb.hne, hb.hr1, ?_, ?_, ?_, hb.hεr⟩
  · intro k hk
    rw [UProd.applyAll_of_out w S hS1 k (hout k hk)]
    exact hb.hL k hk
  · rw [et]
    exact hb.ht
  · rw [eu]
    exact hb.hu
  · rw [et, eu]
    exact hb.htu

/-- **A chain of substitutions on pairs, with the filters.** The variables of `[lo, n)` are
replaced by `7`-integral polynomials in the other variables; `L`, `θ`, `u` lie outside `[lo, n)`;
the flag is `true`. Then the value of the resulting pair differs from the value of the exact chain
by at most `δ`. -/
theorem approx_substAllK {w : ℕ → C7} {L : List ℕ} {it iu : ℕ} {ε δ r : ℝ}
    (hb : Bnd w L it iu ε δ r) {lo n : ℕ} (hout : ∀ i ∈ L, i < lo ∨ n ≤ i)
    (hot : it < lo ∨ n ≤ it) (hou : iu < lo ∨ n ≤ iu) :
    ∀ (S : List (ℕ × QPoly)) (p : QPoly × QPoly),
      (∀ is ∈ S, ((lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) ∧ intOK is.2 = true) →
      pairOK L p = true → (substAllK it iu L S p).2 = true →
      ‖eval w (substAllK it iu L S p).1.1 + eval w (substAllK it iu L S p).1.2 -
        (eval w (substAll S p.1) + eval w (substAll S p.2))‖ ≤ δ
  | [], p, _, _, _ => by
    have e : eval w (substAllK it iu L [] p).1.1 + eval w (substAllK it iu L [] p).1.2 -
        (eval w (substAll [] p.1) + eval w (substAll [] p.2)) = 0 := sub_self _
    rw [e, norm_zero]
    exact hb.hδ0
  | (i, s) :: S, p, h, hp, hflag => by
    have hS : ∀ is ∈ S, ((lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) ∧ intOK is.2 = true :=
      fun is his => h is (List.mem_cons_of_mem _ his)
    have hS' : ∀ is ∈ S, (lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0 := fun is his => (hS is his).1
    have hsi : intOK s = true := (h (i, s) (List.mem_cons.mpr (Or.inl rfl))).2
    have hi1 : lo ≤ i := (h (i, s) (List.mem_cons.mpr (Or.inl rfl))).1.1.1
    have hi2 : i < n := (h (i, s) (List.mem_cons.mpr (Or.inl rfl))).1.1.2
    have hiL : i ∉ L := by
      intro hmem
      rcases hout i hmem with h1 | h1
      · omega
      · omega
    obtain ⟨q, hq⟩ : ∃ q : (QPoly × QPoly) × Bool,
        q = substVarK it iu L i (partL L 0 s) (partL L 1 s) p := ⟨_, rfl⟩
    have eA : (substAllK it iu L ((i, s) :: S) p).1 = (substAllK it iu L S q.1).1 := by
      rw [hq]
      rfl
    have eB1 : substAll ((i, s) :: S) p.1 = substAll S (substVar i s p.1) := rfl
    have eB2 : substAll ((i, s) :: S) p.2 = substAll S (substVar i s p.2) := rfl
    have hflag2 : (q.2 && pairOK L q.1 && (substAllK it iu L S q.1).2) = true := by
      rw [hq]
      exact hflag
    simp only [Bool.and_eq_true] at hflag2
    obtain ⟨⟨hq0, hq2⟩, hrest⟩ := hflag2
    have ih := approx_substAllK hb hout hot hou S q.1 hS hq2 hrest
    -- the point after the remaining substitutions
    obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ → C7, w2 = applyAll w S := ⟨_, rfl⟩
    have hb2 : Bnd w2 L it iu ε δ r := by
      rw [hw2]
      exact hb.apply hout hot hou S (fun is his => ⟨(hS is his).1.1, (hS is his).2⟩)
    have tr : ‖eval w2 q.1.1 + eval w2 q.1.2 -
        (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2))‖ ≤ δ := by
      rw [hq] at hq0 ⊢
      exact approx_substVarK hb2 hiL s hsi p hp hq0
    have e1 : eval w (substAll S q.1.1) = eval w2 q.1.1 := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    have e1' : eval w (substAll S q.1.2) = eval w2 q.1.2 := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    have e2 : eval w (substAll S (substVar i s p.1)) = eval w2 (substVar i s p.1) := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    have e2' : eval w (substAll S (substVar i s p.2)) = eval w2 (substVar i s p.2) := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    rw [e1, e1'] at ih
    rw [eA, eB1, eB2, e2, e2']
    have e3 : eval w (substAllK it iu L S q.1).1.1 + eval w (substAllK it iu L S q.1).1.2 -
        (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2)) =
        (eval w (substAllK it iu L S q.1).1.1 + eval w (substAllK it iu L S q.1).1.2 -
          (eval w2 q.1.1 + eval w2 q.1.2)) +
        (eval w2 q.1.1 + eval w2 q.1.2 -
          (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2))) := by ring
    rw [e3]
    exact nle_add ih tr

/-- **The first pair.** For a `7`-integral polynomial, the two filtered parts of order `0` and
`1` are within `δ` of its value. -/
theorem approx_startK {w : ℕ → C7} {L : List ℕ} {it iu : ℕ} {ε δ r : ℝ}
    (hb : Bnd w L it iu ε δ r) (p : QPoly) (hp : intOK p = true) :
    ‖eval w p - (eval w (startK it iu L p).1 + eval w (startK it iu L p).2)‖ ≤ δ := by
  obtain ⟨hxs, -, -⟩ := split_bounds hb.hw hb.hε0 hb.hε1 hb.hnd hb.hL p hp
  obtain ⟨k1, k2⟩ := filt_pair hb (partL L 0 p) (partL L 1 p) (intOK_partL L 0 p hp)
    (intOK_partL L 1 p hp) (smallL_partL L p)
  have eS1 : (startK it iu L p).1 = filt (keep0 it iu) (partL L 0 p) := rfl
  have eS2 : (startK it iu L p).2 = filt (keep1 it iu) (partL L 1 p) := rfl
  rw [eS1, eS2]
  have e : eval w p - (eval w (filt (keep0 it iu) (partL L 0 p)) +
      eval w (filt (keep1 it iu) (partL L 1 p))) =
      (eval w p - (eval w (partL L 0 p) + eval w (partL L 1 p))) +
        (eval w (partL L 0 p) - eval w (filt (keep0 it iu) (partL L 0 p))) +
        (eval w (partL L 1 p) - eval w (filt (keep1 it iu) (partL L 1 p))) := by ring
  rw [e]
  exact nle_add (nle_add (hxs.trans hb.hεδ) k1) k2

end NahmDR.Trunc23
