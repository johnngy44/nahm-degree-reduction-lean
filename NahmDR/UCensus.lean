import NahmDR.UCensusData
import NahmDR.UTop

/-!
# The residue census at a determinant-unit place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma
`canx:census` in the case `v₇(h) > 0`.

**Statement (`census_point`).** Let `q, τ, t, ρ, p ∈ 𝒪` satisfy the three residue congruences
of `UTop.upoint_residue`, with `q`, `qτ - 1`, `qτ - q - 1`, `p`, `p - 1`, `t` units, and let
`(τ₀, t₀, ρ₀) ∈ {0, …, 6}³` be the residues of `(τ, t, ρ)`. If the class is not one of the two
curve classes, then its certificate (`UCensusData.certs`) has a root `q₀`, and `q ≡ q₀`.

**Proof.** Eliminating `p ≡ 2ρ - t²q` gives `L ≡ C ≡ 0`, where `L, C` are integral
polynomials in `q, τ, t, ρ`; replacing `τ, t, ρ` by their residues changes them by less than
`1` (`norm_eval_sub_lt`). The certificate identity `A L + B C ≡ c ∏ uᵢ^{kᵢ} (q - q₀)^m` then
makes the right side small, and `c`, the `uᵢ` are units. With no root this is impossible.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Chart2 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7 NahmDR.Excl7
  NahmDR.Calc NahmDR.QPoly NahmDR.UPlace NahmDR.UTop NahmDR.UCensusData

namespace NahmDR.UCensus

/-! ## Small facts -/

theorem nint_le_one (z : ℤ) : ‖(z : C7)‖ ≤ 1 := by
  have h := norm_coeff_le (c := (z : ℚ)) (by simp)
  rwa [algebraMap_F, Rat.cast_intCast] at h

theorem nnat_le_one (n : ℕ) : ‖(n : C7)‖ ≤ 1 := by
  have h := nint_le_one (n : ℤ)
  rwa [Int.cast_natCast] at h

theorem norm_eq_of_sub_lt {a b : C7} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = b + (a - b) := by ring
  rw [e, ultra_norm_add_of_lt h]

/-! ## Congruent points give congruent values -/

theorem norm_pow_sub_pow_lt {a b : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ < 1
  | 0 => by simp
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [e]
    refine ultra_add_lt ?_ ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt h
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt (norm_pow_sub_pow_lt ha hb h n)

theorem norm_evalMonAux_sub_lt {w w' : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (hw' : ∀ i, ‖w' i‖ ≤ 1)
    (hd : ∀ i, ‖w i - w' i‖ < 1) :
    ∀ (m : Mon) (i : ℕ), ‖evalMonAux w i m - evalMonAux w' i m‖ < 1
  | [], i => by simp [evalMonAux]
  | e :: es, i => by
    rw [evalMonAux, evalMonAux]
    have k : w i ^ e * evalMonAux w (i + 1) es - w' i ^ e * evalMonAux w' (i + 1) es =
        w i ^ e * (evalMonAux w (i + 1) es - evalMonAux w' (i + 1) es) +
          (w i ^ e - w' i ^ e) * evalMonAux w' (i + 1) es := by ring
    rw [k]
    refine ultra_add_lt ?_ ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hw i))).trans_lt
        (norm_evalMonAux_sub_lt hw hw' hd es (i + 1))
    · rw [norm_mul]
      have hb : ‖evalMonAux w' (i + 1) es‖ ≤ 1 :=
        norm_evalMonAux_le (n := i + 1 + es.length) (fun k _ => hw' k) es (i + 1) le_rfl
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt
        (norm_pow_sub_pow_lt (hw i) (hw' i) (hd i) e)

/-- **Integral polynomials take congruent values at congruent integral points.** -/
theorem norm_eval_sub_lt {w w' : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (hw' : ∀ i, ‖w' i‖ ≤ 1)
    (hd : ∀ i, ‖w i - w' i‖ < 1) :
    ∀ p : QPoly, (p.all fun t => decide (¬ 7 ∣ t.2.den)) = true →
      ‖eval w p - eval w' p‖ < 1
  | [], _ => by simp
  | (m, c) :: p, hp => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [eval_cons, eval_cons]
    have k : algebraMap ℚ C7 c * evalMon w m + eval w p -
        (algebraMap ℚ C7 c * evalMon w' m + eval w' p) =
        algebraMap ℚ C7 c * (evalMon w m - evalMon w' m) + (eval w p - eval w' p) := by ring
    rw [k]
    refine ultra_add_lt ?_ (norm_eval_sub_lt hw hw' hd p hp.2)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_le hp.1)).trans_lt
      (norm_evalMonAux_sub_lt hw hw' hd m 0)

/-! ## Values of the census polynomials -/

/-- The point `(a, b, c, d)` in the variables `q, τ, t, ρ`. -/
noncomputable def w4 (a b c d : C7) : ℕ → C7 := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else 0

theorem w4_le {a b c d : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ∀ i, ‖w4 a b c d i‖ ≤ 1 := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · interval_cases i <;> simp [w4, ha, hb, hc, hd]
  · have k0 : i ≠ 0 := by omega
    have k1 : i ≠ 1 := by omega
    have k2 : i ≠ 2 := by omega
    have k3 : i ≠ 3 := by omega
    simp [w4, k0, k1, k2, k3]

theorem w4_sub {a b c d a' b' c' d' : C7} (ha : ‖a - a'‖ < 1) (hb : ‖b - b'‖ < 1)
    (hc : ‖c - c'‖ < 1) (hd : ‖d - d'‖ < 1) :
    ∀ i, ‖w4 a b c d i - w4 a' b' c' d' i‖ < 1 := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · interval_cases i <;> simp [w4, ha, hb, hc, hd]
  · have k0 : i ≠ 0 := by omega
    have k1 : i ≠ 1 := by omega
    have k2 : i ≠ 2 := by omega
    have k3 : i ≠ 3 := by omega
    simp [w4, k0, k1, k2, k3]

theorem eval_L4 (a b c d : C7) : eval (w4 a b c d) L4 =
    2 * (2 * d - c ^ 2 * a) - 1 +
      c * (3 * a ^ 2 * b ^ 2 - 3 * a ^ 2 * b - 4 * a * b + 2 * a + 1) := by
  have e0 : w4 a b c d 0 = a := by simp [w4]
  have e1 : w4 a b c d 1 = b := by simp [w4]
  have e2 : w4 a b c d 2 = c := by simp [w4]
  have e3 : w4 a b c d 3 = d := by simp [w4]
  simp only [L4, p4, eval_add, eval_sub, eval_neg, eval_mul, eval_smul, eval_pow, eval_const,
    eval_var, algebraMap_F, e0, e1, e2, e3]
  push_cast
  ring

theorem eval_C4 (a b c d : C7) : eval (w4 a b c d) C4 =
    (2 * d - c ^ 2 * a) * (2 * d - c ^ 2 * a - 1) - c ^ 3 * a * (a * b - 1) * (a * b - a - 1) := by
  have e0 : w4 a b c d 0 = a := by simp [w4]
  have e1 : w4 a b c d 1 = b := by simp [w4]
  have e2 : w4 a b c d 2 = c := by simp [w4]
  have e3 : w4 a b c d 3 = d := by simp [w4]
  simp only [C4, p4, eval_add, eval_sub, eval_neg, eval_mul, eval_smul, eval_pow, eval_const,
    eval_var, algebraMap_F, e0, e1, e2, e3]
  push_cast
  ring

theorem eval_Lfor (q : C7) (τ0 t0 ρ0 : ℕ) : eval (fun _ => q) (Lfor τ0 t0 ρ0) =
    2 * (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) - 1 +
      (t0 : C7) * (3 * q ^ 2 * (τ0 : C7) ^ 2 - 3 * q ^ 2 * τ0 - 4 * q * τ0 + 2 * q + 1) := by
  simp only [Lfor, pfor, P3for, qv, cq, eval_add, eval_smul, eval_pow, eval_const, eval_var,
    algebraMap_F]
  push_cast
  ring

theorem eval_Cfor (q : C7) (τ0 t0 ρ0 : ℕ) : eval (fun _ => q) (Cfor τ0 t0 ρ0) =
    (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) * (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q - 1) -
      (t0 : C7) ^ 3 * q * (q * τ0 - 1) * (q * τ0 - q - 1) := by
  simp only [Cfor, pfor, qv, cq, eval_add, eval_sub, eval_mul, eval_smul, eval_pow, eval_const,
    eval_var, algebraMap_F]
  push_cast
  ring

theorem norm_eval_ofCoeffs_le {q : C7} (hq : ‖q‖ ≤ 1) :
    ∀ l : List ℤ, ‖eval (fun _ => q) (ofCoeffs l)‖ ≤ 1
  | [] => by simp [ofCoeffs]
  | c :: cs => by
    rw [ofCoeffs, eval_add, eval_mul]
    have k1 : eval (fun _ => q) (cq (c : ℚ)) = (c : C7) := by simp [cq, eval_const, algebraMap_F]
    have k2 : eval (fun _ => q) qv = q := by simp [qv, eval_var]
    rw [k1, k2]
    refine ultra_add_le (nint_le_one c) ?_
    rw [norm_mul]
    exact mul_le_one₀ hq (norm_nonneg _) (norm_eval_ofCoeffs_le hq cs)

/-- **A polynomial with coefficients in `7ℤ` is small at an integral point.** -/
theorem norm_eval_div7_lt {q : C7} (hq : ‖q‖ ≤ 1) :
    ∀ p : QPoly, p.all div7 = true → ‖eval (fun _ => q) p‖ < 1
  | [], _ => by simp
  | (m, c) :: p, hp => by
    simp only [List.all_cons, Bool.and_eq_true, div7, decide_eq_true_eq] at hp
    obtain ⟨⟨hden, h7⟩, hp⟩ := hp
    rw [eval_cons]
    refine ultra_add_lt ?_ (norm_eval_div7_lt hq p hp)
    obtain ⟨k, hk⟩ := h7
    have hc : c = ((7 * k : ℤ) : ℚ) := by rw [← hk, Rat.coe_int_num_of_den_eq_one hden]
    have hm : ‖evalMon (fun _ => q) m‖ ≤ 1 :=
      norm_evalMonAux_le (n := m.length) (fun _ _ => hq) m 0 (by omega)
    rw [norm_mul, hc, algebraMap_F]
    push_cast
    rw [norm_mul, C7.norm_seven]
    calc (7 : ℝ)⁻¹ * ‖(k : C7)‖ * ‖evalMon (fun _ => q) m‖ ≤ 7⁻¹ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (nint_le_one k) (by norm_num)) hm
            (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num

theorem norm_eval_prodU {q : C7} :
    ∀ (us : List QPoly) (ks : List ℕ), (∀ u ∈ us, ‖eval (fun _ => q) u‖ = 1) →
      ‖eval (fun _ => q) (prodU us ks)‖ = 1
  | u :: us, k :: ks, h => by
    rw [prodU, eval_mul, eval_pow, norm_mul, norm_pow, h u (by simp), one_pow, one_mul]
    exact norm_eval_prodU us ks fun v hv => h v (by simp [hv])
  | [], _, _ => by
    show ‖eval (fun _ => q) (cq 1)‖ = 1
    simp [cq, eval_const]
  | _ :: _, [], _ => by
    show ‖eval (fun _ => q) (cq 1)‖ = 1
    simp [cq, eval_const]

/-! ## The census at a point -/

theorem class_cert {τ0 t0 ρ0 : ℕ} (hτ0 : τ0 < 7) (ht0 : t0 < 7) (hρ0 : ρ0 < 7) (ht00 : t0 ≠ 0)
    (hnc : isCurve τ0 t0 ρ0 = false) :
    ∃ z : Cert, cert τ0 t0 ρ0 = some z ∧ certOK τ0 t0 ρ0 z = true := by
  have h1 := List.all_eq_true.mp certs_ok τ0 (List.mem_range.mpr hτ0)
  have h2 := List.all_eq_true.mp h1 t0 (List.mem_range.mpr ht0)
  have h3 := List.all_eq_true.mp h2 ρ0 (List.mem_range.mpr hρ0)
  have hb : (t0 == 0) = false := by simpa using ht00
  unfold classOK at h3
  rw [hb, hnc, Bool.false_or, Bool.false_or] at h3
  cases hc : cert τ0 t0 ρ0 with
  | none =>
    rw [hc] at h3
    exact absurd h3 (by simp)
  | some z =>
    rw [hc] at h3
    exact ⟨z, rfl, h3⟩

/-- **The census.** Outside the two curve classes, `q` is congruent to the root of the class
certificate (and a class without root has no unit place). -/
theorem census_point {q τ t ρ p : C7} (hq : ‖q‖ = 1) (hτ : ‖τ‖ ≤ 1) (ht : ‖t‖ = 1)
    (hρ : ‖ρ‖ ≤ 1) (u2 : ‖q * τ - 1‖ = 1) (u3 : ‖q * τ - q - 1‖ = 1) (up : ‖p‖ = 1)
    (up1 : ‖p - 1‖ = 1)
    (R1 : ‖p + t ^ 2 * q - 2 * ρ‖ < 1)
    (R2 : ‖p * (p - 1) - t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)‖ < 1)
    (R3 : ‖2 * p - 1 + t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)‖ < 1)
    {τ0 t0 ρ0 : ℕ} (hτ0 : τ0 < 7) (ht0 : t0 < 7) (hρ0 : ρ0 < 7)
    (cτ : ‖τ - τ0‖ < 1) (ct : ‖t - t0‖ < 1) (cρ : ‖ρ - ρ0‖ < 1)
    (hnc : isCurve τ0 t0 ρ0 = false) :
    ∃ z : Cert, cert τ0 t0 ρ0 = some z ∧ ∃ a : ℕ, z.q0 = some a ∧ ‖q - a‖ < 1 := by
  have nτ0 : ‖(τ0 : C7)‖ ≤ 1 := nnat_le_one τ0
  have nt0 : ‖(t0 : C7)‖ ≤ 1 := nnat_le_one t0
  have nρ0 : ‖(ρ0 : C7)‖ ≤ 1 := nnat_le_one ρ0
  have h2 : ‖(2 : C7)‖ = 1 := C7.norm_two
  have ht00 : t0 ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, sub_zero, ht] at ct
    exact lt_irrefl _ ct
  obtain ⟨z, hz, hok⟩ := class_cert hτ0 ht0 hρ0 ht00 hnc
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hc7, hall⟩ := hok
  have mq : q ∈ O7 := mem_O7.mpr hq.le
  have mτ : τ ∈ O7 := mem_O7.mpr hτ
  have mt : t ∈ O7 := mem_O7.mpr ht.le
  have mρ : ρ ∈ O7 := mem_O7.mpr hρ
  -- `p' = 2ρ - t²q` is congruent to `p`
  have hpp : ‖p - (2 * ρ - t ^ 2 * q)‖ < 1 := by
    have e : p - (2 * ρ - t ^ 2 * q) = p + t ^ 2 * q - 2 * ρ := by ring
    rw [e]
    exact R1
  have mp' : 2 * ρ - t ^ 2 * q ∈ O7 :=
    sub_mem (mul_mem (mem_O7.mpr h2.le) mρ) (mul_mem (pow_mem mt 2) mq)
  -- `L` and `C` are small at `(q, τ, t, ρ)`
  have La : ‖2 * (2 * ρ - t ^ 2 * q) - 1 +
      t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)‖ < 1 := by
    have e : 2 * (2 * ρ - t ^ 2 * q) - 1 +
        t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1) =
        (2 * p - 1 + t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)) +
          -(2 * (p + t ^ 2 * q - 2 * ρ)) := by ring
    rw [e]
    refine ultra_add_lt R3 ?_
    rw [norm_neg, norm_mul, h2, one_mul]
    exact R1
  have Ca : ‖(2 * ρ - t ^ 2 * q) * (2 * ρ - t ^ 2 * q - 1) -
      t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)‖ < 1 := by
    have e : (2 * ρ - t ^ 2 * q) * (2 * ρ - t ^ 2 * q - 1) -
        t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1) =
        (p * (p - 1) - t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)) +
          -((p - (2 * ρ - t ^ 2 * q)) * (p + (2 * ρ - t ^ 2 * q) - 1)) := by ring
    rw [e]
    refine ultra_add_lt R2 ?_
    have hm : ‖p + (2 * ρ - t ^ 2 * q) - 1‖ ≤ 1 :=
      mem_O7.mp (sub_mem (add_mem (mem_O7.mpr up.le) mp') (one_mem O7))
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hm).trans_lt hpp
  -- the same at the residues
  have hw := w4_le hq.le hτ ht.le hρ
  have hw' := w4_le (a := q) hq.le nτ0 nt0 nρ0
  have hd := w4_sub (a := q) (a' := q) (by rw [sub_self, norm_zero]; norm_num) cτ ct cρ
  obtain ⟨iL, iC⟩ := LC_int
  have dL := norm_eval_sub_lt hw hw' hd L4 iL
  have dC := norm_eval_sub_lt hw hw' hd C4 iC
  rw [eval_L4, eval_L4] at dL
  rw [eval_C4, eval_C4] at dC
  have Lr : ‖eval (fun _ => q) (Lfor τ0 t0 ρ0)‖ < 1 := by
    rw [eval_Lfor]
    have e : 2 * (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) - 1 +
        (t0 : C7) * (3 * q ^ 2 * (τ0 : C7) ^ 2 - 3 * q ^ 2 * τ0 - 4 * q * τ0 + 2 * q + 1) =
        (2 * (2 * ρ - t ^ 2 * q) - 1 +
          t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)) +
        -((2 * (2 * ρ - t ^ 2 * q) - 1 +
          t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)) -
          (2 * (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) - 1 +
            (t0 : C7) * (3 * q ^ 2 * (τ0 : C7) ^ 2 - 3 * q ^ 2 * τ0 - 4 * q * τ0 + 2 * q + 1)))
        := by ring
    rw [e]
    refine ultra_add_lt La ?_
    rw [norm_neg]
    exact dL
  have Cr : ‖eval (fun _ => q) (Cfor τ0 t0 ρ0)‖ < 1 := by
    rw [eval_Cfor]
    have e : (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) * (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q - 1) -
        (t0 : C7) ^ 3 * q * (q * τ0 - 1) * (q * τ0 - q - 1) =
        ((2 * ρ - t ^ 2 * q) * (2 * ρ - t ^ 2 * q - 1) -
          t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)) +
        -(((2 * ρ - t ^ 2 * q) * (2 * ρ - t ^ 2 * q - 1) -
          t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)) -
          ((2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) * (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q - 1) -
            (t0 : C7) ^ 3 * q * (q * τ0 - 1) * (q * τ0 - q - 1))) := by ring
    rw [e]
    refine ultra_add_lt Ca ?_
    rw [norm_neg]
    exact dC
  -- the unit factors at the residues
  have cp : ‖(2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) - p‖ < 1 := by
    have e : (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) - p =
        2 * ((ρ0 : C7) - ρ) + -(((t0 : C7) - t) * ((t0 : C7) + t) * q) +
          -(p - (2 * ρ - t ^ 2 * q)) := by ring
    rw [e]
    refine ultra_add_lt (ultra_add_lt ?_ ?_) ?_
    · rw [norm_mul, h2, one_mul, ← norm_neg, neg_sub]
      exact cρ
    · rw [norm_neg, norm_mul, norm_mul]
      have hs : ‖(t0 : C7) + t‖ ≤ 1 := ultra_add_le nt0 ht.le
      have hd' : ‖(t0 : C7) - t‖ < 1 := by rw [← norm_neg, neg_sub]; exact ct
      calc ‖(t0 : C7) - t‖ * ‖(t0 : C7) + t‖ * ‖q‖ ≤ ‖(t0 : C7) - t‖ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) hq.le (norm_nonneg _)
              (by positivity)
        _ < 1 := by rw [mul_one, mul_one]; exact hd'
    · rw [norm_neg]
      exact hpp
  have cτq : ‖q * (τ0 : C7) - q * τ‖ < 1 := by
    rw [← mul_sub, norm_mul, hq, one_mul, ← norm_neg, neg_sub]
    exact cτ
  have hU : ∀ u ∈ ufor τ0 t0 ρ0, ‖eval (fun _ => q) u‖ = 1 := by
    intro u hu
    simp only [ufor, List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp only [qv, eval_var]
      exact hq
    · have e : eval (fun _ => q) (add (smul τ0 qv) (cq (-1))) = q * τ0 - 1 := by
        simp only [qv, cq, eval_add, eval_smul, eval_var, eval_const, algebraMap_F]
        push_cast
        ring
      rw [e]
      have k : q * (τ0 : C7) - 1 - (q * τ - 1) = q * τ0 - q * τ := by ring
      exact (norm_eq_of_sub_lt (by rw [k, u2]; exact cτq)).trans u2
    · have e : eval (fun _ => q) (add (smul ((τ0 : ℚ) - 1) qv) (cq (-1))) = q * τ0 - q - 1 := by
        simp only [qv, cq, eval_add, eval_smul, eval_var, eval_const, algebraMap_F]
        push_cast
        ring
      rw [e]
      have k : q * (τ0 : C7) - q - 1 - (q * τ - q - 1) = q * τ0 - q * τ := by ring
      exact (norm_eq_of_sub_lt (by rw [k, u3]; exact cτq)).trans u3
    · have e : eval (fun _ => q) (pfor t0 ρ0) = 2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q := by
        simp only [pfor, qv, cq, eval_add, eval_smul, eval_var, eval_const, algebraMap_F]
        push_cast
        ring
      rw [e]
      exact (norm_eq_of_sub_lt (by rw [up]; exact cp)).trans up
    · have e : eval (fun _ => q) (add (pfor t0 ρ0) (cq (-1))) =
          2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q - 1 := by
        simp only [pfor, qv, cq, eval_add, eval_smul, eval_var, eval_const, algebraMap_F]
        push_cast
        ring
      rw [e]
      have k : 2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q - 1 - (p - 1) =
          (2 * (ρ0 : C7) - (t0 : C7) ^ 2 * q) - p := by ring
      exact (norm_eq_of_sub_lt (by rw [k, up1]; exact cp)).trans up1
  -- the certificate
  have hD := norm_eval_div7_lt hq.le _ hall
  rw [eval_sub, eval_add, eval_mul, eval_mul] at hD
  have hAB : ‖eval (fun _ => q) (ofCoeffs z.A) * eval (fun _ => q) (Lfor τ0 t0 ρ0) +
      eval (fun _ => q) (ofCoeffs z.B) * eval (fun _ => q) (Cfor τ0 t0 ρ0)‖ < 1 := by
    refine ultra_add_lt ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_eval_ofCoeffs_le hq.le _)).trans_lt Lr
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_eval_ofCoeffs_le hq.le _)).trans_lt Cr
  have hR : ‖eval (fun _ => q) (rhs τ0 t0 ρ0 z)‖ < 1 := by
    have e : eval (fun _ => q) (rhs τ0 t0 ρ0 z) =
        (eval (fun _ => q) (ofCoeffs z.A) * eval (fun _ => q) (Lfor τ0 t0 ρ0) +
          eval (fun _ => q) (ofCoeffs z.B) * eval (fun _ => q) (Cfor τ0 t0 ρ0)) +
        -(eval (fun _ => q) (ofCoeffs z.A) * eval (fun _ => q) (Lfor τ0 t0 ρ0) +
          eval (fun _ => q) (ofCoeffs z.B) * eval (fun _ => q) (Cfor τ0 t0 ρ0) -
          eval (fun _ => q) (rhs τ0 t0 ρ0 z)) := by ring
    rw [e]
    refine ultra_add_lt hAB ?_
    rw [norm_neg]
    exact hD
  have nc : ‖eval (fun _ => q) (cq (z.c : ℚ))‖ = 1 := by
    have e : eval (fun _ => q) (cq (z.c : ℚ)) = (z.c : C7) := by
      simp [cq, eval_const, algebraMap_F]
    rw [e]
    exact C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hc7)
  rw [rhs, eval_mul, eval_mul, norm_mul, norm_mul, nc, one_mul,
    norm_eval_prodU _ _ hU, one_mul] at hR
  -- the root
  refine ⟨z, hz, ?_⟩
  cases hq0 : z.q0 with
  | none =>
    simp only [tailP, hq0, cq, eval_const, map_one, norm_one] at hR
    exact absurd hR (lt_irrefl 1)
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simp only [tailP, hq0] at hR
    rw [eval_pow, norm_pow] at hR
    have e : eval (fun _ => q) (add qv (cq (-(a : ℚ)))) = q - a := by
      simp only [qv, cq, eval_add, eval_var, eval_const, algebraMap_F]
      push_cast
      ring
    rw [e] at hR
    rcases Nat.eq_zero_or_pos z.m with hm | hm
    · rw [hm, pow_zero] at hR
      exact absurd hR (lt_irrefl 1)
    · exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp hR

end NahmDR.UCensus
