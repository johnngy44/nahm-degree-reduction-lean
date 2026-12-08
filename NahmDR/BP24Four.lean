import NahmDR.BP24Est

/-!
# The boundary pairs: four points

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18, the
uniqueness of the lift (Lemma 24.7). Two places with the same residue are compared through their
base points: four points `w₁₁, w₁₀, w₀₁, w₀₀` (first index: which place; second index: the place
(`1`) or its base point (`0`)). This file bounds the second difference

  `m(w₁₁) − m(w₁₀) − m(w₀₁) + m(w₀₀)`

of a monomial (`norm_dd_evalMonAux`) from the sizes `σₖ` of the coordinates, their variations in
the two directions (`σₖ r₁`, `σₖ r₂`), and their mixed variations (`σₖ ρ`, with `r₁ r₂ ≤ ρ`), and
deduces the bounds for the two kinds of remainder:

* `norm_remA4`: a remainder of weight `≥ M + 1` moves by at most `c^{M+1} ρ`;
* `norm_remL4`: a remainder of the first-order computation moves by at most `μ (s r̂)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24

namespace NahmDR.BP

/-! ## The second difference of a product -/

theorem dd_mul (g11 g10 g01 g00 h11 h10 h01 h00 : C7) :
    g11 * h11 - g10 * h10 - g01 * h01 + g00 * h00 =
      g11 * (h11 - h10 - h01 + h00) + (g11 - g10 - g01 + g00) * h01 +
        (g11 - g10) * (h10 - h00) + (g10 - g00) * (h01 - h00) := by
  ring

theorem nle_add4 {a b c d : C7} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hd : ‖d‖ ≤ M) : ‖a + b + c + d‖ ≤ M :=
  Excl7.ultra_add_le (Excl7.ultra_add_le (Excl7.ultra_add_le ha hb) hc) hd

/-- **Four points, a power.** -/
theorem norm_dd_pow {a11 a10 a01 a00 : C7} {σ r1 r2 ρ : ℝ} (hσ : 0 ≤ σ) (h1 : 0 ≤ r1)
    (h2 : 0 ≤ r2) (hρ : 0 ≤ ρ) (hr : r1 * r2 ≤ ρ) (s11 : ‖a11‖ ≤ σ) (s10 : ‖a10‖ ≤ σ)
    (s01 : ‖a01‖ ≤ σ) (s00 : ‖a00‖ ≤ σ) (d1 : ‖a10 - a00‖ ≤ σ * r1)
    (d2a : ‖a11 - a10‖ ≤ σ * r2) (d2b : ‖a01 - a00‖ ≤ σ * r2)
    (dm : ‖a11 - a10 - a01 + a00‖ ≤ σ * ρ) :
    ∀ n : ℕ, ‖a11 ^ n - a10 ^ n - a01 ^ n + a00 ^ n‖ ≤ σ ^ n * ρ
  | 0 => by
    have e : a11 ^ 0 - a10 ^ 0 - a01 ^ 0 + a00 ^ 0 = 0 := by ring
    rw [e, norm_zero, pow_zero, one_mul]
    exact hρ
  | n + 1 => by
    have ih := norm_dd_pow hσ h1 h2 hρ hr s11 s10 s01 s00 d1 d2a d2b dm n
    have e : a11 ^ (n + 1) - a10 ^ (n + 1) - a01 ^ (n + 1) + a00 ^ (n + 1) =
        a11 * (a11 ^ n - a10 ^ n - a01 ^ n + a00 ^ n) + (a11 - a10 - a01 + a00) * a01 ^ n +
          (a11 - a10) * (a10 ^ n - a00 ^ n) + (a10 - a00) * (a01 ^ n - a00 ^ n) := by
      ring
    rw [e]
    have hσn : 0 ≤ σ ^ n := pow_nonneg hσ n
    refine nle_add4 ?_ ?_ ?_ ?_
    · rw [norm_mul]
      calc ‖a11‖ * ‖a11 ^ n - a10 ^ n - a01 ^ n + a00 ^ n‖ ≤ σ * (σ ^ n * ρ) :=
            mul_le_mul s11 ih (norm_nonneg _) hσ
        _ = σ ^ (n + 1) * ρ := by ring
    · rw [norm_mul, norm_pow]
      calc ‖a11 - a10 - a01 + a00‖ * ‖a01‖ ^ n ≤ (σ * ρ) * σ ^ n :=
            mul_le_mul dm (pow_le_pow_left₀ (norm_nonneg _) s01 n)
              (pow_nonneg (norm_nonneg _) n) (mul_nonneg hσ hρ)
        _ = σ ^ (n + 1) * ρ := by ring
    · rw [norm_mul]
      calc ‖a11 - a10‖ * ‖a10 ^ n - a00 ^ n‖ ≤ (σ * r2) * (σ ^ n * r1) :=
            mul_le_mul d2a (norm_pow_sub_pow_size hσ h1 s10 s00 d1 n) (norm_nonneg _)
              (mul_nonneg hσ h2)
        _ = σ ^ (n + 1) * (r1 * r2) := by ring
        _ ≤ σ ^ (n + 1) * ρ := mul_le_mul_of_nonneg_left hr (pow_nonneg hσ _)
    · rw [norm_mul]
      calc ‖a10 - a00‖ * ‖a01 ^ n - a00 ^ n‖ ≤ (σ * r1) * (σ ^ n * r2) :=
            mul_le_mul d1 (norm_pow_sub_pow_size hσ h2 s01 s00 d2b n) (norm_nonneg _)
              (mul_nonneg hσ h1)
        _ = σ ^ (n + 1) * (r1 * r2) := by ring
        _ ≤ σ ^ (n + 1) * ρ := mul_le_mul_of_nonneg_left hr (pow_nonneg hσ _)

/-- **Four points, one monomial.** -/
theorem norm_dd_evalMonAux {w11 w10 w01 w00 : ℕ → C7} {σ : ℕ → ℝ} {r1 r2 ρ : ℝ}
    (h0 : ∀ k, 0 ≤ σ k) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (hρ : 0 ≤ ρ) (hr : r1 * r2 ≤ ρ)
    (s11 : ∀ k, ‖w11 k‖ ≤ σ k) (s10 : ∀ k, ‖w10 k‖ ≤ σ k) (s01 : ∀ k, ‖w01 k‖ ≤ σ k)
    (s00 : ∀ k, ‖w00 k‖ ≤ σ k) (d1 : ∀ k, ‖w10 k - w00 k‖ ≤ σ k * r1)
    (d2a : ∀ k, ‖w11 k - w10 k‖ ≤ σ k * r2) (d2b : ∀ k, ‖w01 k - w00 k‖ ≤ σ k * r2)
    (dm : ∀ k, ‖w11 k - w10 k - w01 k + w00 k‖ ≤ σ k * ρ) :
    ∀ (i : ℕ) (m : Mon), ‖evalMonAux w11 i m - evalMonAux w10 i m - evalMonAux w01 i m +
      evalMonAux w00 i m‖ ≤ sizeAux σ i m * ρ
  | i, [] => by
    have e : evalMonAux w11 i [] - evalMonAux w10 i [] - evalMonAux w01 i [] +
        evalMonAux w00 i [] = 0 := by
      show (1 : C7) - 1 - 1 + 1 = 0
      ring
    have e2 : sizeAux σ i [] = 1 := rfl
    rw [e, norm_zero, e2, one_mul]
    exact hρ
  | i, e :: es => by
    have ih := norm_dd_evalMonAux h0 h1 h2 hρ hr s11 s10 s01 s00 d1 d2a d2b dm (i + 1) es
    have hS := sizeAux_nonneg h0 (i + 1) es
    have hσe : 0 ≤ σ i ^ e := pow_nonneg (h0 i) e
    have e1 : ∀ w : ℕ → C7, evalMonAux w i (e :: es) = w i ^ e * evalMonAux w (i + 1) es :=
      fun _ => rfl
    have e2 : sizeAux σ i (e :: es) = σ i ^ e * sizeAux σ (i + 1) es := rfl
    rw [e1 w11, e1 w10, e1 w01, e1 w00, e2, dd_mul]
    refine nle_add4 ?_ ?_ ?_ ?_
    · rw [norm_mul, norm_pow]
      calc ‖w11 i‖ ^ e * ‖evalMonAux w11 (i + 1) es - evalMonAux w10 (i + 1) es -
            evalMonAux w01 (i + 1) es + evalMonAux w00 (i + 1) es‖ ≤
            σ i ^ e * (sizeAux σ (i + 1) es * ρ) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (s11 i) e) ih (norm_nonneg _) hσe
        _ = σ i ^ e * sizeAux σ (i + 1) es * ρ := by ring
    · rw [norm_mul]
      calc ‖w11 i ^ e - w10 i ^ e - w01 i ^ e + w00 i ^ e‖ * ‖evalMonAux w01 (i + 1) es‖ ≤
            (σ i ^ e * ρ) * sizeAux σ (i + 1) es :=
          mul_le_mul (norm_dd_pow (h0 i) h1 h2 hρ hr (s11 i) (s10 i) (s01 i) (s00 i) (d1 i)
            (d2a i) (d2b i) (dm i) e) (norm_evalMonAux_le_size s01 (i + 1) es) (norm_nonneg _)
            (mul_nonneg hσe hρ)
        _ = σ i ^ e * sizeAux σ (i + 1) es * ρ := by ring
    · rw [norm_mul]
      calc ‖w11 i ^ e - w10 i ^ e‖ * ‖evalMonAux w10 (i + 1) es - evalMonAux w00 (i + 1) es‖ ≤
            (σ i ^ e * r2) * (sizeAux σ (i + 1) es * r1) :=
          mul_le_mul (norm_pow_sub_pow_size (h0 i) h2 (s11 i) (s10 i) (d2a i) e)
            (norm_evalMonAux_sub_size h0 h1 s10 s00 d1 (i + 1) es) (norm_nonneg _)
            (mul_nonneg hσe h2)
        _ = σ i ^ e * sizeAux σ (i + 1) es * (r1 * r2) := by ring
        _ ≤ σ i ^ e * sizeAux σ (i + 1) es * ρ :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg hσe hS)
    · rw [norm_mul]
      calc ‖w10 i ^ e - w00 i ^ e‖ * ‖evalMonAux w01 (i + 1) es - evalMonAux w00 (i + 1) es‖ ≤
            (σ i ^ e * r1) * (sizeAux σ (i + 1) es * r2) :=
          mul_le_mul (norm_pow_sub_pow_size (h0 i) h1 (s10 i) (s00 i) (d1 i) e)
            (norm_evalMonAux_sub_size h0 h2 s01 s00 d2b (i + 1) es) (norm_nonneg _)
            (mul_nonneg hσe h1)
        _ = σ i ^ e * sizeAux σ (i + 1) es * (r1 * r2) := by ring
        _ ≤ σ i ^ e * sizeAux σ (i + 1) es * ρ :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg hσe hS)

/-- **Four points, a polynomial.** -/
theorem norm_eval_dd_le {w11 w10 w01 w00 : ℕ → C7} {B : ℝ} (hB : 0 ≤ B) :
    ∀ p : QPoly, (∀ t ∈ p, IntQ t.2 ∧
      ‖evalMon w11 t.1 - evalMon w10 t.1 - evalMon w01 t.1 + evalMon w00 t.1‖ ≤ B) →
      ‖eval w11 p - eval w10 p - eval w01 p + eval w00 p‖ ≤ B
  | [], _ => by
    have e : eval w11 [] - eval w10 [] - eval w01 [] + eval w00 [] = 0 := by
      rw [eval_nil, eval_nil, eval_nil, eval_nil]
      ring
    rw [e, norm_zero]
    exact hB
  | (m, c) :: p, h => by
    rw [eval_cons, eval_cons, eval_cons, eval_cons]
    have k : algebraMap ℚ C7 c * evalMon w11 m + eval w11 p -
        (algebraMap ℚ C7 c * evalMon w10 m + eval w10 p) -
        (algebraMap ℚ C7 c * evalMon w01 m + eval w01 p) +
        (algebraMap ℚ C7 c * evalMon w00 m + eval w00 p) =
        algebraMap ℚ C7 c * (evalMon w11 m - evalMon w10 m - evalMon w01 m + evalMon w00 m) +
          (eval w11 p - eval w10 p - eval w01 p + eval w00 p) := by
      ring
    rw [k]
    refine Excl7.ultra_add_le ?_
      (norm_eval_dd_le hB p fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨hc, hm⟩ := h (m, c) (by simp)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (UTop.norm_coeff_le hc)).trans hm

/-! ## The remainder of `KA`, four points -/

/-- **The remainder of `KA j` at four points.** -/
theorem norm_remA4 {v11 v10 v01 v00 : ℕ → C7} {c r1 r2 ρ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (hρ : 0 ≤ ρ) (hr : r1 * r2 ≤ ρ)
    (s11 : ∀ k, ‖v11 k‖ ≤ sigA c k) (s10 : ∀ k, ‖v10 k‖ ≤ sigA c k)
    (s01 : ∀ k, ‖v01 k‖ ≤ sigA c k) (s00 : ∀ k, ‖v00 k‖ ≤ sigA c k)
    (d1 : ∀ k, ‖v10 k - v00 k‖ ≤ sigA c k * r1) (d2a : ∀ k, ‖v11 k - v10 k‖ ≤ sigA c k * r2)
    (d2b : ∀ k, ‖v01 k - v00 k‖ ≤ sigA c k * r2)
    (dm : ∀ k, ‖v11 k - v10 k - v01 k + v00 k‖ ≤ sigA c k * ρ) (M : ℕ) (Rm : QPoly)
    (hR : RawOK (dropA M) Rm) :
    ‖eval v11 Rm - eval v10 Rm - eval v01 Rm + eval v00 Rm‖ ≤ c ^ (M + 1) * ρ := by
  have h0 : ∀ k, 0 ≤ sigA c k := fun k => by unfold sigA; split_ifs <;> linarith
  refine norm_eval_dd_le (mul_nonneg (pow_nonneg hc0 _) hρ) Rm fun t ht => ?_
  obtain ⟨hD, hI⟩ := hR t ht
  refine ⟨hI, ?_⟩
  have hw1 : M + 1 ≤ wdegA t.1 := by simpa [dropA] using hD
  exact (norm_dd_evalMonAux h0 h1 h2 hρ hr s11 s10 s01 s00 d1 d2a d2b dm 0 t.1).trans
    (mul_le_mul_of_nonneg_right ((size_sigA hc0 hc1 t.1).trans
      (pow_le_pow_of_le_one hc0 hc1 hw1)) hρ)

/-! ## The remainder of the first-order computation, four points -/

/-- The point with the first-order variables set to zero. -/
def zeroE (w : ℕ → C7) : ℕ → C7 := fun k => if 5 ≤ k ∧ k ≤ 8 then 0 else w k

theorem zeroE_in (w : ℕ → C7) {k : ℕ} (h : 5 ≤ k ∧ k ≤ 8) : zeroE w k = 0 := if_pos h

theorem zeroE_out (w : ℕ → C7) {k : ℕ} (h : ¬ (5 ≤ k ∧ k ≤ 8)) : zeroE w k = w k := if_neg h

theorem evalMon_zeroE (w : ℕ → C7) {m : Mon} (h5 : m.getD 5 0 = 0) (h6 : m.getD 6 0 = 0)
    (h7 : m.getD 7 0 = 0) (h8 : m.getD 8 0 = 0) : evalMon w m = evalMon (zeroE w) m :=
  evalMon_congr fun k hk => by
    have hn : ¬ (5 ≤ k ∧ k ≤ 8) := by
      intro hk'
      rcases hk' with ⟨k1, k2⟩
      interval_cases k <;> omega
    rw [zeroE_out w hn]

theorem norm_zeroE_le {w : ℕ → C7} {σ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ σ k) (hw : ∀ k, ‖w k‖ ≤ σ k) :
    ∀ k, ‖zeroE w k‖ ≤ σ k := fun k => by
  by_cases h : 5 ≤ k ∧ k ≤ 8
  · rw [zeroE_in w h, norm_zero]
    exact h0 k
  · rw [zeroE_out w h]
    exact hw k

theorem zeroE_sub_le {w w' : ℕ → C7} {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (h : ∀ k, ¬ (5 ≤ k ∧ k ≤ 8) → ‖w k - w' k‖ ≤ B k) : ∀ k, ‖zeroE w k - zeroE w' k‖ ≤ B k :=
  fun k => by
    by_cases h58 : 5 ≤ k ∧ k ≤ 8
    · rw [zeroE_in w h58, zeroE_in w' h58, sub_self, norm_zero]
      exact hB k
    · rw [zeroE_out w h58, zeroE_out w' h58]
      exact h k h58

theorem zeroE_dd_le {w11 w10 w01 w00 : ℕ → C7} {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (h : ∀ k, ¬ (5 ≤ k ∧ k ≤ 8) → ‖w11 k - w10 k - w01 k + w00 k‖ ≤ B k) :
    ∀ k, ‖zeroE w11 k - zeroE w10 k - zeroE w01 k + zeroE w00 k‖ ≤ B k := fun k => by
  by_cases h58 : 5 ≤ k ∧ k ≤ 8
  · have e : zeroE w11 k - zeroE w10 k - zeroE w01 k + zeroE w00 k = 0 := by
      rw [zeroE_in w11 h58, zeroE_in w10 h58, zeroE_in w01 h58, zeroE_in w00 h58]
      ring
    rw [e, norm_zero]
    exact hB k
  · rw [zeroE_out w11 h58, zeroE_out w10 h58, zeroE_out w01 h58, zeroE_out w00 h58]
    exact h k h58

theorem sigL_one (μ s : ℝ) {k : ℕ} (hk : 9 ≤ k) : sigL μ s k = 1 := by
  unfold sigL
  split_ifs <;> first | rfl | omega

/-- **The remainder of the first-order computation at four points.** The first index is the
place (`X`, `Q` or `X'`, `Q'`), the second is the place (`1`) or its base point (`0`); `r̂` bounds
the variation of `X` and of `Q / s` between the two places. -/
theorem norm_remL4 {w11 w10 w01 w00 : ℕ → C7} {μ s rh : ℝ} (hs0 : 0 ≤ s) (hsμ : s ≤ μ)
    (hμ1 : μ ≤ 1) (hrh : 0 ≤ rh) (s11 : ∀ k, ‖w11 k‖ ≤ sigL μ s k)
    (s10 : ∀ k, ‖w10 k‖ ≤ sigL μ s k) (s01 : ∀ k, ‖w01 k‖ ≤ sigL μ s k)
    (s00 : ∀ k, ‖w00 k‖ ≤ sigL μ s k) (ag1 : ∀ k, k ≤ 4 → w11 k = w10 k)
    (ag0 : ∀ k, k ≤ 4 → w01 k = w00 k) (e1 : ∀ k, 5 ≤ k → k ≤ 8 → w10 k = 0)
    (e0 : ∀ k, 5 ≤ k → k ≤ 8 → w00 k = 0) (p1 : ∀ k, 9 ≤ k → ‖w11 k - w10 k‖ ≤ s)
    (p0 : ∀ k, 9 ≤ k → ‖w01 k - w00 k‖ ≤ s) (x1 : ∀ k, ‖w11 k - w01 k‖ ≤ sigL μ s k * rh)
    (x0 : ∀ k, ‖w10 k - w00 k‖ ≤ sigL μ s k * rh)
    (mx : ∀ k, 9 ≤ k → ‖w11 k - w10 k - w01 k + w00 k‖ ≤ s * rh) (Rm : QPoly)
    (hR : RawOK dropL Rm) :
    ‖eval w11 Rm - eval w10 Rm - eval w01 Rm + eval w00 Rm‖ ≤ μ * (s * rh) := by
  have hμ0 : 0 ≤ μ := hs0.trans hsμ
  have hσ0 : ∀ k, 0 ≤ sigL μ s k := sigL_nonneg hs0 hsμ
  have hsr : 0 ≤ s * rh := mul_nonneg hs0 hrh
  refine norm_eval_dd_le (mul_nonneg hμ0 hsr) Rm fun t ht => ⟨(hR t ht).2, ?_⟩
  obtain ⟨m, c⟩ := t
  have hD := (hR _ ht).1
  simp only [dropL, edeg, Bool.or_eq_true, decide_eq_true_eq] at hD
  have hsz := size_sigL hs0 hsμ hμ1 m
  show ‖evalMon w11 m - evalMon w10 m - evalMon w01 m + evalMon w00 m‖ ≤ μ * (s * rh)
  by_cases he0 : edeg m = 0
  · -- no first-order variable: four points, with the first-order variables set to zero
    have hed : m.getD 5 0 = 0 ∧ m.getD 6 0 = 0 ∧ m.getD 7 0 = 0 ∧ m.getD 8 0 = 0 := by
      simp only [edeg] at he0
      omega
    have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
    rw [evalMon_zeroE w11 hed.1 hed.2.1 hed.2.2.1 hed.2.2.2,
      evalMon_zeroE w10 hed.1 hed.2.1 hed.2.2.1 hed.2.2.2,
      evalMon_zeroE w01 hed.1 hed.2.1 hed.2.2.1 hed.2.2.2,
      evalMon_zeroE w00 hed.1 hed.2.1 hed.2.2.1 hed.2.2.2]
    have hsz' : sizeMon (sigL μ s) m ≤ μ := by
      rw [he0, pow_zero, mul_one] at hsz
      exact hsz.trans (pow_le_self_of hμ0 hμ1 ha)
    have hd2 : ∀ {w w' : ℕ → C7}, (∀ k, k ≤ 4 → w k = w' k) → (∀ k, 9 ≤ k → ‖w k - w' k‖ ≤ s) →
        ∀ k, ¬ (5 ≤ k ∧ k ≤ 8) → ‖w k - w' k‖ ≤ sigL μ s k * s := by
      intro w w' hag hp k hk
      by_cases hk4 : k ≤ 4
      · rw [hag k hk4, sub_self, norm_zero]
        exact mul_nonneg (hσ0 k) hs0
      · rw [sigL_one μ s (by omega : 9 ≤ k), one_mul]
        exact hp k (by omega)
    have hdm : ∀ k, ¬ (5 ≤ k ∧ k ≤ 8) →
        ‖w11 k - w10 k - w01 k + w00 k‖ ≤ sigL μ s k * (s * rh) := by
      intro k hk
      by_cases hk4 : k ≤ 4
      · have e : w11 k - w10 k - w01 k + w00 k = 0 := by
          rw [ag1 k hk4, ag0 k hk4]
          ring
        rw [e, norm_zero]
        exact mul_nonneg (hσ0 k) hsr
      · rw [sigL_one μ s (by omega : 9 ≤ k), one_mul]
        exact mx k (by omega)
    have key := norm_dd_evalMonAux (w11 := zeroE w11) (w10 := zeroE w10) (w01 := zeroE w01)
      (w00 := zeroE w00) (σ := sigL μ s) (r1 := rh) (r2 := s) (ρ := s * rh) hσ0 hrh hs0 hsr
      (le_of_eq (mul_comm rh s)) (norm_zeroE_le hσ0 s11) (norm_zeroE_le hσ0 s10)
      (norm_zeroE_le hσ0 s01) (norm_zeroE_le hσ0 s00)
      (zeroE_sub_le (fun k => mul_nonneg (hσ0 k) hrh) fun k _ => x0 k)
      (zeroE_sub_le (fun k => mul_nonneg (hσ0 k) hs0) (hd2 ag1 p1))
      (zeroE_sub_le (fun k => mul_nonneg (hσ0 k) hs0) (hd2 ag0 p0))
      (zeroE_dd_le (fun k => mul_nonneg (hσ0 k) hsr) hdm) 0 m
    exact key.trans (mul_le_mul_of_nonneg_right hsz' hsr)
  · -- a first-order variable: the base points give `0`
    have hk : ∃ k, 5 ≤ k ∧ k ≤ 8 ∧ m.getD k 0 ≠ 0 := by
      simp only [edeg] at he0
      by_cases h5 : m.getD 5 0 = 0
      · by_cases h6 : m.getD 6 0 = 0
        · by_cases h7 : m.getD 7 0 = 0
          · exact ⟨8, by norm_num, le_rfl, by omega⟩
          · exact ⟨7, by norm_num, by norm_num, h7⟩
        · exact ⟨6, by norm_num, by norm_num, h6⟩
      · exact ⟨5, le_rfl, by norm_num, h5⟩
    obtain ⟨k, k1, k2, hk⟩ := hk
    have e : evalMon w11 m - evalMon w10 m - evalMon w01 m + evalMon w00 m =
        evalMon w11 m - evalMon w01 m := by
      rw [evalMon_eq_zero w10 m k hk (e1 k k1 k2), evalMon_eq_zero w00 m k hk (e0 k k1 k2)]
      ring
    rw [e]
    have h := norm_evalMonAux_sub_size hσ0 hrh s11 s01 x1 0 m
    have he1 : 1 ≤ edeg m := Nat.one_le_iff_ne_zero.mpr he0
    have hsz2 : sizeMon (sigL μ s) m ≤ μ * s := by
      refine hsz.trans ?_
      rcases hD with ((h2 | h3) | h4) | h2e
      · have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
        exact mul_le_mul (pow_le_self_of hμ0 hμ1 ha) (pow_le_self_of hs0 (hsμ.trans hμ1) he1)
          (pow_nonneg hs0 _) hμ0
      · have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
        exact mul_le_mul (pow_le_self_of hμ0 hμ1 ha) (pow_le_self_of hs0 (hsμ.trans hμ1) he1)
          (pow_nonneg hs0 _) hμ0
      · have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
        exact mul_le_mul (pow_le_self_of hμ0 hμ1 ha) (pow_le_self_of hs0 (hsμ.trans hμ1) he1)
          (pow_nonneg hs0 _) hμ0
      · have h2e' : 2 ≤ edeg m := by simpa [edeg] using h2e
        calc μ ^ (m.getD 2 0 + m.getD 3 0 + m.getD 4 0) * s ^ edeg m ≤ 1 * s ^ 2 :=
              mul_le_mul (pow_le_one₀ hμ0 hμ1) (pow_le_pow_of_le_one hs0 (hsμ.trans hμ1) h2e')
                (pow_nonneg hs0 _) zero_le_one
          _ ≤ μ * s := by nlinarith
    calc ‖evalMon w11 m - evalMon w01 m‖ ≤ sizeMon (sigL μ s) m * rh := h
      _ ≤ μ * s * rh := mul_le_mul_of_nonneg_right hsz2 hrh
      _ = μ * (s * rh) := by ring

end NahmDR.BP
