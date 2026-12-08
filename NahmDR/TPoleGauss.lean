import NahmDR.TPoleData
import NahmDR.Chart1

/-!
# The τ-pole error has strictly larger Gauss valuation than the principal (Section 11.24)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.12 and
11.24, the Gauss estimate following equation (11.4).

On the disc `v(1 - y) ≥ ρ = 7/24`, with `s = v₇(h) ≥ 1`, `T = -v₇(τ) ≥ 1` (a pole of `τ`),
`b = v₇(J)`, `c = v₇(K)`, `c_R = v₇(R)` (`J, K, R` possibly poles), every monomial
`co · vⁱ Uᵘ hˡ τᵈ Jʲ Kᵏ Rᵠ` of the error `E24` (`TPoleData.lean`) has valuation strictly greater
than the smallest of the three principal valuations

  `P₁ = min(0, 2b) + 3ρ - 3T`,  `P₂ = s + 2c + 3ρ - 3T`,  `P₃ = c_R + s + 4ρ - 3T`

(`exponent_gt`). Consequently `‖E24‖ < 7^{-min(P₁, P₂, P₃)}` (`norm_E24_lt`), so on the disc the
error cannot change the dominant term of the first-coefficient equation (11.4). The proof is the
uniform cone certificate of the paper: for `q = 0` three regimes (the sign of `b` and of `s + 2c`)
with `nlinarith`, for `q = 1` (an `R`-monomial) the `R`-term comparison `P₃`. The exponent
conditions are those checked by `TPoleData.Ecert_ok`; the minimum margin is `1/2` (unbalanced).
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Depth11

namespace NahmDR.Shift11

/-- **The exponent certificate ⇒ Gauss valuation strictly above the principal.** With the disc
radius `ρ = 7/24`, `s, T ≥ 1`, a monomial passing `PMono.ok` has valuation strictly greater than
`min(P₁, P₂, P₃)`. -/
theorem exponent_gt (m : PMono) (hm : m.ok = true) {s T b c cR : ℝ} (hs : 1 ≤ s) (hT : 1 ≤ T) :
    min (min (min 0 (2 * b)) (s + 2 * c) + 3 * (7 / 24) - 3 * T) (cR + s + 4 * (7 / 24) - 3 * T) <
      (m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR := by
  have hj0 : (0 : ℝ) ≤ m.j := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ m.k := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ m.l := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ m.i := Nat.cast_nonneg _
  by_cases hq0 : m.q = 0
  · -- `q = 0`: beat `P₁ = min(0, 2b) + 2c-part`, i.e. `min(min 0 (2b)) (s+2c) + 3ρ - 3T`
    have hm' : decide (m.d ≤ 3) = true ∧ decide (m.d ≤ m.i) = true ∧
        decide (m.k ≤ 2 * m.l) = true ∧ decide (m.k + m.d ≤ 2 * m.l + 2) = true ∧
        decide (m.j + m.k ≤ 2) = true := by
      rw [PMono.ok, hq0, if_pos rfl, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true] at hm
      exact ⟨hm.1, hm.2.1.1.1, hm.2.1.1.2, hm.2.1.2, hm.2.2⟩
    obtain ⟨hd3b, hdib, hk2lb, h2lb, hjkb⟩ := hm'
    have hd3 : (m.d : ℝ) ≤ 3 := by exact_mod_cast of_decide_eq_true hd3b
    have hdi : (m.d : ℝ) ≤ m.i := by exact_mod_cast of_decide_eq_true hdib
    have hk2l : (m.k : ℝ) ≤ 2 * m.l := by exact_mod_cast of_decide_eq_true hk2lb
    have h2l : (m.k : ℝ) + m.d ≤ 2 * m.l + 2 := by exact_mod_cast of_decide_eq_true h2lb
    have hjk : (m.j : ℝ) + m.k ≤ 2 := by exact_mod_cast of_decide_eq_true hjkb
    have hqz : (m.q : ℝ) = 0 := by rw [hq0]; norm_num
    refine (min_le_left _ _).trans_lt ?_
    rw [hqz, zero_mul, add_zero]
    -- common nonneg products
    have g1 : (0 : ℝ) ≤ (3 - m.d) * (T - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have g2 : (0 : ℝ) ≤ (m.i - m.d) * (7 / 24) :=
      mul_nonneg (by linarith) (by norm_num)
    have g3 : (0 : ℝ) ≤ (2 * m.l - m.k) * (s - 1) :=
      mul_nonneg (by linarith) (by linarith)
    -- three regimes for `μ = min (min 0 (2b)) (s + 2c)`
    rcases le_total (min 0 (2 * b)) (s + 2 * c) with hμ | hμ
    · rw [min_eq_left hμ]
      rcases le_total 0 (2 * b) with hb | hb
      · rw [min_eq_left hb]
        have hsc : (0 : ℝ) ≤ s + 2 * c := le_trans (le_of_eq (min_eq_left hb).symm) hμ
        nlinarith [g1, g2, g3, mul_nonneg hj0 hb, mul_nonneg hk0 hsc]
      · have hm2 : min 0 (2 * b) = 2 * b := min_eq_right hb
        rw [min_eq_right hb]
        nlinarith [g1, g2, g3, mul_nonneg (by linarith : (0:ℝ) ≤ 2 - (m.j + m.k)) (by linarith : (0:ℝ) ≤ -b),
          mul_nonneg hk0 (by linarith : (0:ℝ) ≤ s + 2 * c - 2 * b)]
    · rw [min_eq_right hμ]
      have hsc : s + 2 * c ≤ 0 := le_trans hμ (min_le_left _ _)
      have hsb : s + 2 * c ≤ 2 * b := le_trans hμ (min_le_right _ _)
      nlinarith [g1, g2, g3, mul_nonneg hj0 (by linarith : (0:ℝ) ≤ 2 * b - (s + 2 * c)),
        mul_nonneg (by linarith : (0:ℝ) ≤ 2 - (m.j + m.k)) (by linarith : (0:ℝ) ≤ -(s + 2 * c))]
  · -- `q = 1`: beat `P₃`
    rw [PMono.ok, if_neg hq0, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
    obtain ⟨-, ⟨⟨⟨⟨hq1b, hjb⟩, hkb⟩, hlb⟩, hdib⟩, hd2b⟩ := hm
    have hq1 : m.q = 1 := of_decide_eq_true hq1b
    have hj : m.j = 0 := of_decide_eq_true hjb
    have hk : m.k = 0 := of_decide_eq_true hkb
    have hl1 : (1 : ℝ) ≤ m.l := by exact_mod_cast of_decide_eq_true hlb
    have hdi : (m.d : ℝ) ≤ m.i := by exact_mod_cast of_decide_eq_true hdib
    have hd2 : (m.d : ℝ) ≤ 2 := by exact_mod_cast of_decide_eq_true hd2b
    have hqr : (m.q : ℝ) = 1 := by rw [hq1]; norm_num
    have hjr : (m.j : ℝ) = 0 := by rw [hj]; norm_num
    have hkr : (m.k : ℝ) = 0 := by rw [hk]; norm_num
    refine (min_le_right _ _).trans_lt ?_
    rw [hqr, hjr, hkr, one_mul, zero_mul, zero_mul, add_zero, add_zero]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m.l - 1) (by linarith : (0:ℝ) ≤ s),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - m.d) (by linarith : (0:ℝ) ≤ T - 1),
      mul_nonneg (by linarith : (0:ℝ) ≤ m.i - m.d) (by norm_num : (0:ℝ) ≤ (7:ℝ)/24)]

section Norm

/-- The monomial norm bound, from its exponents. `‖U‖ ≤ 1`, `‖τ‖ = 7^T` (a pole). -/
theorem norm_pmono_le (m : PMono) {v U h τ J K R : C7} {ρ s T b c cR : ℝ}
    (hv : ‖v‖ = (7 : ℝ) ^ (-ρ)) (hU : ‖U‖ ≤ 1) (hh : ‖h‖ = (7 : ℝ) ^ (-s))
    (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-b)) (hK : ‖K‖ ≤ (7 : ℝ) ^ (-c))
    (hR : ‖R‖ ≤ (7 : ℝ) ^ (-cR)) :
    ‖m.eval v U h τ J K R‖ ≤
      (7 : ℝ) ^ (-((m.i : ℝ) * ρ + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR)) := by
  have hco : ‖(m.co : C7)‖ ≤ 1 := C7.norm_intCast_le_one m.co
  have hUu : ‖U‖ ^ m.u ≤ 1 := pow_le_one₀ (norm_nonneg _) hU
  rw [PMono.eval]
  simp only [norm_mul, norm_pow]
  rw [hv, hh, hτ]
  calc ‖(m.co : C7)‖ * ((7 : ℝ) ^ (-ρ)) ^ m.i * ‖U‖ ^ m.u * ((7 : ℝ) ^ (-s)) ^ m.l *
          ((7 : ℝ) ^ (-(-T))) ^ m.d * ‖J‖ ^ m.j * ‖K‖ ^ m.k * ‖R‖ ^ m.q
      ≤ 1 * ((7 : ℝ) ^ (-ρ)) ^ m.i * 1 * ((7 : ℝ) ^ (-s)) ^ m.l *
          ((7 : ℝ) ^ (-(-T))) ^ m.d * ((7 : ℝ) ^ (-b)) ^ m.j * ((7 : ℝ) ^ (-c)) ^ m.k *
          ((7 : ℝ) ^ (-cR)) ^ m.q := by gcongr
    _ = (7 : ℝ) ^ (-((m.i : ℝ) * ρ)) * 7 ^ (-((m.l : ℝ) * s)) * 7 ^ (-((m.d : ℝ) * -T)) *
          7 ^ (-((m.j : ℝ) * b)) * 7 ^ (-((m.k : ℝ) * c)) * 7 ^ (-((m.q : ℝ) * cR)) := by
      rw [rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow]
      ring
    _ = _ := by
      rw [rpow7_mul, rpow7_mul, rpow7_mul, rpow7_mul, rpow7_mul]
      congr 1
      ring

/-- A finite ultrametric sum stays below any bound its terms stay below. -/
theorem norm_list_sum_lt' {α : Type*} {L : List α} {f : α → C7} {M : ℝ} (hM : 0 < M)
    (h : ∀ m ∈ L, ‖f m‖ < M) : ‖(L.map f).sum‖ < M := by
  induction L with
  | nil => simpa using hM
  | cons m L ih =>
    rw [List.map_cons, List.sum_cons]
    exact ultra_add_lt (h m (by simp)) (ih fun m' hm' => h m' (by simp [hm']))

/-- **`‖E24‖ < 7^{-min(P₁, P₂, P₃)}`** on the disc `v(v) ≥ ρ = 7/24`, with `‖τ‖ = 7^T` a pole. -/
theorem norm_E24_lt {v U h τ J K R : C7} {s T b c cR : ℝ} (hs : 1 ≤ s) (hT : 1 ≤ T)
    (hv : ‖v‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) (hU : ‖U‖ ≤ 1) (hh : ‖h‖ = (7 : ℝ) ^ (-s))
    (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-b)) (hK : ‖K‖ ≤ (7 : ℝ) ^ (-c))
    (hR : ‖R‖ ≤ (7 : ℝ) ^ (-cR)) :
    ‖E24 v U h τ J K R‖ <
      (7 : ℝ) ^ (-(min (min (min 0 (2 * b)) (s + 2 * c) + 3 * (7 / 24) - 3 * T)
        (cR + s + 4 * (7 / 24) - 3 * T))) := by
  unfold E24
  refine norm_list_sum_lt' (rpow7_pos _) fun m hm => ?_
  have hok : m.ok = true := List.all_eq_true.mp Ecert_ok m hm
  exact (norm_pmono_le m hv hU hh hτ hJ hK hR).trans_lt
    (rpow7_lt_rpow7.mpr (exponent_gt m hok hs hT))

end Norm

end NahmDR.Shift11
