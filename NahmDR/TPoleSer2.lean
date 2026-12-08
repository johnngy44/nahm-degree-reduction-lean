import NahmDR.TPoleSer

/-!
# The monomial series `κ · vⁱ · U(c·t)ᵘ` and its coefficient bound (Section 11.24)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. Each
monomial `co · vⁱ Uᵘ hˡ τᵈ Jʲ Kᵏ Rᵠ` of `24·Fpole`, rescaled by `v = c·t`, becomes the power series
`termSeries m = C κₘ · (C c · X)ⁱ · U(c·t)ᵘ` over `ℂ₇`, with `κₘ = co · hˡ τᵈ Jʲ Kᵏ Rᵠ`. Its
degree-`n` coefficient vanishes for `n < i`, has norm `≤ ‖κₘ‖·‖c‖ⁱ` always, and norm `< ‖κₘ‖·‖c‖ⁱ`
once `n > i` (`norm_coeff_termSeries_le`, `norm_coeff_termSeries_lt`) — the weight `‖κₘ‖·‖c‖ⁱ` is
`7^{-(iρ + ls - dT + jb + kc + q·c_R)}`, the monomial's Gauss norm, and `exponent_gt` bounds it.
-/

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7

namespace NahmDR.Shift11

variable (hp : ℤ_[7]) (c τ J K R : C7)

/-- The `ℂ₇` scalar `κₘ = co · hˡ τᵈ Jʲ Kᵏ Rᵠ` of a monomial. -/
noncomputable def kappa (m : PMono) : C7 :=
  (m.co : C7) * (ιC hp) ^ m.l * τ ^ m.d * J ^ m.j * K ^ m.k * R ^ m.q

/-- The monomial `κ · (c t)ⁱ · U(c t)ᵘ` as a power series in `t`. -/
noncomputable def termSeries (m : PMono) : PowerSeries C7 :=
  C (kappa hp τ J K R m) * (C c * X) ^ m.i * (USerC hp c) ^ m.u

/-- The degree-`n` coefficient of `termSeries m`. -/
theorem coeff_termSeries (m : PMono) (n : ℕ) :
    (PowerSeries.coeff n) (termSeries hp c τ J K R m) =
      if m.i ≤ n then kappa hp τ J K R m * c ^ m.i * (PowerSeries.coeff (n - m.i)) (USerC hp c ^ m.u)
      else 0 := by
  have e : termSeries hp c τ J K R m =
      C (kappa hp τ J K R m * c ^ m.i) * (X ^ m.i * USerC hp c ^ m.u) := by
    rw [termSeries, mul_pow, ← map_pow, map_mul]; ring
  rw [e, coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

/-- `‖coeffₙ (termSeries m)‖ ≤ ‖κₘ‖ · ‖c‖ⁱ`. -/
theorem norm_coeff_termSeries_le (hc : 7 * ‖c‖ ^ 6 < 1) (m : PMono) (n : ℕ) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ ≤ ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i := by
  rw [coeff_termSeries]
  split_ifs with hle
  · rw [norm_mul, norm_mul, norm_pow]
    calc ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i * ‖(PowerSeries.coeff (n - m.i)) (USerC hp c ^ m.u)‖
        ≤ ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i * 1 :=
          mul_le_mul_of_nonneg_left (norm_coeff_USerC_pow_le hp c hc m.u _) (by positivity)
      _ = ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i := mul_one _
  · rw [norm_zero]; positivity

/-- `‖coeffₙ (termSeries m)‖ < ‖κₘ‖ · ‖c‖ⁱ` once `n > i`. -/
theorem norm_coeff_termSeries_lt (hc : 7 * ‖c‖ ^ 6 < 1) (hcne : c ≠ 0) (m : PMono)
    (hκ : kappa hp τ J K R m ≠ 0) (n : ℕ) (hn : m.i < n) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ < ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i := by
  rw [coeff_termSeries, if_pos hn.le, norm_mul, norm_mul, norm_pow]
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hcne
  have hκ0 : 0 < ‖kappa hp τ J K R m‖ := norm_pos_iff.mpr hκ
  have hlt : ‖(PowerSeries.coeff (n - m.i)) (USerC hp c ^ m.u)‖ < 1 :=
    norm_coeff_USerC_pow_lt hp c hc m.u (by omega)
  calc ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i * ‖(PowerSeries.coeff (n - m.i)) (USerC hp c ^ m.u)‖
      < ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i * 1 := by
        apply mul_lt_mul_of_pos_left hlt
        positivity
    _ = ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i := mul_one _

end NahmDR.Shift11
