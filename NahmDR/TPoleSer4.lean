import NahmDR.TPoleSer2
import NahmDR.TPoleSer3
import NahmDR.Lemma11

/-!
# Evaluating the monomial series at a nonunit place (Section 11.24, Strassmann setup)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. A power
series over the field `ℂ₇` has no `eval₂Hom` (a field is not linearly topologized), so — as in
`Lemma11.ev_aSeq` — we factor each `termSeries m` as a `ℂ₇`-scalar `κₘ` times an `O7` power series
`gmO = vSⁱ · U(c·t)ᵘ`, evaluate the `O7` part through the ring map `evO`, and pull `κₘ` out of the
sum. The result (`ev_termSeries`) is that `termSeries m` sums to `m.eval(c·t, U(c·t), ιC h, τ, J, K,
R)` — the monomial of `24·Fpole` at the branch value.
-/

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Lemma11

namespace NahmDR.Shift11

variable (hp : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) (τ J K R : C7)

/-- The `O7` factor of a monomial: `vSⁱ · U(c·t)ᵘ`. -/
noncomputable def gmO (m : PMono) : PowerSeries O7 := vS hc ^ m.i * Useries hp hc ^ m.u

/-- `U(c·t)` over `ℂ₇` is the coercion of `Useries` over `O7`. -/
theorem USerC_eq_map : USerC hp c = (Useries hp hc).map O7.subtype := by
  ext n
  rw [coeff_USerC, PowerSeries.coeff_map, Useries, coeff_mk]
  rfl

/-- `vS` over `O7` coerces to `C c · X` over `ℂ₇`. -/
theorem vS_map : (vS hc).map O7.subtype = C c * X := by
  rw [vS, map_mul, PowerSeries.map_C, PowerSeries.map_X]
  rfl

/-- `termSeries m = C κₘ · (gmO m coerced to ℂ₇)`. -/
theorem termSeries_eq_map (m : PMono) :
    termSeries hp c τ J K R m = C (kappa hp τ J K R m) * (gmO hp hc m).map O7.subtype := by
  rw [termSeries, gmO, map_mul, map_pow, map_pow, vS_map hc, ← USerC_eq_map hp hc, mul_assoc]

/-- The coefficient of `termSeries m` as a scalar times the coerced `O7` coefficient. -/
theorem coeff_termSeries_map (m : PMono) (n : ℕ) :
    (PowerSeries.coeff n) (termSeries hp c τ J K R m) =
      kappa hp τ J K R m * (((PowerSeries.coeff n) (gmO hp hc m) : O7) : C7) := by
  rw [termSeries_eq_map hp hc τ J K R m, coeff_C_mul, PowerSeries.coeff_map]
  rfl

include hc in
/-- **Per-monomial evaluation.** `termSeries m` sums to the monomial of `24·Fpole` at the branch
value `U(c·t)`. -/
theorem ev_termSeries (m : PMono) {tO : O7} (ht : ‖(tO : C7)‖ < 1) :
    StrassmannC.ev (fun n => (PowerSeries.coeff n) (termSeries hp c τ J K R m)) (tO : C7) =
      m.eval (c * (tO : C7)) (StrassmannC.ev (fun n => ιQ (uCoeff hp n)) (c * (tO : C7)))
        (ιC hp) τ J K R := by
  set φ : PowerSeries O7 →+* C7 := O7.subtype.comp (evO tO ht) with hφ
  have hφC : ∀ a : O7, φ (C a) = (a : C7) := fun a => by
    show ((evO tO ht (C a) : O7) : C7) = a
    rw [evO_C]
  have hφX : φ X = tO := by
    show ((evO tO ht X : O7) : C7) = tO
    rw [evO_X]
  have hφv : φ (vS hc) = c * tO := by
    rw [vS, map_mul, hφC, hφX]
    rfl
  have hφU : φ (Useries hp hc) =
      StrassmannC.ev (fun n => ιQ (uCoeff hp n)) (c * (tO : C7)) :=
    coe_evO_Useries hp hc ht
  have hφg : φ (gmO hp hc m) =
      (c * tO) ^ m.i * StrassmannC.ev (fun n => ιQ (uCoeff hp n)) (c * (tO : C7)) ^ m.u := by
    rw [gmO, map_mul, map_pow, map_pow, hφv, hφU]
  have hev : StrassmannC.ev (fun n => (((PowerSeries.coeff n) (gmO hp hc m) : O7) : C7))
      (tO : C7) = φ (gmO hp hc m) :=
    (coe_evO_eq_ev (gmO hp hc m) ht).symm
  have hκ : StrassmannC.ev (fun n => (PowerSeries.coeff n) (termSeries hp c τ J K R m))
      (tO : C7) =
      kappa hp τ J K R m *
        StrassmannC.ev (fun n => (((PowerSeries.coeff n) (gmO hp hc m) : O7) : C7))
          (tO : C7) := by
    rw [StrassmannC.ev, StrassmannC.ev, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    show (PowerSeries.coeff n) (termSeries hp c τ J K R m) * (tO : C7) ^ n =
      kappa hp τ J K R m *
        ((((PowerSeries.coeff n) (gmO hp hc m) : O7) : C7) * (tO : C7) ^ n)
    rw [coeff_termSeries_map hp hc τ J K R m n]
    ring
  rw [hκ, hev, hφg, PMono.eval, kappa]
  ring

end NahmDR.Shift11
