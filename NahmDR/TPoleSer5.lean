import NahmDR.TPoleSer4

/-!
# The full series `fSer24` and its value `24·Fpole` (Section 11.24, Strassmann setup)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. The
power series `fSer24 = Σ_{m ∈ allMonos} termSeries m` over `ℂ₇` has coefficients tending to zero
(`null_coeff_fSer24`, via the subring `geomRing`) and sums, at a nonunit place `t`, to
`24·Fpole(c·t, U(c·t), …)` (`ev_fSer24`) — using `ev_termSeries` per monomial and `fpole_monoSum`.
Together with `TPoleGauss` this is the input to Strassmann's theorem.
-/

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Lemma11

namespace NahmDR.Shift11

/-- The full rescaled series `Σ termSeries` over `allMonos`. -/
noncomputable def fSer24 (hp : ℤ_[7]) (c τ J K R : C7) : PowerSeries C7 :=
  (allMonos.map (termSeries hp c τ J K R)).sum

variable (hp : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) (τ J K R : C7)

include hc in
/-- The coefficients of each `termSeries m` tend to zero. -/
theorem null_coeff_termSeries (m : PMono) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ)
    (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) :
    StrassmannC.Null fun n => (PowerSeries.coeff n) (termSeries hp c τ J K R m) := by
  have hmem : gmO hp hc m ∈ geomRing hθ0 := by
    unfold gmO
    exact mul_mem (pow_mem (vS_mem hc hθ0 hcθ) m.i) (pow_mem (US_mem hp hc hθ0 hθc) m.u)
  have hnull := null_mul_left (kappa hp τ J K R m) (null_of_mem_geomRing hθ1 hmem)
  have hco : (fun n => (PowerSeries.coeff n) (termSeries hp c τ J K R m))
      = fun n => kappa hp τ J K R m * (((PowerSeries.coeff n) (gmO hp hc m) : O7) : C7) :=
    funext (coeff_termSeries_map hp hc τ J K R m)
  rw [hco]
  exact hnull

include hc in
/-- The coefficients of a list sum of `termSeries` tend to zero. -/
theorem null_coeff_listSum (L : List PMono) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ)
    (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) :
    StrassmannC.Null fun n => (PowerSeries.coeff n) ((L.map (termSeries hp c τ J K R)).sum) := by
  induction L with
  | nil => exact null_of_eventually_zero 0 fun n _ => by simp
  | cons m L ih =>
    have hco : (fun n => (PowerSeries.coeff n) (((m :: L).map (termSeries hp c τ J K R)).sum))
        = fun n => (PowerSeries.coeff n) (termSeries hp c τ J K R m) +
          (PowerSeries.coeff n) ((L.map (termSeries hp c τ J K R)).sum) := by
      funext n
      show (PowerSeries.coeff n) (((m :: L).map (termSeries hp c τ J K R)).sum) =
        (PowerSeries.coeff n) (termSeries hp c τ J K R m) +
          (PowerSeries.coeff n) ((L.map (termSeries hp c τ J K R)).sum)
      rw [List.map_cons, List.sum_cons, map_add]
    rw [hco]
    exact null_add (null_coeff_termSeries hp hc τ J K R m hθ0 hθ1 hcθ hθc) ih

include hc in
/-- **The series sums to the monomial sum over any monomial list.** -/
theorem ev_listSum (L : List PMono) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ)
    (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) {tO : O7} (ht : ‖(tO : C7)‖ < 1) :
    StrassmannC.ev (fun n => (PowerSeries.coeff n) ((L.map (termSeries hp c τ J K R)).sum))
        (tO : C7) =
      (L.map fun m => m.eval (c * (tO : C7))
        (StrassmannC.ev (fun n => ιQ (uCoeff hp n)) (c * (tO : C7))) (ιC hp) τ J K R).sum := by
  induction L with
  | nil => simp [StrassmannC.ev]
  | cons m L ih =>
    have h1 := hasSum_ev (null_coeff_termSeries hp hc τ J K R m hθ0 hθ1 hcθ hθc) ht.le
    have h2 := hasSum_ev (null_coeff_listSum hp hc τ J K R L hθ0 hθ1 hcθ hθc) ht.le
    have H := (h1.add h2).tsum_eq
    rw [ev_termSeries hp hc τ J K R m ht, ih] at H
    have e : StrassmannC.ev
        (fun n => (PowerSeries.coeff n) (((m :: L).map (termSeries hp c τ J K R)).sum))
        (tO : C7) =
        ∑' n, ((PowerSeries.coeff n) (termSeries hp c τ J K R m) * (tO : C7) ^ n +
          (PowerSeries.coeff n) ((L.map (termSeries hp c τ J K R)).sum) * (tO : C7) ^ n) := by
      rw [StrassmannC.ev]
      refine tsum_congr fun n => ?_
      show (PowerSeries.coeff n) (((m :: L).map (termSeries hp c τ J K R)).sum) * (tO : C7) ^ n =
        (PowerSeries.coeff n) (termSeries hp c τ J K R m) * (tO : C7) ^ n +
          (PowerSeries.coeff n) ((L.map (termSeries hp c τ J K R)).sum) * (tO : C7) ^ n
      rw [List.map_cons, List.sum_cons, map_add, add_mul]
    rw [e]
    refine H.trans ?_
    rw [List.map_cons, List.sum_cons]

include hc in
/-- The coefficients of `fSer24` tend to zero. -/
theorem null_coeff_fSer24 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ)
    (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) :
    StrassmannC.Null fun n => (PowerSeries.coeff n) (fSer24 hp c τ J K R) := by
  unfold fSer24
  exact null_coeff_listSum hp hc τ J K R allMonos hθ0 hθ1 hcθ hθc

include hc in
/-- **`fSer24` evaluates to `24·Fpole` at a nonunit place.** -/
theorem ev_fSer24 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6)
    {tO : O7} (ht : ‖(tO : C7)‖ < 1) :
    StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp c τ J K R)) (tO : C7) =
      24 * Fpole (c * (tO : C7)) (StrassmannC.ev (fun n => ιQ (uCoeff hp n)) (c * (tO : C7)))
        (ιC hp) τ J K R := by
  unfold fSer24
  rw [ev_listSum hp hc τ J K R allMonos hθ0 hθ1 hcθ hθc ht,
    fpole_monoSum (c * (tO : C7)) (StrassmannC.ev (fun n => ιQ (uCoeff hp n)) (c * (tO : C7)))
      (ιC hp) τ J K R]

end NahmDR.Shift11
