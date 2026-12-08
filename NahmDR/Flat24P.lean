import NahmDR.GaussN7
import NahmDR.Flat24
import NahmDR.Flat24L

/-!
# The flat fibres: the equations along lines

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.14. In the
normalised conic chart (`γ = 1`: `a = tα`, `b = 1 + tβ`, `d = t`, `X = h − tα`,
`Y = ((1 + tβ)² + tδ)/h − t`, so that `D = tδ`) put

  `Fⱼ(h, δ; α, β, B, C, ρ) = h^{3j} Ψⱼ / t^{2j}`  (minus `ρ h³ δ³` for `j = 1`)   (`Fv`).

Along a line `δ = δ₀ + s δ₁`, `α = α₀ + s α₁`, … (`h, t` fixed) this is a polynomial in `s`
(`lineP`, the universal `Ψⱼ` evaluated over `ℂ₇[s]`, `eval_lineP`). By `conic_lead` and the
two-variable literal `sHⱼ` (`chk2With`), `Fⱼ` is congruent to the literal at every integral point
(`Fv_near`), so by the Gauss norm the line polynomial is integral (`line_int`) and its reduction is
the literal along the reduced line (`line_red`). `expand2`: `f(w) = f₀ + w f₁ + O(w²)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Top5 NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.Res22

namespace NahmDR.Con24

namespace Flat

/-! ## Residues as a function -/

/-- The residue of an integral element (`0` otherwise). -/
def resC (x : C7) : k7 := if hx : ‖x‖ ≤ 1 then res (oc x hx) else 0

theorem resC_eq {x : C7} (hx : ‖x‖ ≤ 1) : resC x = res (oc x hx) := dif_pos hx

theorem resC_add {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    resC (x + y) = resC x + resC y := by
  rw [resC_eq (Excl7.ultra_add_le hx hy), resC_eq hx, resC_eq hy, ← map_add res]
  exact congrArg res (oc_ext rfl)

theorem resC_mul {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    resC (x * y) = resC x * resC y := by
  rw [resC_eq (nle_mul hx hy), resC_eq hx, resC_eq hy, ← map_mul res]
  exact congrArg res (oc_ext rfl)

theorem resC_one : resC 1 = 1 := by
  rw [resC_eq (le_of_eq norm_one), ← map_one res]
  exact congrArg res (oc_ext rfl)

theorem resC_zero : resC 0 = 0 := by
  rw [resC_eq (by rw [norm_zero]; exact zero_le_one), ← map_zero res]
  exact congrArg res (oc_ext rfl)

theorem resC_eq_zero {x : C7} (h : ‖x‖ < 1) : resC x = 0 := by
  rw [resC_eq h.le]
  exact res_eq_zero.mpr h

theorem resC_ne_zero {x : C7} (h : ‖x‖ = 1) : resC x ≠ 0 := by
  rw [resC_eq h.le]
  exact res_ne_zero.mpr h

theorem resC_cong {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) :
    resC x = resC y := by
  rw [resC_eq hx, resC_eq hy]
  exact res_eq.mpr h

theorem resC_nat {x : C7} {n : ℕ} (h : ‖x - (n : C7)‖ < 1) : resC x = φ7 (n : ZMod 7) := by
  rw [resC_eq (int_of_cong h)]
  exact res_of_cong h

/-! ## QPoly over the polynomial ring -/

theorem eval_evalMonAux (s : C7) (V : ℕ → Polynomial C7) : ∀ (i : ℕ) (m : Mon),
    (evalMonAux V i m).eval s = evalMonAux (fun k => (V k).eval s) i m
  | _, [] => by simp [evalMonAux]
  | i, e :: es => by
    simp only [evalMonAux]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_evalMonAux s V (i + 1) es]

theorem eval_evalQ (s : C7) (V : ℕ → Polynomial C7) : ∀ p : QPoly,
    (eval V p).eval s = eval (fun k => (V k).eval s) p
  | [] => by simp
  | (m, c) :: p => by
    rw [eval_cons, eval_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.algebraMap_apply, Polynomial.eval_C, evalMon, evalMon, eval_evalMonAux s V 0 m,
      eval_evalQ s V p]

/-- `P_k(u)` over a commutative ring. -/
def evalPR {R : Type*} [CommRing R] (k : ℕ) (u : R) : R := (Pn k).eval₂ (Int.castRingHom R) u

theorem eval_evalPR (s : C7) (k : ℕ) (u : Polynomial C7) :
    (evalPR k u).eval s = evalP k (u.eval s) := by
  unfold evalPR evalP
  rw [← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    RingHom.ext_int ((Polynomial.evalRingHom s).comp (Int.castRingHom (Polynomial C7)))
      (Int.castRingHom C7)]

/-- The point of the universal calculator over a commutative ring. -/
def uvR {R : Type*} [CommRing R] (a b d B C X Y : R) (i : ℕ) : R :=
  if i = 2 then (a + X) * (d + Y) - b ^ 2 else if i = 3 then d + Y else if i = 4 then -b else
    if i = 5 then a + X else if i = 6 then B else if i = 7 then C else
      if 8 ≤ i ∧ i ≤ 18 then evalPR (i - 8) X else
        if 19 ≤ i ∧ i ≤ 29 then evalPR (i - 19) Y else 0

theorem eval_uvR (s : C7) (a b d B C X Y : Polynomial C7) (i : ℕ) :
    (uvR a b d B C X Y i).eval s =
      uval5 (a.eval s) (b.eval s) (d.eval s) (B.eval s) (C.eval s) (X.eval s) (Y.eval s) i := by
  unfold uvR uval5 hessDet
  split_ifs <;> simp [eval_evalPR]

/-! ## The equations along a line -/

/-- `Fⱼ` at `(h, δ; α, β, B, C, ρ)` in the normalised conic chart (`γ = 1`). -/
def Fv (j : ℕ) (t h δ α β B C ρ : C7) : C7 :=
  h ^ (3 * j) * Psi (t * α) (1 + t * β) t B C (h - t * α) (((1 + t * β) ^ 2 + t * δ) * h⁻¹ - t) j *
      (t ^ (2 * j))⁻¹ -
    if j = 1 then ρ * (h ^ 3 * δ ^ 3) else 0

/-- `Fⱼ` along the line `x + x′ s` in `δ, α, β, B, C, ρ` (`h, t` fixed). -/
def lineP (j : ℕ) (t h : C7) (dl al bl Bl Cl rl : C7 × C7) : Polynomial C7 :=
  Polynomial.C (h ^ (3 * j) * (t ^ (2 * j))⁻¹) *
      eval (uvR (Polynomial.C t * lin al) (1 + Polynomial.C t * lin bl) (Polynomial.C t) (lin Bl)
        (lin Cl) (Polynomial.C h - Polynomial.C t * lin al)
        (((1 + Polynomial.C t * lin bl) ^ 2 + Polynomial.C t * lin dl) * Polynomial.C h⁻¹ -
          Polynomial.C t)) (get Wt22.psi4s j) -
    if j = 1 then lin rl * (Polynomial.C (h ^ 3) * lin dl ^ 3) else 0

theorem eval_lin {R : Type*} [CommRing R] (x : R × R) (s : R) :
    (lin x).eval s = x.1 + x.2 * s := by
  simp [lin]

/-- `D = tδ` in the normalised chart. -/
theorem hess_norm (t h δ α β : C7) (hh : h ≠ 0) :
    hessDet (t * α) (1 + t * β) t (h - t * α) (((1 + t * β) ^ 2 + t * δ) * h⁻¹ - t) = t * δ := by
  have hhi : h * h⁻¹ = 1 := mul_inv_cancel₀ hh
  unfold hessDet
  linear_combination ((1 + t * β) ^ 2 + t * δ) * hhi

/-- **The line polynomial has the values `Fⱼ`.** -/
theorem eval_lineP {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {t h : C7} (ht : t ≠ 0) (hh : h ≠ 0)
    (dl al bl Bl Cl rl : C7 × C7) {s : C7} (hδ : dl.1 + dl.2 * s ≠ 0) :
    (lineP j t h dl al bl Bl Cl rl).eval s =
      Fv j t h (dl.1 + dl.2 * s) (al.1 + al.2 * s) (bl.1 + bl.2 * s) (Bl.1 + Bl.2 * s)
        (Cl.1 + Cl.2 * s) (rl.1 + rl.2 * s) := by
  have hq : (eval (uvR (Polynomial.C t * lin al) (1 + Polynomial.C t * lin bl) (Polynomial.C t)
      (lin Bl) (lin Cl) (Polynomial.C h - Polynomial.C t * lin al)
      (((1 + Polynomial.C t * lin bl) ^ 2 + Polynomial.C t * lin dl) * Polynomial.C h⁻¹ -
        Polynomial.C t)) (get Wt22.psi4s j)).eval s =
      eval (uval5 (t * (al.1 + al.2 * s)) (1 + t * (bl.1 + bl.2 * s)) t (Bl.1 + Bl.2 * s)
        (Cl.1 + Cl.2 * s) (h - t * (al.1 + al.2 * s))
        (((1 + t * (bl.1 + bl.2 * s)) ^ 2 + t * (dl.1 + dl.2 * s)) * h⁻¹ - t))
        (get Wt22.psi4s j) := by
    rw [eval_evalQ]
    congr 1
    funext i
    rw [eval_uvR]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_pow, eval_lin]
  have hD0 : hessDet (t * (al.1 + al.2 * s)) (1 + t * (bl.1 + bl.2 * s)) t
      (h - t * (al.1 + al.2 * s))
      (((1 + t * (bl.1 + bl.2 * s)) ^ 2 + t * (dl.1 + dl.2 * s)) * h⁻¹ - t) ≠ 0 := by
    rw [hess_norm _ _ _ _ _ hh]
    exact mul_ne_zero ht hδ
  unfold lineP Fv
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hq, Wt22.eval_psi4 hD0 hj]
  split_ifs
  · rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      eval_lin, eval_lin]
    ring
  · rw [Polynomial.eval_zero]
    ring

/-! ## `Fⱼ` and the two-variable literals -/

theorem eval_ofNest2F (v : ℕ → C7) : ∀ M : Nest2,
    eval v (ofNest2 M) = evN2 (v 0) (v 18) (v 3) (v 4) (v 5) (v 6) (v 7) (v 19) M
  | [] => by simp [ofNest2, evN2]
  | N :: M => by
    simp only [ofNest2, evN2, eval_add, eval_mul, eval_ofNest, zdel, eval_xC', eval_ofNest2F v M]

/-- **`Fⱼ` is congruent to the two-variable literal** at every integral point (`h` a unit,
`δ ≠ 0`). -/
theorem Fv_near {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true) {t h δ α β B C ρ : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hh : ‖h‖ = 1) (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0) (iα : ‖α‖ ≤ 1) (iβ : ‖β‖ ≤ 1) (iB : ‖B‖ ≤ 1)
    (iC : ‖C‖ ≤ 1) (iρ : ‖ρ‖ ≤ 1) :
    ‖Fv j t h δ α β B C ρ - evN2 h δ α β 1 B C ρ (parseN2 s)‖ < 1 := by
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh
    exact zero_ne_one hh
  have hhi : h * h⁻¹ = 1 := mul_inv_cancel₀ h0
  have nhi : ‖h⁻¹‖ = 1 := by rw [norm_inv, hh, inv_one]
  obtain ⟨Y, hY⟩ : ∃ Y : C7, Y = ((1 + t * β) ^ 2 + t * δ) * h⁻¹ - t := ⟨_, rfl⟩
  have e1 : t * α + (h - t * α) = h := by ring
  have hh' : ‖t * α + (h - t * α)‖ = 1 := by rw [e1]; exact hh
  have hD : hessDet (t * α) (1 + t * β) (t * 1) (h - t * α) Y = t * δ := by
    rw [hY, mul_one]
    exact hess_norm t h δ α β h0
  have hD0 : hessDet (t * α) (1 + t * β) (t * 1) (h - t * α) Y ≠ 0 := by
    rw [hD]
    exact mul_ne_zero ht0 hδ0
  have L := conic_lead hj ht.le iα iβ (le_of_eq norm_one) iB iC hh' iδ hD hD0
  rw [e1, mul_one] at L
  obtain ⟨E, hE⟩ : ∃ E : C7, E = eval (ptH h h⁻¹ α β 1 B C δ) (hP j) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : C7, A = h ^ (3 * j) * Psi (t * α) (1 + t * β) t B C (h - t * α) Y j :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : C7, T = t ^ (2 * j) := ⟨_, rfl⟩
  rw [← hE, ← hA, ← hT] at L
  have hT0 : T ≠ 0 := by
    rw [hT]
    exact pow_ne_zero _ ht0
  have hTi : T * T⁻¹ = 1 := mul_inv_cancel₀ hT0
  have s1 : ‖A * T⁻¹ - E‖ ≤ ‖t‖ := by
    have e : A - T * E = t ^ (2 * j) * (A * T⁻¹ - E) := by
      rw [← hT]
      linear_combination (-A) * hTi
    rw [e] at L
    exact div_pow_le ht0 L
  have iv : ∀ i, ‖ptF h h⁻¹ α β 1 B C t δ ρ 0 0 i‖ ≤ 1 :=
    ptF_le hh.le nhi.le iα iβ (le_of_eq norm_one) iB iC ht.le iδ iρ n_zero n_zero
  have hv0 : ptF h h⁻¹ α β 1 B C t δ ρ 0 0 0 * ptF h h⁻¹ α β 1 B C t δ ρ 0 0 26 = 1 := by
    rw [pf0, pf26]
    exact hhi
  have ev : eval (ptF h h⁻¹ α β 1 B C t δ ρ 0 0) (hP j) = E := by
    rw [hE]
    refine Norm22.eval_congr_vars vP (hP j) hv fun k hk => ?_
    simp only [vP, List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ptF, ptH]
  have h4 := norm_eval_small iv _ hc
  rw [eval_normalize, eval_sub, eval_padC, eval_padC, UProd.eval_cancelXW _ hv0, eval_ofNest2F,
    pf0, pf18, pf3, pf4, pf5, pf6, pf7, pf19] at h4
  have hq : eval (ptF h h⁻¹ α β 1 B C t δ ρ 0 0) (hQof j (hP j)) =
      E - if j = 1 then ρ * (h ^ 3 * δ ^ 3) else 0 := by
    unfold hQof
    split_ifs
    · rw [eval_sub, ev, eval_mul, eval_mul, eval_pow, eval_pow, zh, zdel, eval_xC', eval_xC',
        eval_xC', pf19, pf0, pf18]
    · rw [ev, sub_zero]
  rw [hq] at h4
  have hFv : Fv j t h δ α β B C ρ = A * T⁻¹ - if j = 1 then ρ * (h ^ 3 * δ ^ 3) else 0 := by
    rw [Fv, hA, hT, hY]
  rw [hFv]
  have e2 : A * T⁻¹ - (if j = 1 then ρ * (h ^ 3 * δ ^ 3) else 0) -
      evN2 h δ α β 1 B C ρ (parseN2 s) = (A * T⁻¹ - E) +
        (E - (if j = 1 then ρ * (h ^ 3 * δ ^ 3) else 0) - evN2 h δ α β 1 B C ρ (parseN2 s)) := by
    ring
  rw [e2]
  exact ultra_add_lt (lt_of_le_of_lt s1 ht) h4

/-! ## Residues of the literals -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_evN2F (f : R →+* S) (h d a b g u v r : R) : ∀ M : Nest2,
    f (evN2 h d a b g u v r M) = evN2 (f h) (f d) (f a) (f b) (f g) (f u) (f v) (f r) M
  | [] => by simp [evN2]
  | N :: M => by
    simp only [evN2, map_add, map_mul, map_evN f h a b g u v r, map_evN2F f h d a b g u v r M]

end Map

/-- At an integral point the literal is integral and its residue is the literal at the residues. -/
theorem resC_evN2 {h d a b g u v r : C7} (ih : ‖h‖ ≤ 1) (id : ‖d‖ ≤ 1) (ia : ‖a‖ ≤ 1)
    (ib : ‖b‖ ≤ 1) (ig : ‖g‖ ≤ 1) (iu : ‖u‖ ≤ 1) (iv : ‖v‖ ≤ 1) (ir : ‖r‖ ≤ 1) (M : Nest2) :
    ‖evN2 h d a b g u v r M‖ ≤ 1 ∧
      resC (evN2 h d a b g u v r M) =
        evN2 (resC h) (resC d) (resC a) (resC b) (resC g) (resC u) (resC v) (resC r) M := by
  have e := map_evN2F O7.subtype (oc h ih) (oc d id) (oc a ia) (oc b ib) (oc g ig) (oc u iu)
    (oc v iv) (oc r ir) M
  simp only [sub_apply, coe_oc] at e
  have hn : ‖evN2 h d a b g u v r M‖ ≤ 1 := by
    rw [← e]
    exact (evN2 (oc h ih) (oc d id) (oc a ia) (oc b ib) (oc g ig) (oc u iu) (oc v iv)
      (oc r ir) M).2
  refine ⟨hn, ?_⟩
  have e2 : oc (evN2 h d a b g u v r M) hn = evN2 (oc h ih) (oc d id) (oc a ia) (oc b ib)
      (oc g ig) (oc u iu) (oc v iv) (oc r ir) M := oc_ext (by rw [coe_oc]; exact e.symm)
  rw [resC_eq hn, e2, map_evN2F res, ← resC_eq ih, ← resC_eq id, ← resC_eq ia, ← resC_eq ib,
    ← resC_eq ig, ← resC_eq iu, ← resC_eq iv, ← resC_eq ir]

/-- `Fⱼ` is integral, with the residue of the literal. -/
theorem Fv_res {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true) {t h δ α β B C ρ : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hh : ‖h‖ = 1) (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0) (iα : ‖α‖ ≤ 1) (iβ : ‖β‖ ≤ 1) (iB : ‖B‖ ≤ 1)
    (iC : ‖C‖ ≤ 1) (iρ : ‖ρ‖ ≤ 1) :
    ‖Fv j t h δ α β B C ρ‖ ≤ 1 ∧ resC (Fv j t h δ α β B C ρ) =
      evN2 (resC h) (resC δ) (resC α) (resC β) 1 (resC B) (resC C) (resC ρ) (parseN2 s) := by
  have hn := Fv_near hj hc hv ht0 ht hh iδ hδ0 iα iβ iB iC iρ
  obtain ⟨hl, hr⟩ := resC_evN2 hh.le iδ iα iβ (le_of_eq norm_one) iB iC iρ (parseN2 s)
  have hF : ‖Fv j t h δ α β B C ρ‖ ≤ 1 := by
    have e : Fv j t h δ α β B C ρ = (Fv j t h δ α β B C ρ - evN2 h δ α β 1 B C ρ (parseN2 s)) +
        evN2 h δ α β 1 B C ρ (parseN2 s) := by ring
    rw [e]
    exact Excl7.ultra_add_le hn.le hl
  refine ⟨hF, ?_⟩
  rw [resC_cong hF hl hn, hr, resC_one]

/-! ## Lines -/

/-- The residues of a line. -/
def rlin (x : C7 × C7) : k7 × k7 := (resC x.1, resC x.2)

/-- The literal along the reduced line. -/
def litL (s : String) (ξ : k7) (dl al bl Bl Cl rl : C7 × C7) : Polynomial k7 :=
  evN2 (lin (ξ, 0)) (lin (rlin dl)) (lin (rlin al)) (lin (rlin bl)) (lin (1, 0)) (lin (rlin Bl))
    (lin (rlin Cl)) (lin (rlin rl)) (parseN2 s)

/-- An integral line. -/
def IntL (x : C7 × C7) : Prop := ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1

theorem IntL.val {x : C7 × C7} (hx : IntL x) {s : C7} (hs : ‖s‖ ≤ 1) : ‖x.1 + x.2 * s‖ ≤ 1 :=
  Excl7.ultra_add_le hx.1 (nle_mul hx.2 hs)

theorem IntL.rv {x : C7 × C7} (hx : IntL x) {s : C7} (hs : ‖s‖ ≤ 1) :
    resC (x.1 + x.2 * s) = (rlin x).1 + (rlin x).2 * resC s := by
  rw [resC_add hx.1 (nle_mul hx.2 hs), resC_mul hx.2 hs]
  rfl

/-- **The line polynomial is integral, with the literal as reduction.** -/
theorem line_red {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true) {t h : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hh : ‖h‖ = 1)
    {dl al bl Bl Cl rl : C7 × C7} (idl : IntL dl) (ial : IntL al) (ibl : IntL bl)
    (iBl : IntL Bl) (iCl : IntL Cl) (irl : IntL rl) (E : Finset C7)
    (hE : ∀ x : C7, ‖x‖ ≤ 1 → x ∉ E → dl.1 + dl.2 * x ≠ 0) :
    ∃ hf : GaussN.IntPoly (lineP j t h dl al bl Bl Cl rl),
      GaussN.redP _ hf = litL s (resC h) dl al bl Bl Cl rl := by
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh
    exact zero_ne_one hh
  have hval : ∀ x : C7, ‖x‖ ≤ 1 → x ∉ E →
      ‖(lineP j t h dl al bl Bl Cl rl).eval x‖ ≤ 1 ∧
        resC ((lineP j t h dl al bl Bl Cl rl).eval x) = (litL s (resC h) dl al bl Bl Cl rl).eval
          (resC x) := by
    intro x hx hxE
    rw [eval_lineP hj ht0 h0 dl al bl Bl Cl rl (hE x hx hxE)]
    obtain ⟨hF, hr⟩ := Fv_res hj hc hv ht0 ht hh (idl.val hx) (hE x hx hxE) (ial.val hx)
      (ibl.val hx) (iBl.val hx) (iCl.val hx) (irl.val hx)
    refine ⟨hF, ?_⟩
    rw [hr, idl.rv hx, ial.rv hx, ibl.rv hx, iBl.rv hx, iCl.rv hx, irl.rv hx, litL,
      ← Polynomial.coe_evalRingHom, map_evN2F]
    simp only [Polynomial.coe_evalRingHom, eval_lin, zero_mul, add_zero]
  have hf : GaussN.IntPoly (lineP j t h dl al bl Bl Cl rl) :=
    GaussN.gauss E fun x hx hxE => (hval x hx hxE).1
  refine ⟨hf, GaussN.redP_eq hf E fun x hx hxE => ?_⟩
  have e := (hval x hx hxE).2
  rw [resC_eq (GaussN.norm_eval_le_one hf hx), resC_eq hx] at e
  exact e

/-! ## The expansion to second order -/

/-- `f(w) = f₀ + w f₁ + w² r` with `r` integral. -/
theorem expand2 {f : Polynomial C7} (hf : GaussN.IntPoly f) {w : C7} (hw : ‖w‖ ≤ 1) :
    ∃ r : C7, ‖r‖ ≤ 1 ∧ f.eval w = f.coeff 0 + w * f.coeff 1 + w ^ 2 * r := by
  refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), f.coeff (i + 1 + 1) * w ^ i, ?_, ?_⟩
  · refine nsum_le zero_le_one _ fun i _ => ?_
    show ‖f.coeff (i + 1 + 1) * w ^ i‖ ≤ 1
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hf _) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hw)
  · rw [Polynomial.eval_eq_sum_range' (show f.natDegree < f.natDegree + 1 + 1 + 1 by omega),
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
    have e : ∀ i ∈ Finset.range (f.natDegree + 1), f.coeff (i + 1 + 1) * w ^ (i + 1 + 1) =
        w ^ 2 * (f.coeff (i + 1 + 1) * w ^ i) := fun i _ => by ring
    rw [Finset.sum_congr rfl e]
    simp only [zero_add, pow_zero, mul_one, pow_one]
    ring

/-- The coefficient `f₁` reduces to the coefficient of the reduction. -/
theorem resC_coeff {f : Polynomial C7} (hf : GaussN.IntPoly f) (n : ℕ) :
    resC (f.coeff n) = (GaussN.redP f hf).coeff n := by
  rw [GaussN.coeff_redP, resC_eq (hf n)]

end Flat

end NahmDR.Con24
