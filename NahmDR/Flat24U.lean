import NahmDR.Flat24F
import NahmDR.Flat24JData

/-!
# The flat fibres: uniqueness over a residue

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.15. Two
conic places over one datum `p* + w η` of a flat fibre with the same residue `h̄` coincide.

Put `q = h − t α*` and `Y = (1 + t w ζ)/q`. At a conic place `ζ` is integral and
`(δ − g)/w = h ζ/q − η₁ (b + b*)` (`del_g`), so `ζ̄ = z̄ + 2η̄₁` with `z̄` the solution of the
first-order system. For two places `(h, ζ) ≠ (h′, ζ′)` with the same residues write
`(h′, ζ′) = (h, ζ) + λ (e_h, e_ζ)` with `0 < ‖λ‖ < 1`, `e_h = 1` or `e_ζ = 1`. Along the curve
`s ↦ (h + s e_h, ζ + s e_ζ)` the function `w⁻¹ q(s)^M Fⱼ` is a polynomial `ψⱼ` (`curveP`: the
universal `Ψⱼ` over `ℂ₇[s][v]` with `v` for `1/q(s)`, cleared by `homog`). It is integral, with
reduction `ℓ^m (z̄(s) νⱼ(ℓ) + λⱼ(ℓ))`, `ℓ = h̄ + ē_h s`, `z̄(s) = z̄ + ē_ζ s` (`curve_red`, from
`fo_val` at every admissible point and the Gauss norm with finitely many excluded residues,
`gaussR`, `redP_eqR`). As `ψⱼ(0) = ψⱼ(λ) = 0`, its first-order coefficient reduces to `0`:

  `ē_ζ νⱼ(h̄) + ē_h (z̄ ν′ⱼ(h̄) + λ′ⱼ(h̄)) = 0`   (`j = 1, …, 4`, `curve_step`).

With `z̄ νⱼ + λⱼ = 0` this gives `ē_h P′₁ₖ(h̄) = 0` (`jac_alg`), and the Jacobian census
(`jacOK`: `P′₁₂(h̄) ≠ 0` or `P′₁₃(h̄) ≠ 0` at every root of `gp`) forces `ē_h = 0`, then
`ē_ζ = 0` (`flatFib_nu`): a contradiction (`flat_unique`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Top5 NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.Res22 NahmDR.FPoly

namespace NahmDR.Con24

namespace Flat

/-! ## Residues -/

theorem ne_zero_of_norm_one {x : C7} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro e
  rw [e, norm_zero] at h
  exact zero_ne_one h

theorem norm_one_of_resC {x : C7} (hx : ‖x‖ ≤ 1) (h : resC x ≠ 0) : ‖x‖ = 1 := by
  rw [resC_eq hx] at h
  exact res_ne_zero.mp h

theorem sub_lt_of_resC {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : resC x = resC y) :
    ‖x - y‖ < 1 := by
  rw [resC_eq hx, resC_eq hy] at h
  have h2 := res_eq.mp h
  rw [coe_oc, coe_oc] at h2
  exact h2

theorem resC_neg {x : C7} (hx : ‖x‖ ≤ 1) : resC (-x) = -resC x := by
  have e : resC (-x) + resC x = 0 := by
    rw [← resC_add (by rw [norm_neg]; exact hx) hx, neg_add_cancel, resC_zero]
  linear_combination e

theorem resC_sub {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    resC (x - y) = resC x - resC y := by
  rw [sub_eq_add_neg, resC_add hx (by rw [norm_neg]; exact hy), resC_neg hy, ← sub_eq_add_neg]

theorem resC_pow {x : C7} (hx : ‖x‖ ≤ 1) : ∀ n : ℕ, resC (x ^ n) = resC x ^ n
  | 0 => by rw [pow_zero, pow_zero, resC_one]
  | n + 1 => by
    have hxn : ‖x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    rw [pow_succ, pow_succ, resC_mul hxn hx, resC_pow hx n]

theorem resC_two : resC (2 : C7) = 2 := by
  have e : (2 : C7) = 1 + 1 := by norm_num
  rw [e, resC_add (le_of_eq norm_one) (le_of_eq norm_one), resC_one]
  norm_num

/-! ## Gauss norms with finitely many excluded residues -/

/-- **The Gauss norm is the sup norm**, outside finitely many residue classes. -/
theorem gaussR {f : Polynomial C7} (S : List k7)
    (hf : ∀ x : C7, ‖x‖ ≤ 1 → resC x ∉ S → ‖f.eval x‖ ≤ 1) : GaussN.IntPoly f := by
  classical
  haveI := GaussN.k7_infinite
  by_contra hne
  unfold GaussN.IntPoly at hne
  push_neg at hne
  obtain ⟨n1, hn1⟩ := hne
  have hn1d : n1 ∈ Finset.range (f.natDegree + 1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    by_contra hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hlt), norm_zero] at hn1
    exact absurd hn1 (by norm_num)
  obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image (Finset.range (f.natDegree + 1))
    (fun n => ‖f.coeff n‖) ⟨n1, hn1d⟩
  obtain ⟨c, hc⟩ : ∃ c : C7, c = f.coeff n0 := ⟨_, rfl⟩
  have hM : 1 < ‖c‖ := lt_of_lt_of_le hn1 (by rw [hc]; exact hmax n1 hn1d)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hM
    exact absurd hM (by norm_num)
  have nc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  obtain ⟨g, hg⟩ : ∃ g : Polynomial C7, g = Polynomial.C c⁻¹ * f := ⟨_, rfl⟩
  have hgc : ∀ n, g.coeff n = c⁻¹ * f.coeff n := fun n => by rw [hg, Polynomial.coeff_C_mul]
  have hgi : GaussN.IntPoly g := by
    intro n
    rw [hgc, norm_mul, norm_inv]
    by_cases hn : n ∈ Finset.range (f.natDegree + 1)
    · rw [inv_mul_le_iff₀ nc0, mul_one, hc]
      exact hmax n hn
    · have h0 : f.coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have := Finset.mem_range.not.mp hn
          omega)
      rw [h0, norm_zero, mul_zero]
      exact zero_le_one
  have hg0 : g.coeff n0 = 1 := by rw [hgc, ← hc, inv_mul_cancel₀ hc0]
  have hred0 : GaussN.redP g hgi ≠ 0 := by
    intro h
    have e := GaussN.coeff_redP g hgi n0
    rw [h, Polynomial.coeff_zero] at e
    have e1 : oc (g.coeff n0) (hgi n0) = 1 := oc_ext (by rw [coe_oc, hg0]; rfl)
    rw [e1, map_one] at e
    exact zero_ne_one e
  obtain ⟨xb, hxb⟩ :=
    Infinite.exists_notMem_finset ((GaussN.redP g hgi).roots.toFinset ∪ S.toFinset)
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective xb
  have hx0' : res x0 = xb := hx0
  have hs1 : ‖(x0 : C7)‖ ≤ 1 := x0.2
  have hxeq : oc (x0 : C7) hs1 = x0 := oc_ext rfl
  have hsS : resC (x0 : C7) ∉ S := by
    rw [resC_eq hs1, hxeq, hx0']
    exact fun h => hxb (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have hroot : (GaussN.redP g hgi).eval xb ≠ 0 := by
    intro h0
    apply hxb
    refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ?_)
    exact (Polynomial.mem_roots hred0).mpr h0
  have hev := GaussN.eval_redP hgi hs1
  rw [hxeq, hx0'] at hev
  rw [hev] at hroot
  have hnorm : ‖g.eval (x0 : C7)‖ = 1 := res_ne_zero.mp hroot
  have hfe : f.eval (x0 : C7) = c * g.eval (x0 : C7) := by
    rw [hg, Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hle := hf (x0 : C7) hs1 hsS
  rw [hfe, norm_mul, hnorm, mul_one] at hle
  exact absurd hle (not_le.mpr hM)

/-- **Identification of the reduction** from the values outside finitely many residue
classes. -/
theorem redP_eqR {f : Polynomial C7} (hf : GaussN.IntPoly f) {P : Polynomial k7} (S : List k7)
    (h : ∀ x : C7, ‖x‖ ≤ 1 → resC x ∉ S → resC (f.eval x) = P.eval (resC x)) :
    GaussN.redP f hf = P := by
  classical
  haveI := GaussN.k7_infinite
  have hz : GaussN.redP f hf - P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have hsub : ((S.toFinset : Set k7))ᶜ ⊆
        {y | Polynomial.IsRoot (GaussN.redP f hf - P) y} := by
      intro y hy0
      have hy : y ∉ S := fun h => hy0 (List.mem_toFinset.mpr h)
      obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective y
      have hx0' : res x0 = y := hx0
      have hs1 : ‖(x0 : C7)‖ ≤ 1 := x0.2
      have hxeq : oc (x0 : C7) hs1 = x0 := oc_ext rfl
      have hr : resC (x0 : C7) = y := by rw [resC_eq hs1, hxeq, hx0']
      have hsS : resC (x0 : C7) ∉ S := by
        rw [hr]
        exact hy
      have e1 := GaussN.eval_redP hf hs1
      have e2 := h (x0 : C7) hs1 hsS
      rw [hxeq, hx0'] at e1
      rw [hr, resC_eq (GaussN.norm_eval_le_one hf hs1)] at e2
      show (GaussN.redP f hf - P).eval y = 0
      rw [Polynomial.eval_sub, e1, e2, sub_self]
    exact Set.Infinite.mono hsub (Set.Finite.infinite_compl (Finset.finite_toSet _))
  exact sub_eq_zero.mp hz

/-! ## The universal calculator over `ℂ₇[s][v]` -/

theorem hom_evalMonAux {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (V : ℕ → R) : ∀ (i : ℕ) (m : Mon),
    f (evalMonAux V i m) = evalMonAux (fun k => f (V k)) i m
  | _, [] => by simp [evalMonAux]
  | i, e :: es => by
    simp only [evalMonAux]
    rw [map_mul, map_pow, hom_evalMonAux f V (i + 1) es]

theorem hom_evalQ {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (V : ℕ → R) : ∀ p : QPoly, f (eval V p) = eval (fun k => f (V k)) p
  | [] => by simp
  | (m, c) :: p => by
    rw [eval_cons, eval_cons, map_add, map_mul, RingHom.map_rat_algebraMap, evalMon, evalMon,
      hom_evalMonAux f V 0 m, hom_evalQ f V p]

theorem hom_evalPR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (u : R) :
    f (evalPR k u) = evalPR k (f u) := by
  unfold evalPR
  rw [Polynomial.hom_eval₂, RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem hom_uvR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b d B C X Y : R)
    (i : ℕ) : f (uvR a b d B C X Y i) = uvR (f a) (f b) (f d) (f B) (f C) (f X) (f Y) i := by
  unfold uvR
  split_ifs <;> simp [hom_evalPR]

theorem uvR_C7 (a b d B C X Y : C7) (i : ℕ) : uvR a b d B C X Y i = uval5 a b d B C X Y i :=
  rfl

/-- The bivariate ring `ℂ₇[s][v]`. -/
abbrev R2 : Type := Polynomial (Polynomial C7)

/-- Evaluation at `s = s₀`, `v = v₀`. -/
def ev2 (s0 v0 : C7) : R2 →+* C7 := Polynomial.eval₂RingHom (Polynomial.evalRingHom s0) v0

theorem ev2_C (s0 v0 : C7) (p : Polynomial C7) : ev2 s0 v0 (Polynomial.C p) = p.eval s0 := by
  simp [ev2]

theorem ev2_X (s0 v0 : C7) : ev2 s0 v0 Polynomial.X = v0 := by
  simp [ev2]

/-- The point of the universal calculator along the curve `h = h₀ + e_h s`, `ζ = z₀ + e_ζ s`:
`X = h − tα`, `Y = (1 + t w ζ) v`. -/
def cPt (t al be B C w h0 eh z0 ez : C7) : ℕ → R2 :=
  uvR (Polynomial.C (Polynomial.C (t * al))) (Polynomial.C (Polynomial.C (1 + t * be)))
    (Polynomial.C (Polynomial.C t)) (Polynomial.C (Polynomial.C B))
    (Polynomial.C (Polynomial.C C)) (Polynomial.C (lin (h0, eh) - Polynomial.C (t * al)))
    (Polynomial.C (1 + Polynomial.C (t * w) * lin (z0, ez)) * Polynomial.X)

/-- `δ = (h (Y + t) − (1 + tβ)²)/t` along the curve. -/
def cDel (t be w h0 eh z0 ez : C7) : R2 :=
  (Polynomial.C (lin (h0, eh)) * (Polynomial.C (1 + Polynomial.C (t * w) * lin (z0, ez)) *
      Polynomial.X + Polynomial.C (Polynomial.C t)) -
    Polynomial.C (Polynomial.C ((1 + t * be) ^ 2))) * Polynomial.C (Polynomial.C t⁻¹)

/-- `Fⱼ` along the curve, with `v` in place of `1/q`. -/
def cPhi (j : ℕ) (t al be B C ρ w h0 eh z0 ez : C7) : R2 :=
  Polynomial.C (Polynomial.C ((t ^ (2 * j))⁻¹) * lin (h0, eh) ^ (3 * j)) *
      eval (cPt t al be B C w h0 eh z0 ez) (get Wt22.psi4s j) -
    if j = 1 then Polynomial.C (Polynomial.C ρ * lin (h0, eh) ^ 3) * cDel t be w h0 eh z0 ez ^ 3
    else 0

/-- Clearing `v = 1/q`: `Σ_{k ≤ M} Φₖ q^{M−k}`. -/
def homog (Φ : R2) (q : Polynomial C7) (M : ℕ) : Polynomial C7 :=
  ∑ k ∈ Finset.range (M + 1), Φ.coeff k * q ^ (M - k)

/-- **The curve polynomial** `w⁻¹ q(s)^M Fⱼ(h(s), δ(s))`, `q = h − qa`, `M = deg_v + K`. -/
def curveP (j K : ℕ) (t al be B C ρ w h0 eh z0 ez qa : C7) : Polynomial C7 :=
  Polynomial.C w⁻¹ * homog (cPhi j t al be B C ρ w h0 eh z0 ez) (lin (h0, eh) - Polynomial.C qa)
    ((cPhi j t al be B C ρ w h0 eh z0 ez).natDegree + K)

theorem eval_homog {Φ : R2} {q : Polynomial C7} {M : ℕ} (hM : Φ.natDegree ≤ M) {s0 : C7}
    (hq : q.eval s0 ≠ 0) :
    (homog Φ q M).eval s0 = q.eval s0 ^ M * ev2 s0 (q.eval s0)⁻¹ Φ := by
  unfold homog ev2
  rw [Polynomial.eval_finset_sum, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum_range' _ (show Φ.natDegree < M + 1 by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.coe_evalRingHom, inv_pow]
  have e : q.eval s0 ^ M = q.eval s0 ^ (M - k) * q.eval s0 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  have hk0 : q.eval s0 ^ k * (q.eval s0 ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hq)
  rw [e]
  linear_combination (-(Polynomial.eval s0 (Φ.coeff k) * q.eval s0 ^ (M - k))) * hk0

theorem ev2_cPt (s0 v0 t al be B C w h0 eh z0 ez : C7) (i : ℕ) :
    ev2 s0 v0 (cPt t al be B C w h0 eh z0 ez i) =
      uval5 (t * al) (1 + t * be) t B C (h0 + eh * s0 - t * al)
        ((1 + t * w * (z0 + ez * s0)) * v0) i := by
  unfold cPt
  rw [hom_uvR, map_mul (ev2 s0 v0), uvR_C7]
  simp only [ev2_C, ev2_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, eval_lin]

theorem ev2_cDel (s0 v0 t be w h0 eh z0 ez : C7) :
    ev2 s0 v0 (cDel t be w h0 eh z0 ez) =
      ((h0 + eh * s0) * ((1 + t * w * (z0 + ez * s0)) * v0 + t) - (1 + t * be) ^ 2) * t⁻¹ := by
  unfold cDel
  rw [map_mul (ev2 s0 v0), map_sub (ev2 s0 v0), map_mul (ev2 s0 v0), map_add (ev2 s0 v0),
    map_mul (ev2 s0 v0)]
  simp only [ev2_C, ev2_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, eval_lin]

theorem ev2_cPhi {j : ℕ} (s0 v0 t al be B C ρ w h0 eh z0 ez : C7) :
    ev2 s0 v0 (cPhi j t al be B C ρ w h0 eh z0 ez) =
      (t ^ (2 * j))⁻¹ * (h0 + eh * s0) ^ (3 * j) *
          eval (uval5 (t * al) (1 + t * be) t B C (h0 + eh * s0 - t * al)
            ((1 + t * w * (z0 + ez * s0)) * v0)) (get Wt22.psi4s j) -
        if j = 1 then ρ * (h0 + eh * s0) ^ 3 *
          (((h0 + eh * s0) * ((1 + t * w * (z0 + ez * s0)) * v0 + t) - (1 + t * be) ^ 2) *
            t⁻¹) ^ 3
        else 0 := by
  unfold cPhi
  rw [map_sub (ev2 s0 v0), map_mul (ev2 s0 v0), ev2_C, hom_evalQ]
  have e : (fun k => ev2 s0 v0 (cPt t al be B C w h0 eh z0 ez k)) =
      uval5 (t * al) (1 + t * be) t B C (h0 + eh * s0 - t * al)
        ((1 + t * w * (z0 + ez * s0)) * v0) :=
    funext fun k => ev2_cPt s0 v0 t al be B C w h0 eh z0 ez k
  rw [e]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, eval_lin]
  split_ifs with hj1
  · rw [map_mul (ev2 s0 v0), map_pow (ev2 s0 v0), ev2_C, ev2_cDel]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, eval_lin]
  · rw [map_zero]

/-- **The values of the curve polynomial**: `w⁻¹ q^M Fⱼ` at the point of the curve. -/
theorem eval_curveP {j K : ℕ} (hj : j ∈ [1, 2, 3, 4])
    {t al be B C ρ w h0 eh z0 ez qa s Y δ : C7} (ht0 : t ≠ 0) (hh : h0 + eh * s ≠ 0)
    (hq : h0 + eh * s - qa ≠ 0) (hY : Y = (1 + t * w * (z0 + ez * s)) * (h0 + eh * s - qa)⁻¹)
    (hδ : δ = ((h0 + eh * s) * (Y + t) - (1 + t * be) ^ 2) * t⁻¹) (hδ0 : δ ≠ 0) :
    (curveP j K t al be B C ρ w h0 eh z0 ez qa).eval s =
      w⁻¹ * (h0 + eh * s - qa) ^ ((cPhi j t al be B C ρ w h0 eh z0 ez).natDegree + K) *
        Fv j t (h0 + eh * s) δ al be B C ρ := by
  have eq : (lin (h0, eh) - Polynomial.C qa).eval s = h0 + eh * s - qa := by
    rw [Polynomial.eval_sub, eval_lin, Polynomial.eval_C]
  have hqs : (lin (h0, eh) - Polynomial.C qa).eval s ≠ 0 := by
    rw [eq]
    exact hq
  unfold curveP
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    eval_homog (Φ := cPhi j t al be B C ρ w h0 eh z0 ez) (Nat.le_add_right _ K) hqs, eq,
    ev2_cPhi, ← hY]
  have hδ' : ((h0 + eh * s) * (Y + t) - (1 + t * be) ^ 2) * t⁻¹ = δ := hδ.symm
  rw [hδ']
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
  have hhh : (h0 + eh * s) * (h0 + eh * s)⁻¹ = 1 := mul_inv_cancel₀ hh
  have hD : hessDet (t * al) (1 + t * be) t (h0 + eh * s - t * al) Y ≠ 0 := by
    have e : hessDet (t * al) (1 + t * be) t (h0 + eh * s - t * al) Y = t * δ := by
      rw [hδ]
      unfold hessDet
      linear_combination (-((h0 + eh * s) * (Y + t) - (1 + t * be) ^ 2)) * htt
    rw [e]
    exact mul_ne_zero ht0 hδ0
  rw [Wt22.eval_psi4 hD hj]
  have hY' : ((1 + t * be) ^ 2 + t * δ) * (h0 + eh * s)⁻¹ - t = Y := by
    rw [hδ]
    linear_combination (((h0 + eh * s) * (Y + t) - (1 + t * be) ^ 2) * (h0 + eh * s)⁻¹) * htt +
      (Y + t) * hhh
  unfold Fv
  rw [hY']
  split_ifs <;> ring

/-- The curve polynomial vanishes at a conic place on the curve. -/
theorem curve_root {j K : ℕ} (hj : j ∈ [1, 2, 3, 4])
    {t al be B C ρ w h0 eh z0 ez qa s h δ Y : C7} (ht0 : t ≠ 0) (hh : h0 + eh * s = h)
    (hh0 : h ≠ 0) (hq : h - qa ≠ 0) (hY : Y = (1 + t * w * (z0 + ez * s)) * (h - qa)⁻¹)
    (hδ : δ = (h * (Y + t) - (1 + t * be) ^ 2) * t⁻¹) (hδ0 : δ ≠ 0)
    (hF : Fv j t h δ al be B C ρ = 0) :
    (curveP j K t al be B C ρ w h0 eh z0 ez qa).eval s = 0 := by
  subst hh
  rw [eval_curveP hj ht0 hh0 hq hY hδ hδ0, hF, mul_zero]

/-! ## The normal coordinate `ζ` -/

theorem norm_aS (f : ℕ) : ‖aS f‖ ≤ 1 := by
  unfold aS
  split_ifs
  · rw [norm_zero]
    exact zero_le_one
  · exact le_of_eq norm_one

theorem norm_bS (f : ℕ) : ‖bS f‖ ≤ 1 := by
  unfold bS
  split_ifs
  · rw [norm_zero]
    exact zero_le_one
  · rw [norm_neg]
    exact le_of_eq norm_one

theorem norm_q {f : ℕ} {t h : C7} (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) : ‖h - t * aS f‖ = 1 := by
  rw [← hh]
  refine UCensus.norm_eq_of_sub_lt ?_
  rw [show h - t * aS f - h = -(t * aS f) by ring, norm_neg, hh, mul_comm]
  exact nlt_mul (norm_aS f) ht

theorem resC_q {f : ℕ} {t h : C7} (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) :
    resC (h - t * aS f) = resC h := by
  refine resC_cong (norm_q ht hh).le hh.le ?_
  rw [show h - t * aS f - h = -(t * aS f) by ring, norm_neg, mul_comm]
  exact nlt_mul (norm_aS f) ht

/-- `Y = (1 + t w ζ)/q` and `δ = (h (Y + t) − b²)/t` for `ζ = (Y q − 1)/(t w)`. -/
theorem zeta_facts {t w be h δ qa Y ζ : C7} (ht0 : t ≠ 0) (hw0 : w ≠ 0) (hh0 : h ≠ 0)
    (hq0 : h - qa ≠ 0) (hY : Y = ((1 + t * be) ^ 2 + t * δ) * h⁻¹ - t)
    (hζ : ζ = (Y * (h - qa) - 1) * (t * w)⁻¹) :
    Y = (1 + t * w * ζ) * (h - qa)⁻¹ ∧ δ = (h * (Y + t) - (1 + t * be) ^ 2) * t⁻¹ := by
  constructor
  · rw [hζ]
    field_simp
    ring
  · rw [hY]
    field_simp
    ring

/-- **`δ − g` in the normal coordinate**: `δ − g = w (h ζ/q − η₁ (b + b*))`. -/
theorem del_g {f : ℕ} {t w η1 h ζ Y δ : C7} (ht0 : t ≠ 0) (hh0 : h ≠ 0)
    (hq0 : h - t * aS f ≠ 0) (hY : Y = (1 + t * w * ζ) * (h - t * aS f)⁻¹)
    (hδ : δ = (h * (Y + t) - (1 + t * (bS f + η1 * w)) ^ 2) * t⁻¹) :
    δ - gOf f t h = w * (h * ζ * (h - t * aS f)⁻¹ -
      η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f))) := by
  subst hY hδ
  by_cases hf2 : f ≤ 2
  · have ea : aS f = 0 := if_pos hf2
    have eb : bS f = 0 := if_pos hf2
    have eg : gOf f t h = h := if_pos hf2
    rw [ea, eb, eg]
    rw [ea] at hq0
    simp only [mul_zero, sub_zero, zero_add, add_zero] at hq0 ⊢
    field_simp
    ring
  · have ea : aS f = 1 := if_neg hf2
    have eb : bS f = -1 := if_neg hf2
    have eg : gOf f t h = (h - t + 1) ^ 2 * (h - t)⁻¹ := if_neg hf2
    rw [ea, eb, eg]
    rw [ea] at hq0
    simp only [mul_one] at hq0 ⊢
    field_simp
    ring

theorem norm_bb {f : ℕ} {t w η1 : C7} (ht : ‖t‖ < 1) (hw1 : ‖w‖ < 1) (iη1 : ‖η1‖ ≤ 1) :
    ‖(1 + t * (bS f + η1 * w)) + (1 + t * bS f)‖ ≤ 1 ∧
      resC ((1 + t * (bS f + η1 * w)) + (1 + t * bS f)) = 2 := by
  have ibe : ‖bS f + η1 * w‖ ≤ 1 := Excl7.ultra_add_le (norm_bS f) (nle_mul iη1 hw1.le)
  have ib1 : ‖1 + t * (bS f + η1 * w)‖ ≤ 1 :=
    Excl7.ultra_add_le (le_of_eq norm_one) (nle_mul ht.le ibe)
  have ib2 : ‖1 + t * bS f‖ ≤ 1 :=
    Excl7.ultra_add_le (le_of_eq norm_one) (nle_mul ht.le (norm_bS f))
  have ibb := Excl7.ultra_add_le ib1 ib2
  refine ⟨ibb, ?_⟩
  have e : (1 + t * (bS f + η1 * w)) + (1 + t * bS f) - 2 = t * ((bS f + η1 * w) + bS f) := by
    ring
  have hsm : ‖(1 + t * (bS f + η1 * w)) + (1 + t * bS f) - 2‖ < 1 := by
    rw [e, mul_comm]
    exact nlt_mul (Excl7.ultra_add_le ibe (norm_bS f)) ht
  rw [resC_cong ibb (le_of_eq norm_two') hsm, resC_two]

/-- The normal coordinate reduces to `ζ̄ − 2η̄₁`. -/
theorem res_zz {f : ℕ} {t w η1 h ζ : C7} {e1 : ℕ} (ht : ‖t‖ < 1) (hw1 : ‖w‖ < 1)
    (hh : ‖h‖ = 1) (iζ : ‖ζ‖ ≤ 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) :
    ‖h * ζ * (h - t * aS f)⁻¹ - η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f))‖ ≤ 1 ∧
      resC (h * ζ * (h - t * aS f)⁻¹ - η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f))) =
        resC ζ - 2 * φ7 (e1 : ZMod 7) := by
  have iη1 : ‖η1‖ ≤ 1 := int_of_cong c1
  obtain ⟨ibb, rbb⟩ := norm_bb (f := f) ht hw1 iη1
  have nq := norm_q (f := f) ht hh
  have q0 := ne_zero_of_norm_one nq
  have iqi : ‖(h - t * aS f)⁻¹‖ = 1 := by rw [norm_inv, nq, inv_one]
  have ihz : ‖h * ζ * (h - t * aS f)⁻¹‖ ≤ 1 := nle_mul (nle_mul hh.le iζ) iqi.le
  have iη : ‖η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f))‖ ≤ 1 := nle_mul iη1 ibb
  refine ⟨by rw [sub_eq_add_neg]; exact Excl7.ultra_add_le ihz (by rw [norm_neg]; exact iη), ?_⟩
  have e : h * ζ * (h - t * aS f)⁻¹ - ζ = ζ * (t * aS f) * (h - t * aS f)⁻¹ := by
    field_simp
    ring
  have hsm : ‖h * ζ * (h - t * aS f)⁻¹ - ζ‖ < 1 := by
    rw [e, norm_mul, iqi, mul_one]
    have hta : ‖t * aS f‖ < 1 := by
      rw [mul_comm]
      exact nlt_mul (norm_aS f) ht
    exact nlt_mul iζ hta
  rw [resC_sub ihz iη, resC_cong ihz iζ hsm, resC_mul iη1 ibb, resC_nat c1, rbb]
  ring

/-- `ζ` is integral at a conic place. -/
theorem zeta_int {f : ℕ} {t w η1 h ζ : C7} (ht : ‖t‖ < 1) (hw1 : ‖w‖ < 1) (hh : ‖h‖ = 1)
    (iη1 : ‖η1‖ ≤ 1)
    (hz : ‖h * ζ * (h - t * aS f)⁻¹ - η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f))‖ ≤ 1) :
    ‖ζ‖ ≤ 1 := by
  obtain ⟨ibb, -⟩ := norm_bb (f := f) ht hw1 iη1
  have nq := norm_q (f := f) ht hh
  have e : ‖h * ζ * (h - t * aS f)⁻¹‖ = ‖ζ‖ := by
    rw [norm_mul, norm_mul, hh, norm_inv, nq, inv_one, one_mul, mul_one]
  rw [← e]
  have e2 : h * ζ * (h - t * aS f)⁻¹ = (h * ζ * (h - t * aS f)⁻¹ -
      η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f))) +
        η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f)) := by ring
  rw [e2]
  exact Excl7.ultra_add_le hz (nle_mul iη1 ibb)

/-! ## The census polynomials over `k₇` -/

/-- `νⱼ` of the literal `s`, over `k₇`. -/
def nuK (f : ℕ) (c : ZMod 7) (s : String) : Polynomial k7 :=
  (toPoly (nuOf f (famBase f c) (parseN2 s))).map φ7

/-- `λⱼ(e)` of the literal `s`, over `k₇`. -/
def laK (f : ℕ) (c : ZMod 7) (e : List (ZMod 7)) (s : String) : Polynomial k7 :=
  (toPoly (lamEta (famTv f) e ((famTv f).map fun i => lamOf f (famBase f c) i
    (parseN2 s)))).map φ7

/-- The reduction of the curve polynomial. -/
def redCurve (m : ℕ) (xi eh z ez : k7) (nP lP : Polynomial k7) : Polynomial k7 :=
  lin (xi, eh) ^ m * (lin (z, ez) * nP.comp (lin (xi, eh)) + lP.comp (lin (xi, eh)))

/-! ## The value of the curve polynomial at an admissible point -/

/-- **The curve polynomial at an admissible point** is integral, with residue
`ξ^M (z̄ ∂_δH̄ + λ̄)`, `ξ = h̄(x)`, `z̄ = ζ̄(x) − 2ē₁`. -/
theorem curve_val {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ} {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true) (K : ℕ) {t C w η0 η1 η3 η4 η5 h0 eh z0 ez x : C7}
    {e0 e1 e3 e4 e5 : ℕ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (iC : ‖C‖ ≤ 1)
    (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1) (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1)
    (hx : ‖h0 + eh * x‖ = 1) (hx1 : ‖h0 + eh * x + 1‖ = 1) (iz : ‖z0 + ez * x‖ ≤ 1) :
    ‖(curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w) (lCs f t C + η4 * w)
        (lR f t C + η5 * w) w h0 eh z0 ez (t * aS f)).eval x‖ ≤ 1 ∧
      resC ((curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
        (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez (t * aS f)).eval x) =
        resC (h0 + eh * x) ^ ((cPhi j t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
          (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez).natDegree + K) *
        ((resC (z0 + ez * x) - 2 * φ7 (e1 : ZMod 7)) *
            (toD (litP2 (famBase f (c : ZMod 7)) (resC (h0 + eh * x))
              (resC (gOf f t (h0 + eh * x))) (parseN2 s))).2 +
          (toD (litP1 (famBase f (c : ZMod 7)) (resC (h0 + eh * x))
            (resC (gOf f t (h0 + eh * x))) (φ7 (e0 : ZMod 7)) (φ7 (e1 : ZMod 7))
            (φ7 (e3 : ZMod 7)) (φ7 (e4 : ZMod 7)) (φ7 (e5 : ZMod 7)) (parseN2 s))).2) := by
  have hx0 : h0 + eh * x ≠ 0 := ne_zero_of_norm_one hx
  have nq := norm_q (f := f) ht hx
  have q0 := ne_zero_of_norm_one nq
  obtain ⟨Y, hY⟩ : ∃ Y : C7, Y = (1 + t * w * (z0 + ez * x)) * (h0 + eh * x - t * aS f)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : C7,
      δ = ((h0 + eh * x) * (Y + t) - (1 + t * (bS f + η1 * w)) ^ 2) * t⁻¹ := ⟨_, rfl⟩
  have hdg := del_g (η1 := η1) ht0 hx0 q0 hY hδ
  obtain ⟨izz, rzz⟩ := res_zz (f := f) (w := w) ht hw1 hx iz c1
  obtain ⟨zz, hzz⟩ : ∃ zz : C7,
      zz = (h0 + eh * x) * (z0 + ez * x) * (h0 + eh * x - t * aS f)⁻¹ -
        η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f)) := ⟨_, rfl⟩
  rw [← hzz] at hdg izz rzz
  have hdg1 : ‖δ - gOf f t (h0 + eh * x)‖ < 1 := by
    rw [hdg, norm_mul]
    calc ‖w‖ * ‖zz‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left izz (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hw1
  have ng : ‖gOf f t (h0 + eh * x)‖ = 1 := norm_gOf ht hx hx1
  have nδ : ‖δ‖ = 1 := by
    rw [← ng]
    refine UCensus.norm_eq_of_sub_lt ?_
    rw [ng]
    exact hdg1
  have δ0 : δ ≠ 0 := ne_zero_of_norm_one nδ
  obtain ⟨a, b, r, q, ia, ib, ir, iq, E, ra, rb⟩ :=
    fo_val hf (c := c) hj hc hv ht0 ht hx hx1 nδ.le δ0 hdg1 iC cC hw1 c0 c1 c3 c4 c5
  have ev := eval_curveP (K := K) hj (al := aS f + η0 * w) (B := lBs f C + η3 * w)
    (C := lCs f t C + η4 * w) (ρ := lR f t C + η5 * w) ht0 hx0 q0 hY hδ δ0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (cPhi j t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez).natDegree + K := ⟨_, rfl⟩
  rw [← hM] at ev ⊢
  rw [E, hdg] at ev
  have hwi : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  have ev2 : (curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez (t * aS f)).eval x =
      (h0 + eh * x - t * aS f) ^ M * (zz * a + b + w * (zz * zz * r + q)) := by
    rw [ev]
    linear_combination ((h0 + eh * x - t * aS f) ^ M * (zz * a + b + w * (zz * zz * r + q))) *
      hwi
  have iU1 : ‖zz * a + b‖ ≤ 1 := Excl7.ultra_add_le (nle_mul izz ia) ib
  have iX : ‖zz * zz * r + q‖ ≤ 1 := Excl7.ultra_add_le (nle_mul (nle_mul izz izz) ir) iq
  have iW : ‖w * (zz * zz * r + q)‖ < 1 := by
    rw [mul_comm]
    exact nlt_mul iX hw1
  have iU : ‖zz * a + b + w * (zz * zz * r + q)‖ ≤ 1 := Excl7.ultra_add_le iU1 iW.le
  have iQM : ‖(h0 + eh * x - t * aS f) ^ M‖ ≤ 1 := by rw [norm_pow, nq, one_pow]
  refine ⟨by rw [ev2]; exact nle_mul iQM iU, ?_⟩
  rw [ev2, resC_mul iQM iU, resC_pow nq.le, resC_q ht hx, resC_add iU1 iW.le,
    resC_eq_zero iW, add_zero, resC_add (nle_mul izz ia) ib, resC_mul izz ia, ra, rb, rzz]

/-- A linear equation `a x + b = 0` with `a ≠ 0` has at most one root in a domain. -/
theorem lin_unique {R : Type*} [CommRing R] [NoZeroDivisors R] {a b x y : R} (ha : a ≠ 0)
    (hx : a * x + b = 0) (hy : a * y + b = 0) : x = y := by
  have e : a * (x - y) = 0 := by linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha)

open Classical in
/-- The root `ξ` of `a ξ + b = 0` in `k₇` (`0` if there is none). -/
def linSolF (a b : k7) : k7 := if h : ∃ ξ : k7, a * ξ + b = 0 then Classical.choose h else 0

open Classical in
theorem linSolF_eq {a b ξ : k7} (ha : a ≠ 0) (h : a * ξ + b = 0) : ξ = linSolF a b := by
  have hex : ∃ ξ : k7, a * ξ + b = 0 := ⟨ξ, h⟩
  have hc : a * Classical.choose hex + b = 0 := Classical.choose_spec hex
  unfold linSolF
  rw [dif_pos hex]
  exact lin_unique ha h hc

set_option maxHeartbeats 2000000 in
/-- **The reduction of the curve polynomial** (`h̄₀ ∉ {0, −1}`). -/
theorem curve_red {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ} {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true) {K : ℕ}
    (hK : K = if famA f then 0 else (parseN2 s).length - 1)
    {t C w η0 η1 η3 η4 η5 h0 eh z0 ez : C7} {e0 e1 e3 e4 e5 : ℕ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (iC : ‖C‖ ≤ 1) (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1) (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1)
    (he4 : (f = 1 ∨ f = 3) → (e4 : ZMod 7) = 0)
    (ih0 : ‖h0‖ ≤ 1) (ieh : ‖eh‖ ≤ 1) (iz0 : ‖z0‖ ≤ 1) (iez : ‖ez‖ ≤ 1) (hξ : resC h0 ≠ 0)
    (hξ1 : resC h0 + 1 ≠ 0) :
    ∃ hI : GaussN.IntPoly (curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
        (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez (t * aS f)),
      GaussN.redP _ hI =
        redCurve (cPhi j t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
          (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez).natDegree (resC h0) (resC eh)
          (resC z0 - 2 * φ7 (e1 : ZMod 7)) (resC ez) (nuK f (c : ZMod 7) s)
          (laK f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7) (e3 : ZMod 7) (e4 : ZMod 7)
            (e5 : ZMod 7)) s) := by
  obtain ⟨S, hS⟩ : ∃ S : List k7,
      S = [linSolF (resC eh) (resC h0), linSolF (resC eh) (resC h0 + 1)] := ⟨_, rfl⟩
  have hval : ∀ x : C7, ‖x‖ ≤ 1 → resC x ∉ S →
      ‖(curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w) (lCs f t C + η4 * w)
          (lR f t C + η5 * w) w h0 eh z0 ez (t * aS f)).eval x‖ ≤ 1 ∧
        resC ((curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
          (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez (t * aS f)).eval x) =
        (redCurve (cPhi j t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
          (lCs f t C + η4 * w) (lR f t C + η5 * w) w h0 eh z0 ez).natDegree (resC h0) (resC eh)
          (resC z0 - 2 * φ7 (e1 : ZMod 7)) (resC ez) (nuK f (c : ZMod 7) s)
          (laK f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7) (e3 : ZMod 7) (e4 : ZMod 7)
            (e5 : ZMod 7)) s)).eval (resC x) := by
    intro x hx hxS
    have ihx : ‖h0 + eh * x‖ ≤ 1 := Excl7.ultra_add_le ih0 (nle_mul ieh hx)
    have rhx : resC (h0 + eh * x) = resC h0 + resC eh * resC x := by
      rw [resC_add ih0 (nle_mul ieh hx), resC_mul ieh hx]
    have izx : ‖z0 + ez * x‖ ≤ 1 := Excl7.ultra_add_le iz0 (nle_mul iez hx)
    have rzx : resC (z0 + ez * x) = resC z0 + resC ez * resC x := by
      rw [resC_add iz0 (nle_mul iez hx), resC_mul iez hx]
    have a1 : ‖h0 + eh * x‖ = 1 := by
      refine norm_one_of_resC ihx ?_
      rw [rhx]
      intro h0'
      by_cases he : resC eh = 0
      · rw [he, zero_mul, add_zero] at h0'
        exact hξ h0'
      · apply hxS
        have e2 : resC eh * resC x + resC h0 = 0 := by linear_combination h0'
        rw [hS, List.mem_cons]
        left
        exact linSolF_eq he e2
    have a2 : ‖h0 + eh * x + 1‖ = 1 := by
      refine norm_one_of_resC (Excl7.ultra_add_le ihx (le_of_eq norm_one)) ?_
      rw [resC_add ihx (le_of_eq norm_one), resC_one, rhx]
      intro h0'
      by_cases he : resC eh = 0
      · rw [he, zero_mul, add_zero] at h0'
        exact hξ1 h0'
      · apply hxS
        have e2 : resC eh * resC x + (resC h0 + 1) = 0 := by linear_combination h0'
        rw [hS, List.mem_cons, List.mem_singleton]
        right
        exact linSolF_eq he e2
    obtain ⟨n1, n2⟩ := curve_val hf hj hc hv K ht0 ht iC cC hw0 hw1 c0 c1 c3 c4 c5 a1 a2 izx
    refine ⟨n1, ?_⟩
    rw [n2]
    obtain ⟨gA, gB⟩ := res_g hf ht a1 a2
    have eν := nu_line (famBase f (c : ZMod 7)) gA gB (parseN2 s)
    have eLa := lam_line hf (famBase f (c : ZMod 7)) gA gB (e0 := (e0 : ZMod 7))
      (e1 := (e1 : ZMod 7)) (e3 := (e3 : ZMod 7)) (e5 := (e5 : ZMod 7)) he4 (parseN2 s)
    have hσ : (if famA f then (1 : k7) else resC (h0 + eh * x) ^ ((parseN2 s).length - 1)) =
        resC (h0 + eh * x) ^ K := by
      rw [hK]
      split_ifs <;> simp
    rw [hσ] at eν eLa
    unfold redCurve nuK laK
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_comp, eval_lin, Polynomial.eval_map]
    rw [← rhx, eν, eLa, rzx, pow_add]
    ring
  have hI := gaussR S fun x hx hxS => (hval x hx hxS).1
  exact ⟨hI, redP_eqR hI S fun x hx hxS => (hval x hx hxS).2⟩

/-! ## The first-order coefficient -/

theorem dlin {R : Type*} [CommRing R] (x : R × R) :
    Polynomial.derivative (lin x) = Polynomial.C x.2 := by
  simp [lin]

theorem evlin0 {R : Type*} [CommRing R] (x : R × R) : (lin x).eval 0 = x.1 := by
  simp [lin]

theorem coeff_one_eq {R : Type*} [CommRing R] (p : Polynomial R) :
    p.coeff 1 = (Polynomial.derivative p).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

/-- The first-order coefficient of the reduction, at a solution of the first-order system. -/
theorem coeff1_curve {m : ℕ} {xi eh z ez : k7} {nP lP : Polynomial k7}
    (h0 : z * nP.eval xi + lP.eval xi = 0) :
    (redCurve m xi eh z ez nP lP).coeff 1 =
      xi ^ m * (ez * nP.eval xi + eh * (z * (Polynomial.derivative nP).eval xi +
        (Polynomial.derivative lP).eval xi)) := by
  rw [coeff_one_eq, redCurve, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_comp,
    Polynomial.derivative_comp, dlin, dlin]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_comp, evlin0]
  linear_combination ((m : k7) * xi ^ (m - 1) * eh) * h0

/-- **One equation along the curve**: `ē_ζ νⱼ(h̄) + ē_h (z̄ ν′ⱼ(h̄) + λ′ⱼ(h̄)) = 0`. -/
theorem curve_step {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ} {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true)
    {t C w η0 η1 η3 η4 η5 h ζ eh ez lam h1 ζ1 Y Y1 δ δ1 : C7} {e0 e1 e3 e4 e5 : ℕ}
    (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (iC : ‖C‖ ≤ 1) (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1)
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1)
    (he4 : (f = 1 ∨ f = 3) → (e4 : ZMod 7) = 0)
    (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1) (iζ : ‖ζ‖ ≤ 1) (ieh : ‖eh‖ ≤ 1) (iez : ‖ez‖ ≤ 1)
    (hl0 : lam ≠ 0) (hl1 : ‖lam‖ < 1) (hm1 : h + eh * lam = h1) (hm2 : ζ + ez * lam = ζ1)
    (hn1 : h1 ≠ 0) (hq1 : h1 - t * aS f ≠ 0)
    (hY : Y = (1 + t * w * ζ) * (h - t * aS f)⁻¹)
    (hδ : δ = (h * (Y + t) - (1 + t * (bS f + η1 * w)) ^ 2) * t⁻¹) (hδ0 : δ ≠ 0)
    (hY1 : Y1 = (1 + t * w * ζ1) * (h1 - t * aS f)⁻¹)
    (hδ1 : δ1 = (h1 * (Y1 + t) - (1 + t * (bS f + η1 * w)) ^ 2) * t⁻¹) (hδ10 : δ1 ≠ 0)
    (hF0 : Fv j t h δ (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w) (lCs f t C + η4 * w)
      (lR f t C + η5 * w) = 0)
    (hF1 : Fv j t h1 δ1 (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) = 0)
    (hA : (resC ζ - 2 * φ7 (e1 : ZMod 7)) * (nuK f (c : ZMod 7) s).eval (resC h) +
      (laK f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7) (e3 : ZMod 7) (e4 : ZMod 7)
        (e5 : ZMod 7)) s).eval (resC h) = 0) :
    resC ez * (nuK f (c : ZMod 7) s).eval (resC h) +
      resC eh * ((resC ζ - 2 * φ7 (e1 : ZMod 7)) *
          (Polynomial.derivative (nuK f (c : ZMod 7) s)).eval (resC h) +
        (Polynomial.derivative (laK f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7)
          (e3 : ZMod 7) (e4 : ZMod 7) (e5 : ZMod 7)) s)).eval (resC h)) = 0 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = if famA f then 0 else (parseN2 s).length - 1 := ⟨_, rfl⟩
  have hξ : resC h ≠ 0 := resC_ne_zero hh
  have hξ1 : resC h + 1 ≠ 0 := by
    rw [← resC_one, ← resC_add hh.le (le_of_eq norm_one)]
    exact resC_ne_zero hh1
  obtain ⟨hI, hred⟩ := curve_red hf hj hc hv hK ht0 ht iC cC hw0 hw1 c0 c1 c3 c4 c5 he4 hh.le
    ieh iζ iez hξ hξ1
  -- the two zeros
  have z0 : (curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) w h eh ζ ez (t * aS f)).eval 0 = 0 :=
    curve_root hj ht0 (by ring) (ne_zero_of_norm_one hh) (ne_zero_of_norm_one (norm_q ht hh))
      (by rw [mul_zero, add_zero]; exact hY) hδ hδ0 hF0
  have z1 : (curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) w h eh ζ ez (t * aS f)).eval lam = 0 :=
    curve_root hj ht0 hm1 hn1 hq1 (by rw [hm2]; exact hY1) hδ1 hδ10 hF1
  -- the first-order coefficient reduces to zero
  obtain ⟨r, ir, xr⟩ := expand2 hI hl1.le
  rw [z1, Polynomial.coeff_zero_eq_eval_zero, z0, zero_add] at xr
  have e : lam * ((curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) w h eh ζ ez (t * aS f)).coeff 1 + lam * r) = 0 := by
    linear_combination -xr
  have e2 := (mul_eq_zero.mp e).resolve_left hl0
  have hr1 : resC ((curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) w h eh ζ ez (t * aS f)).coeff 1) = 0 := by
    have e3 : (curveP j K t (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
        (lCs f t C + η4 * w) (lR f t C + η5 * w) w h eh ζ ez (t * aS f)).coeff 1 =
        -(lam * r) := by
      linear_combination e2
    rw [e3]
    refine resC_eq_zero ?_
    rw [norm_neg, norm_mul]
    calc ‖lam‖ * ‖r‖ ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left ir (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hl1
  rw [resC_coeff hI, hred, coeff1_curve hA] at hr1
  exact (mul_eq_zero.mp hr1).resolve_left (pow_ne_zero _ hξ)

/-! ## The Jacobian -/

theorem toPoly_fder : ∀ l : FP, toPoly (fder l) = Polynomial.derivative (toPoly l)
  | [] => by simp [fder]
  | a :: l => by
    have ih := toPoly_fder l
    simp only [fder, toPoly_fadd, toPoly_cons, ih, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X, map_zero]
    ring

theorem ev_fder_pair (n0 n1 l0 l1 : FP) (ξ : k7) :
    (toPoly (fder (fsub (fmul n0 l1) (fmul n1 l0)))).eval₂ φ7 ξ =
      (Polynomial.derivative ((toPoly n0).map φ7)).eval ξ * ((toPoly l1).map φ7).eval ξ +
          ((toPoly n0).map φ7).eval ξ * (Polynomial.derivative ((toPoly l1).map φ7)).eval ξ -
        ((Polynomial.derivative ((toPoly n1).map φ7)).eval ξ * ((toPoly l0).map φ7).eval ξ +
          ((toPoly n1).map φ7).eval ξ * (Polynomial.derivative ((toPoly l0).map φ7)).eval ξ) := by
  rw [← Polynomial.eval_map, toPoly_fder, toPoly_fsub, toPoly_fmul, toPoly_fmul,
    ← Polynomial.derivative_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul]

theorem pairs01 (nu la : List FP) : (pairsP nu la).getD 0 [] =
    fsub (fmul (nu.getD 0 []) (la.getD 1 [])) (fmul (nu.getD 1 []) (la.getD 0 [])) := rfl

theorem pairs02 (nu la : List FP) : (pairsP nu la).getD 1 [] =
    fsub (fmul (nu.getD 0 []) (la.getD 2 [])) (fmul (nu.getD 2 []) (la.getD 0 [])) := rfl

theorem getD_nu (f : ℕ) (base : List (ZMod 7)) :
    (litH.map (nuOf f base)).getD 0 [] = nuOf f base (parseN2 sH1) ∧
      (litH.map (nuOf f base)).getD 1 [] = nuOf f base (parseN2 sH2) ∧
      (litH.map (nuOf f base)).getD 2 [] = nuOf f base (parseN2 sH3) :=
  ⟨rfl, rfl, rfl⟩

theorem getD_la (f : ℕ) (base : List (ZMod 7)) (e : List (ZMod 7)) :
    ((litH.map fun M => (famTv f).map fun i => lamOf f base i M).map
        (lamEta (famTv f) e)).getD 0 [] =
        lamEta (famTv f) e ((famTv f).map fun i => lamOf f base i (parseN2 sH1)) ∧
      ((litH.map fun M => (famTv f).map fun i => lamOf f base i M).map
        (lamEta (famTv f) e)).getD 1 [] =
        lamEta (famTv f) e ((famTv f).map fun i => lamOf f base i (parseN2 sH2)) ∧
      ((litH.map fun M => (famTv f).map fun i => lamOf f base i M).map
        (lamEta (famTv f) e)).getD 2 [] =
        lamEta (famTv f) e ((famTv f).map fun i => lamOf f base i (parseN2 sH3)) :=
  ⟨rfl, rfl, rfl⟩

theorem jac01 (f : ℕ) (c : ZMod 7) (e : List (ZMod 7)) (ξ : k7) :
    (toPoly (fder ((pairsP (litH.map (nuOf f (famBase f c)))
      ((litH.map fun M => (famTv f).map fun i => lamOf f (famBase f c) i M).map
        (lamEta (famTv f) e))).getD 0 []))).eval₂ φ7 ξ =
      (Polynomial.derivative (nuK f c sH1)).eval ξ * (laK f c e sH2).eval ξ +
          (nuK f c sH1).eval ξ * (Polynomial.derivative (laK f c e sH2)).eval ξ -
        ((Polynomial.derivative (nuK f c sH2)).eval ξ * (laK f c e sH1).eval ξ +
          (nuK f c sH2).eval ξ * (Polynomial.derivative (laK f c e sH1)).eval ξ) := by
  obtain ⟨n1, n2, -⟩ := getD_nu f (famBase f c)
  obtain ⟨l1, l2, -⟩ := getD_la f (famBase f c) e
  rw [pairs01, n1, n2, l1, l2]
  exact ev_fder_pair _ _ _ _ ξ

theorem jac02 (f : ℕ) (c : ZMod 7) (e : List (ZMod 7)) (ξ : k7) :
    (toPoly (fder ((pairsP (litH.map (nuOf f (famBase f c)))
      ((litH.map fun M => (famTv f).map fun i => lamOf f (famBase f c) i M).map
        (lamEta (famTv f) e))).getD 1 []))).eval₂ φ7 ξ =
      (Polynomial.derivative (nuK f c sH1)).eval ξ * (laK f c e sH3).eval ξ +
          (nuK f c sH1).eval ξ * (Polynomial.derivative (laK f c e sH3)).eval ξ -
        ((Polynomial.derivative (nuK f c sH3)).eval ξ * (laK f c e sH1).eval ξ +
          (nuK f c sH3).eval ξ * (Polynomial.derivative (laK f c e sH1)).eval ξ) := by
  obtain ⟨n1, -, n3⟩ := getD_nu f (famBase f c)
  obtain ⟨l1, -, l3⟩ := getD_la f (famBase f c) e
  rw [pairs02, n1, n3, l1, l3]
  exact ev_fder_pair _ _ _ _ ξ

/-- **The Jacobian identity**: at a solution of both first-order systems,
`ē_h P′₁ₖ(h̄) = 0`. -/
theorem jac_alg {R : Type*} [CommRing R] {z eh ez n0 n1 l0 l1 dn0 dn1 dl0 dl1 : R}
    (a0 : z * n0 + l0 = 0) (a1 : z * n1 + l1 = 0)
    (b0 : ez * n0 + eh * (z * dn0 + dl0) = 0) (b1 : ez * n1 + eh * (z * dn1 + dl1) = 0) :
    eh * (dn0 * l1 + n0 * dl1 - (dn1 * l0 + n1 * dl0)) = 0 := by
  linear_combination eh * dn0 * a1 + n0 * b1 - eh * dn1 * a0 - n1 * b0

theorem jacE_root {Ps : List FP} (h : jacE Ps = true) (hz : fzero (mkCertL Ps).gp = false)
    {ξ : k7} (h0 : (toPoly (mkCertL Ps).gp).eval₂ φ7 ξ = 0) :
    (toPoly (fder (Ps.getD 0 []))).eval₂ φ7 ξ ≠ 0 ∨
      (toPoly (fder (Ps.getD 1 []))).eval₂ φ7 ξ ≠ 0 := by
  simp only [jacE, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h1 | h2) | h3
  · exact absurd h0 (const_ne hz h1 ξ)
  · exact Or.inl (bez_ne h2 h0)
  · exact Or.inr (bez_ne h3 h0)

theorem jacFib_ent {f : ℕ} {c : ZMod 7} (h : jacFib f c = true) {e : List (ZMod 7)}
    (hlen : e.length = (famTv f).length) (hne : ∃ x ∈ e, x ≠ 0) :
    jacE (pairsP (litH.map (nuOf f (famBase f c)))
      ((litH.map fun M => (famTv f).map fun i => lamOf f (famBase f c) i M).map
        (lamEta (famTv f) e))) = true := by
  simp only [jacFib] at h
  have hall := List.all_eq_true.mp h e (by rw [← hlen]; exact mem_allV e)
  simp only [Bool.or_eq_true] at hall
  rcases hall with h0 | hok
  · exfalso
    obtain ⟨x, hx, hx0⟩ := hne
    exact hx0 (of_decide_eq_true (List.all_eq_true.mp h0 x hx))
  · exact hok

/-- The Jacobian census for the four families. -/
theorem jacFib_of {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ} (hc : c < 7)
    (hc3 : (f = 2 ∨ f = 4) → c = 3) : jacFib f (c : ZMod 7) = true := by
  have h := jacOK_ok
  unfold jacOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h13, h2, h4⟩ := h
  rcases hf with rfl | rfl | rfl | rfl
  · exact (h13 c hc).1
  · rw [hc3 (Or.inl rfl), Nat.cast_ofNat]
    exact h2
  · exact (h13 c hc).2
  · rw [hc3 (Or.inr rfl), Nat.cast_ofNat]
    exact h4

/-! ## Uniqueness -/

set_option maxHeartbeats 4000000 in
/-- **Uniqueness over a residue** (Lemma 15.15): two conic places over one datum `p* + w η` of a
flat fibre (`η̄ ≠ 0`) with the same residue of `h` coincide. -/
theorem flat_unique {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ}
    (hfib : flatFib f (c : ZMod 7) = true) (hjac : jacFib f (c : ZMod 7) = true)
    (k1 : chk2With 1 (hP 1) sH1 = true) (k2 : chk2With 2 (hP 2) sH2 = true)
    (k3 : chk2With 3 (hP 3) sH3 = true) (k4 : chk2With 4 (hP 4) sH4 = true)
    (v1 : Norm22.varsOK vP (hP 1) = true) (v2 : Norm22.varsOK vP (hP 2) = true)
    (v3 : Norm22.varsOK vP (hP 3) = true) (v4 : Norm22.varsOK vP (hP 4) = true)
    {t C w η0 η1 η3 η4 η5 h δ h' δ' : C7} {e0 e1 e3 e4 e5 : ℕ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (iC : ‖C‖ ≤ 1) (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1) (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1)
    (he4 : (f = 1 ∨ f = 3) → (e4 : ZMod 7) = 0)
    (hne : (e0 : ZMod 7) ≠ 0 ∨ (e1 : ZMod 7) ≠ 0 ∨ (e3 : ZMod 7) ≠ 0 ∨ (e4 : ZMod 7) ≠ 0 ∨
      (e5 : ZMod 7) ≠ 0)
    (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1) (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0)
    (hδg : ‖δ - gOf f t h‖ < 1)
    (hh' : ‖h'‖ = 1) (hh1' : ‖h' + 1‖ = 1) (iδ' : ‖δ'‖ ≤ 1) (hδ0' : δ' ≠ 0)
    (hδg' : ‖δ' - gOf f t h'‖ < 1)
    (hF : ∀ j ∈ [1, 2, 3, 4], Fv j t h δ (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) = 0)
    (hF' : ∀ j ∈ [1, 2, 3, 4], Fv j t h' δ' (aS f + η0 * w) (bS f + η1 * w)
      (lBs f C + η3 * w) (lCs f t C + η4 * w) (lR f t C + η5 * w) = 0)
    (hres : resC h = resC h') : h = h' ∧ δ = δ' := by
  -- the first-order systems
  obtain ⟨hle, hsys⟩ := flat_sys hf hfib k1 k2 k3 k4 v1 v2 v3 v4 ht0 ht hh hh1 iδ hδ0 hδg iC cC
    hw0 hw1 c0 c1 c3 c4 c5 hF
  obtain ⟨hle', hsys'⟩ := flat_sys hf hfib k1 k2 k3 k4 v1 v2 v3 v4 ht0 ht hh' hh1' iδ' hδ0' hδg'
    iC cC hw0 hw1 c0 c1 c3 c4 c5 hF'
  have hξ : resC h ≠ 0 := resC_ne_zero hh
  have hξ1 : resC h + 1 ≠ 0 := by
    rw [← resC_one, ← resC_add hh.le (le_of_eq norm_one)]
    exact resC_ne_zero hh1
  obtain ⟨gA, gB⟩ := res_g hf ht hh hh1
  obtain ⟨gA', gB'⟩ := res_g hf ht hh' hh1'
  have hgg : resC (gOf f t h') = resC (gOf f t h) := by
    cases hA : famA f
    · have e1' := gB hA
      have e2' := gB' hA
      rw [← hres] at e2'
      exact mul_left_cancel₀ hξ (e2'.trans e1'.symm)
    · rw [gA hA, gA' hA, hres]
  rw [← hres, hgg] at hsys'
  -- the common solution `z̄`
  obtain ⟨M0, hM0, hne0⟩ := fib_nu hfib hξ hξ1 gA gB
  have hz12 : resC ((δ - gOf f t h) * w⁻¹) = resC ((δ' - gOf f t h') * w⁻¹) := by
    have a1 := hsys M0 hM0
    have a2 := hsys' M0 hM0
    have e : (resC ((δ - gOf f t h) * w⁻¹) - resC ((δ' - gOf f t h') * w⁻¹)) *
        (toD (litP2 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h)) M0)).2 = 0 := by
      linear_combination a1 - a2
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hne0)
  -- the normal coordinates `ζ`, `ζ′`
  have iη1 : ‖η1‖ ≤ 1 := int_of_cong c1
  have h00 := ne_zero_of_norm_one hh
  have h00' := ne_zero_of_norm_one hh'
  have q0 := ne_zero_of_norm_one (norm_q (f := f) ht hh)
  have q0' := ne_zero_of_norm_one (norm_q (f := f) ht hh')
  obtain ⟨Y, hY⟩ : ∃ Y : C7, Y = ((1 + t * (bS f + η1 * w)) ^ 2 + t * δ) * h⁻¹ - t := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y' : C7, Y' = ((1 + t * (bS f + η1 * w)) ^ 2 + t * δ') * h'⁻¹ - t :=
    ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : C7, ζ = (Y * (h - t * aS f) - 1) * (t * w)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : C7, ζ' = (Y' * (h' - t * aS f) - 1) * (t * w)⁻¹ := ⟨_, rfl⟩
  obtain ⟨fY, fδ⟩ := zeta_facts ht0 hw0 h00 q0 hY hζ
  obtain ⟨fY', fδ'⟩ := zeta_facts ht0 hw0 h00' q0' hY' hζ'
  have dg := del_g (η1 := η1) ht0 h00 q0 fY fδ
  have dg' := del_g (η1 := η1) ht0 h00' q0' fY' fδ'
  have hzw : ‖(δ - gOf f t h) * w⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr hw0), one_mul]
    exact hle
  have hzw' : ‖(δ' - gOf f t h') * w⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr hw0), one_mul]
    exact hle'
  have ezz : (δ - gOf f t h) * w⁻¹ = h * ζ * (h - t * aS f)⁻¹ -
      η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f)) := by
    rw [dg, mul_comm w, mul_inv_cancel_right₀ hw0]
  have ezz' : (δ' - gOf f t h') * w⁻¹ = h' * ζ' * (h' - t * aS f)⁻¹ -
      η1 * ((1 + t * (bS f + η1 * w)) + (1 + t * bS f)) := by
    rw [dg', mul_comm w, mul_inv_cancel_right₀ hw0]
  have iζ : ‖ζ‖ ≤ 1 := zeta_int (f := f) (ζ := ζ) ht hw1 hh iη1 (by rw [← ezz]; exact hzw)
  have iζ' : ‖ζ'‖ ≤ 1 :=
    zeta_int (f := f) (ζ := ζ') ht hw1 hh' iη1 (by rw [← ezz']; exact hzw')
  have rζ := (res_zz (f := f) (w := w) ht hw1 hh iζ c1).2
  have rζ' := (res_zz (f := f) (w := w) ht hw1 hh' iζ' c1).2
  rw [← ezz] at rζ
  rw [← ezz'] at rζ'
  have hζζ : resC ζ = resC ζ' := by
    have e := hz12
    rw [rζ, rζ'] at e
    linear_combination e
  -- two distinct places would give a direction `(e_h, e_ζ)`
  by_contra hcon
  have hdiff : ¬ (h = h' ∧ ζ = ζ') := by
    rintro ⟨e1', e2'⟩
    apply hcon
    refine ⟨e1', ?_⟩
    have eY : Y = Y' := by rw [fY, fY', e1', e2']
    rw [fδ, fδ', eY, e1']
  have nh : ‖h' - h‖ < 1 := sub_lt_of_resC hh'.le hh.le hres.symm
  have nz : ‖ζ' - ζ‖ < 1 := sub_lt_of_resC iζ' iζ hζζ.symm
  obtain ⟨lam, eh, ez, hl0, hl1, ieh, iez, he1, he2, hdir⟩ : ∃ lam eh ez : C7, lam ≠ 0 ∧
      ‖lam‖ < 1 ∧ ‖eh‖ ≤ 1 ∧ ‖ez‖ ≤ 1 ∧ h + eh * lam = h' ∧ ζ + ez * lam = ζ' ∧
      (eh = 1 ∨ ez = 1) := by
    by_cases hcmp : ‖ζ' - ζ‖ ≤ ‖h' - h‖
    · have hl0 : h' - h ≠ 0 := by
        intro e
        apply hdiff
        rw [e, norm_zero] at hcmp
        exact ⟨(sub_eq_zero.mp e).symm, (sub_eq_zero.mp (norm_le_zero_iff.mp hcmp)).symm⟩
      have hli : (h' - h)⁻¹ * (h' - h) = 1 := inv_mul_cancel₀ hl0
      refine ⟨h' - h, 1, (ζ' - ζ) * (h' - h)⁻¹, hl0, nh, le_of_eq norm_one, ?_, by ring, ?_,
        Or.inl rfl⟩
      · rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr hl0), one_mul]
        exact hcmp
      · linear_combination (ζ' - ζ) * hli
    · have hlt : ‖h' - h‖ < ‖ζ' - ζ‖ := not_le.mp hcmp
      have hl0 : ζ' - ζ ≠ 0 := by
        intro e
        rw [e, norm_zero] at hlt
        exact absurd hlt (not_lt.mpr (norm_nonneg _))
      have hli : (ζ' - ζ)⁻¹ * (ζ' - ζ) = 1 := inv_mul_cancel₀ hl0
      refine ⟨ζ' - ζ, (h' - h) * (ζ' - ζ)⁻¹, 1, hl0, nz, ?_, le_of_eq norm_one, ?_, by ring,
        Or.inr rfl⟩
      · rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr hl0), one_mul]
        exact hlt.le
      · linear_combination (h' - h) * hli
  -- the first-order system in census form, and the equations along the curve
  have Ak : ∀ {s : String}, parseN2 s ∈ litH →
      (resC ζ - 2 * φ7 (e1 : ZMod 7)) * (nuK f (c : ZMod 7) s).eval (resC h) +
        (laK f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7) (e3 : ZMod 7) (e4 : ZMod 7)
          (e5 : ZMod 7)) s).eval (resC h) = 0 := by
    intro s hs
    have hs1 := hsys (parseN2 s) hs
    rw [rζ] at hs1
    have eν := nu_line (famBase f (c : ZMod 7)) gA gB (parseN2 s)
    have eLa := lam_line hf (famBase f (c : ZMod 7)) gA gB (e0 := (e0 : ZMod 7))
      (e1 := (e1 : ZMod 7)) (e3 := (e3 : ZMod 7)) (e5 := (e5 : ZMod 7)) he4 (parseN2 s)
    unfold nuK laK
    rw [Polynomial.eval_map, Polynomial.eval_map, eν, eLa]
    linear_combination (if famA f then (1 : k7) else resC h ^ ((parseN2 s).length - 1)) * hs1
  have Bk : ∀ {j : ℕ}, j ∈ [1, 2, 3, 4] → ∀ {s : String}, chk2With j (hP j) s = true →
      Norm22.varsOK vP (hP j) = true → parseN2 s ∈ litH →
      resC ez * (nuK f (c : ZMod 7) s).eval (resC h) +
        resC eh * ((resC ζ - 2 * φ7 (e1 : ZMod 7)) *
            (Polynomial.derivative (nuK f (c : ZMod 7) s)).eval (resC h) +
          (Polynomial.derivative (laK f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7)
            (e3 : ZMod 7) (e4 : ZMod 7) (e5 : ZMod 7)) s)).eval (resC h)) = 0 := by
    intro j hj s hc hv hs
    exact curve_step hf hj hc hv ht0 ht iC cC hw0 hw1 c0 c1 c3 c4 c5 he4 hh hh1 iζ ieh iez hl0
      hl1 he1 he2 h00' q0' fY fδ hδ0 fY' fδ' hδ0' (hF j hj) (hF' j hj) (Ak hs)
  have m1 : parseN2 sH1 ∈ litH := by simp [litH_eq]
  have m2 : parseN2 sH2 ∈ litH := by simp [litH_eq]
  have m3 : parseN2 sH3 ∈ litH := by simp [litH_eq]
  have m4 : parseN2 sH4 ∈ litH := by simp [litH_eq]
  have A1 := Ak m1
  have A2 := Ak m2
  have A3 := Ak m3
  have B1 := Bk (by simp) k1 v1 m1
  have B2 := Bk (by simp) k2 v2 m2
  have B3 := Bk (by simp) k3 v3 m3
  have B4 := Bk (by simp) k4 v4 m4
  -- the Jacobian census: `ē_h = 0`
  have hroot := fib_root hf hfib hξ hξ1 gA gB he4 hne hsys
  have hlen := eOf_length hf (e0 : ZMod 7) (e1 : ZMod 7) (e3 : ZMod 7) (e4 : ZMod 7)
    (e5 : ZMod 7)
  have hne2 := eOf_ne hf he4 hne
  have hJ := jacFib_ent hjac hlen hne2
  have hz0 := (gpF_card hfib hlen hne2).2
  have heh : resC eh = 0 := by
    rcases jacE_root hJ hz0 hroot with hP1 | hP2
    · rw [jac01] at hP1
      exact (mul_eq_zero.mp (jac_alg A1 A2 B1 B2)).resolve_right hP1
    · rw [jac02] at hP2
      exact (mul_eq_zero.mp (jac_alg A1 A3 B1 B3)).resolve_right hP2
  -- then `ē_ζ = 0`
  have hez : resC ez = 0 := by
    obtain ⟨M, hM, hnz⟩ := flatFib_nu hfib hξ hξ1
    simp only [litH_eq, List.mem_cons, List.mem_nil_iff, or_false] at hM
    rcases hM with hM | hM | hM | hM
    · rw [hM] at hnz
      have b := B1
      rw [heh, zero_mul, add_zero] at b
      unfold nuK at b
      rw [Polynomial.eval_map] at b
      exact (mul_eq_zero.mp b).resolve_right hnz
    · rw [hM] at hnz
      have b := B2
      rw [heh, zero_mul, add_zero] at b
      unfold nuK at b
      rw [Polynomial.eval_map] at b
      exact (mul_eq_zero.mp b).resolve_right hnz
    · rw [hM] at hnz
      have b := B3
      rw [heh, zero_mul, add_zero] at b
      unfold nuK at b
      rw [Polynomial.eval_map] at b
      exact (mul_eq_zero.mp b).resolve_right hnz
    · rw [hM] at hnz
      have b := B4
      rw [heh, zero_mul, add_zero] at b
      unfold nuK at b
      rw [Polynomial.eval_map] at b
      exact (mul_eq_zero.mp b).resolve_right hnz
  rcases hdir with e | e
  · rw [e, resC_one] at heh
    exact one_ne_zero heh
  · rw [e, resC_one] at hez
    exact one_ne_zero hez

end Flat

end NahmDR.Con24
