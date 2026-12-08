import NahmDR.Elim14

/-!
# Five points and the norms of `X` and `1 + X` (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13
(the norm relation under four global units). In the 32 five-point fibres of the uncovered
simple stratum the leaves of `Elim14.solve` are linear or constant in `Y`, distinct linear
leaves have coprime `m`, and the product `P` of the `m` of the linear leaves has degree five
(`fiveOK`). A set `T` of at least five points on the leaves is then the set of the five roots
of `P`, each with its `Y` (the first coordinate determines the point), so the products of `X`
and of `1 + X` over `T` are `-P(0)/lc(P)` and `-P(-1)/lc(P)`. `fiveOK` also checks that one of
them is not `±1`: the five points cannot carry the norms `±1` of global units (`five_norm`).
-/

namespace NahmDR.U1S

open Polynomial FPoly BPoly Elim14

/-! ## The check -/

/-- A leaf linear in `Y`. -/
def linLeaf (p : FP × BP) : Bool := decide ((btr p.2).length = 2)

/-- A Bézout certificate: `u` and `v` have no common root. -/
def bezOK (u v : FP) : Bool :=
  decide ((ftr (fxgcd u v).1).length = 1) && decide ((ftr (fxgcd u v).1).getD 0 0 ≠ 0) &&
    feq (fadd (fmul (fxgcd u v).2.1 u) (fmul (fxgcd u v).2.2 v)) (ftr (fxgcd u v).1)

/-- The product of a list of polynomials. -/
def prodL : List FP → FP
  | [] => [1]
  | p :: l => fmul p (prodL l)

/-- The product `P` of the `m` of the leaves linear in `Y`. -/
def linP (L : List (FP × BP)) : FP := prodL ((L.filter linLeaf).map fun p => ftr p.1)

/-- Good leaves, linear or constant in `Y`. -/
def fiveShape (L : List (FP × BP)) : Bool :=
  L.all fun p => leafOK p && decide ((btr p.2).length ≤ 2)

/-- Distinct linear leaves have coprime `m`. -/
def fiveCop (L : List (FP × BP)) : Bool :=
  (L.filter linLeaf).all fun p => (L.filter linLeaf).all fun q => decide (p = q) || bezOK p.1 q.1

/-- `P` has degree five. -/
def fiveDeg (L : List (FP × BP)) : Bool :=
  decide ((linP L).length = 6) && decide ((linP L).getD 5 0 ≠ 0)

/-- The product of `X` or of `1 + X` over the five roots of `P` is not `±1`. -/
def fiveNorm (L : List (FP × BP)) : Bool :=
  (decide ((linP L).getD 0 0 ≠ (linP L).getD 5 0) &&
      decide ((linP L).getD 0 0 ≠ -(linP L).getD 5 0)) ||
    (decide (fevalm1 (linP L) ≠ (linP L).getD 5 0) &&
      decide (fevalm1 (linP L) ≠ -(linP L).getD 5 0))

/-- **The five-point check.** -/
def fiveOK (L : List (FP × BP)) : Bool := fiveShape L && fiveCop L && fiveDeg L && fiveNorm L

/-! ## The argument -/

noncomputable section

section Sem

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K)

/-- At a root of `m`, the leading coefficient of a good leaf does not vanish. -/
theorem lead_ne_zero {p : FP × BP} (hp : leafOK p = true) {x : K} (hx : ev1 φ x p.1 = 0) :
    ev1 φ x ((btr p.2).getD ((btr p.2).length - 1) []) ≠ 0 := by
  intro h0
  simp only [leafOK, Bool.and_eq_true, Bool.not_eq_true'] at hp
  have e := ev1_zero_of_fmd φ x hp.2 hx
  rw [ev1_fsub, ev1_fmul, h0, zero_mul, ev1_cons, ev1_nil, map_one] at e
  norm_num at e

/-- A good leaf constant in `Y` carries no point. -/
theorem not_onLeaf_const {p : FP × BP} (hp : leafOK p = true) (hc : (btr p.2).length ≤ 1)
    {x y : K} (h : OnLeaf φ x y p) : False := by
  have hl := lead_ne_zero φ hp h.1
  have h2 : ev2 φ x y (btr p.2) = 0 := by
    rw [ev2_btr]
    exact h.2
  revert hc hl h2
  generalize btr p.2 = G
  intro hc hl h2
  rcases G with _ | ⟨c, _ | ⟨c', l⟩⟩
  · exact hl (by simp)
  · apply hl
    simpa [ev2_cons] using h2
  · simp only [List.length_cons] at hc
    omega

/-- On a good leaf linear in `Y`, the point is determined by its `X`. -/
theorem onLeaf_lin {p : FP × BP} (hp : leafOK p = true) (hlin : (btr p.2).length = 2)
    {x y y' : K} (h : OnLeaf φ x y p) (h' : OnLeaf φ x y' p) : y = y' := by
  have hl := lead_ne_zero φ hp h.1
  have h2 : ev2 φ x y (btr p.2) = 0 := by
    rw [ev2_btr]
    exact h.2
  have h2' : ev2 φ x y' (btr p.2) = 0 := by
    rw [ev2_btr]
    exact h'.2
  revert hlin hl h2 h2'
  generalize btr p.2 = G
  intro hlin hl h2 h2'
  rcases G with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, l⟩⟩⟩
  · simp at hlin
  · simp at hlin
  · simp only [ev2_cons, ev2_nil, mul_zero, add_zero] at h2 h2'
    have hl' : ev1 φ x g1 ≠ 0 := by simpa using hl
    have e : (y - y') * ev1 φ x g1 = 0 := by linear_combination h2 - h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hl')
  · simp only [List.length_cons] at hlin
    omega

/-- **Bézout.** Polynomials with a certificate have no common root. -/
theorem bez_false (hφ : Function.Injective φ) {u v : FP} (h : bezOK u v = true) {x : K}
    (hu : ev1 φ x u = 0) (hv : ev1 φ x v = 0) : False := by
  simp only [bezOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hne⟩, heq⟩ := h
  have e := ev1_of_feq φ x heq
  rw [ev1_fadd, ev1_fmul, ev1_fmul, hu, hv, mul_zero, mul_zero, add_zero] at e
  revert hl hne e
  generalize ftr (fxgcd u v).1 = g
  intro hl hne e
  rcases g with _ | ⟨c, _ | ⟨c', l⟩⟩
  · simp at hl
  · rw [ev1_cons, ev1_nil, mul_zero, add_zero] at e
    have hc : c ≠ 0 := by simpa using hne
    exact hc (hφ (by rw [map_zero]; exact e.symm))
  · simp only [List.length_cons] at hl
    omega

/-- A root of one factor is a root of the product. -/
theorem ev1_prodL_zero {x : K} : ∀ (l : List FP) (q : FP), q ∈ l → ev1 φ x q = 0 →
    ev1 φ x (prodL l) = 0
  | [], _, hq, _ => by simp at hq
  | p :: l, q, hq, h0 => by
    rw [prodL, ev1_fmul]
    rcases List.mem_cons.mp hq with e | hq'
    · rw [← e, h0, zero_mul]
    · rw [ev1_prodL_zero l q hq' h0, mul_zero]

/-- The value at `0`. -/
theorem ev1_at_zero (l : FP) : ev1 φ 0 l = φ (l.getD 0 0) := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [ev1_cons, zero_mul, add_zero]
    rfl

/-- The value at `-1`. -/
theorem ev1_at_m1 : ∀ l : FP, ev1 φ (-1) l = φ (fevalm1 l)
  | [] => by simp [fevalm1]
  | a :: l => by
    rw [ev1_cons, ev1_at_m1 l, fevalm1, map_sub]
    ring

/-- **Five points on the leaves.** If at least five points lie on the leaves of `L` and
`fiveOK L` holds, the products of `X` and of `1 + X` over them are not both `±1`. -/
theorem five_norm (hφ : Function.Injective φ) {L : List (FP × BP)} (hL : fiveOK L = true)
    (T : Finset (K × K)) (hT : ∀ z ∈ T, ∃ p ∈ L, OnLeaf φ z.1 z.2 p) (h5 : 5 ≤ T.card)
    (nX : ∏ z ∈ T, z.1 = 1 ∨ ∏ z ∈ T, z.1 = -1)
    (nX1 : ∏ z ∈ T, (1 + z.1) = 1 ∨ ∏ z ∈ T, (1 + z.1) = -1) : False := by
  classical
  simp only [fiveOK, Bool.and_eq_true] at hL
  obtain ⟨⟨⟨hsh, hcop⟩, hdeg⟩, hnorm⟩ := hL
  have hsh' : L.all (fun p => leafOK p && decide ((btr p.2).length ≤ 2)) = true := hsh
  have hcop' : (L.filter linLeaf).all
      (fun p => (L.filter linLeaf).all fun q => decide (p = q) || bezOK p.1 q.1) = true := hcop
  -- every point lies on a linear leaf
  have hlin : ∀ z ∈ T, ∃ p ∈ L.filter linLeaf, OnLeaf φ z.1 z.2 p := by
    intro z hz
    obtain ⟨p, hp, hon⟩ := hT z hz
    have hs := List.all_eq_true.mp hsh' p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    by_cases h2 : (btr p.2).length = 2
    · exact ⟨p, List.mem_filter.mpr ⟨hp, by simp [linLeaf, h2]⟩, hon⟩
    · exact (not_onLeaf_const φ hs1 (by omega) hon).elim
  -- the first coordinate determines the point
  have hinj : Set.InjOn Prod.fst (T : Set (K × K)) := by
    intro z hz z' hz' e
    obtain ⟨p, hp, hon⟩ := hlin z (Finset.mem_coe.mp hz)
    obtain ⟨q, hq, hon'⟩ := hlin z' (Finset.mem_coe.mp hz')
    have hpL := List.mem_filter.mp hp
    have hpok := List.all_eq_true.mp hsh' p hpL.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpok
    have hplin : (btr p.2).length = 2 := by simpa [linLeaf] using hpL.2
    by_cases hpq : p = q
    · rw [← hpq] at hon'
      have hon'' : OnLeaf φ z.1 z'.2 p := by
        rw [e]
        exact hon'
      exact Prod.ext e (onLeaf_lin φ hpok.1 hplin hon hon'')
    · have hc := List.all_eq_true.mp (List.all_eq_true.mp hcop' p hp) q hq
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rcases hc with hc | hc
      · exact absurd hc hpq
      · refine (bez_false φ hφ hc hon.1 ?_).elim
        rw [e]
        exact hon'.1
  -- the roots of `P`
  have hroot : ∀ z ∈ T, ev1 φ z.1 (linP L) = 0 := by
    intro z hz
    obtain ⟨p, hp, hon⟩ := hlin z hz
    refine ev1_prodL_zero φ _ (ftr p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩) ?_
    rw [ev1_ftr]
    exact hon.1
  simp only [fiveDeg, Bool.and_eq_true, decide_eq_true_eq] at hdeg
  obtain ⟨hlen, hlc⟩ := hdeg
  have hP0 : toPoly (linP L) ≠ 0 := by
    intro h0
    have h1 := coeff_toPoly (linP L) 5
    rw [h0, Polynomial.coeff_zero] at h1
    exact hlc h1.symm
  have hdegP : (toPoly (linP L)).natDegree = 5 := by
    apply le_antisymm
    · have h1 := natDegree_toPoly_le (linP L)
      rw [hlen] at h1
      omega
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_toPoly]
      exact hlc
  obtain ⟨PK, hPK⟩ : ∃ PK : K[X], PK = (toPoly (linP L)).map φ := ⟨_, rfl⟩
  have hPK0 : PK ≠ 0 := by
    rw [hPK]
    exact (Polynomial.map_ne_zero_iff hφ).mpr hP0
  have hdegK : PK.natDegree = 5 := by
    rw [hPK, Polynomial.natDegree_map_eq_of_injective hφ, hdegP]
  have hevK : ∀ u : K, PK.eval u = ev1 φ u (linP L) := fun u => by
    rw [hPK]
    exact Polynomial.eval_map φ u
  -- the first coordinates are the roots
  obtain ⟨S1, hS1⟩ : ∃ S1 : Finset K, S1 = T.image Prod.fst := ⟨_, rfl⟩
  have hS1card : S1.card = T.card := by
    rw [hS1]
    exact Finset.card_image_of_injOn hinj
  have hsub : S1.val ≤ PK.roots := by
    rw [Multiset.le_iff_subset S1.nodup]
    intro s hs
    have hs' : s ∈ S1 := hs
    rw [hS1] at hs'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs'
    rw [Polynomial.mem_roots hPK0, Polynomial.IsRoot.def, hevK]
    exact hroot z hz
  have hle5 : Multiset.card PK.roots ≤ 5 := by
    have h2 := Polynomial.card_roots' PK
    rw [hdegK] at h2
    exact h2
  have hcS : Multiset.card S1.val = S1.card := rfl
  have hcard5 : S1.card = 5 := by
    have h1 : Multiset.card S1.val ≤ Multiset.card PK.roots := Multiset.card_le_card hsub
    omega
  have hroots : S1.val = PK.roots := Multiset.eq_of_le_of_card_le hsub (by omega)
  have hrc : Multiset.card PK.roots = PK.natDegree := by
    rw [← hroots, hdegK, hcS, hcard5]
  -- Vieta
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hrc
  have hlcK : PK.leadingCoeff = φ ((linP L).getD 5 0) := by
    rw [Polynomial.leadingCoeff, hdegK, hPK, Polynomial.coeff_map, coeff_toPoly]
  have hev : ∀ u : K, PK.eval u = φ ((linP L).getD 5 0) * ∏ s ∈ S1, (u - s) := by
    intro u
    have e := congrArg (Polynomial.eval u) hfac
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      hlcK] at e
    rw [← e, Finset.prod_eq_multiset_prod, hroots]
    congr 2
    apply Multiset.map_congr rfl
    intro s _
    simp
  have hX0 : ∏ s ∈ S1, (0 - s) = -∏ s ∈ S1, s := by
    rw [Finset.prod_congr rfl (fun s _ => show (0 : K) - s = -1 * s by ring),
      Finset.prod_mul_distrib, Finset.prod_const, hcard5]
    ring
  have hX1 : ∏ s ∈ S1, (-1 - s) = -∏ s ∈ S1, (1 + s) := by
    rw [Finset.prod_congr rfl (fun s _ => show (-1 : K) - s = -1 * (1 + s) by ring),
      Finset.prod_mul_distrib, Finset.prod_const, hcard5]
    ring
  have eX : φ ((linP L).getD 0 0) = -(φ ((linP L).getD 5 0) * ∏ s ∈ S1, s) := by
    rw [← ev1_at_zero φ, ← hevK, hev 0, hX0, mul_neg]
  have eX1 : φ (fevalm1 (linP L)) = -(φ ((linP L).getD 5 0) * ∏ s ∈ S1, (1 + s)) := by
    rw [← ev1_at_m1 φ, ← hevK, hev (-1), hX1, mul_neg]
  -- the products over `T`
  have hprodX : ∏ z ∈ T, z.1 = ∏ s ∈ S1, s := by
    rw [hS1]
    exact (Finset.prod_image (f := fun s : K => s) hinj).symm
  have hprodX1 : ∏ z ∈ T, (1 + z.1) = ∏ s ∈ S1, (1 + s) := by
    rw [hS1]
    exact (Finset.prod_image (f := fun s : K => 1 + s) hinj).symm
  rw [hprodX] at nX
  rw [hprodX1] at nX1
  simp only [fiveNorm, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnorm
  rcases hnorm with ⟨n1, n2⟩ | ⟨n1, n2⟩
  · rcases nX with h | h
    · rw [h, mul_one] at eX
      exact n2 (hφ (by rw [eX, map_neg]))
    · rw [h, mul_neg_one, neg_neg] at eX
      exact n1 (hφ eX)
  · rcases nX1 with h | h
    · rw [h, mul_one] at eX1
      exact n2 (hφ (by rw [eX1, map_neg]))
    · rw [h, mul_neg_one, neg_neg] at eX1
      exact n1 (hφ eX1)

end Sem

end

end NahmDR.U1S
