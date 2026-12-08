import NahmDR.Con24CData
import NahmDR.Con24U

/-!
# The conic census: the general lemmas

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. Norms,
the evaluation of nested literals and their residues, the certificates of the census
(`Con24CDefs`) over the residue field, and the points `ptF` of the conic chart. The conic places
themselves are in `Con24C.lean`; the chart `R1` in `Con24R.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22

namespace NahmDR.Con24

/-! ## Norms -/

theorem nlt_sub {x y : C7} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact ultra_add_lt hx (by rwa [norm_neg])

theorem nlt_mul {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 :=
  BP.slt_mul_left one_pos hx hy

theorem nle_mul {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem nself (x : C7) : ‖x - x‖ < 1 := by
  rw [sub_self, norm_zero]
  exact one_pos

/-- Congruent products. -/
theorem nlt_mul_sub {x y x' y' : C7} (iy : ‖y‖ ≤ 1) (ix' : ‖x'‖ ≤ 1) (hx : ‖x - x'‖ < 1)
    (hy : ‖y - y'‖ < 1) : ‖x * y - x' * y'‖ < 1 := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  exact ultra_add_lt (by rw [mul_comm]; exact nlt_mul iy hx) (nlt_mul ix' hy)

/-! ## Values of nested polynomials -/

theorem map_evIn {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b g : R) :
    ∀ l : NIn, f (evIn a b g l) = evIn (f a) (f b) (f g) l
  | [] => by simp [evIn]
  | t :: l => by
    simp only [evIn, map_add, map_mul, map_pow, map_natCast, map_evIn f a b g l]

theorem map_evMid {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b g B C r : R) :
    ∀ l : NMid, f (evMid a b g B C r l) = evMid (f a) (f b) (f g) (f B) (f C) (f r) l
  | [] => by simp [evMid]
  | t :: l => by
    simp only [evMid, map_add, map_mul, map_pow, map_evIn f a b g, map_evMid f a b g B C r l]

theorem map_evN {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (h a b g B C r : R) :
    ∀ N : Nest, f (evN h a b g B C r N) = evN (f h) (f a) (f b) (f g) (f B) (f C) (f r) N
  | [] => by simp [evN]
  | row :: N => by
    simp only [evN, map_add, map_mul, map_evMid f a b g B C r, map_evN f h a b g B C r N]

theorem evC_dirRow (a b g B C r : ZMod 7) :
    ∀ row : NMid, evC B C r (dirRow a b g row) = evMid a b g B C r row
  | [] => rfl
  | t :: l => by
    have e : dirRow a b g (t :: l) = (t.1, t.2.1, t.2.2.1, evIn a b g t.2.2.2) :: dirRow a b g l :=
      rfl
    rw [e]
    simp only [evC, evMid]
    rw [evC_dirRow a b g B C r l]

/-- The census polynomial of a nested literal, evaluated at `ξ` over `k₇`. -/
theorem ev_fpC (ξ : k7) (a b g B C r : ZMod 7) :
    ∀ N : Nest, (toPoly (fpC B C r (dirC a b g N))).eval₂ φ7 ξ =
      evN ξ (φ7 a) (φ7 b) (φ7 g) (φ7 B) (φ7 C) (φ7 r) N
  | [] => by simp [fpC, dirC, evN]
  | row :: N => by
    have e : fpC B C r (dirC a b g (row :: N)) =
        evC B C r (dirRow a b g row) :: fpC B C r (dirC a b g N) := rfl
    rw [e, toPoly_cons, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, ev_fpC ξ a b g B C r N, evC_dirRow, map_evMid]
    simp only [evN]

theorem eval_inQ (v : ℕ → C7) : ∀ l : NIn, eval v (inQ l) = evIn (v 3) (v 4) (v 5) l
  | [] => by simp [inQ, evIn]
  | t :: l => by
    simp only [inQ, evIn, eval_add, eval_mul, eval_pow, eval_cC', eval_xC', za, zbe, zd,
      eval_inQ v l]

theorem eval_midQ (v : ℕ → C7) :
    ∀ l : NMid, eval v (midQ l) = evMid (v 3) (v 4) (v 5) (v 6) (v 7) (v 19) l
  | [] => by simp [midQ, evMid]
  | t :: l => by
    simp only [midQ, evMid, eval_add, eval_mul, eval_pow, eval_xC', zB, zC, eval_inQ,
      eval_midQ v l]

theorem eval_ofNest (v : ℕ → C7) :
    ∀ N : Nest, eval v (ofNest N) = evN (v 0) (v 3) (v 4) (v 5) (v 6) (v 7) (v 19) N
  | [] => by simp [ofNest, evN]
  | r :: N => by
    simp only [ofNest, evN, eval_add, eval_mul, eval_xC', zh, eval_midQ, eval_ofNest v N]

/-- **Residues of nested polynomials.** At a point congruent to the residue datum, the value of a
nested polynomial is integral and its residue is the value of the census polynomial at the residue
of `h`. -/
theorem res_nest {a b g B0 C0 r : ℕ} {h α β γ B C ρ : C7} (ih : ‖h‖ ≤ 1)
    (cα : ‖α - (a : C7)‖ < 1) (cβ : ‖β - (b : C7)‖ < 1) (cγ : ‖γ - (g : C7)‖ < 1)
    (cB : ‖B - (B0 : C7)‖ < 1) (cC : ‖C - (C0 : C7)‖ < 1) (cρ : ‖ρ - (r : C7)‖ < 1)
    (N : Nest) :
    ∃ z : O7, (z : C7) = evN h α β γ B C ρ N ∧
      res z = (toPoly (fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
        (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) N))).eval₂ φ7 (res (oc h ih)) := by
  refine ⟨evN (oc h ih) (oc α (int_of_cong cα)) (oc β (int_of_cong cβ)) (oc γ (int_of_cong cγ))
    (oc B (int_of_cong cB)) (oc C (int_of_cong cC)) (oc ρ (int_of_cong cρ)) N, ?_, ?_⟩
  · have e := map_evN O7.subtype (oc h ih) (oc α (int_of_cong cα)) (oc β (int_of_cong cβ))
      (oc γ (int_of_cong cγ)) (oc B (int_of_cong cB)) (oc C (int_of_cong cC))
      (oc ρ (int_of_cong cρ)) N
    simpa only [sub_apply, coe_oc] using e
  · rw [map_evN res, ev_fpC, res_of_cong (z := oc α (int_of_cong cα)) cα,
      res_of_cong (z := oc β (int_of_cong cβ)) cβ, res_of_cong (z := oc γ (int_of_cong cγ)) cγ,
      res_of_cong (z := oc B (int_of_cong cB)) cB, res_of_cong (z := oc C (int_of_cong cC)) cC,
      res_of_cong (z := oc ρ (int_of_cong cρ)) cρ]

/-! ## Certificates over `k₇` -/

theorem ev_fadd (ξ : k7) (p q : FP) :
    (toPoly (fadd p q)).eval₂ φ7 ξ = (toPoly p).eval₂ φ7 ξ + (toPoly q).eval₂ φ7 ξ := by
  rw [toPoly_fadd, Polynomial.eval₂_add]

theorem ev_fmul (ξ : k7) (p q : FP) :
    (toPoly (fmul p q)).eval₂ φ7 ξ = (toPoly p).eval₂ φ7 ξ * (toPoly q).eval₂ φ7 ξ := by
  rw [toPoly_fmul, Polynomial.eval₂_mul]

theorem ev_fsub (ξ : k7) (p q : FP) :
    (toPoly (fsub p q)).eval₂ φ7 ξ = (toPoly p).eval₂ φ7 ξ - (toPoly q).eval₂ φ7 ξ := by
  rw [toPoly_fsub, Polynomial.eval₂_sub]

theorem ev_fpow (ξ : k7) (p : FP) (k : ℕ) :
    (toPoly (fpow p k)).eval₂ φ7 ξ = (toPoly p).eval₂ φ7 ξ ^ k := by
  rw [toPoly_fpow, Polynomial.eval₂_pow]

theorem ev_feq (ξ : k7) {p q : FP} (h : feq p q = true) :
    (toPoly p).eval₂ φ7 ξ = (toPoly q).eval₂ φ7 ξ := by
  rw [toPoly_eq_of_feq h]

theorem ev_const (ξ : k7) (c : ZMod 7) : (toPoly [c]).eval₂ φ7 ξ = φ7 c := by
  simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.eval₂_C]

theorem ev_combo (ξ : k7) :
    ∀ (As Ps : List FP), (∀ P ∈ Ps, (toPoly P).eval₂ φ7 ξ = 0) →
      (toPoly (combo As Ps)).eval₂ φ7 ξ = 0
  | A :: As, P :: Ps, h => by
    show (toPoly (fadd (fmul A P) (combo As Ps))).eval₂ φ7 ξ = 0
    rw [ev_fadd, ev_fmul, h P (List.mem_cons.mpr (Or.inl rfl)), mul_zero, zero_add]
    exact ev_combo ξ As Ps fun Q hQ => h Q (List.mem_cons.mpr (Or.inr hQ))
  | [], _, _ => by
    show (toPoly []).eval₂ φ7 ξ = 0
    simp
  | _ :: _, [], _ => by
    show (toPoly []).eval₂ φ7 ξ = 0
    simp

/-- **The root of the certificate.** A common root of the `Pⱼ` with `ξ ≠ 0`, `ξ + 1 ≠ 0`,
`hL(ξ) ≠ 0` is a root of `gp`. -/
theorem cert_root {Ps : List FP} {hL : FP} {n : ℕ} {k : Cert} (hc : certChk Ps hL n k = true)
    {ξ : k7} (hP : ∀ P ∈ Ps, (toPoly P).eval₂ φ7 ξ = 0) (hξ : ξ ≠ 0) (hξ1 : ξ + 1 ≠ 0)
    (hL0 : (toPoly hL).eval₂ φ7 ξ ≠ 0) : (toPoly k.gp).eval₂ φ7 ξ = 0 := by
  unfold certChk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨h1, h2, h3, -⟩ := hc
  have eg : (toPoly k.g).eval₂ φ7 ξ = 0 := by
    rw [← ev_feq ξ h1]
    exact ev_combo ξ k.As Ps hP
  rw [← ev_feq ξ h2, ev_fmul, ev_fmul, ev_fmul, ev_fpow, ev_fpow, toPoly_X, toPoly_X_add_one,
    Polynomial.eval₂_X, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one] at eg
  have hw : (toPoly k.w).eval₂ φ7 ξ ≠ 0 := by
    have e3 := ev_feq ξ h3
    rw [ev_fmul, ev_fpow] at e3
    have hne : (toPoly k.w).eval₂ φ7 ξ * (toPoly k.v).eval₂ φ7 ξ ≠ 0 := by
      rw [e3]
      exact pow_ne_zero _ hL0
    exact left_ne_zero_of_mul hne
  have ha : ξ ^ k.a ≠ 0 := pow_ne_zero _ hξ
  have hb : (ξ + 1) ^ k.b ≠ 0 := pow_ne_zero _ hξ1
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eg).resolve_left ha)).resolve_left
    hb)).resolve_left hw

theorem cert_ne {Ps : List FP} {hL : FP} {n : ℕ} {k : Cert} (hc : certChk Ps hL n k = true) :
    fzero k.gp = false ∧ k.gp.length ≤ n + 1 := by
  unfold certChk at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  exact hc.2.2.2

/-- The Bezout identity: at a root of `gp`, `J` does not vanish. -/
theorem bez_ne {gp J : FP} (hb : bezChk gp J = true) {ξ : k7}
    (h0 : (toPoly gp).eval₂ φ7 ξ = 0) : (toPoly J).eval₂ φ7 ξ ≠ 0 := by
  unfold bezChk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hc, he⟩ := hb
  have e := ev_feq ξ he
  rw [ev_fadd, ev_fmul, ev_fmul, h0, mul_zero, zero_add, ev_const] at e
  intro hJ
  rw [hJ, mul_zero] at e
  exact hc (φ7_injective (e.symm.trans (map_zero φ7).symm))

/-- A nonzero constant has no root. -/
theorem const_ne {gp : FP} (h1 : fzero gp = false) (h2 : gp.length ≤ 1) (ξ : k7) :
    (toPoly gp).eval₂ φ7 ξ ≠ 0 := by
  match gp, h1, h2 with
  | [c], h1, _ =>
    have hc : c ≠ 0 := by
      intro e
      rw [e] at h1
      exact absurd h1 (by decide)
    rw [ev_const]
    intro e
    exact hc (φ7_injective (e.trans (map_zero φ7).symm))
  | [], h1, _ => exact absurd h1 (by decide)
  | _ :: _ :: _, _, h2 => simp at h2

/-! ## The census at one datum -/

theorem census_entry {a b g B0 C0 r : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB : B0 < 7)
    (hC : C0 < 7) (hr : r < 7) (hf : (a, b, g, B0, C0, r) ∉ flat24) :
    entryOK (litP.map (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7)))
      (litQ.map (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))) (hLF (a : ZMod 7) (b : ZMod 7)
        (g : ZMod 7)) (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7) = true := by
  have h1 := List.all_eq_true.mp censusOK_ok _ hd
  unfold censusDir at h1
  dsimp only at h1
  have h2 := List.all_eq_true.mp h1 B0 (List.mem_range.mpr hB)
  have h3 := List.all_eq_true.mp h2 C0 (List.mem_range.mpr hC)
  have h4 := List.all_eq_true.mp h3 r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true] at h4
  rcases h4 with h4 | h4
  · exact h4
  · exact absurd (of_decide_eq_true h4) hf

/-- The polynomial `gp` of a residue datum. -/
def gpOf (a b g B0 C0 r : ℕ) : FP :=
  (mkCertC (psOf (litP.map (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))) (B0 : ZMod 7)
    (C0 : ZMod 7) (r : ZMod 7)) (hLF (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))).gp

/-- `Ĵ` of a residue datum. -/
def jOf (a b g B0 C0 r : ℕ) : FP :=
  jmF (psOf (litQ.map (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))) (B0 : ZMod 7) (C0 : ZMod 7)
    (r : ZMod 7))

theorem entry_facts {a b g B0 C0 r : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB : B0 < 7)
    (hC : C0 < 7) (hr : r < 7) (hf : (a, b, g, B0, C0, r) ∉ flat24) :
    certChk (psOf (litP.map (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))) (B0 : ZMod 7)
        (C0 : ZMod 7) (r : ZMod 7)) (hLF (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))
        (bnd (r : ZMod 7))
        (mkCertC (psOf (litP.map (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))) (B0 : ZMod 7)
          (C0 : ZMod 7) (r : ZMod 7)) (hLF (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))) = true ∧
      ((gpOf a b g B0 C0 r).length ≤ 1 ∨
        bezChk (gpOf a b g B0 C0 r) (jOf a b g B0 C0 r) = true) := by
  have h := census_entry hd hB hC hr hf
  unfold entryOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

open Classical in
/-- **The degree bound** for the roots of `gp`. -/
theorem gp_card {a b g B0 C0 r : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB : B0 < 7)
    (hC : C0 < 7) (hr : r < 7) (hf : (a, b, g, B0, C0, r) ∉ flat24) :
    ((toPoly (gpOf a b g B0 C0 r)).map φ7).roots.toFinset.card ≤ bnd (r : ZMod 7) := by
  obtain ⟨h1, -⟩ := entry_facts hd hB hC hr hf
  obtain ⟨-, hl⟩ := cert_ne h1
  calc ((toPoly (gpOf a b g B0 C0 r)).map φ7).roots.toFinset.card
      ≤ ((toPoly (gpOf a b g B0 C0 r)).map φ7).roots.card := Multiset.toFinset_card_le _
    _ ≤ ((toPoly (gpOf a b g B0 C0 r)).map φ7).natDegree := Polynomial.card_roots' _
    _ ≤ (toPoly (gpOf a b g B0 C0 r)).natDegree := by apply Polynomial.natDegree_map_le
    _ ≤ (gpOf a b g B0 C0 r).length - 1 := natDegree_toPoly_le _
    _ ≤ bnd (r : ZMod 7) := by
      unfold gpOf
      omega

open Classical in
/-- A root of `gp` lies in the root set of its image over `k₇`. -/
theorem mem_roots_gp {a b g B0 C0 r : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB : B0 < 7)
    (hC : C0 < 7) (hr : r < 7) (hf : (a, b, g, B0, C0, r) ∉ flat24) {ξ : k7}
    (h0 : (toPoly (gpOf a b g B0 C0 r)).eval₂ φ7 ξ = 0) :
    ξ ∈ ((toPoly (gpOf a b g B0 C0 r)).map φ7).roots.toFinset := by
  obtain ⟨h1, -⟩ := entry_facts hd hB hC hr hf
  obtain ⟨hz, -⟩ := cert_ne h1
  have hne : (toPoly (gpOf a b g B0 C0 r)).map φ7 ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ7_injective).mpr (toPoly_ne_zero hz)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Polynomial.eval_map]
  exact h0

/-! ## Points -/

theorem ptF_le {h hi α β γ B C t δ ρ h' δ' : C7} (n0 : ‖h‖ ≤ 1) (n26 : ‖hi‖ ≤ 1)
    (n3 : ‖α‖ ≤ 1) (n4 : ‖β‖ ≤ 1) (n5 : ‖γ‖ ≤ 1) (n6 : ‖B‖ ≤ 1) (n7 : ‖C‖ ≤ 1) (n16 : ‖t‖ ≤ 1)
    (n18 : ‖δ‖ ≤ 1) (n19 : ‖ρ‖ ≤ 1) (n20 : ‖h'‖ ≤ 1) (n21 : ‖δ'‖ ≤ 1) (i : ℕ) :
    ‖ptF h hi α β γ B C t δ ρ h' δ' i‖ ≤ 1 := by
  unfold ptF
  exact ite_le n0 (ite_le n3 (ite_le n4 (ite_le n5 (ite_le n6 (ite_le n7 (ite_le n16
    (ite_le n18 (ite_le n19 (ite_le n20 (ite_le n21 (ite_le n26 n_zero)))))))))))

theorem ite_sub_lt {P : Prop} [Decidable P] {x y x' y' : C7} (h1 : ‖x - x'‖ < 1)
    (h2 : ‖y - y'‖ < 1) : ‖(if P then x else y) - (if P then x' else y')‖ < 1 := by
  split_ifs
  · exact h1
  · exact h2

theorem ptF_cong {h hi α β γ B C t δ ρ h' δ' h₂ hi₂ α₂ β₂ γ₂ B₂ C₂ t₂ δ₂ ρ₂ h'₂ δ'₂ : C7}
    (c0 : ‖h - h₂‖ < 1) (c26 : ‖hi - hi₂‖ < 1) (c3 : ‖α - α₂‖ < 1) (c4 : ‖β - β₂‖ < 1)
    (c5 : ‖γ - γ₂‖ < 1) (c6 : ‖B - B₂‖ < 1) (c7 : ‖C - C₂‖ < 1) (c16 : ‖t - t₂‖ < 1)
    (c18 : ‖δ - δ₂‖ < 1) (c19 : ‖ρ - ρ₂‖ < 1) (c20 : ‖h' - h'₂‖ < 1) (c21 : ‖δ' - δ'₂‖ < 1)
    (i : ℕ) :
    ‖ptF h hi α β γ B C t δ ρ h' δ' i - ptF h₂ hi₂ α₂ β₂ γ₂ B₂ C₂ t₂ δ₂ ρ₂ h'₂ δ'₂ i‖ < 1 := by
  have z : ‖(0 : C7) - 0‖ < 1 := by
    rw [sub_self, norm_zero]
    exact zero_lt_one
  unfold ptF
  exact ite_sub_lt c0 (ite_sub_lt c3 (ite_sub_lt c4 (ite_sub_lt c5 (ite_sub_lt c6 (ite_sub_lt c7
    (ite_sub_lt c16 (ite_sub_lt c18 (ite_sub_lt c19 (ite_sub_lt c20 (ite_sub_lt c21
      (ite_sub_lt c26 z)))))))))))

theorem upd16 (h hi α β γ B C t δ ρ h' δ' u : C7) :
    Function.update (ptF h hi α β γ B C t δ ρ h' δ') 16 u = ptF h hi α β γ B C u δ ρ h' δ' := by
  funext k
  by_cases hk : k = 16
  · subst hk
    simp [ptF]
  · rw [Function.update_of_ne hk]
    simp [ptF, hk]

theorem upd18 (h hi α β γ B C t δ ρ h' δ' u : C7) :
    Function.update (ptF h hi α β γ B C t δ ρ h' δ') 18 u = ptF h hi α β γ B C t u ρ h' δ' := by
  funext k
  by_cases hk : k = 18
  · subst hk
    simp [ptF]
  · rw [Function.update_of_ne hk]
    simp [ptF, hk]

theorem upd20 (h hi α β γ B C t δ ρ h' δ' u : C7) :
    Function.update (ptF h hi α β γ B C t δ ρ h' δ') 20 u = ptF h hi α β γ B C t δ ρ u δ' := by
  funext k
  by_cases hk : k = 20
  · subst hk
    simp [ptF]
  · rw [Function.update_of_ne hk]
    simp [ptF, hk]

theorem upd21 (h hi α β γ B C t δ ρ h' δ' u : C7) :
    Function.update (ptF h hi α β γ B C t δ ρ h' δ') 21 u = ptF h hi α β γ B C t δ ρ h' u := by
  funext k
  by_cases hk : k = 21
  · subst hk
    simp [ptF]
  · rw [Function.update_of_ne hk]
    simp [ptF, hk]

theorem eval_zLp (v : ℕ → C7) : eval v zLp = v 3 * v 26 - 2 * v 4 + v 5 * v 0 := by
  simp only [zLp, za, zhi, zbe, zd, zh, eval_add, eval_sub, eval_mul, eval_smul, eval_xC',
    algebraMap_F]
  push_cast
  ring

/-- The diagonal substitution. -/
theorem eval_subD (F : QPoly) (h hi α β γ B C t δ ρ h' δ' : C7) :
    eval (ptF h hi α β γ B C t δ ρ h' δ') (subD F) =
      eval (ptF h hi α β γ B C 0 (α * hi - 2 * β + γ * h) ρ h (α * hi - 2 * β + γ * h)) F := by
  unfold subD
  rw [Wt22.eval_substVarB, eval_zLp, pf3, pf26, pf4, pf5, pf0, upd18, Wt22.eval_substVarB,
    eval_zLp, pf3, pf26, pf4, pf5, pf0, upd21, Wt22.eval_substVarB, zh, eval_xC', pf0, upd20,
    Wt22.eval_substVarB, eval_cC', Nat.cast_zero, upd16]

theorem chkP_facts {j : ℕ} {s : String} (hc : chkP j s = true) :
    Norm22.varsOK vP (hP j) = true ∧ intOK (hQ j) = true ∧
      smallOK (normalize (sub (padC (mP j)) (padC (ofNest (parseN s))))) = true := by
  unfold chkP chkWith at hc
  simp only [Bool.and_eq_true] at hc
  exact hc

theorem div_pow_le {t x : C7} {k : ℕ} (ht0 : t ≠ 0) (h : ‖t ^ k * x‖ ≤ ‖t‖ ^ (k + 1)) :
    ‖x‖ ≤ ‖t‖ := by
  rw [norm_mul, norm_pow, pow_succ] at h
  exact le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr ht0) k)

theorem int_of_near {x : C7} {z : O7} (h : ‖x - (z : C7)‖ < 1) : ‖x‖ ≤ 1 := by
  have e : x = (x - (z : C7)) + (z : C7) := by ring
  rw [e]
  exact Excl7.ultra_add_le h.le z.2

end NahmDR.Con24
