import NahmDR.Con24CBase
import NahmDR.Con24RData
import NahmDR.Ent24Deep

/-!
# The chart `R1` is empty

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.6(iii)
("the chart R1 is empty for every r") and Section 17. An `R1` place (`PlR`) is a conic place
(`D = tδ`, `δ` a unit) with `‖XY − 1‖ = ‖t‖` (`v(σ) = k`), whose data are congruent modulo `7`
to the residue datum (`‖α − a‖ ≤ 1/7`, ...; rational data have this property).

* By Lemma 15.3 (`Ent24.deep_frob`, the Frobenius restriction) `N(h̄) = 0`; by the leading forms
  (`conic_lead`) and the two-variable literals `H̄₂ = H̄₃ = H̄₄ = 0` at `(h̄, δ̄)`; the census of
  `Con24RDefs.lean` (`census_r1`) gives a unit minor of `(H₂, H₄)` and `h̄⁴⁹ = h̄`, `δ̄⁴⁹ = δ̄`.
* The seventh power map is a ring endomorphism of `R₇ = O₇/(‖·‖ ≤ 1/7)` (`frob7`), so
  `(h⁴⁹, δ⁴⁹)` is again a solution modulo `7`, and the divided differences of `(H₂, H₄)` give
  `‖h − h⁴⁹‖ ≤ 1/7` (`PlR.chord`: the unit lifting Jacobian). Then `x`, `y` and `W = x^A y^B` are
  fixed modulo `7` by the `49`-th power map, so `‖W − 1‖ ≤ 1/7`.
* But `v(W − 1) = 1/7` for suitable `A, B` (Lemma 24.2): a contradiction ("the latter would give
  `e = 1`, whereas the Frobenius step gives `7 | e`").

The checks of the literals of `H₂, H₃, H₄` are hypotheses of `PlR.excluded`; they are proved in
`Con24L2D12.lean`, `Con24LD3.lean` and `Con24LD4.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22

namespace NahmDR.Con24

namespace R1

/-! ## `𝔽₄₉` in the residue field -/

variable {I : k7}

/-- `x₁ + x₂ i ↦ φ₇ x₁ + φ₇ x₂ I`. -/
def ι (I : k7) (x : F49) : k7 := φ7 x.1 + φ7 x.2 * I

theorem ι_gadd (I : k7) (x y : F49) : ι I (gadd x y) = ι I x + ι I y := by
  simp only [ι, gadd, map_add]
  ring

theorem ι_gsub (I : k7) (x y : F49) : ι I (gsub x y) = ι I x - ι I y := by
  simp only [ι, gsub, map_sub]
  ring

theorem ι_gmul (hI : I * I = -1) (x y : F49) : ι I (gmul x y) = ι I x * ι I y := by
  simp only [ι, gmul, map_add, map_sub, map_mul]
  linear_combination (-(φ7 x.2 * φ7 y.2)) * hI

theorem ι_gof (I : k7) (c : ZMod 7) : ι I (gof c) = φ7 c := by
  simp only [ι, gof, map_zero, zero_mul, add_zero]

theorem ι_zero (I : k7) : ι I (0, 0) = 0 := by
  simp only [ι, map_zero, zero_mul, add_zero]

theorem ι_one (I : k7) : ι I (1, 0) = 1 := by
  simp only [ι, map_one, map_zero, zero_mul, add_zero]

theorem ι_negone (I : k7) : ι I (-1, 0) = -1 := by
  simp only [ι, map_neg, map_one, map_zero, zero_mul, add_zero]

theorem sq_add_sq_zmod7 : ∀ u v : ZMod 7, u * u + v * v = 0 → u = 0 ∧ v = 0 := by decide

/-- `ι` is injective (`−1` is not a square modulo `7`). -/
theorem ι_eq_zero (hI : I * I = -1) {x : F49} (h : ι I x = 0) : x = (0, 0) := by
  have h1 : φ7 x.1 = -(φ7 x.2 * I) := by
    unfold ι at h
    linear_combination h
  have e : φ7 (x.1 * x.1 + x.2 * x.2) = 0 := by
    rw [map_add, map_mul, map_mul, h1]
    linear_combination (φ7 x.2 * φ7 x.2) * hI
  have e' : x.1 * x.1 + x.2 * x.2 = 0 := φ7_injective (e.trans (map_zero φ7).symm)
  obtain ⟨u1, u2⟩ := sq_add_sq_zmod7 x.1 x.2 e'
  exact Prod.ext u1 u2

theorem φ7_pow7 (c : ZMod 7) : φ7 c ^ 7 = φ7 c := by
  rw [← map_pow, ZMod.pow_card]

theorem ι_pow7 (hI : I * I = -1) (x : F49) : ι I x ^ 7 = ι I (x.1, -x.2) := by
  have hI7 : I ^ 7 = -I := by
    have e : I ^ 7 = (I * I) ^ 3 * I := by ring
    rw [e, hI]
    ring
  simp only [ι]
  rw [Per24.add_pow7, mul_pow, φ7_pow7, φ7_pow7, hI7, map_neg]
  ring

/-- Every element of `ι(𝔽₄₉)` is fixed by the `49`-th power map. -/
theorem ι_pow49 (hI : I * I = -1) (x : F49) : ι I x ^ 49 = ι I x := by
  have h1 := ι_pow7 hI x
  have h2 := ι_pow7 hI (x.1, -x.2)
  simp only [neg_neg, Prod.mk.eta] at h2
  calc ι I x ^ 49 = (ι I x ^ 7) ^ 7 := by ring
    _ = ι I x := by rw [h1, h2]

/-! ## Polynomials over `𝔽₄₉`, evaluated in the residue field -/

/-- The value at `ξ ∈ k₇`, the coefficients mapped by `ι`. -/
def gev (I ξ : k7) : GP → k7
  | [] => 0
  | a :: l => ι I a + ξ * gev I ξ l

theorem gev_gpadd (I ξ : k7) : ∀ p q : GP, gev I ξ (gpadd p q) = gev I ξ p + gev I ξ q
  | [], q => by simp only [gpadd, gev, zero_add]
  | a :: p, [] => by simp only [gpadd, gev, add_zero]
  | a :: p, b :: q => by
    simp only [gpadd, gev, ι_gadd, gev_gpadd I ξ p q]
    ring

theorem gev_gpsmul (hI : I * I = -1) (ξ : k7) (c : F49) :
    ∀ p : GP, gev I ξ (gpsmul c p) = ι I c * gev I ξ p
  | [] => by simp only [gpsmul, gev, mul_zero]
  | a :: p => by
    simp only [gpsmul, gev, ι_gmul hI, gev_gpsmul hI ξ c p]
    ring

theorem gev_gpsub (hI : I * I = -1) (ξ : k7) (p q : GP) :
    gev I ξ (gpsub p q) = gev I ξ p - gev I ξ q := by
  rw [gpsub, gev_gpadd, gev_gpsmul hI, ι_negone]
  ring

theorem gev_gpmul (hI : I * I = -1) (ξ : k7) :
    ∀ p q : GP, gev I ξ (gpmul p q) = gev I ξ p * gev I ξ q
  | [], q => by simp only [gpmul, gev, zero_mul]
  | a :: p, q => by
    simp only [gpmul, gev_gpadd, gev_gpsmul hI, gev, ι_zero, gev_gpmul hI ξ p q]
    ring

theorem gev_gpzero (I ξ : k7) : ∀ p : GP, gpzero p = true → gev I ξ p = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [gpzero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [gev, h.1, ι_zero, gev_gpzero I ξ l h.2, mul_zero, add_zero]

theorem gev_gpeq (hI : I * I = -1) (ξ : k7) {p q : GP} (h : gpeq p q = true) :
    gev I ξ p = gev I ξ q := by
  have h0 := gev_gpzero I ξ (gpsub p q) h
  rw [gev_gpsub hI] at h0
  exact sub_eq_zero.mp h0

theorem ι_gpev (hI : I * I = -1) : ∀ (p : GP) (x : F49), ι I (gpev p x) = gev I (ι I x) p
  | [], x => by simp only [gpev, gev, ι_zero]
  | a :: l, x => by simp only [gpev, gev, ι_gadd, ι_gmul hI, ι_gpev hI l x]

theorem gev_gprod (hI : I * I = -1) (ξ : k7) :
    ∀ ds : List F49, gev I ξ (gprod ds) = (ds.map fun d => ξ - ι I d).prod
  | [] => by simp only [gprod, gev, ι_one, List.map_nil, List.prod_nil, mul_zero, add_zero]
  | d :: ds => by
    simp only [gprod]
    rw [gev_gpmul hI, gev_gprod hI ξ ds]
    simp only [List.map_cons, List.prod_cons, gev, ι_gsub, ι_zero, ι_one]
    ring

/-- A root of a split polynomial is one of its roots. -/
theorem root_of_split (hI : I * I = -1) {p : GP} {c : F49} {ds : List F49}
    (hs : gpeq p (gpsmul c (gprod ds)) = true) (hc : c ≠ (0, 0)) {ξ : k7}
    (h0 : gev I ξ p = 0) : ∃ d ∈ ds, ξ = ι I d := by
  rw [gev_gpeq hI ξ hs, gev_gpsmul hI, gev_gprod hI] at h0
  have hc' : ι I c ≠ 0 := fun h => hc (ι_eq_zero hI h)
  have hp : (ds.map fun d => ξ - ι I d).prod = 0 := (mul_eq_zero.mp h0).resolve_left hc'
  obtain ⟨d, hd, e⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hp)
  exact ⟨d, hd, sub_eq_zero.mp e⟩

/-- The value of the derivative (Horner form). -/
def gevD (I ξ : k7) : GP → k7
  | [] => 0
  | _ :: l => gev I ξ l + ξ * gevD I ξ l

theorem gev_gpder (I ξ : k7) : ∀ p : GP, gev I ξ (gpder p) = gevD I ξ p
  | [] => rfl
  | a :: l => by
    simp only [gpder, gev_gpadd, gev, ι_zero, gev_gpder I ξ l, gevD]
    ring

theorem gev_x (hI : I * I = -1) (η : k7) (u v : F49) :
    gev I η (gpmul [(0, 0), (1, 0)] [gsub (0, 0) u, v]) = η * (ι I v * η - ι I u) := by
  simp only [gev_gpmul hI, gev, ι_zero, ι_one, ι_gsub]
  ring

/-! ## Derivatives and divided differences of nested polynomials -/

section Gen

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `h`-derivative of `evN` (Horner form). -/
def evNd (h a b g B C r : R) : Nest → R
  | [] => 0
  | _ :: N => evN h a b g B C r N + h * evNd h a b g B C r N

/-- The `h`-derivative of `evN2`. -/
def evN2h (h d a b g B C r : R) : Nest2 → R
  | [] => 0
  | N :: M => evNd h a b g B C r N + d * evN2h h d a b g B C r M

/-- The `δ`-derivative of `evN2` (Horner form). -/
def evN2d (h d a b g B C r : R) : Nest2 → R
  | [] => 0
  | _ :: M => evN2 h d a b g B C r M + d * evN2d h d a b g B C r M

/-- The minor `∂ₕH₂ ∂_δH₄ − ∂ₕH₄ ∂_δH₂`. -/
def minorR (h d a b g B C r : R) (N2 N4 : Nest2) : R :=
  evN2h h d a b g B C r N2 * evN2d h d a b g B C r N4 -
    evN2h h d a b g B C r N4 * evN2d h d a b g B C r N2

theorem map_evN2 (f : R →+* S) (h d a b g B C r : R) : ∀ M : Nest2,
    f (evN2 h d a b g B C r M) = evN2 (f h) (f d) (f a) (f b) (f g) (f B) (f C) (f r) M
  | [] => by simp [evN2]
  | N :: M => by
    simp only [evN2, map_add, map_mul, map_evN f h a b g B C r, map_evN2 f h d a b g B C r M]

/-- `h ↦ ξ`: divided differences in `h`. -/
def ddN (h h' a b g B C r : R) : Nest → R
  | [] => 0
  | _ :: N => evN h a b g B C r N + h' * ddN h h' a b g B C r N

theorem ddN_eq (h h' a b g B C r : R) : ∀ N : Nest,
    evN h a b g B C r N - evN h' a b g B C r N = (h - h') * ddN h h' a b g B C r N
  | [] => by simp [evN, ddN]
  | row :: N => by
    have ih := ddN_eq h h' a b g B C r N
    simp only [evN, ddN]
    linear_combination h' * ih

def ddN2h (h h' d a b g B C r : R) : Nest2 → R
  | [] => 0
  | N :: M => ddN h h' a b g B C r N + d * ddN2h h h' d a b g B C r M

theorem ddN2h_eq (h h' d a b g B C r : R) : ∀ M : Nest2,
    evN2 h d a b g B C r M - evN2 h' d a b g B C r M = (h - h') * ddN2h h h' d a b g B C r M
  | [] => by simp [evN2, ddN2h]
  | N :: M => by
    have e1 := ddN_eq h h' a b g B C r N
    have ih := ddN2h_eq h h' d a b g B C r M
    simp only [evN2, ddN2h]
    linear_combination e1 + d * ih

def ddN2d (h d d' a b g B C r : R) : Nest2 → R
  | [] => 0
  | _ :: M => evN2 h d a b g B C r M + d' * ddN2d h d d' a b g B C r M

theorem ddN2d_eq (h d d' a b g B C r : R) : ∀ M : Nest2,
    evN2 h d a b g B C r M - evN2 h d' a b g B C r M = (d - d') * ddN2d h d d' a b g B C r M
  | [] => by simp [evN2, ddN2d]
  | N :: M => by
    have ih := ddN2d_eq h d d' a b g B C r M
    simp only [evN2, ddN2d]
    linear_combination d' * ih

theorem map_ddN (f : R →+* S) {h h' : R} {ξ : S} (e1 : f h = ξ) (e2 : f h' = ξ)
    (a b g B C r : R) : ∀ N : Nest,
    f (ddN h h' a b g B C r N) = evNd ξ (f a) (f b) (f g) (f B) (f C) (f r) N
  | [] => by simp [ddN, evNd]
  | _ :: N => by
    simp only [ddN, evNd, map_add, map_mul, map_evN f h a b g B C r, e1, e2,
      map_ddN f e1 e2 a b g B C r N]

theorem map_ddN2h (f : R →+* S) {h h' d : R} {ξ η : S} (e1 : f h = ξ) (e2 : f h' = ξ)
    (e3 : f d = η) (a b g B C r : R) : ∀ M : Nest2,
    f (ddN2h h h' d a b g B C r M) = evN2h ξ η (f a) (f b) (f g) (f B) (f C) (f r) M
  | [] => by simp [ddN2h, evN2h]
  | N :: M => by
    simp only [ddN2h, evN2h, map_add, map_mul, map_ddN f e1 e2 a b g B C r, e3,
      map_ddN2h f e1 e2 e3 a b g B C r M]

theorem map_ddN2d (f : R →+* S) {h d d' : R} {ξ η : S} (e1 : f h = ξ) (e2 : f d = η)
    (e3 : f d' = η) (a b g B C r : R) : ∀ M : Nest2,
    f (ddN2d h d d' a b g B C r M) = evN2d ξ η (f a) (f b) (f g) (f B) (f C) (f r) M
  | [] => by simp [ddN2d, evN2d]
  | _ :: M => by
    simp only [ddN2d, evN2d, map_add, map_mul, map_evN2 f h d a b g B C r, e1, e2, e3,
      map_ddN2d f e1 e2 e3 a b g B C r M]

end Gen

/-! ## The census in the residue field -/

theorem ι_fev49 (hI : I * I = -1) :
    ∀ (p : FP) (e : F49), ι I (fev49 p e) = (toPoly p).eval₂ φ7 (ι I e)
  | [], e => by simp [fev49, ι_zero]
  | a :: l, e => by
    simp only [fev49]
    rw [ι_gadd, ι_gmul hI, ι_gof, ι_fev49 hI l e, toPoly_cons, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]

theorem ι_fev49_nest (hI : I * I = -1) (e : F49) (a b g B C r : ZMod 7) (N : Nest) :
    ι I (fev49 (fpC B C r (dirC a b g N)) e) =
      evN (ι I e) (φ7 a) (φ7 b) (φ7 g) (φ7 B) (φ7 C) (φ7 r) N := by
  rw [ι_fev49 hI, ev_fpC]

theorem ι_fdv49_nest (hI : I * I = -1) (e : F49) (a b g B C r : ZMod 7) : ∀ N : Nest,
    ι I (fdv49 (fpC B C r (dirC a b g N)) e) =
      evNd (ι I e) (φ7 a) (φ7 b) (φ7 g) (φ7 B) (φ7 C) (φ7 r) N
  | [] => by simp [fpC, dirC, fdv49, evNd, ι_zero]
  | row :: N => by
    have hfp : fpC B C r (dirC a b g (row :: N)) =
        evC B C r (dirRow a b g row) :: fpC B C r (dirC a b g N) := rfl
    rw [hfp]
    simp only [fdv49, evNd]
    rw [ι_gadd, ι_gmul hI, ι_fev49_nest hI e a b g B C r N, ι_fdv49_nest hI e a b g B C r N]

theorem gev_lev (hI : I * I = -1) (e : F49) (a b g B C r : ZMod 7) (η : k7) : ∀ M : Nest2,
    gev I η (((M.map (dirC a b g)).map (fpC B C r)).map fun p => fev49 p e) =
      evN2 (ι I e) η (φ7 a) (φ7 b) (φ7 g) (φ7 B) (φ7 C) (φ7 r) M
  | [] => by simp [gev, evN2]
  | N :: M => by
    simp only [List.map_cons, gev, evN2]
    rw [ι_fev49_nest hI, gev_lev hI e a b g B C r η M]

theorem gev_levd (hI : I * I = -1) (e : F49) (a b g B C r : ZMod 7) (η : k7) : ∀ M : Nest2,
    gev I η (((M.map (dirC a b g)).map (fpC B C r)).map fun p => fdv49 p e) =
      evN2h (ι I e) η (φ7 a) (φ7 b) (φ7 g) (φ7 B) (φ7 C) (φ7 r) M
  | [] => by simp [gev, evN2h]
  | N :: M => by
    simp only [List.map_cons, gev, evN2h]
    rw [ι_fdv49_nest hI, gev_levd hI e a b g B C r η M]

theorem gevD_lev (hI : I * I = -1) (e : F49) (a b g B C r : ZMod 7) (η : k7) : ∀ M : Nest2,
    gevD I η (((M.map (dirC a b g)).map (fpC B C r)).map fun p => fev49 p e) =
      evN2d (ι I e) η (φ7 a) (φ7 b) (φ7 g) (φ7 B) (φ7 C) (φ7 r) M
  | [] => by simp [gevD, evN2d]
  | N :: M => by
    simp only [List.map_cons, gevD, evN2d]
    rw [gev_lev hI, gevD_lev hI e a b g B C r η M]

/-! ### The parts of the check at a root -/

/-- The values at `e` of the level lists. -/
def eQ (L : List FP) (e : F49) : GP := L.map fun p => fev49 p e

/-- The values at `e` of the derivatives of the level lists. -/
def eD (L : List FP) (e : F49) : GP := L.map fun p => fdv49 p e

/-- The minor. -/
def eMn (L2 L4 : List FP) (e : F49) : GP :=
  gpsub (gpmul (eD L2 e) (gpder (eQ L4 e))) (gpmul (eD L4 e) (gpder (eQ L2 e)))

/-- `hL(e)`. -/
def eHL (a b g : ZMod 7) (e : F49) : F49 :=
  gadd (gsub (gof a) (gmul (gof (b + b)) e)) (gmul (gof g) (gmul e e))

/-- `δ (e δ − hL(e))`. -/
def eX (a b g : ZMod 7) (e : F49) : GP := gpmul [(0, 0), (1, 0)] [gsub (0, 0) (eHL a b g e), e]

/-- The first gcd. -/
def eC1 (L2 L3 : List FP) (e : F49) : GP × GP × GP := gpxgcd (eQ L2 e) (eQ L3 e)

/-- The second gcd. -/
def eC2 (L2 L3 L4 : List FP) (e : F49) : GP × GP × GP := gpxgcd (eC1 L2 L3 e).1 (eQ L4 e)

/-- The splitting of the gcd. -/
def eSp (L2 L3 L4 : List FP) (e : F49) : GP × List F49 := splitR (eC2 L2 L3 L4 e).1

/-- Its leading coefficient. -/
def eC0 (L2 L3 L4 : List FP) (e : F49) : F49 := (gptrim (eSp L2 L3 L4 e).1).headD (0, 0)

theorem entR_eq (a b g : ZMod 7) (L2 L3 L4 : List FP) (e : F49) :
    entR a b g L2 L3 L4 e =
      (gpeq (gpadd (gpadd (gpmul (gpmul (eC2 L2 L3 L4 e).2.1 (eC1 L2 L3 e).2.1) (eQ L2 e))
          (gpmul (gpmul (eC2 L2 L3 L4 e).2.1 (eC1 L2 L3 e).2.2) (eQ L3 e)))
          (gpmul (eC2 L2 L3 L4 e).2.2 (eQ L4 e))) (eC2 L2 L3 L4 e).1 &&
        (gpeq (eC2 L2 L3 L4 e).1 (gpsmul (eC0 L2 L3 L4 e) (gprod (eSp L2 L3 L4 e).2)) &&
          (decide (eC0 L2 L3 L4 e ≠ (0, 0)) &&
            (eSp L2 L3 L4 e).2.all fun d => decide (gpev (eX a b g e) d = (0, 0)) ||
              decide (gpev (eMn L2 L4 e) d ≠ (0, 0))))) := rfl

theorem ι_eHL (hI : I * I = -1) (a b g : ZMod 7) (e : F49) :
    ι I (eHL a b g e) = φ7 a - (φ7 b + φ7 b) * ι I e + φ7 g * (ι I e * ι I e) := by
  unfold eHL
  rw [ι_gadd, ι_gsub, ι_gmul hI, ι_gmul hI, ι_gmul hI, ι_gof, ι_gof, ι_gof, map_add]

set_option maxHeartbeats 1000000 in
/-- The certificate at a root `e` of `N` and a shift. -/
theorem entR_sound (hI : I * I = -1) {a b g : ZMod 7} {L2 L3 L4 : List FP} {e : F49}
    (hE : entR a b g L2 L3 L4 e = true) {η : k7}
    (h2 : gev I η (L2.map fun p => fev49 p e) = 0) (h3 : gev I η (L3.map fun p => fev49 p e) = 0)
    (h4 : gev I η (L4.map fun p => fev49 p e) = 0)
    (hx : η * (ι I e * η - (φ7 a - (φ7 b + φ7 b) * ι I e + φ7 g * (ι I e * ι I e))) ≠ 0) :
    (∃ d : F49, η = ι I d) ∧
      gev I η (L2.map fun p => fdv49 p e) * gevD I η (L4.map fun p => fev49 p e) -
        gev I η (L4.map fun p => fdv49 p e) * gevD I η (L2.map fun p => fev49 p e) ≠ 0 := by
  rw [entR_eq] at hE
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
  obtain ⟨hcomb, hsp, hc0, hds⟩ := hE
  have h2' : gev I η (eQ L2 e) = 0 := h2
  have h3' : gev I η (eQ L3 e) = 0 := h3
  have h4' : gev I η (eQ L4 e) = 0 := h4
  have hg0 := gev_gpeq hI η hcomb
  simp only [gev_gpadd, gev_gpmul hI, h2', h3', h4', mul_zero, add_zero] at hg0
  obtain ⟨d, hd, hηd⟩ := root_of_split hI hsp hc0 hg0.symm
  refine ⟨⟨d, hηd⟩, ?_⟩
  rcases hds d hd with hxd | hmd
  · exfalso
    have hz := congrArg (ι I) hxd
    rw [ι_gpev hI, ι_zero, ← hηd, eX, gev_x hI, ι_eHL hI] at hz
    exact hx hz
  · intro h0
    refine hmd (ι_eq_zero hI ?_)
    rw [ι_gpev hI, ← hηd, eMn, gev_gpsub hI, gev_gpmul hI, gev_gpmul hI, gev_gpder, gev_gpder]
    exact h0

set_option maxHeartbeats 1000000 in
/-- **The census of the chart `R1` over the residue field.** At residues `(ξ, η)` with
`N(ξ) = 0`, `ξ ≠ 0, −1`, `η ≠ 0`, `ξη ≠ hL(ξ)` and `H̄₂ = H̄₃ = H̄₄ = 0`, the minor of
`(H₂, H₄)` does not vanish, and `ξ, η` are fixed by the `49`-th power map. -/
theorem census_r1 (hI : I * I = -1) {a b g B0 C0 : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57)
    (hB : B0 < 7) (hC : C0 < 7) {ξ η : k7}
    (hN : φ7 (g : ZMod 7) * ξ ^ 8 - φ7 (b : ZMod 7) * (ξ ^ 7 + ξ) + φ7 (a : ZMod 7) = 0)
    (h0 : ξ ≠ 0) (h1 : ξ + 1 ≠ 0) (hη : η ≠ 0)
    (hx : ξ * η - (φ7 (a : ZMod 7) - (φ7 (b : ZMod 7) + φ7 (b : ZMod 7)) * ξ +
      φ7 (g : ZMod 7) * (ξ * ξ)) ≠ 0)
    (e2 : evN2 ξ η (φ7 (a : ZMod 7)) (φ7 (b : ZMod 7)) (φ7 (g : ZMod 7)) (φ7 (B0 : ZMod 7))
      (φ7 (C0 : ZMod 7)) 0 (parseN2 sH2) = 0)
    (e3 : evN2 ξ η (φ7 (a : ZMod 7)) (φ7 (b : ZMod 7)) (φ7 (g : ZMod 7)) (φ7 (B0 : ZMod 7))
      (φ7 (C0 : ZMod 7)) 0 (parseN2 sH3) = 0)
    (e4 : evN2 ξ η (φ7 (a : ZMod 7)) (φ7 (b : ZMod 7)) (φ7 (g : ZMod 7)) (φ7 (B0 : ZMod 7))
      (φ7 (C0 : ZMod 7)) 0 (parseN2 sH4) = 0) :
    minorR ξ η (φ7 (a : ZMod 7)) (φ7 (b : ZMod 7)) (φ7 (g : ZMod 7)) (φ7 (B0 : ZMod 7))
      (φ7 (C0 : ZMod 7)) 0 (parseN2 sH2) (parseN2 sH4) ≠ 0 ∧ ξ ^ 49 = ξ ∧ η ^ 49 = η := by
  have hok := r1OK_ok
  unfold r1OK at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have hdir := hok.2.2.2 _ hd
  unfold r1Dir at hdir
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hdir
  obtain ⟨hsplit, hc, hroots⟩ := hdir
  have hev : gev I ξ (nbarG (a : ZMod 7) (b : ZMod 7) (g : ZMod 7)) = 0 := by
    rw [← hN]
    simp only [nbarG, gev, ι_gof, ι_zero, map_neg]
    ring
  obtain ⟨e, he, hξe⟩ := root_of_split hI hsplit hc hev
  rcases hroots e he with he0 | he1 | hent
  · exact absurd (by rw [hξe, he0, ι_zero]) h0
  · exfalso
    apply h1
    have eg : gadd (-1, 0) (1, 0) = ((0 : ZMod 7), (0 : ZMod 7)) := by decide
    rw [hξe, he1, ← ι_one I, ← ι_gadd, eg, ι_zero]
  · have hE := hent B0 hB C0 hC
    have g2 := gev_lev (I := I) hI e (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (B0 : ZMod 7)
      (C0 : ZMod 7) 0 η (parseN2 sH2)
    have g3 := gev_lev (I := I) hI e (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (B0 : ZMod 7)
      (C0 : ZMod 7) 0 η (parseN2 sH3)
    have g4 := gev_lev (I := I) hI e (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (B0 : ZMod 7)
      (C0 : ZMod 7) 0 η (parseN2 sH4)
    rw [← hξe, map_zero, e2] at g2
    rw [← hξe, map_zero, e3] at g3
    rw [← hξe, map_zero, e4] at g4
    have hx' : η * (ι I e * η - (φ7 (a : ZMod 7) - (φ7 (b : ZMod 7) + φ7 (b : ZMod 7)) * ι I e +
        φ7 (g : ZMod 7) * (ι I e * ι I e))) ≠ 0 := by
      rw [← hξe]
      exact mul_ne_zero hη hx
    obtain ⟨⟨d, hηd⟩, hmin⟩ := entR_sound hI hE g2 g3 g4 hx'
    refine ⟨?_, ?_, ?_⟩
    · rw [gev_levd hI, gev_levd hI, gevD_lev hI, gevD_lev hI, ← hξe, map_zero] at hmin
      exact hmin
    · rw [hξe]
      exact ι_pow49 hI e
    · rw [hηd]
      exact ι_pow49 hI d

/-! ## The ring `R₇ = O₇/(‖·‖ ≤ 1/7)` and its Frobenius -/

/-- `{‖x‖ ≤ 1/7}`, an ideal of the unit disc. -/
def m7 : Ideal O7 where
  carrier := {x | ‖(x : C7)‖ ≤ 7⁻¹}
  add_mem' {a b} ha hb := (C7.isNonarchimedean a b).trans (max_le ha hb)
  zero_mem' := by
    show ‖((0 : O7) : C7)‖ ≤ 7⁻¹
    rw [ZeroMemClass.coe_zero, norm_zero]
    norm_num
  smul_mem' c {x} hx := by
    show ‖((c * x : O7) : C7)‖ ≤ 7⁻¹
    have hx' : ‖(x : C7)‖ ≤ 7⁻¹ := hx
    rw [MulMemClass.coe_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans hx'

/-- `O₇/(‖·‖ ≤ 1/7)`. -/
abbrev R7 : Type := O7 ⧸ m7

/-- The reduction modulo `7`. -/
def π7 : O7 →+* R7 := Ideal.Quotient.mk m7

theorem π7_eq_zero {x : O7} : π7 x = 0 ↔ ‖(x : C7)‖ ≤ 7⁻¹ := by
  unfold π7
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

theorem π7_eq {x y : O7} : π7 x = π7 y ↔ ‖(x : C7) - (y : C7)‖ ≤ 7⁻¹ := by
  rw [← sub_eq_zero, ← map_sub, π7_eq_zero]
  exact Iff.rfl

theorem seven_R7 : (7 : R7) = 0 := by
  have h : π7 ((7 : ℕ) : O7) = 0 := by
    rw [π7_eq_zero, coe_natCast]
    have e : ‖((7 : ℕ) : C7)‖ = 7⁻¹ := by rw [Nat.cast_ofNat, C7.norm_seven]
    exact e.le
  rw [map_natCast, Nat.cast_ofNat] at h
  exact h

theorem add_pow7_R7 (x y : R7) : (x + y) ^ 7 = x ^ 7 + y ^ 7 := by
  have e : (x + y) ^ 7 =
      x ^ 7 + y ^ 7 + 7 * (x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) ^ 2) := by ring
  rw [e, seven_R7, zero_mul, add_zero]

/-- The seventh power map of `R₇`. -/
def frob7 : R7 →+* R7 where
  toFun u := u ^ 7
  map_one' := one_pow 7
  map_mul' u v := mul_pow u v 7
  map_zero' := zero_pow (by norm_num)
  map_add' := add_pow7_R7

theorem frob7_apply (u : R7) : frob7 u = u ^ 7 := rfl

theorem frob49_apply (u : R7) : frob7 (frob7 u) = u ^ 49 := by
  rw [frob7_apply, frob7_apply]
  ring

/-- A unit of the disc is a unit modulo `7`. -/
theorem isUnit_π7 {u : O7} (hu : ‖(u : C7)‖ = 1) : IsUnit (π7 u) := by
  have hu0 : (u : C7) ≠ 0 := Val7.ne_zero_of_unit hu
  have hv : ‖(u : C7)⁻¹‖ ≤ 1 := by rw [norm_inv, hu, inv_one]
  have e : u * oc ((u : C7)⁻¹) hv = 1 := oc_ext (by
    rw [MulMemClass.coe_mul, coe_oc, OneMemClass.coe_one]
    exact mul_inv_cancel₀ hu0)
  exact (isUnit_of_mul_eq_one u _ e).map π7

theorem add_pow49_R7 (x y : R7) : (x + y) ^ 49 = x ^ 49 + y ^ 49 := by
  have e : ∀ z : R7, z ^ 49 = (z ^ 7) ^ 7 := fun z => by ring
  rw [e, e x, e y, add_pow7_R7, add_pow7_R7]

/-- `u (1 + v) = v` with `v` and `1 + v` fixed by the `49`-th power map: so is `u`. -/
theorem fix49 {u v : R7} (h : u * (1 + v) = v) (hv : v ^ 49 = v) (hu1 : IsUnit (1 + v)) :
    u ^ 49 = u := by
  have e : u ^ 49 * (1 + v) = v := by
    have h' := congrArg (fun z => z ^ 49) h
    simp only [mul_pow, add_pow49_R7, one_pow, hv] at h'
    exact h'
  have e2 : (u ^ 49 - u) * (1 + v) = 0 := by rw [sub_mul, e, h, sub_self]
  exact sub_eq_zero.mp (hu1.mul_left_eq_zero.mp e2)

/-- `u v = 1` with `u` fixed by the `49`-th power map: so is `v`. -/
theorem fix49_inv {u v : R7} (h : u * v = 1) (hu : u ^ 49 = u) : v ^ 49 = v := by
  have e : u * v ^ 49 = 1 := by
    have h' := congrArg (fun z => z ^ 49) h
    simp only [mul_pow, one_pow, hu] at h'
    exact h'
  have e2 : u * (v ^ 49 - v) = 0 := by rw [mul_sub, e, h, sub_self]
  exact sub_eq_zero.mp ((isUnit_of_mul_eq_one u v h).mul_right_eq_zero.mp e2)

/-! ## Places of the chart `R1` -/

theorem norm_eval_small7 {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (p : QPoly)
    (hp : smallOK p = true) : ‖eval w p‖ ≤ 7⁻¹ := by
  have h70 : (0 : ℝ) ≤ 7⁻¹ := by norm_num
  refine Top5.norm_eval_le_of_terms (M := 7⁻¹) h70 p fun t ht => ?_
  have h1 : (decide (¬ 7 ∣ t.2.den) && decide ((7 : ℤ) ∣ t.2.num)) = true :=
    List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true] at h1
  have hc := norm_coeff_le_seventh (of_decide_eq_true h1.1) (of_decide_eq_true h1.2)
  have hm : ‖evalMon w t.1‖ ≤ 1 := norm_evalMonAux_le_one hw t.1 0
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 7⁻¹ * 1 :=
        mul_le_mul hc hm (norm_nonneg _) h70
    _ = 7⁻¹ := mul_one _

theorem eval_ofNest2 (v : ℕ → C7) : ∀ M : Nest2,
    eval v (ofNest2 M) = evN2 (v 0) (v 18) (v 3) (v 4) (v 5) (v 6) (v 7) (v 19) M
  | [] => by simp [ofNest2, evN2]
  | N :: M => by
    simp only [ofNest2, evN2, eval_add, eval_mul, eval_ofNest, zdel, eval_xC', eval_ofNest2 v M]

theorem ptH6 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 6 = B := by simp [ptH]

theorem ptH7 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 7 = C := by simp [ptH]

theorem ptH19 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 19 = 0 := by simp [ptH]

theorem ptH26 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 26 = hi := by simp [ptH]

theorem near_nat {x : C7} {n : ℕ} (h : ‖x - (n : C7)‖ ≤ 7⁻¹) : ‖x‖ ≤ 1 :=
  int_of_cong (lt_of_le_of_lt h (by norm_num))

/-- **Lemma 24.2 at a place with `v(σ) = k`**: some `W = x^A y^B` has `v(W − 1) = 1/7`. -/
theorem w_seventh {t α β : C7} {k : ℕ} (ht : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1)) (iα : ‖α‖ ≤ 1)
    (iβ : ‖β‖ ≤ 1) {x y : C7} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (hs : ‖x + y - 1‖ = ‖t‖)
    {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb : ℤ} (hea : t * α * (m : C7) = (ea : C7))
    (heb : (1 + t * β) * (m : C7) = (eb : C7)) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ)) :
    ∃ A B : ℤ, x ^ A * y ^ B - 1 ≠ 0 ∧ Val7.val (x ^ A * y ^ B - 1) = 1 / 7 := by
  have hy0 : y ≠ 0 := Val7.ne_zero_of_unit uy
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hs1 : ‖x + y - 1‖ < 1 := by
    rw [hs, ht]
    exact hlt1
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have nα : ‖(ea : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [← hea, ← ht, norm_mul, um, mul_one]
    exact Frob24.mul_small le_rfl iα
  obtain ⟨A, hA⟩ := BPDeep.int_div nα
  have hβC : ((eb - (m : ℤ) : ℤ) : C7) = t * β * (m : C7) := by
    rw [Int.cast_sub, Int.cast_natCast, ← heb]
    ring
  have nβ : ‖((eb - (m : ℤ) : ℤ) : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [hβC, ← ht, norm_mul, um, mul_one]
    exact Frob24.mul_small le_rfl iβ
  obtain ⟨B, hB⟩ := BPDeep.int_div nβ
  have e1 := BPDeep.W1_pow hy0 E1 hA hB
  have hU1 : ‖(1 - (x + y - 1) / y) ^ m - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) :=
    (BPDeep.norm_U hm hs1 uy).trans (hs.trans ht)
  have uW1 : ‖x ^ A * y ^ B‖ = 1 := by
    rw [norm_mul, Frob24.unit_zpow ux A, Frob24.unit_zpow uy B, one_mul]
  exact ⟨A, B, BPDeep.val_seventh uW1 e1 hU1 (hden A B)⟩

/-- An **`R1` place** over the residue datum `(a, b, g; B₀, C₀)`: in the chart `a = tα`,
`b = 1 + tβ`, `d = tγ`, with `‖t‖ ≤ 1/7`, data congruent to `(a, b, g; B₀, C₀)` modulo `7`,
`X, 1 + X` units, `D = tδ` with `‖δ‖ = 1`, `‖XY − 1‖ = ‖t‖` and `Ψ₂ = Ψ₃ = Ψ₄ = 0`. -/
structure PlR (a b g B0 C0 : ℕ) (t α β γ B C X Y δ : C7) : Prop where
  ht0 : t ≠ 0
  ht : ‖t‖ ≤ 7⁻¹
  cα : ‖α - (a : C7)‖ ≤ 7⁻¹
  cβ : ‖β - (b : C7)‖ ≤ 7⁻¹
  cγ : ‖γ - (g : C7)‖ ≤ 7⁻¹
  cB : ‖B - (B0 : C7)‖ ≤ 7⁻¹
  cC : ‖C - (C0 : C7)‖ ≤ 7⁻¹
  hX : ‖X‖ = 1
  hX1 : ‖1 + X‖ = 1
  hD : hessDet (t * α) (1 + t * β) (t * γ) X Y = t * δ
  hδ : ‖δ‖ = 1
  hσ : ‖X * Y - 1‖ = ‖t‖
  e2 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 2 = 0
  e3 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 3 = 0
  e4 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 4 = 0

namespace PlR

variable {a b g B0 C0 : ℕ} {t α β γ B C X Y δ : C7}

theorem iα (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖α‖ ≤ 1 := near_nat P.cα

theorem iβ (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖β‖ ≤ 1 := near_nat P.cβ

theorem iγ (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖γ‖ ≤ 1 := near_nat P.cγ

theorem iB (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖B‖ ≤ 1 := near_nat P.cB

theorem iC (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖C‖ ≤ 1 := near_nat P.cC

theorem ht1 (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖t‖ < 1 :=
  lt_of_le_of_lt P.ht (by norm_num)

theorem tα (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖t * α‖ ≤ 7⁻¹ :=
  Frob24.mul_small P.ht P.iα

/-- `h = tα + X` is a unit. -/
theorem hh (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖t * α + X‖ = 1 := by
  have e : t * α + X - X = t * α := by ring
  rw [← P.hX]
  exact UCensus.norm_eq_of_sub_lt (by rw [e, P.hX]; exact lt_of_le_of_lt P.tα (by norm_num))

/-- `h + 1` is a unit. -/
theorem hh1 (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖t * α + X + 1‖ = 1 := by
  have e : t * α + X + 1 - (1 + X) = t * α := by ring
  rw [← P.hX1]
  exact UCensus.norm_eq_of_sub_lt (by rw [e, P.hX1]; exact lt_of_le_of_lt P.tα (by norm_num))

theorem h0 (P : PlR a b g B0 C0 t α β γ B C X Y δ) : t * α + X ≠ 0 := by
  intro e
  have h := P.hh
  rw [e, norm_zero] at h
  exact zero_ne_one h

theorem δ0 (P : PlR a b g B0 C0 t α β γ B C X Y δ) : t * δ ≠ 0 := by
  refine mul_ne_zero P.ht0 fun e => ?_
  have h := P.hδ
  rw [e, norm_zero] at h
  exact zero_ne_one h

/-- `h Y ≡ 1`. -/
theorem hYh (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖(t * α + X) * Y - 1‖ ≤ 7⁻¹ := by
  have hD := P.hD
  unfold hessDet at hD
  have e : (t * α + X) * Y - 1 = t * (β + β + t * β ^ 2 + δ - γ * (t * α + X)) := by
    linear_combination hD
  rw [e]
  refine Frob24.mul_small P.ht ?_
  exact Cubic22.i_sub (Cubic22.i_add (Cubic22.i_add (Cubic22.i_add P.iβ P.iβ)
    (Cubic22.i_mul P.ht1.le (Cubic22.i_pow P.iβ 2))) P.hδ.le) (Cubic22.i_mul P.iγ P.hh.le)

theorem hY (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖Y‖ = 1 := by
  have h1 : ‖(t * α + X) * Y - 1‖ < ‖(1 : C7)‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt P.hYh (by norm_num)
  have h2 := UCensus.norm_eq_of_sub_lt h1
  rw [norm_one, norm_mul, P.hh, one_mul] at h2
  exact h2

theorem hY1 (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖1 + Y‖ = 1 := by
  have e : (t * α + X) * (1 + Y) - (t * α + X + 1) = (t * α + X) * Y - 1 := by ring
  have h1 : ‖(t * α + X) * (1 + Y) - (t * α + X + 1)‖ < ‖t * α + X + 1‖ := by
    rw [e, P.hh1]
    exact lt_of_le_of_lt P.hYh (by norm_num)
  have h2 := UCensus.norm_eq_of_sub_lt h1
  rw [P.hh1, norm_mul, P.hh, one_mul] at h2
  exact h2

/-- **`δ ≢ L(h)`**: `‖hδ − hL(h)‖ = 1` (since `v(σ) = k`). -/
theorem cLR (P : PlR a b g B0 C0 t α β γ B C X Y δ) :
    ‖(t * α + X) * δ - (α - (β + β) * (t * α + X) + γ * ((t * α + X) * (t * α + X)))‖ = 1 := by
  have hD := P.hD
  unfold hessDet at hD
  have key : t * ((t * α + X) * δ - (α - (β + β) * (t * α + X) +
      γ * ((t * α + X) * (t * α + X)))) =
      (t * α + X) * (X * Y - 1) + t * (α * ((t * α + X) * Y - 1) - t * β ^ 2 * (t * α + X)) := by
    linear_combination (-(t * α + X)) * hD
  have nt : 0 < ‖t‖ := norm_pos_iff.mpr P.ht0
  have nW : ‖α * ((t * α + X) * Y - 1) - t * β ^ 2 * (t * α + X)‖ < 1 := by
    have i1 : ‖α * ((t * α + X) * Y - 1)‖ ≤ 7⁻¹ := Frob24.small_mul P.iα P.hYh
    have i2 : ‖t * β ^ 2 * (t * α + X)‖ ≤ 7⁻¹ :=
      Frob24.mul_small (Frob24.mul_small P.ht (Cubic22.i_pow P.iβ 2)) P.hh.le
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (Excl7.ultra_add_le i1 (by rwa [norm_neg])) (by norm_num)
  have hXY : ‖(t * α + X) * (X * Y - 1)‖ = ‖t‖ := by rw [norm_mul, P.hh, one_mul, P.hσ]
  have hsum : ‖(t * α + X) * (X * Y - 1) +
      t * (α * ((t * α + X) * Y - 1) - t * β ^ 2 * (t * α + X))‖ = ‖t‖ := by
    rw [← hXY]
    refine UCensus.norm_eq_of_sub_lt ?_
    rw [add_sub_cancel_left, hXY, norm_mul]
    calc ‖t‖ * ‖α * ((t * α + X) * Y - 1) - t * β ^ 2 * (t * α + X)‖ < ‖t‖ * 1 :=
          mul_lt_mul_of_pos_left nW nt
      _ = ‖t‖ := mul_one _
  rw [← key, norm_mul] at hsum
  exact mul_left_cancel₀ nt.ne' (hsum.trans (mul_one _).symm)

/-- **The leading forms**: `‖Hⱼ(h, δ)‖ ≤ ‖t‖ ≤ 1/7` (`j = 2, 3, 4`). -/
theorem lead (P : PlR a b g B0 C0 t α β γ B C X Y δ) {j : ℕ} (hj : j ∈ [2, 3, 4]) :
    ‖eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP j)‖ ≤ 7⁻¹ := by
  have hD0 : hessDet (t * α) (1 + t * β) (t * γ) X Y ≠ 0 := by
    rw [P.hD]
    exact P.δ0
  have hj' : j ∈ [1, 2, 3, 4] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj ⊢
    omega
  have L := conic_lead hj' P.ht1.le P.iα P.iβ P.iγ P.iB P.iC P.hh P.hδ.le P.hD hD0
  have hPsi : Psi (t * α) (1 + t * β) (t * γ) B C X Y j = 0 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact P.e2
    · exact P.e3
    · exact P.e4
  rw [hPsi, mul_zero, zero_sub, norm_neg] at L
  exact (div_pow_le P.ht0 L).trans P.ht

/-- **The literals at the place**: `‖H̃ⱼ(h, δ; α, β, γ, B, C)‖ ≤ 1/7` for the literal `H̃ⱼ`. -/
theorem lit (P : PlR a b g B0 C0 t α β γ B C X Y δ) {j : ℕ} (hj : j ∈ [2, 3, 4]) {s : String}
    (hc : chk2With j (hP j) s = true) :
    ‖evN2 (t * α + X) δ α β γ B C 0 (parseN2 s)‖ ≤ 7⁻¹ := by
  have nhi : ‖(t * α + X)⁻¹‖ = 1 := by rw [norm_inv, P.hh, inv_one]
  have iv : ∀ i, ‖ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ i‖ ≤ 1 :=
    ptH_le P.hh.le P.iα P.iβ P.iγ P.iB P.iC P.hδ.le nhi.le
  have hv0 : ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ 0 *
      ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ 26 = 1 := by
    rw [ph0, ptH26]
    exact mul_inv_cancel₀ P.h0
  have hj1 : j ≠ 1 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    omega
  have h4 := norm_eval_small7 iv _ hc
  rw [eval_normalize, eval_sub, eval_padC, eval_padC, UProd.eval_cancelXW _ hv0, hQof,
    if_neg hj1, eval_ofNest2, ph0, ph3, ph4, ph5, ptH6, ptH7, ph18, ptH19] at h4
  have hl := P.lead hj
  have e : evN2 (t * α + X) δ α β γ B C 0 (parseN2 s) =
      eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP j) +
        -(eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP j) -
          evN2 (t * α + X) δ α β γ B C 0 (parseN2 s)) := by ring
  rw [e]
  exact Excl7.ultra_add_le hl (by rw [norm_neg]; exact h4)

/-- The point in the disc. -/
theorem ihO (P : PlR a b g B0 C0 t α β γ B C X Y δ) : ‖t * α + X‖ ≤ 1 := P.hh.le

/-- **Residues**: `H̄ⱼ(h̄, δ̄) = 0` over `k₇`. -/
theorem res_lit (P : PlR a b g B0 C0 t α β γ B C X Y δ) {j : ℕ} (hj : j ∈ [2, 3, 4])
    {s : String} (hc : chk2With j (hP j) s = true) :
    evN2 (res (oc (t * α + X) P.ihO)) (res (oc δ P.hδ.le)) (φ7 (a : ZMod 7)) (φ7 (b : ZMod 7))
      (φ7 (g : ZMod 7)) (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 (parseN2 s) = 0 := by
  have hz : res (evN2 (oc (t * α + X) P.ihO) (oc δ P.hδ.le) (oc α P.iα) (oc β P.iβ)
      (oc γ P.iγ) (oc B P.iB) (oc C P.iC) 0 (parseN2 s)) = 0 := by
    refine res_small ?_
    have e := map_evN2 O7.subtype (oc (t * α + X) P.ihO) (oc δ P.hδ.le) (oc α P.iα)
      (oc β P.iβ) (oc γ P.iγ) (oc B P.iB) (oc C P.iC) 0 (parseN2 s)
    simp only [sub_apply, coe_oc, map_zero, ZeroMemClass.coe_zero] at e
    rw [e]
    exact lt_of_le_of_lt (P.lit hj hc) (by norm_num)
  rw [map_evN2 res, res_of_cong (z := oc α P.iα) (lt_of_le_of_lt P.cα (by norm_num)),
    res_of_cong (z := oc β P.iβ) (lt_of_le_of_lt P.cβ (by norm_num)),
    res_of_cong (z := oc γ P.iγ) (lt_of_le_of_lt P.cγ (by norm_num)),
    res_of_cong (z := oc B P.iB) (lt_of_le_of_lt P.cB (by norm_num)),
    res_of_cong (z := oc C P.iC) (lt_of_le_of_lt P.cC (by norm_num)), map_zero] at hz
  exact hz

/-- **Reduction modulo `7`**: `H̃ⱼ(h, δ; a, b, g, B₀, C₀) ≡ 0` in `R₇`. -/
theorem π7_lit (P : PlR a b g B0 C0 t α β γ B C X Y δ) {j : ℕ} (hj : j ∈ [2, 3, 4])
    {s : String} (hc : chk2With j (hP j) s = true) :
    evN2 (π7 (oc (t * α + X) P.ihO)) (π7 (oc δ P.hδ.le)) (a : R7) (b : R7) (g : R7) (B0 : R7)
      (C0 : R7) 0 (parseN2 s) = 0 := by
  have hz : π7 (evN2 (oc (t * α + X) P.ihO) (oc δ P.hδ.le) (oc α P.iα) (oc β P.iβ)
      (oc γ P.iγ) (oc B P.iB) (oc C P.iC) 0 (parseN2 s)) = 0 := by
    refine π7_eq_zero.mpr ?_
    have e := map_evN2 O7.subtype (oc (t * α + X) P.ihO) (oc δ P.hδ.le) (oc α P.iα)
      (oc β P.iβ) (oc γ P.iγ) (oc B P.iB) (oc C P.iC) 0 (parseN2 s)
    simp only [sub_apply, coe_oc, map_zero, ZeroMemClass.coe_zero] at e
    rw [e]
    exact P.lit hj hc
  have cnat : ∀ {z : C7} {n : ℕ} (hz1 : ‖z‖ ≤ 1), ‖z - (n : C7)‖ ≤ 7⁻¹ →
      π7 (oc z hz1) = (n : R7) := by
    intro z n hz1 hzn
    rw [← map_natCast π7 n, π7_eq, coe_oc, coe_natCast]
    exact hzn
  rw [map_evN2 π7, cnat P.iα P.cα, cnat P.iβ P.cβ, cnat P.iγ P.cγ, cnat P.iB P.cB,
    cnat P.iC P.cC, map_zero] at hz
  exact hz

/-- The residue of `h`. -/
abbrev ξ (P : PlR a b g B0 C0 t α β γ B C X Y δ) : k7 := res (oc (t * α + X) P.ihO)

/-- The residue of `δ`. -/
abbrev η (P : PlR a b g B0 C0 t α β γ B C X Y δ) : k7 := res (oc δ P.hδ.le)

set_option maxHeartbeats 1000000 in
/-- **The unit lifting Jacobian**: if the minor of `(H₂, H₄)` is a unit and `h̄, δ̄` are fixed by
the `49`-th power map, then `h ≡ h⁴⁹` modulo `7`. -/
theorem chord (P : PlR a b g B0 C0 t α β γ B C X Y δ) (k2 : chk2With 2 (hP 2) sH2 = true)
    (k4 : chk2With 4 (hP 4) sH4 = true)
    (hmin : minorR P.ξ P.η (φ7 (a : ZMod 7)) (φ7 (b : ZMod 7)) (φ7 (g : ZMod 7))
      (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 (parseN2 sH2) (parseN2 sH4) ≠ 0)
    (hξ : P.ξ ^ 49 = P.ξ) (hη : P.η ^ 49 = P.η) :
    π7 (oc (t * α + X) P.ihO) ^ 49 = π7 (oc (t * α + X) P.ihO) := by
  obtain ⟨H, hH⟩ : ∃ H : O7, H = oc (t * α + X) P.ihO := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : O7, Δ = oc δ P.hδ.le := ⟨_, rfl⟩
  have rH : res H = P.ξ := congrArg res hH
  have rΔ : res Δ = P.η := congrArg res hΔ
  rw [← hH]
  -- the literals modulo `7`, at `(h, δ)` and at `(h⁴⁹, δ⁴⁹)`
  have z2 := P.π7_lit (j := 2) (by simp) k2
  have z4 := P.π7_lit (j := 4) (by simp) k4
  rw [← hH, ← hΔ] at z2 z4
  have fr : ∀ (M : Nest2), evN2 (π7 H) (π7 Δ) (a : R7) (b : R7) (g : R7) (B0 : R7) (C0 : R7) 0
      M = 0 → evN2 (π7 H ^ 49) (π7 Δ ^ 49) (a : R7) (b : R7) (g : R7) (B0 : R7) (C0 : R7) 0
      M = 0 := by
    intro M hM
    have e := congrArg (fun z => frob7 (frob7 z)) hM
    simp only [map_evN2 frob7, map_natCast, map_zero, frob49_apply] at e
    exact e
  have w2 := fr _ z2
  have w4 := fr _ z4
  -- divided differences in `O₇`, with the natural parameters
  have dd : ∀ M : Nest2, evN2 H Δ (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0 M -
      evN2 (H ^ 49) (Δ ^ 49) (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0 M =
      (H - H ^ 49) * ddN2h H (H ^ 49) Δ (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0 M +
        (Δ - Δ ^ 49) * ddN2d (H ^ 49) Δ (Δ ^ 49) (a : O7) (b : O7) (g : O7) (B0 : O7)
          (C0 : O7) 0 M := by
    intro M
    have e1 := ddN2h_eq H (H ^ 49) Δ (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0 M
    have e2 := ddN2d_eq (H ^ 49) Δ (Δ ^ 49) (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0 M
    linear_combination e1 + e2
  have p2 := congrArg π7 (dd (parseN2 sH2))
  have p4 := congrArg π7 (dd (parseN2 sH4))
  simp only [RingHom.map_sub, RingHom.map_add, RingHom.map_mul, RingHom.map_pow, map_evN2 π7,
    map_natCast, map_zero] at p2 p4
  rw [z2, w2, sub_self] at p2
  rw [z4, w4, sub_self] at p4
  -- Cramer
  generalize hu2 : ddN2h H (H ^ 49) Δ (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0
    (parseN2 sH2) = u2 at p2
  generalize hu4 : ddN2h H (H ^ 49) Δ (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0
    (parseN2 sH4) = u4 at p4
  generalize hv2 : ddN2d (H ^ 49) Δ (Δ ^ 49) (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0
    (parseN2 sH2) = v2 at p2
  generalize hv4 : ddN2d (H ^ 49) Δ (Δ ^ 49) (a : O7) (b : O7) (g : O7) (B0 : O7) (C0 : O7) 0
    (parseN2 sH4) = v4 at p4
  have cr : π7 (H - H ^ 49) * π7 (u2 * v4 - u4 * v2) = 0 := by
    rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_mul, RingHom.map_mul, RingHom.map_pow]
    linear_combination π7 v2 * p4 - π7 v4 * p2
  -- the minor is a unit
  have rH49 : res (H ^ 49) = P.ξ := by rw [RingHom.map_pow, rH, hξ]
  have rΔ49 : res (Δ ^ 49) = P.η := by rw [RingHom.map_pow, rΔ, hη]
  have hdet : res (u2 * v4 - u4 * v2) ≠ 0 := by
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_mul, ← hu2, ← hu4, ← hv2, ← hv4,
      map_ddN2h res rH rH49 rΔ,
      map_ddN2h res rH rH49 rΔ, map_ddN2d res rH49 rΔ rΔ49, map_ddN2d res rH49 rΔ rΔ49]
    simp only [map_natCast, map_zero]
    simp only [map_natCast, map_zero] at hmin
    exact hmin
  have hu : IsUnit (π7 (u2 * v4 - u4 * v2)) := isUnit_π7 (res_ne_zero.mp hdet)
  have h0 : π7 (H - H ^ 49) = 0 := hu.mul_left_eq_zero.mp cr
  rw [RingHom.map_sub, sub_eq_zero] at h0
  rw [RingHom.map_pow] at h0
  exact h0.symm

/-- `x, y, 1 − x, 1 − y` are units. -/
theorem units_xy (P : PlR a b g B0 C0 t α β γ B C X Y δ) {x y : C7} (hXx : X * (1 - x) = x)
    (hYy : Y * (1 - y) = y) : ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖1 - x‖ = 1 ∧ ‖1 - y‖ = 1 := by
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have u1x : ‖1 - x‖ = 1 := by
    have h := congrArg norm h1X
    rw [norm_mul, P.hX1, one_mul, norm_one] at h
    exact h
  have u1y : ‖1 - y‖ = 1 := by
    have h := congrArg norm h1Y
    rw [norm_mul, P.hY1, one_mul, norm_one] at h
    exact h
  have ux : ‖x‖ = 1 := by
    have h := congrArg norm hXx
    rw [norm_mul, P.hX, u1x, mul_one] at h
    exact h.symm
  have uy : ‖y‖ = 1 := by
    have h := congrArg norm hYy
    rw [norm_mul, P.hY, u1y, mul_one] at h
    exact h.symm
  exact ⟨ux, uy, u1x, u1y⟩

/-- `‖x + y − 1‖ = ‖t‖` (`v(σ) = k`). -/
theorem hs (P : PlR a b g B0 C0 t α β γ B C X Y δ) {x y : C7} (hXx : X * (1 - x) = x)
    (hYy : Y * (1 - y) = y) : ‖x + y - 1‖ = ‖t‖ := by
  obtain ⟨-, -, u1x, u1y⟩ := P.units_xy hXx hYy
  have hsXY : x + y - 1 = (X * Y - 1) * ((1 - x) * (1 - y)) := by
    linear_combination (-(Y * (1 - y))) * hXx - x * hYy
  rw [hsXY, norm_mul, norm_mul, u1x, u1y, mul_one, mul_one, P.hσ]

theorem ξ_ne (P : PlR a b g B0 C0 t α β γ B C X Y δ) : P.ξ ≠ 0 := res_unit P.hh

theorem η_ne (P : PlR a b g B0 C0 t α β γ B C X Y δ) : P.η ≠ 0 := res_unit P.hδ

theorem ξ1_ne (P : PlR a b g B0 C0 t α β γ B C X Y δ) : P.ξ + 1 ≠ 0 := by
  have h := res_unit (z := oc (t * α + X + 1) P.hh1.le) P.hh1
  have e' : oc (t * α + X + 1) P.hh1.le = oc (t * α + X) P.ihO + 1 := oc_ext rfl
  rw [e', map_add, map_one] at h
  exact h

/-- `ξη ≠ hL(ξ)` over `k₇`. -/
theorem hx_ne (P : PlR a b g B0 C0 t α β γ B C X Y δ) :
    P.ξ * P.η - (φ7 (a : ZMod 7) - (φ7 (b : ZMod 7) + φ7 (b : ZMod 7)) * P.ξ +
      φ7 (g : ZMod 7) * (P.ξ * P.ξ)) ≠ 0 := by
  have hu := P.cLR
  have hz := res_unit (z := oc ((t * α + X) * δ - (α - (β + β) * (t * α + X) +
    γ * ((t * α + X) * (t * α + X)))) hu.le) hu
  have e : oc ((t * α + X) * δ - (α - (β + β) * (t * α + X) +
      γ * ((t * α + X) * (t * α + X)))) hu.le =
      oc (t * α + X) P.ihO * oc δ P.hδ.le - (oc α P.iα - (oc β P.iβ + oc β P.iβ) *
        oc (t * α + X) P.ihO + oc γ P.iγ * (oc (t * α + X) P.ihO * oc (t * α + X) P.ihO)) :=
    oc_ext rfl
  rw [e] at hz
  simp only [map_sub, map_mul, map_add] at hz
  rw [res_of_cong (z := oc α P.iα) (lt_of_le_of_lt P.cα (by norm_num)),
    res_of_cong (z := oc β P.iβ) (lt_of_le_of_lt P.cβ (by norm_num)),
    res_of_cong (z := oc γ P.iγ) (lt_of_le_of_lt P.cγ (by norm_num))] at hz
  exact hz

set_option maxHeartbeats 1000000 in
/-- **The Frobenius condition** (Lemma 15.3): `N(ξ) = 0`. -/
theorem frob (P : PlR a b g B0 C0 t α β γ B C X Y δ) {k : ℕ}
    (htk : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1)) {x y : C7} (hXx : X * (1 - x) = x)
    (hYy : Y * (1 - y) = y) {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb ed : ℤ}
    (hea : t * α * (m : C7) = (ea : C7)) (heb : (1 + t * β) * (m : C7) = (eb : C7))
    (hed : t * γ * (m : C7) = (ed : C7)) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ))
    {f : ℕ} (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) :
    φ7 (g : ZMod 7) * P.ξ ^ 8 - φ7 (b : ZMod 7) * (P.ξ ^ 7 + P.ξ) + φ7 (a : ZMod 7) = 0 := by
  have hfr := Ent24.deep_frob P.ht0 htk P.iα P.iβ P.iγ P.hX P.hX1 P.hY P.hY1 P.hσ hXx hYy hm
    hea heb hed E1 E2 hden hper
  obtain ⟨ux, uy, u1x, u1y⟩ := P.units_xy hXx hYy
  obtain ⟨xb, hxb⟩ : ∃ xb : k7, xb = res (oc x ux.le) := ⟨_, rfl⟩
  obtain ⟨yb, hyb⟩ : ∃ yb : k7, yb = res (oc y uy.le) := ⟨_, rfl⟩
  have rp : res (oc α P.iα) = φ7 (a : ZMod 7) :=
    res_of_cong (lt_of_le_of_lt P.cα (by norm_num))
  have rq : res (oc β P.iβ) = φ7 (b : ZMod 7) :=
    res_of_cong (lt_of_le_of_lt P.cβ (by norm_num))
  have rg : res (oc γ P.iγ) = φ7 (g : ZMod 7) :=
    res_of_cong (lt_of_le_of_lt P.cγ (by norm_num))
  have hk : yb * (φ7 (a : ZMod 7) * yb - φ7 (b : ZMod 7) * xb) ^ 7 -
      xb * (φ7 (b : ZMod 7) * yb - φ7 (g : ZMod 7) * xb) ^ 7 = 0 := by
    have h := Ent24.t_frob (xO := oc x ux.le) (yO := oc y uy.le) (pO := oc α P.iα)
      (qO := oc β P.iβ) (gO := oc γ P.iγ) hfr
    rw [rp, rq, rg, ← hxb, ← hyb] at h
    exact h
  -- `ȳ = 1 − x̄`
  have hs1 : ‖x + y - 1‖ < 1 := by
    rw [P.hs hXx hYy]
    exact P.ht1
  have ry : xb + yb - 1 = 0 := by
    have hz : res (oc x ux.le + oc y uy.le - 1) = 0 := Res22.res_small hs1
    rw [RingHom.map_sub, RingHom.map_add, RingHom.map_one, ← hxb, ← hyb] at hz
    exact hz
  -- `ξ (1 − x̄) = x̄`
  have hXξ : res (oc X P.hX.le) = P.ξ := by
    refine res_eq.mpr ?_
    show ‖X - (t * α + X)‖ < 1
    rw [show X - (t * α + X) = -(t * α) by ring, norm_neg]
    exact lt_of_le_of_lt P.tα (by norm_num)
  have rX : P.ξ * (1 - xb) = xb := by
    have e : oc X P.hX.le * (1 - oc x ux.le) = oc x ux.le := oc_ext hXx
    have h := congrArg res e
    rw [RingHom.map_mul, RingHom.map_sub, RingHom.map_one, ← hxb, hXξ] at h
    exact h
  have rv : 1 - xb ≠ 0 := by
    have hz : res (1 - oc x ux.le) ≠ 0 := res_unit u1x
    rw [RingHom.map_sub, RingHom.map_one, ← hxb] at hz
    exact hz
  obtain ⟨v, hv⟩ : ∃ v : k7, v = 1 - xb := ⟨_, rfl⟩
  rw [← hv] at rX rv
  have hy' : yb = v := by
    rw [hv]
    linear_combination ry
  have hx' : xb = P.ξ * v := rX.symm
  have hN : (φ7 (a : ZMod 7) - φ7 (b : ZMod 7) * P.ξ) ^ 7 -
      P.ξ * (φ7 (b : ZMod 7) - φ7 (g : ZMod 7) * P.ξ) ^ 7 = 0 := by
    rw [hy', hx'] at hk
    have e8 : v ^ 8 * ((φ7 (a : ZMod 7) - φ7 (b : ZMod 7) * P.ξ) ^ 7 -
        P.ξ * (φ7 (b : ZMod 7) - φ7 (g : ZMod 7) * P.ξ) ^ 7) = 0 := by
      linear_combination hk
    rcases mul_eq_zero.mp e8 with h | h
    · exact absurd h (pow_ne_zero 8 rv)
    · exact h
  -- the Frobenius form
  have h7 : (7 : k7) = 0 := Per24.seven_zero k7
  have eA := φ7_pow7 (a : ZMod 7)
  have eB := φ7_pow7 (b : ZMod 7)
  have eC := φ7_pow7 (g : ZMod 7)
  linear_combination hN - eA + (P.ξ ^ 7 + P.ξ) * eB - P.ξ ^ 8 * eC +
    (φ7 (a : ZMod 7) * φ7 (b : ZMod 7) * P.ξ * (φ7 (a : ZMod 7) - φ7 (b : ZMod 7) * P.ξ) *
      (φ7 (a : ZMod 7) ^ 2 - φ7 (a : ZMod 7) * φ7 (b : ZMod 7) * P.ξ +
        φ7 (b : ZMod 7) ^ 2 * P.ξ ^ 2) ^ 2 -
      P.ξ * (φ7 (b : ZMod 7) * φ7 (g : ZMod 7) * P.ξ *
        (φ7 (b : ZMod 7) - φ7 (g : ZMod 7) * P.ξ) *
        (φ7 (b : ZMod 7) ^ 2 - φ7 (b : ZMod 7) * φ7 (g : ZMod 7) * P.ξ +
          φ7 (g : ZMod 7) ^ 2 * P.ξ ^ 2) ^ 2)) * h7

set_option maxHeartbeats 1000000 in
/-- **`x, y` are fixed modulo `7` by the `49`-th power map**, given `h ≡ h⁴⁹`. -/
theorem w49 (P : PlR a b g B0 C0 t α β γ B C X Y δ)
    (hch : π7 (oc (t * α + X) P.ihO) ^ 49 = π7 (oc (t * α + X) P.ihO)) {x y : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) :
    ‖x ^ 49 - x‖ ≤ 7⁻¹ ∧ ‖y ^ 49 - y‖ ≤ 7⁻¹ := by
  obtain ⟨H, hH⟩ : ∃ H : O7, H = oc (t * α + X) P.ihO := ⟨_, rfl⟩
  rw [← hH] at hch
  have hXH : π7 (oc X P.hX.le) = π7 H := by
    rw [hH, π7_eq, coe_oc, coe_oc, show X - (t * α + X) = -(t * α) by ring, norm_neg]
    exact P.tα
  have ex : oc x ux.le * (1 + oc X P.hX.le) = oc X P.hX.le := oc_ext (by
    rw [MulMemClass.coe_mul, AddMemClass.coe_add, OneMemClass.coe_one, coe_oc, coe_oc]
    linear_combination (-1 : C7) * hXx)
  have ex' := congrArg π7 ex
  rw [RingHom.map_mul, RingHom.map_add, RingHom.map_one, hXH] at ex'
  have hu1 : IsUnit (1 + π7 H) := by
    have h := isUnit_π7 (u := 1 + H) (by
      rw [AddMemClass.coe_add, OneMemClass.coe_one, hH, coe_oc, add_comm]
      exact P.hh1)
    rwa [RingHom.map_add, RingHom.map_one] at h
  have fx := fix49 ex' hch hu1
  have hHY : π7 H * π7 (oc Y P.hY.le) = 1 := by
    rw [← map_mul, ← map_one π7, π7_eq, MulMemClass.coe_mul, OneMemClass.coe_one, hH, coe_oc,
      coe_oc]
    exact P.hYh
  have fY := fix49_inv hHY hch
  have ey : oc y uy.le * (1 + oc Y P.hY.le) = oc Y P.hY.le := oc_ext (by
    rw [MulMemClass.coe_mul, AddMemClass.coe_add, OneMemClass.coe_one, coe_oc, coe_oc]
    linear_combination (-1 : C7) * hYy)
  have ey' := congrArg π7 ey
  rw [RingHom.map_mul, RingHom.map_add, RingHom.map_one] at ey'
  have hu2 : IsUnit (1 + π7 (oc Y P.hY.le)) := by
    have h := isUnit_π7 (u := 1 + oc Y P.hY.le) (by
      rw [AddMemClass.coe_add, OneMemClass.coe_one, coe_oc]
      exact P.hY1)
    rwa [RingHom.map_add, RingHom.map_one] at h
  have fy := fix49 ey' fY hu2
  have hx : π7 (oc x ux.le ^ 49) = π7 (oc x ux.le) := by
    rw [RingHom.map_pow]
    exact fx
  have hy : π7 (oc y uy.le ^ 49) = π7 (oc y uy.le) := by
    rw [RingHom.map_pow]
    exact fy
  have hx2 := π7_eq.mp hx
  have hy2 := π7_eq.mp hy
  rw [SubmonoidClass.coe_pow, coe_oc] at hx2 hy2
  exact ⟨hx2, hy2⟩

set_option maxHeartbeats 1000000 in
/-- **The chart `R1` is empty.** No `R1` place with `‖t‖ = 7^{-(k+1)}` carries a solution `(x, y)`
of the Nahm equations (`x = X/(1 + X)`, `y = Y/(1 + Y)`) whose units `x^A y^B − 1` have
valuations with denominators at most `41`. -/
theorem excluded {a b g B0 C0 : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB0 : B0 < 7)
    (hC0 : C0 < 7) (k2 : chk2With 2 (hP 2) sH2 = true) (k3 : chk2With 3 (hP 3) sH3 = true)
    (k4 : chk2With 4 (hP 4) sH4 = true) (P : PlR a b g B0 C0 t α β γ B C X Y δ) {k : ℕ}
    (htk : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1)) {x y : C7} (hXx : X * (1 - x) = x)
    (hYy : Y * (1 - y) = y) {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb ed : ℤ}
    (hea : t * α * (m : C7) = (ea : C7)) (heb : (1 + t * β) * (m : C7) = (eb : C7))
    (hed : t * γ * (m : C7) = (ed : C7)) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ))
    {f : ℕ} (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) : False := by
  -- `I ∈ k₇` with `I² = −1`
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl 7) (by norm_num : 0 < 2)
  have hi2 : ιA κ * ιA κ = -1 := by
    rw [← map_mul, ← sq, hκ, map_neg, map_one]
  have ni : ‖ιA κ‖ = 1 := by
    have h := congrArg norm hi2
    rw [norm_mul, norm_neg, norm_one] at h
    refine (mul_self_eq_one_iff.mp h).resolve_right fun h' => ?_
    have := norm_nonneg (ιA κ)
    linarith
  obtain ⟨I, hId⟩ : ∃ I : k7, I = res (oc (ιA κ) ni.le) := ⟨_, rfl⟩
  have hI : I * I = -1 := by
    have e : oc (ιA κ) ni.le * oc (ιA κ) ni.le = -1 := oc_ext (by
      rw [MulMemClass.coe_mul, coe_oc, NegMemClass.coe_neg, OneMemClass.coe_one]
      exact hi2)
    rw [hId, ← map_mul, e, map_neg, map_one]
  -- the residues
  have hN := P.frob htk hXx hYy hm hea heb hed E1 E2 hden hper
  have e2 := P.res_lit (j := 2) (by simp) k2
  have e3 := P.res_lit (j := 3) (by simp) k3
  have e4 := P.res_lit (j := 4) (by simp) k4
  obtain ⟨hmin, hξ, hη⟩ := census_r1 hI hd hB0 hC0 hN P.ξ_ne P.ξ1_ne P.η_ne P.hx_ne e2 e3 e4
  -- the unit lifting Jacobian, and `x, y` modulo `7`
  have hch := P.chord k2 k4 hmin hξ hη
  obtain ⟨ux, uy, -, -⟩ := P.units_xy hXx hYy
  obtain ⟨hx49, hy49⟩ := P.w49 hch hXx hYy ux uy
  -- `W = x^A y^B` with `v(W − 1) = 1/7`
  obtain ⟨A, Bz, hW0, hWv⟩ := w_seventh htk P.iα P.iβ ux uy (P.hs hXx hYy) hm hea heb E1 hden
  have hWW : ‖x ^ A * y ^ Bz - (x ^ A * y ^ Bz) ^ 49‖ ≤ 7⁻¹ := by
    have ux49 : ‖x ^ 49‖ = 1 := Frob24.unit_pow ux 49
    have uy49 : ‖y ^ 49‖ = 1 := Frob24.unit_pow uy 49
    have e : (x ^ A * y ^ Bz) ^ 49 = (x ^ 49) ^ A * (y ^ 49) ^ Bz := by
      rw [mul_pow, Frob24.zpow_pow_comm, Frob24.zpow_pow_comm]
    have e' : x ^ A * y ^ Bz - (x ^ 49) ^ A * (y ^ 49) ^ Bz =
        (x ^ A - (x ^ 49) ^ A) * y ^ Bz + (x ^ 49) ^ A * (y ^ Bz - (y ^ 49) ^ Bz) := by ring
    rw [e, e']
    refine Excl7.ultra_add_le ?_ ?_
    · rw [norm_mul, Frob24.unit_zpow uy Bz, mul_one]
      refine (Frob24.zpow_sub_le ux ux49 A).trans ?_
      rw [norm_sub_rev]
      exact hx49
    · rw [norm_mul, Frob24.unit_zpow ux49 A, one_mul]
      refine (Frob24.zpow_sub_le uy uy49 Bz).trans ?_
      rw [norm_sub_rev]
      exact hy49
  have hρ7 := Frob24.rho_of_val hW0 hWv
  have h7 := Frob24.pow7_of_rho (W := x ^ A * y ^ Bz) rfl hρ7
  have h49 : ‖(x ^ A * y ^ Bz) ^ 49 - 1‖ ≤ 7⁻¹ := by
    have e : (x ^ A * y ^ Bz) ^ 49 = ((x ^ A * y ^ Bz) ^ 7) ^ 7 := by ring
    rw [e]
    exact Frob24.pow7_one_le (by norm_num) h7
  have hle : ‖x ^ A * y ^ Bz - 1‖ ≤ 7⁻¹ := by
    have e : x ^ A * y ^ Bz - 1 =
        (x ^ A * y ^ Bz - (x ^ A * y ^ Bz) ^ 49) + ((x ^ A * y ^ Bz) ^ 49 - 1) := by ring
    rw [e]
    exact Excl7.ultra_add_le hWW h49
  have hgt := (Frob24.rho_facts (norm_nonneg _) hρ7).2.1
  linarith

end PlR

end R1

end NahmDR.Con24
