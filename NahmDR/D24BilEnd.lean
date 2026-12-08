import NahmDR.D24Bil

/-!
# The bilinear case: the endpoint family

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, the common components of degree `(1, 1)`. Two independent statements, both needed for
the endpoint family a = 1, d = 1 + b^2 of the bilinear case. They use the lemmas of `D24Thin` and
`D24Bil`.

1. bil_shape: in the situation of bil_master, if the cubic is coprime to its derivative (so it is
   squarefree), then g0 is a nonzero constant multiple of p. This is the squarefree branch of the
   proof of bil_master (bil_squarefree_divides proves Associated g0 p internally); only h1, h2, h3
   are needed.

2. F40_ne_zero: the polynomial F40 of degree 40, which the resultant argument of the endpoint
   family (`D24EndArith`) shows to vanish at b^2, has no rational root.
   The leading coefficient is 1 modulo 11 and F40 has no root modulo 11, so: write u = m / n in
   lowest terms, clear denominators, reduce modulo 11.

The proofs were written and compiled by ChatGPT (Lean 4.24.0, Mathlib `f897ebcf`) from the
statements.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-- In the squarefree case `g0` is a nonzero constant multiple of `p`. -/
theorem bil_shape {g0 g1 l0 l1 j0 p e J0 U1 U2 : ℚ[X]} {c0 c1 c2 c3 β : ℚ}
    (hg0 : g0.natDegree ≤ 2) (hl0 : l0.natDegree ≤ 4)
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h2 : g1 * l0 + g0 * l1 =
      C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 - C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0)
    (h3 : g0 * j0 =
      C (-5 / 21) * (C (7 * β / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
        cub c0 c1 c2 c3 * (C (7 / 48 * β ^ 2) * p ^ 2 * cub2 c2 c3 + U1 * cub c0 c1 c2 c3 +
          U2 * cub1 c1 c2 c3))
    (hβ : β ≠ 0) (hc3 : c3 ≠ 0) (hp : p.natDegree ≤ 2) (hpne : p ≠ 0)
    (hp0 : p.eval 0 = c0) (hJ0 : J0.eval 0 = 15 * c0)
    (prim : ∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ g0 → ¬ q ∣ g1)
    (prim0 : X ^ 2 ∣ g0 → ¬ X ^ 2 ∣ g1)
    (hcop : IsCoprime (cub c0 c1 c2 c3) (cub1 c1 c2 c3)) :
    ∃ γ : ℚ, γ ≠ 0 ∧ g0 = C γ * p := by
  have hder := thin_cub_derivative c0 c1 c2 c3
  have ha : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)
  obtain ⟨hg0ne, _, hg0d, _⟩ :=
    bil_factor_degrees hg0 hl0 (thin_cub_natDegree hc3) ha h1
  have hp0' : p.eval 0 = (cub c0 c1 c2 c3).eval 0 := by
    simpa [cub] using hp0
  have hJ0' : J0.eval 0 = 15 * (cub c0 c1 c2 c3).eval 0 := by
    simpa [cub] using hJ0
  have hu : IsUnit (C (-5 / 24 * β ^ 3) : ℚ[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  have hgQ : g0 ∣ cub c0 c1 c2 c3 ^ 2 := by
    apply hu.dvd_mul_left.mp
    rw [← h1]
    exact dvd_mul_right g0 l0
  have hgsq : Squarefree g0 := (squarefree_iff_no_irreducibles hg0ne).mpr (by
    intro q hq hq2
    have hqg : q ∣ g0 := (dvd_mul_left q q).trans hq2
    have hqQ := thin_factor_dvd_Q h1 hβ hq hqg
    have hqQ' : ¬ q ∣ cub1 c1 c2 c3 :=
      fun hh => hq.not_isUnit (hcop.isUnit_of_dvd' hqQ hh)
    have hh := thin_simple_factor hder h1 h2 h3 hβ hp0' hJ0' prim prim0 hq hqg hqQ'
    exact hh.2 (by simpa only [pow_two] using hq2))
  have hgQ1 : g0 ∣ cub c0 c1 c2 c3 :=
    (hgsq.dvd_pow_iff_dvd two_ne_zero).mp hgQ
  have hu0 : IsUnit (C (-5 / 21 : ℚ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (-5 / 21 : ℚ) ≠ 0))
  have hb : (7 * β / 10 : ℚ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num : (7 : ℚ) ≠ 0) hβ) (by norm_num)
  have hu1 : IsUnit (C (7 * β / 10) : ℚ[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)
  have hd : g0 ∣ g0 * j0 := dvd_mul_right _ _
  rw [h3, dvd_add_left (dvd_mul_of_dvd_left hgQ1 _)] at hd
  have hs : g0 ∣ p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3 :=
    hu1.dvd_mul_left.mp
      ((hgsq.dvd_pow_iff_dvd two_ne_zero).mp (hu0.dvd_mul_left.mp hd))
  have hpQ : g0 ∣ p * cub1 c1 c2 c3 := by
    simpa only [sub_add_cancel] using dvd_add hs (dvd_mul_of_dvd_right hgQ1 e)
  have hgp : g0 ∣ p :=
    (hcop.of_isCoprime_of_dvd_left hgQ1).dvd_of_dvd_mul_right hpQ
  have hassoc : Associated g0 p := associated_of_dvd_of_natDegree_le hgp hpne (by omega)
  obtain ⟨v, hv⟩ := hassoc.symm
  obtain ⟨γ, hγ, hC⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨γ, isUnit_iff_ne_zero.mp hγ, ?_⟩
  rw [← hv, ← hC, mul_comm]

/-- The polynomial `F40` of the second resultant identity. -/
def F40 (u : ℚ) : ℚ :=
  122555562749021795328 * u ^ 40 + 2071026574352573429943 * u ^ 39
    + 278308465324300149964830 * u ^ 38 + 3858003497556583248621600 * u ^ 37
    - 198167508820880853891888330 * u ^ 36 - 3517903542703085769536642808 * u ^ 35
    + 1736760922973976073553207982 * u ^ 34 + 364854295915523741777567940855 * u ^ 33
    + 2747022994541250298438316925840 * u ^ 32 + 4214741263731480575096143245828 * u ^ 31
    - 59660626294708139789561401387560 * u ^ 30 - 532559345592020950596295189570968 * u ^ 29
    - 2544988748268026636014184705486232 * u ^ 28 - 8762796677146069436126361100282152 * u ^ 27
    - 23809298516058287312072414843273928 * u ^ 26 - 53260364914263807244675619969036412 * u ^ 25
    - 100544049226654907622560006130553104 * u ^ 24
    - 162716636107397681862632739823066038 * u ^ 23
    - 228038409009250690728249348535678428 * u ^ 22
    - 278555686151270876676251284542300648 * u ^ 21
    - 297659761560680412555541299635931196 * u ^ 20
    - 278555686151270876676251284542300648 * u ^ 19
    - 228038409009250690728249348535678428 * u ^ 18
    - 162716636107397681862632739823066038 * u ^ 17
    - 100544049226654907622560006130553104 * u ^ 16
    - 53260364914263807244675619969036412 * u ^ 15 - 23809298516058287312072414843273928 * u ^ 14
    - 8762796677146069436126361100282152 * u ^ 13 - 2544988748268026636014184705486232 * u ^ 12
    - 532559345592020950596295189570968 * u ^ 11 - 59660626294708139789561401387560 * u ^ 10
    + 4214741263731480575096143245828 * u ^ 9 + 2747022994541250298438316925840 * u ^ 8
    + 364854295915523741777567940855 * u ^ 7 + 1736760922973976073553207982 * u ^ 6
    - 3517903542703085769536642808 * u ^ 5 - 198167508820880853891888330 * u ^ 4
    + 3858003497556583248621600 * u ^ 3 + 278308465324300149964830 * u ^ 2
    + 2071026574352573429943 * u + 122555562749021795328

/-- An integer polynomial with nonzero leading coefficient modulo a prime and no root
in that prime field has no rational root. -/
lemma bil_rat_eval₂_ne_zero_of_mod {q : ℕ} [Fact q.Prime] (f : ℤ[X])
    (hlc : (f.leadingCoeff : ZMod q) ≠ 0)
    (hmod : ∀ z : ZMod q, f.eval₂ (Int.castRingHom (ZMod q)) z ≠ 0)
    (u : ℚ) : f.eval₂ (Int.castRingHom ℚ) u ≠ 0 := by
  intro hu
  have hau : aeval u f = 0 := hu
  let n : ℤ := IsFractionRing.num ℤ u
  let d : ℤ := IsFractionRing.den ℤ u
  have hden : d ∣ f.leadingCoeff := den_dvd_of_is_root hau
  have hd : (d : ZMod q) ≠ 0 := by
    intro hzero
    obtain ⟨v, hv⟩ := hden
    apply hlc
    rw [hv, Int.cast_mul, hzero, zero_mul]
  have hi : (f.scaleRoots d).eval n = 0 :=
    num_isRoot_scaleRoots_of_aeval_eq_zero hau
  have hm : (f.scaleRoots d).eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) = 0 := by
    simpa only [Int.coe_castRingHom, hi, Int.cast_zero] using
      (eval₂_at_apply (p := f.scaleRoots d) (Int.castRingHom (ZMod q)) n)
  let z : ZMod q := (n : ZMod q) / (d : ZMod q)
  have hmul : (d : ZMod q) * z = (n : ZMod q) := by
    dsimp [z]
    field_simp
  have heq := scaleRoots_eval₂_mul (p := f) (Int.castRingHom (ZMod q)) z d
  simp only [Int.coe_castRingHom] at heq
  rw [hmul, hm] at heq
  exact (mul_ne_zero (pow_ne_zero _ hd) (hmod z)) heq.symm

private def F40Expr {R : Type*} [Ring R] (u : R) : R :=
  122555562749021795328 * u ^ 40 + 2071026574352573429943 * u ^ 39
    + 278308465324300149964830 * u ^ 38 + 3858003497556583248621600 * u ^ 37
    - 198167508820880853891888330 * u ^ 36 - 3517903542703085769536642808 * u ^ 35
    + 1736760922973976073553207982 * u ^ 34 + 364854295915523741777567940855 * u ^ 33
    + 2747022994541250298438316925840 * u ^ 32 + 4214741263731480575096143245828 * u ^ 31
    - 59660626294708139789561401387560 * u ^ 30 - 532559345592020950596295189570968 * u ^ 29
    - 2544988748268026636014184705486232 * u ^ 28 - 8762796677146069436126361100282152 * u ^ 27
    - 23809298516058287312072414843273928 * u ^ 26 - 53260364914263807244675619969036412 * u ^ 25
    - 100544049226654907622560006130553104 * u ^ 24
    - 162716636107397681862632739823066038 * u ^ 23
    - 228038409009250690728249348535678428 * u ^ 22
    - 278555686151270876676251284542300648 * u ^ 21
    - 297659761560680412555541299635931196 * u ^ 20
    - 278555686151270876676251284542300648 * u ^ 19
    - 228038409009250690728249348535678428 * u ^ 18
    - 162716636107397681862632739823066038 * u ^ 17
    - 100544049226654907622560006130553104 * u ^ 16
    - 53260364914263807244675619969036412 * u ^ 15 - 23809298516058287312072414843273928 * u ^ 14
    - 8762796677146069436126361100282152 * u ^ 13 - 2544988748268026636014184705486232 * u ^ 12
    - 532559345592020950596295189570968 * u ^ 11 - 59660626294708139789561401387560 * u ^ 10
    + 4214741263731480575096143245828 * u ^ 9 + 2747022994541250298438316925840 * u ^ 8
    + 364854295915523741777567940855 * u ^ 7 + 1736760922973976073553207982 * u ^ 6
    - 3517903542703085769536642808 * u ^ 5 - 198167508820880853891888330 * u ^ 4
    + 3858003497556583248621600 * u ^ 3 + 278308465324300149964830 * u ^ 2
    + 2071026574352573429943 * u + 122555562749021795328

private def F40Poly : ℤ[X] := F40Expr X

private lemma F40Poly_aeval {R : Type*} [CommRing R] (u : R) :
    aeval u F40Poly = F40Expr u := by
  simp [F40Poly, F40Expr, map_ofNat]

private lemma F40Poly_rat (u : ℚ) : aeval u F40Poly = F40 u := by
  simpa only [F40Expr, F40] using F40Poly_aeval u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma F40Expr_mod_ne : ∀ u : ZMod 11, F40Expr u ≠ 0 := by
  decide

set_option maxHeartbeats 800000 in
private lemma F40Poly_natDegree : F40Poly.natDegree = 40 := by
  unfold F40Poly F40Expr
  compute_degree!

set_option maxHeartbeats 800000 in
private lemma F40Poly_leadingCoeff :
    F40Poly.leadingCoeff = 122555562749021795328 := by
  rw [← coeff_natDegree, F40Poly_natDegree]
  unfold F40Poly F40Expr
  compute_degree!

/-- `F40` has no rational root. -/
theorem F40_ne_zero (u : ℚ) : F40 u ≠ 0 := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hlc : (F40Poly.leadingCoeff : ZMod 11) ≠ 0 := by
    rw [F40Poly_leadingCoeff]
    decide
  have hmod : ∀ z : ZMod 11, F40Poly.eval₂ (Int.castRingHom (ZMod 11)) z ≠ 0 := by
    intro z
    change aeval z F40Poly ≠ 0
    rw [F40Poly_aeval]
    exact F40Expr_mod_ne z
  have h := bil_rat_eval₂_ne_zero_of_mod F40Poly hlc hmod u
  change aeval u F40Poly ≠ 0 at h
  rwa [F40Poly_rat] at h

end NahmDR.D24
