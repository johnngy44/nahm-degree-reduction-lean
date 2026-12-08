import Mathlib

/-!
# A Lagrangian lattice modulo three (Lemma 12.4: the linear algebra)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 12.4. For a
rational symmetric matrix `A = (α β; β δ)/m` the relation plane
`V = span{(-a, -b, 1, 0), (-b, -d, 0, 1)}` is Lagrangian for
`ω(u, v) = u₁v₃ + u₂v₄ − v₁u₃ − v₂u₄` (the coordinates are the exponents of
`x, y, 1 − x, 1 − y`). Its integer points `S = V ∩ ℤ⁴` (`InS`, `Ssub`) form a saturated lattice
of rank two, so its reduction modulo three is a Lagrangian plane `W ⊂ 𝔽₃⁴`; two vectors of `𝔽₃⁴`
that annihilate `W` for the dot product have `ω = 0` (`lag3`). Denominators divisible by three are
allowed: the saturation is taken before the reduction.

* `om_minor01` … `om_minor23`: `ω(u, v)·(pᵢqⱼ − pⱼqᵢ)` is a combination of `u·p, u·q, v·p, v·q`
  and `ω(p, q)`; `minors_dep`: hence, if `ω(u, v) ≠ 0`, two vectors annihilated by `u` and `v`
  with `ω(p, q) = 0` are dependent;
* `om_S`: `ω` vanishes on `S`; `sv_li`: `S` has rank at least two;
* `basis_mod3`: two members of a basis of `S` stay independent modulo three (saturation);
* `lag3`: the lemma.
-/

namespace NahmDR.Lag3

section Forms

variable {R : Type*} [CommRing R]

/-- The symplectic form `ω(u, v) = u₁v₃ + u₂v₄ − v₁u₃ − v₂u₄`. -/
def om (u v : Fin 4 → R) : R := u 0 * v 2 + u 1 * v 3 - v 0 * u 2 - v 1 * u 3

/-- The dot product. -/
def dot (u v : Fin 4 → R) : R := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

theorem om_minor01 (p q u v : Fin 4 → R) :
    om u v * (p 0 * q 1 - p 1 * q 0) =
      (-q 0*v 3 + q 1*v 2) * dot u p + (p 0*v 3 - p 1*v 2) * dot u q + (q 0*u 3 - q 1*u 2) * dot v p +
        (-p 0*u 3 + p 1*u 2) * dot v q + (-u 2*v 3 + u 3*v 2) * om p q := by
  simp only [om, dot]
  ring

theorem om_minor02 (p q u v : Fin 4 → R) :
    om u v * (p 0 * q 2 - p 2 * q 0) =
      (-q 1*v 1 - q 3*v 3) * dot u p + (p 1*v 1 + p 3*v 3) * dot u q + (-q 0*u 0 - q 2*u 2) * dot v p +
        (p 0*u 0 + p 2*u 2) * dot v q + (u 1*v 3 - u 3*v 1) * om p q := by
  simp only [om, dot]
  ring

theorem om_minor03 (p q u v : Fin 4 → R) :
    om u v * (p 0 * q 3 - p 3 * q 0) =
      (q 0*v 1 + q 3*v 2) * dot u p + (-p 0*v 1 - p 3*v 2) * dot u q + (-q 0*u 1 - q 3*u 2) * dot v p +
        (p 0*u 1 + p 3*u 2) * dot v q + (-u 1*v 2 + u 2*v 1) * om p q := by
  simp only [om, dot]
  ring

theorem om_minor12 (p q u v : Fin 4 → R) :
    om u v * (p 1 * q 2 - p 2 * q 1) =
      (q 1*v 0 + q 2*v 3) * dot u p + (-p 1*v 0 - p 2*v 3) * dot u q + (-q 1*u 0 - q 2*u 3) * dot v p +
        (p 1*u 0 + p 2*u 3) * dot v q + (-u 0*v 3 + u 3*v 0) * om p q := by
  simp only [om, dot]
  ring

theorem om_minor13 (p q u v : Fin 4 → R) :
    om u v * (p 1 * q 3 - p 3 * q 1) =
      (q 1*v 1 + q 3*v 3) * dot u p + (-p 1*v 1 - p 3*v 3) * dot u q + (q 0*u 0 + q 2*u 2) * dot v p +
        (-p 0*u 0 - p 2*u 2) * dot v q + (u 0*v 2 - u 2*v 0) * om p q := by
  simp only [om, dot]
  ring

theorem om_minor23 (p q u v : Fin 4 → R) :
    om u v * (p 2 * q 3 - p 3 * q 2) =
      (q 2*v 1 - q 3*v 0) * dot u p + (-p 2*v 1 + p 3*v 0) * dot u q + (-q 2*u 1 + q 3*u 0) * dot v p +
        (p 2*u 1 - p 3*u 0) * dot v q + (-u 0*v 1 + u 1*v 0) * om p q := by
  simp only [om, dot]
  ring

end Forms

/-- `ω` commutes with the reduction of integer vectors. -/
theorem om_intCast {S : Type*} [CommRing S] (u v : Fin 4 → ℤ) :
    ((om u v : ℤ) : S) = om (fun i => (u i : S)) (fun i => (v i : S)) := by
  simp only [om, Int.cast_sub, Int.cast_add, Int.cast_mul]

/-- **Vanishing minors give a dependence.** -/
theorem dep_of_minors {F : Type*} [Field F] (p q : Fin 4 → F)
    (h01 : p 0 * q 1 - p 1 * q 0 = 0) (h02 : p 0 * q 2 - p 2 * q 0 = 0)
    (h03 : p 0 * q 3 - p 3 * q 0 = 0) (h12 : p 1 * q 2 - p 2 * q 1 = 0)
    (h13 : p 1 * q 3 - p 3 * q 1 = 0) (h23 : p 2 * q 3 - p 3 * q 2 = 0) :
    ∃ c1 c2 : F, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ c1 * p 0 + c2 * q 0 = 0 ∧ c1 * p 1 + c2 * q 1 = 0 ∧
      c1 * p 2 + c2 * q 2 = 0 ∧ c1 * p 3 + c2 * q 3 = 0 := by
  by_cases h0 : p 0 ≠ 0
  · refine ⟨q 0, -p 0, Or.inr (neg_ne_zero.mpr h0), ?_, ?_, ?_, ?_⟩
    · ring
    · linear_combination -h01
    · linear_combination -h02
    · linear_combination -h03
  by_cases h1 : p 1 ≠ 0
  · refine ⟨q 1, -p 1, Or.inr (neg_ne_zero.mpr h1), ?_, ?_, ?_, ?_⟩
    · linear_combination h01
    · ring
    · linear_combination -h12
    · linear_combination -h13
  by_cases h2 : p 2 ≠ 0
  · refine ⟨q 2, -p 2, Or.inr (neg_ne_zero.mpr h2), ?_, ?_, ?_, ?_⟩
    · linear_combination h02
    · linear_combination h12
    · ring
    · linear_combination -h23
  by_cases h3 : p 3 ≠ 0
  · refine ⟨q 3, -p 3, Or.inr (neg_ne_zero.mpr h3), ?_, ?_, ?_, ?_⟩
    · linear_combination h03
    · linear_combination h13
    · linear_combination h23
    · ring
  push_neg at h0 h1 h2 h3
  refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [h0]; ring
  · rw [h1]; ring
  · rw [h2]; ring
  · rw [h3]; ring

/-- **The minor argument.** If `ω(u, v) ≠ 0`, two vectors annihilated by `u` and `v` (dot
product) with `ω(p, q) = 0` are dependent. -/
theorem minors_dep {F : Type*} [Field F] {u v p q : Fin 4 → F} (hne : om u v ≠ 0)
    (hup : dot u p = 0) (huq : dot u q = 0) (hvp : dot v p = 0) (hvq : dot v q = 0)
    (hpq : om p q = 0) :
    ∃ c1 c2 : F, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ ∀ i, c1 * p i + c2 * q i = 0 := by
  have hz : ∀ t : F, om u v * t = 0 → t = 0 := fun t ht =>
    (mul_eq_zero.mp ht).resolve_left hne
  have m01 : p 0 * q 1 - p 1 * q 0 = 0 :=
    hz _ (by rw [om_minor01, hup, huq, hvp, hvq, hpq]; ring)
  have m02 : p 0 * q 2 - p 2 * q 0 = 0 :=
    hz _ (by rw [om_minor02, hup, huq, hvp, hvq, hpq]; ring)
  have m03 : p 0 * q 3 - p 3 * q 0 = 0 :=
    hz _ (by rw [om_minor03, hup, huq, hvp, hvq, hpq]; ring)
  have m12 : p 1 * q 2 - p 2 * q 1 = 0 :=
    hz _ (by rw [om_minor12, hup, huq, hvp, hvq, hpq]; ring)
  have m13 : p 1 * q 3 - p 3 * q 1 = 0 :=
    hz _ (by rw [om_minor13, hup, huq, hvp, hvq, hpq]; ring)
  have m23 : p 2 * q 3 - p 3 * q 2 = 0 :=
    hz _ (by rw [om_minor23, hup, huq, hvp, hvq, hpq]; ring)
  obtain ⟨c1, c2, hc, e0, e1, e2, e3⟩ := dep_of_minors p q m01 m02 m03 m12 m13 m23
  refine ⟨c1, c2, hc, fun i => ?_⟩
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-! ## The relation lattice -/

/-- The integer points of `V`: `m w₁ = −(α w₃ + β w₄)`, `m w₂ = −(β w₃ + δ w₄)`. -/
def InS (m α β δ : ℤ) (w : Fin 4 → ℤ) : Prop :=
  m * w 0 = -(α * w 2 + β * w 3) ∧ m * w 1 = -(β * w 2 + δ * w 3)

/-- `S` as a submodule of `ℤ⁴`. -/
def Ssub (m α β δ : ℤ) : Submodule ℤ (Fin 4 → ℤ) where
  carrier := {w | InS m α β δ w}
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, ?_⟩
    · show m * (a 0 + b 0) = -(α * (a 2 + b 2) + β * (a 3 + b 3))
      linear_combination ha1 + hb1
    · show m * (a 1 + b 1) = -(β * (a 2 + b 2) + δ * (a 3 + b 3))
      linear_combination ha2 + hb2
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · show m * 0 = -(α * 0 + β * 0)
      ring
    · show m * 0 = -(β * 0 + δ * 0)
      ring
  smul_mem' := by
    intro c a ha
    obtain ⟨ha1, ha2⟩ := ha
    refine ⟨?_, ?_⟩
    · show m * (c * a 0) = -(α * (c * a 2) + β * (c * a 3))
      linear_combination c * ha1
    · show m * (c * a 1) = -(β * (c * a 2) + δ * (c * a 3))
      linear_combination c * ha2

theorem mem_Ssub {m α β δ : ℤ} {w : Fin 4 → ℤ} : w ∈ Ssub m α β δ ↔ InS m α β δ w := Iff.rfl

/-- **`S` is isotropic** for `ω` (`A` is symmetric). -/
theorem om_S {m α β δ : ℤ} (hm : m ≠ 0) {a b : Fin 4 → ℤ} (ha : InS m α β δ a)
    (hb : InS m α β δ b) : om a b = 0 := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have h : m * om a b = 0 := by
    simp only [om]
    linear_combination b 2 * ha1 + b 3 * ha2 - a 2 * hb1 - a 3 * hb2
  exact (mul_eq_zero.mp h).resolve_left hm

/-- **`S` is saturated** at three. -/
theorem InS_div3 {m α β δ : ℤ} {w : Fin 4 → ℤ} (hw : InS m α β δ w)
    (h3 : ∀ i, (3 : ℤ) ∣ w i) : InS m α β δ (fun i => w i / 3) := by
  obtain ⟨h1, h2⟩ := hw
  have e : ∀ i, w i = 3 * (w i / 3) := fun i => (Int.mul_ediv_cancel' (h3 i)).symm
  refine ⟨?_, ?_⟩
  · have h : (3 : ℤ) * (m * (w 0 / 3)) = 3 * (-(α * (w 2 / 3) + β * (w 3 / 3))) := by
      linear_combination h1 - m * e 0 - α * e 2 - β * e 3
    exact mul_left_cancel₀ (by norm_num) h
  · have h : (3 : ℤ) * (m * (w 1 / 3)) = 3 * (-(β * (w 2 / 3) + δ * (w 3 / 3))) := by
      linear_combination h2 - m * e 1 - β * e 2 - δ * e 3
    exact mul_left_cancel₀ (by norm_num) h

/-- The two spanning vectors `m·(−a, −b, 1, 0)` and `m·(−b, −d, 0, 1)`. -/
def s1v (m α β : ℤ) : Fin 4 → ℤ := ![-α, -β, m, 0]

def s2v (m β δ : ℤ) : Fin 4 → ℤ := ![-β, -δ, 0, m]

theorem s1v_0 (m α β : ℤ) : s1v m α β 0 = -α := rfl
theorem s1v_1 (m α β : ℤ) : s1v m α β 1 = -β := rfl
theorem s1v_2 (m α β : ℤ) : s1v m α β 2 = m := rfl
theorem s1v_3 (m α β : ℤ) : s1v m α β 3 = 0 := rfl
theorem s2v_0 (m β δ : ℤ) : s2v m β δ 0 = -β := rfl
theorem s2v_1 (m β δ : ℤ) : s2v m β δ 1 = -δ := rfl
theorem s2v_2 (m β δ : ℤ) : s2v m β δ 2 = 0 := rfl
theorem s2v_3 (m β δ : ℤ) : s2v m β δ 3 = m := rfl

theorem s1_mem {m α β δ : ℤ} : InS m α β δ (s1v m α β) := by
  refine ⟨?_, ?_⟩
  · rw [s1v_0, s1v_2, s1v_3]; ring
  · rw [s1v_1, s1v_2, s1v_3]; ring

theorem s2_mem {m α β δ : ℤ} : InS m α β δ (s2v m β δ) := by
  refine ⟨?_, ?_⟩
  · rw [s2v_0, s2v_2, s2v_3]; ring
  · rw [s2v_1, s2v_2, s2v_3]; ring

/-- The pair of spanning vectors as members of `S`. -/
def sv (m α β δ : ℤ) : Fin 2 → Ssub m α β δ :=
  ![⟨s1v m α β, mem_Ssub.mpr s1_mem⟩, ⟨s2v m β δ, mem_Ssub.mpr s2_mem⟩]

/-- **`S` has rank at least two.** -/
theorem sv_li {m α β δ : ℤ} (hm : m ≠ 0) : LinearIndependent ℤ (sv m α β δ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h2 : g 0 * m + g 1 * 0 = 0 := by
    have e := congrArg (fun z : Ssub m α β δ => (z : Fin 4 → ℤ) 2) hg
    first
      | exact e
      | (simp [sv, s1v, s2v] at e; linarith)
  have h3 : g 0 * 0 + g 1 * m = 0 := by
    have e := congrArg (fun z : Ssub m α β δ => (z : Fin 4 → ℤ) 3) hg
    first
      | exact e
      | (simp [sv, s1v, s2v] at e; linarith)
  rw [mul_zero, add_zero] at h2
  rw [mul_zero, zero_add] at h3
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp h2).resolve_right hm
  · exact (mul_eq_zero.mp h3).resolve_right hm

/-- `ZMod 3`: a natural number below three that is divisible by three is zero. -/
theorem val_eq_zero_of_dvd {c : ZMod 3} (h : (3 : ℤ) ∣ (c.val : ℤ)) : c = 0 := by
  have hlt : c.val < 3 := ZMod.val_lt c
  have h' : c.val = 0 := by omega
  exact (ZMod.val_eq_zero c).mp h'

/-- **Saturation.** Two members of a basis of `S` stay independent modulo three. -/
theorem basis_mod3 {m α β δ : ℤ} {n : ℕ} (b : Module.Basis (Fin n) ℤ (Ssub m α β δ))
    {i0 i1 : Fin n} (h01 : i0 ≠ i1) {c1 c2 : ZMod 3}
    (hc : ∀ i : Fin 4, c1 * ((((b i0 : Ssub m α β δ) : Fin 4 → ℤ) i : ℤ) : ZMod 3) +
      c2 * ((((b i1 : Ssub m α β δ) : Fin 4 → ℤ) i : ℤ) : ZMod 3) = 0) :
    c1 = 0 ∧ c2 = 0 := by
  classical
  obtain ⟨W, hWc, hWr⟩ : ∃ W : Ssub m α β δ,
      (∀ i, (W : Fin 4 → ℤ) i = (c1.val : ℤ) * ((b i0 : Ssub m α β δ) : Fin 4 → ℤ) i +
        (c2.val : ℤ) * ((b i1 : Ssub m α β δ) : Fin 4 → ℤ) i) ∧
      b.repr W = Finsupp.single i0 (c1.val : ℤ) + Finsupp.single i1 (c2.val : ℤ) := by
    refine ⟨b.repr.symm (Finsupp.single i0 (c1.val : ℤ) + Finsupp.single i1 (c2.val : ℤ)),
      fun i => ?_, b.repr.apply_symm_apply _⟩
    rw [map_add, b.repr_symm_single, b.repr_symm_single]
    try rfl
  have h3 : ∀ i, (3 : ℤ) ∣ (W : Fin 4 → ℤ) i := by
    intro i
    have hz : (((W : Fin 4 → ℤ) i : ℤ) : ZMod 3) = 0 := by
      rw [hWc i, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hc i
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
    exact_mod_cast h
  obtain ⟨W', hW'⟩ : ∃ W' : Ssub m α β δ, W = W' + W' + W' := by
    refine ⟨⟨fun i => (W : Fin 4 → ℤ) i / 3, InS_div3 (mem_Ssub.mp W.2) h3⟩, ?_⟩
    apply Subtype.ext
    funext i
    show (W : Fin 4 → ℤ) i =
      (W : Fin 4 → ℤ) i / 3 + (W : Fin 4 → ℤ) i / 3 + (W : Fin 4 → ℤ) i / 3
    have := h3 i
    omega
  have hr : Finsupp.single i0 (c1.val : ℤ) + Finsupp.single i1 (c2.val : ℤ) =
      b.repr W' + b.repr W' + b.repr W' := by
    rw [← hWr, hW', map_add, map_add]
  have r0 := DFunLike.congr_fun hr i0
  have r1 := DFunLike.congr_fun hr i1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h01, add_zero] at r0
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Ne.symm h01), zero_add] at r1
  constructor
  · apply val_eq_zero_of_dvd
    omega
  · apply val_eq_zero_of_dvd
    omega

/-- **Lemma 12.4, the linear algebra.** Two vectors of `𝔽₃⁴` that annihilate the reduction of
`S` have `ω = 0`. -/
theorem lag3 {m α β δ : ℤ} (hm : m ≠ 0) (u v : Fin 4 → ZMod 3)
    (hu : ∀ w : Fin 4 → ℤ, InS m α β δ w → dot u (fun i => (w i : ZMod 3)) = 0)
    (hv : ∀ w : Fin 4 → ℤ, InS m α β δ w → dot v (fun i => (w i : ZMod 3)) = 0) :
    om u v = 0 := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin 4)) (Ssub m α β δ)
  have hn : 2 ≤ n := by
    have h := b.card_le_card_of_linearIndependent (sv_li (α := α) (β := β) (δ := δ) hm)
    simpa only [Fintype.card_fin] using h
  by_contra hne
  have m0 := mem_Ssub.mp (b ⟨0, by omega⟩).2
  have m1 := mem_Ssub.mp (b ⟨1, by omega⟩).2
  have hpq := congrArg (Int.cast : ℤ → ZMod 3) (om_S hm m0 m1)
  rw [om_intCast, Int.cast_zero] at hpq
  obtain ⟨c1, c2, hc, hdep⟩ := minors_dep hne (hu _ m0) (hu _ m1) (hv _ m0) (hv _ m1) hpq
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have e := congrArg Fin.val h
    simp at e
  obtain ⟨e1, e2⟩ := basis_mod3 b h01 hdep
  rcases hc with hc | hc
  · exact hc e1
  · exact hc e2

end NahmDR.Lag3
