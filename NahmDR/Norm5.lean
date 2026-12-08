import NahmDR.Norm5Data

/-!
# The norm test of the whole-field assembly

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.6.
Algebra over a domain `F` that receives `𝔽₇` (the residue ring of the unit disc of `ℂ₇`).

* `vieta`, `four_roots`: a cubic `c₃z³ + c₂z² + c₁z + c₀` with three distinct roots has the
  coefficients given by the symmetric functions; with four distinct roots it is zero.
* `count5`: the places over `7` are indexed by `ι`, with the residue `hb i` of `h = a + X`. The
  nonsoft places `N` have distinct residues, roots of the cubic; the soft places `S` have one
  residue, and there are at most three of them, at most two if the soft residue is not a root.
  If there are five places, three of them carry the three roots and the two others are soft.
* `norm5`: in that configuration the norms of `X, 1 + X, Y, 1 + Y` cannot all be `±1`
  (the check `norm5Chk`).
-/

open NahmDR.Cen22 (regular)

open NahmDR.Cubic22 (k3 k2 k1 k0 discQ disc4)

namespace NahmDR.Norm5

/-! ## Residues modulo seven -/

theorem zmod_cast (z : ZMod 7) : ∃ n : ℕ, n < 7 ∧ (n : ZMod 7) = z :=
  ⟨z.val, ZMod.val_lt z, ZMod.natCast_zmod_val z⟩

theorem mem_sgns {e : ZMod 7} (h : e = 1 ∨ e = -1) : e ∈ sgns := by
  unfold sgns
  rw [List.mem_cons, List.mem_singleton]
  exact h

/-- A regular residue matrix: `b ≠ 0` and the discriminant of the cubic is not zero. -/
theorem reg_fact {a b d : ZMod 7} (hreg : regular a b d = true) : b ≠ 0 ∧ discQ a b d ≠ 0 := by
  obtain ⟨a0, ha0, rfl⟩ := zmod_cast a
  obtain ⟨b0, hb0, rfl⟩ := zmod_cast b
  obtain ⟨d0, hd0, rfl⟩ := zmod_cast d
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp regChk_ok a0
    (List.mem_range.mpr ha0)) b0 (List.mem_range.mpr hb0)) d0 (List.mem_range.mpr hd0)
  have h' : (!regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ||
      (decide ((b0 : ZMod 7) ≠ 0) &&
        decide (discQ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ≠ 0))) = true := h
  rw [hreg, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  exact ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩

/-- **The norm test.** -/
theorem norm5_fact {a b d s e1 e2 e3 e4 : ZMod 7} (hreg : regular a b d = true)
    (hk : k3 d ≠ 0) (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1) (h3 : e3 = 1 ∨ e3 = -1)
    (h4 : e4 = 1 ∨ e4 = -1) (c1 : Gc a b d s 1 (-a) = k3 d * e1)
    (c2 : Gc a b d s 1 (1 - a) = k3 d * e2)
    (c3 : Gc a b d s (-d) (b ^ 2) = Gc a b d s 1 0 * e3)
    (c4 : Gc a b d s (1 - d) (b ^ 2) = Gc a b d s 1 0 * e4) : False := by
  obtain ⟨a0, ha0, rfl⟩ := zmod_cast a
  obtain ⟨b0, hb0, rfl⟩ := zmod_cast b
  obtain ⟨d0, hd0, rfl⟩ := zmod_cast d
  obtain ⟨s0, hs0, rfl⟩ := zmod_cast s
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp norm5Chk_ok a0 (List.mem_range.mpr ha0)) b0 (List.mem_range.mpr hb0))
    d0 (List.mem_range.mpr hd0)) s0 (List.mem_range.mpr hs0)
  have h' : (!regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ||
      decide (k3 (d0 : ZMod 7) = 0) ||
      sgns.all fun e1 => sgns.all fun e2 => sgns.all fun e3 => sgns.all fun e4 =>
        !normOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (s0 : ZMod 7) e1 e2 e3 e4) = true := h
  rw [hreg, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h'
  rcases h' with hk0 | hall
  · exact hk (of_decide_eq_true hk0)
  · have hn := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hall e1 (mem_sgns h1)) e2 (mem_sgns h2)) e3 (mem_sgns h3)) e4
      (mem_sgns h4)
    have hn' : (!normOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (s0 : ZMod 7)
        e1 e2 e3 e4) = true := hn
    have hok : normOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (s0 : ZMod 7) e1 e2 e3 e4 =
        true := by
      unfold normOK
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨⟨decide_eq_true c1, decide_eq_true c2⟩, decide_eq_true c3⟩, decide_eq_true c4⟩
    rw [hok, Bool.not_true] at hn'
    exact Bool.false_ne_true hn'

/-! ## Cubics over a domain -/

section Dom

variable {F : Type*} [CommRing F] [IsDomain F]

/-- **Three distinct roots of a cubic** give its coefficients. -/
theorem vieta {c3 c2 c1 c0 h1 h2 h3 : F} (r1 : c3 * h1 ^ 3 + c2 * h1 ^ 2 + c1 * h1 + c0 = 0)
    (r2 : c3 * h2 ^ 3 + c2 * h2 ^ 2 + c1 * h2 + c0 = 0)
    (r3 : c3 * h3 ^ 3 + c2 * h3 ^ 2 + c1 * h3 + c0 = 0) (n12 : h1 ≠ h2) (n13 : h1 ≠ h3)
    (n23 : h2 ≠ h3) :
    c2 = -(c3 * (h1 + h2 + h3)) ∧ c1 = c3 * (h1 * h2 + h1 * h3 + h2 * h3) ∧
      c0 = -(c3 * (h1 * h2 * h3)) := by
  have A12 : c3 * (h1 ^ 2 + h1 * h2 + h2 ^ 2) + c2 * (h1 + h2) + c1 = 0 := by
    have e : (h1 - h2) * (c3 * (h1 ^ 2 + h1 * h2 + h2 ^ 2) + c2 * (h1 + h2) + c1) = 0 := by
      linear_combination r1 - r2
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (sub_eq_zero.mp h) n12
    · exact h
  have A13 : c3 * (h1 ^ 2 + h1 * h3 + h3 ^ 2) + c2 * (h1 + h3) + c1 = 0 := by
    have e : (h1 - h3) * (c3 * (h1 ^ 2 + h1 * h3 + h3 ^ 2) + c2 * (h1 + h3) + c1) = 0 := by
      linear_combination r1 - r3
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (sub_eq_zero.mp h) n13
    · exact h
  have B : c3 * (h1 + h2 + h3) + c2 = 0 := by
    have e : (h2 - h3) * (c3 * (h1 + h2 + h3) + c2) = 0 := by linear_combination A12 - A13
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (sub_eq_zero.mp h) n23
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination B
  · linear_combination A12 - (h1 + h2) * B
  · linear_combination r1 - h1 ^ 2 * B - h1 * (A12 - (h1 + h2) * B)

/-- **Four distinct roots**: the cubic is zero. -/
theorem four_roots {c3 c2 c1 c0 h1 h2 h3 h4 : F}
    (r1 : c3 * h1 ^ 3 + c2 * h1 ^ 2 + c1 * h1 + c0 = 0)
    (r2 : c3 * h2 ^ 3 + c2 * h2 ^ 2 + c1 * h2 + c0 = 0)
    (r3 : c3 * h3 ^ 3 + c2 * h3 ^ 2 + c1 * h3 + c0 = 0)
    (r4 : c3 * h4 ^ 3 + c2 * h4 ^ 2 + c1 * h4 + c0 = 0) (n12 : h1 ≠ h2) (n13 : h1 ≠ h3)
    (n14 : h1 ≠ h4) (n23 : h2 ≠ h3) (n24 : h2 ≠ h4) (n34 : h3 ≠ h4) :
    c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  obtain ⟨v2, v1, v0⟩ := vieta r1 r2 r3 n12 n13 n23
  obtain ⟨w2, -, -⟩ := vieta r1 r2 r4 n12 n14 n24
  have hc3 : c3 = 0 := by
    have e : c3 * (h3 - h4) = 0 := by linear_combination v2 - w2
    rcases mul_eq_zero.mp e with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) n34
  refine ⟨hc3, ?_, ?_, ?_⟩
  · rw [v2, hc3, zero_mul, neg_zero]
  · rw [v1, hc3, zero_mul]
  · rw [v0, hc3, zero_mul, neg_zero]

/-! ## Five places -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Five places**: three of them carry the three roots of the cubic and the two others are
soft. -/
theorem count5 {c3 c2 c1 c0 : F} (hc : ¬(c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0)) (hb : ι → F)
    (N S : Finset ι) (hcov : ∀ i, i ∈ N ∨ i ∈ S)
    (hroot : ∀ i ∈ N, c3 * hb i ^ 3 + c2 * hb i ^ 2 + c1 * hb i + c0 = 0)
    (hinj : ∀ i ∈ N, ∀ j ∈ N, hb i = hb j → i = j)
    (hne : ∀ i ∈ N, ∀ j ∈ S, hb i ≠ hb j) (hS : ∀ i ∈ S, ∀ j ∈ S, hb i = hb j)
    (hS3 : S.card ≤ 3)
    (hS2 : ∀ j ∈ S, c3 * hb j ^ 3 + c2 * hb j ^ 2 + c1 * hb j + c0 ≠ 0 → S.card ≤ 2)
    (h5 : 5 ≤ Fintype.card ι) :
    ∃ T : Finset ι, ∃ j ∈ S, T.card = 3 ∧ Tᶜ.card = 2 ∧
      (∀ i ∈ T, c3 * hb i ^ 3 + c2 * hb i ^ 2 + c1 * hb i + c0 = 0) ∧
      (∀ i ∈ T, ∀ i' ∈ T, hb i = hb i' → i = i') ∧ ∀ i ∈ Tᶜ, hb i = hb j := by
  have hcard : Fintype.card ι ≤ N.card + S.card := by
    have hsub : (Finset.univ : Finset ι) ⊆ N ∪ S := by
      intro i _
      rcases hcov i with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    exact le_trans h1 (Finset.card_union_le N S)
  have hN3 : N.card ≤ 3 := by
    by_contra hcon
    have h4 : 3 < N.card := not_le.mp hcon
    obtain ⟨i1, i2, i3, i4, m1, m2, m3, m4, n12, n13, n14, n23, n24, n34⟩ :=
      Finset.three_lt_card_iff.mp h4
    exact hc (four_roots (hroot i1 m1) (hroot i2 m2) (hroot i3 m3) (hroot i4 m4)
      (fun e => n12 (hinj i1 m1 i2 m2 e)) (fun e => n13 (hinj i1 m1 i3 m3 e))
      (fun e => n14 (hinj i1 m1 i4 m4 e)) (fun e => n23 (hinj i2 m2 i3 m3 e))
      (fun e => n24 (hinj i2 m2 i4 m4 e)) (fun e => n34 (hinj i3 m3 i4 m4 e)))
  have hSpos : 0 < S.card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hSpos
  have hjN : j ∉ N := fun h => hne j h j hj rfl
  by_cases hq : c3 * hb j ^ 3 + c2 * hb j ^ 2 + c1 * hb j + c0 = 0
  · -- the soft residue is a root: two nonsoft places and three soft places
    have hN2 : N.card ≤ 2 := by
      by_contra hcon
      have h3 : 2 < N.card := not_le.mp hcon
      obtain ⟨i1, i2, i3, m1, m2, m3, n12, n13, n23⟩ := Finset.two_lt_card_iff.mp h3
      exact hc (four_roots (hroot i1 m1) (hroot i2 m2) (hroot i3 m3) hq
        (fun e => n12 (hinj i1 m1 i2 m2 e)) (fun e => n13 (hinj i1 m1 i3 m3 e))
        (hne i1 m1 j hj) (fun e => n23 (hinj i2 m2 i3 m3 e)) (hne i2 m2 j hj)
        (hne i3 m3 j hj))
    have eN : N.card = 2 := by omega
    have ecard : Fintype.card ι = 5 := by omega
    have eins : (insert j N).card = N.card + 1 := Finset.card_insert_of_notMem hjN
    refine ⟨insert j N, j, hj, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · have hcm := Finset.card_compl (insert j N)
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h]
        exact hq
      · exact hroot i h
    · intro i hi i' hi' e
      rcases Finset.mem_insert.mp hi with h | h
      · rcases Finset.mem_insert.mp hi' with h' | h'
        · rw [h, h']
        · exfalso
          rw [h] at e
          exact hne i' h' j hj e.symm
      · rcases Finset.mem_insert.mp hi' with h' | h'
        · exfalso
          rw [h'] at e
          exact hne i h j hj e
        · exact hinj i h i' h' e
    · intro i hi
      have hi' : i ∉ insert j N := Finset.mem_compl.mp hi
      have hiN : i ∉ N := fun h => hi' (Finset.mem_insert_of_mem h)
      rcases hcov i with h | h
      · exact absurd h hiN
      · exact hS i h j hj
  · -- the soft residue is not a root: three nonsoft places and two soft places
    have hS2' : S.card ≤ 2 := hS2 j hj hq
    have eN : N.card = 3 := by omega
    have ecard : Fintype.card ι = 5 := by omega
    refine ⟨N, j, hj, eN, ?_, hroot, hinj, ?_⟩
    · have hcm := Finset.card_compl N
      omega
    · intro i hi
      have hiN : i ∉ N := Finset.mem_compl.mp hi
      rcases hcov i with h | h
      · exact absurd h hiN
      · exact hS i h j hj

/-- A sign of `F` comes from `𝔽₇`. -/
theorem sgn_lift (φ : ZMod 7 →+* F) {p : F} (h : p = 1 ∨ p = -1) :
    ∃ e : ZMod 7, (e = 1 ∨ e = -1) ∧ φ e = p := by
  rcases h with h | h
  · exact ⟨1, Or.inl rfl, by rw [map_one, h]⟩
  · exact ⟨-1, Or.inr rfl, by rw [map_neg, map_one, h]⟩

/-- **The norm test in the configuration of degree five.** The residues `hb` of `h = a + X` at
the five places are the three roots of the cubic (on `T`) and twice the soft residue `φ s`; the
residues of `X, Y` are `Xb = hb - a` and `Yb` with `hb (d + Yb) = b²`. The four norms cannot all
be `±1`. -/
theorem norm5 (φ : ZMod 7 →+* F) (hφ : Function.Injective φ) {a b d s : ZMod 7}
    (hreg : regular a b d = true) (hb Xb Yb : ι → F) (hX : ∀ i, Xb i = hb i - φ a)
    (hD : ∀ i, hb i * (φ d + Yb i) = φ b ^ 2) (T : Finset ι) (hT : T.card = 3)
    (hTc : Tᶜ.card = 2)
    (hroot : ∀ i ∈ T, k3 (φ d) * hb i ^ 3 + k2 (φ b) (φ d) * hb i ^ 2 +
      k1 (φ a) (φ b) * hb i + k0 (φ a) (φ b) = 0)
    (hinj : ∀ i ∈ T, ∀ i' ∈ T, hb i = hb i' → i = i') (hsoft : ∀ i ∈ Tᶜ, hb i = φ s)
    (n1 : ∏ i, Xb i = 1 ∨ ∏ i, Xb i = -1)
    (n2 : ∏ i, (1 + Xb i) = 1 ∨ ∏ i, (1 + Xb i) = -1)
    (n3 : ∏ i, Yb i = 1 ∨ ∏ i, Yb i = -1)
    (n4 : ∏ i, (1 + Yb i) = 1 ∨ ∏ i, (1 + Yb i) = -1) : False := by
  obtain ⟨-, hdisc⟩ := reg_fact hreg
  obtain ⟨i1, i2, i3, n12, n13, n23, hTe⟩ := Finset.card_eq_three.mp hT
  have m1 : i1 ∈ T := by
    rw [hTe]
    simp
  have m2 : i2 ∈ T := by
    rw [hTe]
    simp
  have m3 : i3 ∈ T := by
    rw [hTe]
    simp
  obtain ⟨v2, v1, v0⟩ := vieta (hroot i1 m1) (hroot i2 m2) (hroot i3 m3)
    (fun e => n12 (hinj i1 m1 i2 m2 e)) (fun e => n13 (hinj i1 m1 i3 m3 e))
    (fun e => n23 (hinj i2 m2 i3 m3 e))
  -- the leading coefficient is not zero
  have hk : k3 d ≠ 0 := by
    intro h0
    have hk3 : k3 (φ d) = 0 := by rw [← map_k3 φ d, h0, map_zero]
    have z2 : k2 (φ b) (φ d) = 0 := by rw [v2, hk3, zero_mul, neg_zero]
    have z1 : k1 (φ a) (φ b) = 0 := by rw [v1, hk3, zero_mul]
    have z0 : k0 (φ a) (φ b) = 0 := by rw [v0, hk3, zero_mul, neg_zero]
    have hd0 : discQ (φ a) (φ b) (φ d) = 0 := by
      unfold discQ disc4
      rw [hk3, z2, z1, z0]
      ring
    rw [← Cubic22.map_discQ φ a b d] at hd0
    exact hdisc (hφ (hd0.trans (map_zero φ).symm))
  -- the product over the five places
  have key : ∀ l m : F,
      k3 (φ d) * ∏ i, (l * hb i + m) = Gc (φ a) (φ b) (φ d) (φ s) l m := by
    intro l m
    have e1 : ∏ i, (l * hb i + m) = (∏ i ∈ T, (l * hb i + m)) * ∏ i ∈ Tᶜ, (l * hb i + m) :=
      (Finset.prod_mul_prod_compl T fun i => l * hb i + m).symm
    have c : ∏ i ∈ Tᶜ, (l * hb i + m) = ∏ _i ∈ Tᶜ, (l * φ s + m) :=
      Finset.prod_congr rfl fun i hi => by rw [hsoft i hi]
    have e2 : ∏ i ∈ Tᶜ, (l * hb i + m) = (l * φ s + m) ^ 2 := by
      rw [c, Finset.prod_const, hTc]
    have e3 : ∏ i ∈ T, (l * hb i + m) =
        (l * hb i1 + m) * ((l * hb i2 + m) * (l * hb i3 + m)) := by
      have h23 : i2 ∉ ({i3} : Finset ι) := by simp [n23]
      have h123 : i1 ∉ ({i2, i3} : Finset ι) := by simp [n12, n13]
      rw [hTe, Finset.prod_insert h123, Finset.prod_insert h23, Finset.prod_singleton]
    rw [e1, e2, e3]
    unfold Gc Qs
    linear_combination ((l * φ s + m) ^ 2 * (m ^ 2 * l)) * v2 -
      ((l * φ s + m) ^ 2 * (m * l ^ 2)) * v1 + ((l * φ s + m) ^ 2 * l ^ 3) * v0
  -- the four norms
  have p1 : ∏ i, (1 * hb i + -φ a) = ∏ i, Xb i :=
    Finset.prod_congr rfl fun i _ => by
      rw [hX i]
      ring
  have p2 : ∏ i, (1 * hb i + (1 - φ a)) = ∏ i, (1 + Xb i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [hX i]
      ring
  have p3 : ∏ i, (-φ d * hb i + φ b ^ 2) = (∏ i, (1 * hb i + 0)) * ∏ i, Yb i := by
    have c : ∏ i, (-φ d * hb i + φ b ^ 2) = ∏ i, (1 * hb i + 0) * Yb i :=
      Finset.prod_congr rfl fun i _ => by linear_combination (-1 : F) * hD i
    rw [c, Finset.prod_mul_distrib]
  have p4 : ∏ i, ((1 - φ d) * hb i + φ b ^ 2) =
      (∏ i, (1 * hb i + 0)) * ∏ i, (1 + Yb i) := by
    have c : ∏ i, ((1 - φ d) * hb i + φ b ^ 2) = ∏ i, (1 * hb i + 0) * (1 + Yb i) :=
      Finset.prod_congr rfl fun i _ => by linear_combination (-1 : F) * hD i
    rw [c, Finset.prod_mul_distrib]
  have g1 : Gc (φ a) (φ b) (φ d) (φ s) 1 (-φ a) = k3 (φ d) * ∏ i, Xb i := by
    rw [← key 1 (-φ a), p1]
  have g2 : Gc (φ a) (φ b) (φ d) (φ s) 1 (1 - φ a) = k3 (φ d) * ∏ i, (1 + Xb i) := by
    rw [← key 1 (1 - φ a), p2]
  have g3 : Gc (φ a) (φ b) (φ d) (φ s) (-φ d) (φ b ^ 2) =
      Gc (φ a) (φ b) (φ d) (φ s) 1 0 * ∏ i, Yb i := by
    rw [← key (-φ d) (φ b ^ 2), ← key 1 0, p3, mul_assoc]
  have g4 : Gc (φ a) (φ b) (φ d) (φ s) (1 - φ d) (φ b ^ 2) =
      Gc (φ a) (φ b) (φ d) (φ s) 1 0 * ∏ i, (1 + Yb i) := by
    rw [← key (1 - φ d) (φ b ^ 2), ← key 1 0, p4, mul_assoc]
  obtain ⟨e1, s1, f1⟩ := sgn_lift φ n1
  obtain ⟨e2, s2, f2⟩ := sgn_lift φ n2
  obtain ⟨e3, s3, f3⟩ := sgn_lift φ n3
  obtain ⟨e4, s4, f4⟩ := sgn_lift φ n4
  have t1 : Gc a b d s 1 (-a) = k3 d * e1 := by
    apply hφ
    rw [map_Gc, map_mul, map_k3, map_one, map_neg, f1]
    exact g1
  have t2 : Gc a b d s 1 (1 - a) = k3 d * e2 := by
    apply hφ
    rw [map_Gc, map_mul, map_k3, map_sub, map_one, f2]
    exact g2
  have t3 : Gc a b d s (-d) (b ^ 2) = Gc a b d s 1 0 * e3 := by
    apply hφ
    rw [map_mul, map_Gc, map_Gc, map_neg, map_pow, map_one, map_zero, f3]
    exact g3
  have t4 : Gc a b d s (1 - d) (b ^ 2) = Gc a b d s 1 0 * e4 := by
    apply hφ
    rw [map_mul, map_Gc, map_Gc, map_sub, map_pow, map_one, map_zero, f4]
    exact g4
  exact norm5_fact hreg hk s1 s2 s3 s4 t1 t2 t3 t4

end Dom

end NahmDR.Norm5
