import NahmDR.Unit22

/-!
# The cubic of Section 22.2 and its simple roots

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2. On
`D = 0` put `h = a + X`. The regular cubic centres are the roots of

  `q(h) = d(d - 1)h³ - b²(b + 2d - 1)h² + b³(2a - 1 + b)h - b³a(a - 1)`

(`qcub`), with derivative `dqcub`. `discQ a b d` is the binary cubic discriminant of `q`; it is
`b⁶ Disc(q_A)` (`discQ_eq`), a unit for a regular matrix.

* `disc_identity`: the discriminant of `c₃h³ + c₂h² + c₁h + c₀` is `A q + B q'` with `A, B`
  polynomials with integer coefficients in `c₀, …, c₃, h`. No leading coefficient is inverted,
  so degree drops are covered.
* `simple_root`: in `ℂ₇`, if the coefficients and `h` are integral, the discriminant is a unit
  and `q(h)` is small, then `q'(h)` is a unit.
-/

noncomputable section

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra

namespace NahmDR.Cubic22

/-! ## Definitions and the identity -/

section Alg

variable {R : Type*} [CommRing R]

/-- The cubic `q(h)` of Section 22.2. -/
def qcub (a b d h : R) : R :=
  d * (d - 1) * h ^ 3 - b ^ 2 * (b + 2 * d - 1) * h ^ 2 + b ^ 3 * (2 * a - 1 + b) * h -
    b ^ 3 * (a * (a - 1))

/-- `q'(h)`. -/
def dqcub (a b d h : R) : R :=
  3 * (d * (d - 1)) * h ^ 2 - 2 * (b ^ 2 * (b + 2 * d - 1)) * h + b ^ 3 * (2 * a - 1 + b)

/-- The binary cubic discriminant of `c₃h³ + c₂h² + c₁h + c₀`. -/
def disc4 (c3 c2 c1 c0 : R) : R :=
  c2 * c2 * c1 * c1 - 4 * c3 * c1 ^ 3 - 4 * c2 ^ 3 * c0 - 27 * c3 * c3 * c0 * c0 +
    18 * c3 * c2 * c1 * c0

/-- The cofactor of `q`. -/
def discA (c3 c2 c1 c0 h : R) : R :=
  -(27 * (c0 * c3 ^ 2)) + 15 * (c1 * c2 * c3) - 4 * c2 ^ 3 +
    (18 * (c1 * c3 ^ 2) - 6 * (c2 ^ 2 * c3)) * h

/-- The cofactor of `q'`. -/
def discB (c3 c2 c1 c0 h : R) : R :=
  3 * (c0 * c2 * c3) - 4 * (c1 ^ 2 * c3) + c1 * c2 ^ 2 +
      (9 * (c0 * c3 ^ 2) - 7 * (c1 * c2 * c3) + 2 * c2 ^ 3) * h +
    (2 * (c2 ^ 2 * c3) - 6 * (c1 * c3 ^ 2)) * h ^ 2

/-- **The discriminant lies in the ideal of `q` and `q'`**, with integer cofactors. -/
theorem disc_identity (c3 c2 c1 c0 h : R) :
    disc4 c3 c2 c1 c0 =
      discA c3 c2 c1 c0 h * (c3 * h ^ 3 + c2 * h ^ 2 + c1 * h + c0) +
        discB c3 c2 c1 c0 h * (3 * c3 * h ^ 2 + 2 * c2 * h + c1) := by
  unfold disc4 discA discB
  ring

/-- The coefficients of `q`. -/
def k3 (d : R) : R := d * (d - 1)

def k2 (b d : R) : R := -(b ^ 2 * (b + 2 * d - 1))

def k1 (a b : R) : R := b ^ 3 * (2 * a - 1 + b)

def k0 (a b : R) : R := -(b ^ 3 * (a * (a - 1)))

theorem qcub_eq (a b d h : R) :
    qcub a b d h = k3 d * h ^ 3 + k2 b d * h ^ 2 + k1 a b * h + k0 a b := by
  unfold qcub k3 k2 k1 k0
  ring

theorem dqcub_eq (a b d h : R) :
    dqcub a b d h = 3 * k3 d * h ^ 2 + 2 * k2 b d * h + k1 a b := by
  unfold dqcub k3 k2 k1
  ring

/-- The discriminant of `q`. -/
def discQ (a b d : R) : R := disc4 (k3 d) (k2 b d) (k1 a b) (k0 a b)

/-- `Disc(q) = A q + B q'`. -/
theorem discQ_identity (a b d h : R) :
    discQ a b d =
      discA (k3 d) (k2 b d) (k1 a b) (k0 a b) h * qcub a b d h +
        discB (k3 d) (k2 b d) (k1 a b) (k0 a b) h * dqcub a b d h := by
  rw [qcub_eq, dqcub_eq, discQ]
  exact disc_identity _ _ _ _ h

/-- `Disc(q) = b⁶ Disc(q_A)`, with `q_A(z) = d(d-1)z³ + b(b+2d-1)z² + b(2a-1+b)z + a(a-1)`. -/
theorem discQ_eq (a b d : R) :
    discQ a b d =
      b ^ 6 * disc4 (d * (d - 1)) (b * (b + 2 * d - 1)) (b * (2 * a - 1 + b)) (a * (a - 1)) := by
  unfold discQ disc4 k3 k2 k1 k0
  ring

/-- Ring homomorphisms commute with `q`. -/
theorem map_qcub {S : Type*} [CommRing S] (φ : R →+* S) (a b d h : R) :
    φ (qcub a b d h) = qcub (φ a) (φ b) (φ d) (φ h) := by
  simp only [qcub, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]

theorem map_dqcub {S : Type*} [CommRing S] (φ : R →+* S) (a b d h : R) :
    φ (dqcub a b d h) = dqcub (φ a) (φ b) (φ d) (φ h) := by
  simp only [dqcub, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]

theorem map_discQ {S : Type*} [CommRing S] (φ : R →+* S) (a b d : R) :
    φ (discQ a b d) = discQ (φ a) (φ b) (φ d) := by
  simp only [discQ, disc4, k3, k2, k1, k0, map_sub, map_add, map_mul, map_pow, map_neg, map_one,
    map_ofNat]

end Alg

/-! ## Norms in `ℂ₇` -/

theorem i_add {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := nle_add hx hy

theorem i_neg {x : C7} (hx : ‖x‖ ≤ 1) : ‖-x‖ ≤ 1 := by rwa [norm_neg]

theorem i_sub {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact i_add hx (i_neg hy)

theorem i_mul {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ hx (norm_nonneg _) hy

theorem i_pow {x : C7} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem i_one : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one

theorem n2 : ‖(2 : C7)‖ ≤ 1 := by simpa using norm_nat_le 2

theorem n3 : ‖(3 : C7)‖ ≤ 1 := by simpa using norm_nat_le 3

theorem n4 : ‖(4 : C7)‖ ≤ 1 := by simpa using norm_nat_le 4

theorem n6 : ‖(6 : C7)‖ ≤ 1 := by simpa using norm_nat_le 6

theorem n7 : ‖(7 : C7)‖ ≤ 1 := by simpa using norm_nat_le 7

theorem n9 : ‖(9 : C7)‖ ≤ 1 := by simpa using norm_nat_le 9

theorem n15 : ‖(15 : C7)‖ ≤ 1 := by simpa using norm_nat_le 15

theorem n18 : ‖(18 : C7)‖ ≤ 1 := by simpa using norm_nat_le 18

theorem n27 : ‖(27 : C7)‖ ≤ 1 := by simpa using norm_nat_le 27

/-- The cofactor `A` is integral. -/
theorem norm_discA {c3 c2 c1 c0 h : C7} (i3 : ‖c3‖ ≤ 1) (i2 : ‖c2‖ ≤ 1) (i1 : ‖c1‖ ≤ 1)
    (i0 : ‖c0‖ ≤ 1) (ih : ‖h‖ ≤ 1) : ‖discA c3 c2 c1 c0 h‖ ≤ 1 := by
  unfold discA
  exact i_add
    (i_sub
      (i_add (i_neg (i_mul n27 (i_mul i0 (i_pow i3 2)))) (i_mul n15 (i_mul (i_mul i1 i2) i3)))
      (i_mul n4 (i_pow i2 3)))
    (i_mul (i_sub (i_mul n18 (i_mul i1 (i_pow i3 2))) (i_mul n6 (i_mul (i_pow i2 2) i3))) ih)

/-- The cofactor `B` is integral. -/
theorem norm_discB {c3 c2 c1 c0 h : C7} (i3 : ‖c3‖ ≤ 1) (i2 : ‖c2‖ ≤ 1) (i1 : ‖c1‖ ≤ 1)
    (i0 : ‖c0‖ ≤ 1) (ih : ‖h‖ ≤ 1) : ‖discB c3 c2 c1 c0 h‖ ≤ 1 := by
  unfold discB
  exact i_add
    (i_add
      (i_add
        (i_sub (i_mul n3 (i_mul (i_mul i0 i2) i3)) (i_mul n4 (i_mul (i_pow i1 2) i3)))
        (i_mul i1 (i_pow i2 2)))
      (i_mul
        (i_add
          (i_sub (i_mul n9 (i_mul i0 (i_pow i3 2))) (i_mul n7 (i_mul (i_mul i1 i2) i3)))
          (i_mul n2 (i_pow i2 3)))
        ih))
    (i_mul (i_sub (i_mul n2 (i_mul (i_pow i2 2) i3)) (i_mul n6 (i_mul i1 (i_pow i3 2))))
      (i_pow ih 2))

/-- **Simple roots.** If the discriminant is a unit and `q(h)` is small, `q'(h)` is a unit. -/
theorem simple_root {c3 c2 c1 c0 h : C7} (i3 : ‖c3‖ ≤ 1) (i2 : ‖c2‖ ≤ 1) (i1 : ‖c1‖ ≤ 1)
    (i0 : ‖c0‖ ≤ 1) (ih : ‖h‖ ≤ 1) (hd : ‖disc4 c3 c2 c1 c0‖ = 1)
    (hq : ‖c3 * h ^ 3 + c2 * h ^ 2 + c1 * h + c0‖ < 1) :
    ‖3 * c3 * h ^ 2 + 2 * c2 * h + c1‖ = 1 := by
  have iq' : ‖3 * c3 * h ^ 2 + 2 * c2 * h + c1‖ ≤ 1 :=
    i_add (i_add (i_mul (i_mul n3 i3) (i_pow ih 2)) (i_mul (i_mul n2 i2) ih)) i1
  by_contra hne
  have hlt : ‖3 * c3 * h ^ 2 + 2 * c2 * h + c1‖ < 1 := lt_of_le_of_ne iq' hne
  have hA : ‖discA c3 c2 c1 c0 h * (c3 * h ^ 3 + c2 * h ^ 2 + c1 * h + c0)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (norm_discA i3 i2 i1 i0 ih)) hq
  have hB : ‖discB c3 c2 c1 c0 h * (3 * c3 * h ^ 2 + 2 * c2 * h + c1)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (norm_discB i3 i2 i1 i0 ih)) hlt
  have h1 := nlt_add hA hB
  rw [← disc_identity, hd] at h1
  exact lt_irrefl _ h1

/-- The coefficients of `q` are integral. -/
theorem norm_k {a b d : C7} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1) :
    ‖k3 d‖ ≤ 1 ∧ ‖k2 b d‖ ≤ 1 ∧ ‖k1 a b‖ ≤ 1 ∧ ‖k0 a b‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold k3
    exact i_mul id (i_sub id i_one)
  · unfold k2
    exact i_neg (i_mul (i_pow ib 2) (i_sub (i_add ib (i_mul n2 id)) i_one))
  · unfold k1
    exact i_mul (i_pow ib 3) (i_add (i_sub (i_mul n2 ia) i_one) ib)
  · unfold k0
    exact i_neg (i_mul (i_pow ib 3) (i_mul ia (i_sub ia i_one)))

/-- `q(h)` and `q'(h)` are integral. -/
theorem norm_qcub {a b d h : C7} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1) (ih : ‖h‖ ≤ 1) :
    ‖qcub a b d h‖ ≤ 1 ∧ ‖dqcub a b d h‖ ≤ 1 := by
  obtain ⟨i3, i2, i1, i0⟩ := norm_k ia ib id
  refine ⟨?_, ?_⟩
  · rw [qcub_eq]
    exact i_add (i_add (i_add (i_mul i3 (i_pow ih 3)) (i_mul i2 (i_pow ih 2))) (i_mul i1 ih)) i0
  · rw [dqcub_eq]
    exact i_add (i_add (i_mul (i_mul n3 i3) (i_pow ih 2)) (i_mul (i_mul n2 i2) ih)) i1

/-- **The roots of `q` are simple** when its discriminant is a unit. -/
theorem simple_root_q {a b d h : C7} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1)
    (ih : ‖h‖ ≤ 1) (hd : ‖discQ a b d‖ = 1) (hq : ‖qcub a b d h‖ < 1) :
    ‖dqcub a b d h‖ = 1 := by
  obtain ⟨i3, i2, i1, i0⟩ := norm_k ia ib id
  rw [qcub_eq] at hq
  rw [dqcub_eq]
  exact simple_root i3 i2 i1 i0 ih hd hq

end NahmDR.Cubic22
