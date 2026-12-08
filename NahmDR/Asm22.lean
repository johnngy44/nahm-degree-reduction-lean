import NahmDR.Iface22Pt
import NahmDR.Bdry22
import NahmDR.Soft22
import NahmDR.Lemma223
import NahmDR.Res22
import NahmDR.Norm5

/-!
# The whole-field assembly for regular shift poles

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.6. The
places over `7` of the field are a finite family of points `(x, y)` of `ℂ₇²`, all of which have
`x, 1 - x, y, 1 - y` units, satisfy the Nahm equations and `λ₁ = r`, `λ₂ = … = λ₅ = 0`. Write
`X = x/(1 - x)`, `Y = y/(1 - y)`, `h = a + X`, `D = (a + X)(d + Y) - b²`, and `(u, v) = θ(B, C)`.

* A place with `D` a unit: there is at most one (Lemma 22.3, a hypothesis here).
* A place with `D` small is *soft* if `bu ≡ hv` and *nonsoft* otherwise.
  A nonsoft place has `v(D) = k`, `q(h) ≡ 0`, `v(r) = -3k` (`nonsoft_iface`: Lemma 22.2 and the
  shallow and interface places), it is determined by the residue of `h`, and its existence
  excludes the places with `D` a unit (`unit_excl`).
* The soft places have the same residues; there are at most three of them, and at most two if
  `q(h)` is a unit there (`Soft22.soft_core`).

So there are at most five places, and five only if the residues of `h` are the three roots of
the cubic and twice the soft residue; then the norms of `X, 1 + X, Y, 1 + Y` are not all `±1`
(`Norm5.norm5`). Hence at most four places: `core_le_four`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22 NahmDR.Iface22 NahmDR.Bdry22 NahmDR.Res22

open NahmDR.Cubic22 (qcub dqcub discQ k3 k2 k1 k0)

namespace NahmDR.Asm22

/-! ## A place with a small determinant -/

theorem Psi_zero {a b d B C X Y : C7} {j : ℕ} (h : lam a b d B C X Y j = 0) :
    Psi a b d B C X Y j = 0 := by
  unfold Psi
  rw [h, mul_zero]

theorem Psi_one {a b d B C r X Y : C7} (h : lam a b d B C X Y 1 = r) :
    Psi a b d B C X Y 1 = hessDet a b d X Y ^ 3 * r := by
  subst h
  rfl

theorem mem234 {j : ℕ} (hj : j ∈ [2, 3, 4]) : j ∈ [2, 3, 4, 5] := by
  have hc : j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
  rcases hc with h | h | h <;> simp [h]

/-- **A nonsoft place with a small determinant** lies on the interface `v(D) = k`: it is cubic,
and `v(r) = -3k`. -/
theorem nonsoft_iface {a b d B C θ r X Y : C7} {β : ℝ} (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1)
    (id : ‖d‖ ≤ 1) (hdisc : ‖discQ a b d‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1)
    (hD0 : hessDet a b d X Y ≠ 0) (sD : ‖hessDet a b d X Y‖ < 1)
    (h1 : lam a b d B C X Y 1 = r) (hl : ∀ j ∈ [2, 3, 4], lam a b d B C X Y j = 0)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) : IfaceFacts a b d B C θ r X Y := by
  have uh : ‖a + X‖ = 1 := unit_h ia ub id (le_of_eq uX) iY sD
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have hP : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0 := fun j hj => Psi_zero (hl j hj)
  have hP23 : ∀ j ∈ [2, 3], Psi a b d B C X Y j = 0 := by
    intro j hj
    have hc : j = 2 ∨ j = 3 := by simpa using hj
    rcases hc with h | h
    · exact hP j (by simp [h])
    · exact hP j (by simp [h])
  rcases lt_trichotomy (‖hessDet a b d X Y‖ * β) 1 with hlt | heq | hgt
  · exact (deep_chart7 ub uh uX uX1 iY hD0 hβ hθ hB hC hS hlt (hreg_of_disc ia ib id uh hdisc)
      hP).elim
  · exact iface_point ia ub id uh uX uX1 iY hD0 hβ hθ hB hC hS heq hdisc (Psi_one h1) hP
  · exact (shallow_chart ia ub id uh uX uX1 iY hD0 sD hθ hB hC hS hgt hdisc hP23).elim

/-- **A nonsoft interface place excludes the places with a unit determinant**: there
`v(r) ≥ -2k`. -/
theorem unit_excl {a b d B C θ r X Y X' Y' : C7} {β : ℝ} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1)
    (id : ‖d‖ ≤ 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (iu : ‖θ * B‖ ≤ 1) (iv : ‖θ * C‖ ≤ 1) (F : IfaceFacts a b d B C θ r X Y) (uX' : ‖X'‖ = 1)
    (uY' : ‖Y'‖ = 1) (uD' : ‖hessDet a b d X' Y'‖ = 1) (h1' : lam a b d B C X' Y' 1 = r) :
    False := by
  have iρ : ‖θ ^ 2 * r‖ ≤ 1 := Lemma223.rho_int ia ib id uX' uY' uD' hβ hθ hB hC iu iv h1'
  have e : r * θ ^ 3 = θ * (θ ^ 2 * r) := by ring
  have h := F.uρ
  rw [e, norm_mul] at h
  have h2 : ‖θ‖ * ‖θ ^ 2 * r‖ ≤ ‖θ‖ * 1 := mul_le_mul_of_nonneg_left iρ (norm_nonneg _)
  rw [h, mul_one] at h2
  exact absurd h2 (not_le.mpr F.sθ)

/-! ## `x` and `X = x/(1 - x)` -/

theorem x_cong {x x0 X X0 : C7} (hXx : X * (1 - x) = x) (hXx0 : X0 * (1 - x0) = x0)
    (u1 : ‖1 + X‖ = 1) (u10 : ‖1 + X0‖ = 1) (h : ‖X - X0‖ < 1) : ‖x - x0‖ < 1 := by
  have e : (x - x0) * ((1 + X) * (1 + X0)) = X - X0 := by
    linear_combination (-(1 + X0)) * hXx + (1 + X) * hXx0
  have n : ‖(x - x0) * ((1 + X) * (1 + X0))‖ = ‖x - x0‖ := by
    rw [norm_mul, norm_mul, u1, u10, mul_one, mul_one]
  rw [← n, e]
  exact h

theorem x_of_X {x x' X : C7} (h : X * (1 - x) = x) (h' : X * (1 - x') = x')
    (u : ‖1 + X‖ = 1) : x = x' := by
  have hne : (1 : C7) + X ≠ 0 := ne_of_unit u
  have e : (x - x') * (1 + X) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.mp e with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hne

/-! ## Residues -/

/-- The residue of `q(a + X)`. -/
theorem t_qcub {aO bO dO XO : O7} {a b d X : C7} (ea : (aO : C7) = a) (eb : (bO : C7) = b)
    (ed : (dO : C7) = d) (eX : (XO : C7) = X) :
    ∃ z : O7, (z : C7) = qcub a b d (a + X) ∧
      res z = k3 (res dO) * (res aO + res XO) ^ 3 + k2 (res bO) (res dO) * (res aO + res XO) ^ 2 +
        k1 (res aO) (res bO) * (res aO + res XO) + k0 (res aO) (res bO) := by
  subst ea eb ed eX
  refine ⟨qcub aO bO dO (aO + XO), Cubic22.map_qcub O7.subtype aO bO dO (aO + XO), ?_⟩
  rw [Cubic22.map_qcub res, RingHom.map_add res aO XO, Cubic22.qcub_eq]

/-- A small determinant: `h (d + Y) ≡ b²`. -/
theorem t_hess {aO bO dO XO YO : O7} {a b d X Y : C7} (ea : (aO : C7) = a) (eb : (bO : C7) = b)
    (ed : (dO : C7) = d) (eX : (XO : C7) = X) (eY : (YO : C7) = Y)
    (h : ‖hessDet a b d X Y‖ < 1) : (res aO + res XO) * (res dO + res YO) = res bO ^ 2 := by
  subst ea eb ed eX eY
  have e : (((aO + XO) * (dO + YO) - bO ^ 2 : O7) : C7) =
      hessDet (aO : C7) (bO : C7) (dO : C7) (XO : C7) (YO : C7) := by
    first
      | rfl
      | (unfold hessDet; push_cast <;> ring)
  have hz : res ((aO + XO) * (dO + YO) - bO ^ 2) = 0 :=
    res_small (lt_of_eq_of_lt (congrArg norm e) h)
  have e2 : res ((aO + XO) * (dO + YO) - bO ^ 2) =
      (res aO + res XO) * (res dO + res YO) - res bO ^ 2 := by
    rw [RingHom.map_sub res, RingHom.map_mul res, RingHom.map_add res aO XO,
      RingHom.map_add res dO YO, RingHom.map_pow res]
  rw [e2] at hz
  exact sub_eq_zero.mp hz

/-- The residue of `bu - hv`. -/
theorem t_soft {bO uO vO aO XO : O7} {b u v a X : C7} (eb : (bO : C7) = b) (eu : (uO : C7) = u)
    (ev : (vO : C7) = v) (ea : (aO : C7) = a) (eX : (XO : C7) = X) :
    ∃ z : O7, (z : C7) = b * u - (a + X) * v ∧
      res z = res bO * res uO - (res aO + res XO) * res vO := by
  subst eb eu ev ea eX
  refine ⟨bO * uO - (aO + XO) * vO, ?_, by
    rw [RingHom.map_sub res, RingHom.map_mul res, RingHom.map_mul res, RingHom.map_add res]⟩
  first
    | rfl
    | (push_cast <;> ring)

/-- A product that is `±1`. -/
theorem t_prod {ι : Type*} [Fintype ι] (f : ι → O7) (g : ι → C7) (e : ∀ i, (f i : C7) = g i)
    (h : ∏ i, g i = 1 ∨ ∏ i, g i = -1) : ∏ i, res (f i) = 1 ∨ ∏ i, res (f i) = -1 := by
  have e1 : ((∏ i, f i : O7) : C7) = ∏ i, g i :=
    (Res22.coe_prod Finset.univ f).trans (Finset.prod_congr rfl fun i _ => e i)
  have e0 : ∏ i, res (f i) = res (∏ i, f i) := (map_prod res f Finset.univ).symm
  rw [e0]
  rcases h with h | h
  · left
    have e2 : ((∏ i, f i : O7) : C7) = ((1 : O7) : C7) := e1.trans h
    have e3 : (∏ i, f i : O7) = 1 := oc_ext e2
    rw [e3, RingHom.map_one res]
  · right
    have e2 : ((∏ i, f i : O7) : C7) = ((-1 : O7) : C7) := e1.trans h
    have e3 : (∏ i, f i : O7) = -1 := oc_ext e2
    rw [e3, RingHom.map_neg res, RingHom.map_one res]

/-- An inverse in `𝔽₇`. -/
theorem fermat7 : ∀ v : ZMod 7, v ≠ 0 → v ^ 5 * v = 1 := by native_decide

/-! ## The places -/

/-- The facts at a place over `7`: the point `(x, y)`, with `X = x/(1 - x)`, `Y = y/(1 - y)`. -/
structure PtFacts (a b d B C r : C7) (m : ℕ) (α β δ : ℤ) (x y X Y : C7) : Prop where
  hXx : X * (1 - x) = x
  hYy : Y * (1 - y) = y
  ux : ‖x‖ = 1
  u1x : ‖1 - x‖ = 1
  uy : ‖y‖ = 1
  u1y : ‖1 - y‖ = 1
  E1 : (1 - x) ^ m = x ^ α * y ^ β
  E2 : (1 - y) ^ m = x ^ β * y ^ δ
  uX : ‖X‖ = 1
  uX1 : ‖1 + X‖ = 1
  uY : ‖Y‖ = 1
  uY1 : ‖1 + Y‖ = 1
  hD0 : hessDet a b d X Y ≠ 0
  h1 : lam a b d B C X Y 1 = r
  hl : ∀ j ∈ [2, 3, 4, 5], lam a b d B C X Y j = 0

set_option maxHeartbeats 4000000 in
/-- **At most four places.** The places are indexed by `ι`; different places have different
points; at most one place has a unit determinant; the products of `X`, `1 + X`, `Y`, `1 + Y`
over the places (the norms) are `±1`. -/
theorem core_le_four {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r θ : C7} {βr : ℝ} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 u0 v0 : ℕ} (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - (d0 : C7)‖ < 1) (cu : ‖θ * B - (u0 : C7)‖ < 1) (cv : ‖θ * C - (v0 : C7)‖ < 1)
    (hreg : regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true) (hβ : 7 ≤ βr)
    (hθ : ‖θ‖ * βr = 1) (hB : ‖B‖ ≤ βr) (hC : ‖C‖ ≤ βr)
    (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1) (xc yc Xc Yc : ι → C7)
    (hpt : ∀ i, PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j)
    (hunit : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → ‖hessDet a b d (Xc j) (Yc j)‖ = 1 →
      i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1)
    (nY : ∏ i, Yc i = 1 ∨ ∏ i, Yc i = -1)
    (nY1 : ∏ i, (1 + Yc i) = 1 ∨ ∏ i, (1 + Yc i) = -1) : Fintype.card ι ≤ 4 := by
  classical
  by_contra hcon
  have h5 : 5 ≤ Fintype.card ι := by omega
  have ia : ‖a‖ ≤ 1 := int_of_cong ca
  have ib : ‖b‖ ≤ 1 := int_of_cong cb
  have id : ‖d‖ ≤ 1 := int_of_cong cd
  have iu : ‖θ * B‖ ≤ 1 := int_of_cong cu
  have iv : ‖θ * C‖ ≤ 1 := int_of_cong cv
  -- the elements of the unit disc
  obtain ⟨aO, eaO⟩ : ∃ aO : O7, (aO : C7) = a := ⟨oc a ia, rfl⟩
  obtain ⟨bO, ebO⟩ : ∃ bO : O7, (bO : C7) = b := ⟨oc b ib, rfl⟩
  obtain ⟨dO, edO⟩ : ∃ dO : O7, (dO : C7) = d := ⟨oc d id, rfl⟩
  obtain ⟨uO, euO⟩ : ∃ uO : O7, (uO : C7) = θ * B := ⟨oc (θ * B) iu, rfl⟩
  obtain ⟨vO, evO⟩ : ∃ vO : O7, (vO : C7) = θ * C := ⟨oc (θ * C) iv, rfl⟩
  obtain ⟨XO, eXO⟩ : ∃ XO : ι → O7, ∀ i, (XO i : C7) = Xc i :=
    ⟨fun i => oc (Xc i) (le_of_eq (hpt i).uX), fun i => rfl⟩
  obtain ⟨YO, eYO⟩ : ∃ YO : ι → O7, ∀ i, (YO i : C7) = Yc i :=
    ⟨fun i => oc (Yc i) (le_of_eq (hpt i).uY), fun i => rfl⟩
  -- their residues
  have ra : res aO = φ7 (a0 : ZMod 7) := res_of_cong (by rw [eaO]; exact ca)
  have rb : res bO = φ7 (b0 : ZMod 7) := res_of_cong (by rw [ebO]; exact cb)
  have rd : res dO = φ7 (d0 : ZMod 7) := res_of_cong (by rw [edO]; exact cd)
  have ru : res uO = φ7 (u0 : ZMod 7) := res_of_cong (by rw [euO]; exact cu)
  have rv : res vO = φ7 (v0 : ZMod 7) := res_of_cong (by rw [evO]; exact cv)
  -- the regular residue matrix
  obtain ⟨hb0, hdz⟩ := Norm5.reg_fact hreg
  have rb0 : res bO ≠ 0 := by
    rw [rb]
    exact fun h => hb0 (φ7_injective (h.trans (RingHom.map_zero φ7).symm))
  have ub : ‖b‖ = 1 := by
    rw [← ebO]
    exact res_ne_zero.mp rb0
  have hdisc : ‖discQ a b d‖ = 1 := by
    have e1 : ((discQ aO bO dO : O7) : C7) = discQ (aO : C7) (bO : C7) (dO : C7) :=
      Cubic22.map_discQ O7.subtype aO bO dO
    rw [eaO, ebO, edO] at e1
    rw [← e1]
    apply res_ne_zero.mp
    rw [Cubic22.map_discQ res, ra, rb, rd, ← Cubic22.map_discQ φ7]
    exact fun h => hdz (φ7_injective (h.trans (RingHom.map_zero φ7).symm))
  have hc : ¬(k3 (res dO) = 0 ∧ k2 (res bO) (res dO) = 0 ∧ k1 (res aO) (res bO) = 0 ∧
      k0 (res aO) (res bO) = 0) := by
    rintro ⟨z3, z2, z1, z0⟩
    have hz : discQ (res aO) (res bO) (res dO) = 0 := by
      unfold discQ Cubic22.disc4
      rw [z3, z2, z1, z0]
      ring
    rw [ra, rb, rd, ← Cubic22.map_discQ φ7] at hz
    exact hdz (φ7_injective (hz.trans (RingHom.map_zero φ7).symm))
  have hβ1 : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, ub, C7.norm_natCast_eq_one hm, one_mul]
  -- the residue of `h = a + X`
  obtain ⟨hbar, ehb⟩ : ∃ hbar : ι → k7, ∀ i, hbar i = res aO + res (XO i) :=
    ⟨fun i => res aO + res (XO i), fun i => rfl⟩
  have iD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≤ 1 := by
    intro i
    unfold hessDet
    exact i_sub (i_mul (i_add ia (le_of_eq (hpt i).uX)) (i_add id (le_of_eq (hpt i).uY)))
      (i_pow ib 2)
  -- a place with a small determinant
  have keyD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ‖hessDet a b d (Xc i) (Yc i)‖ < 1 ∧ hbar i * (res dO + res (YO i)) = res bO ^ 2 := by
    intro i hi
    have sD : ‖hessDet a b d (Xc i) (Yc i)‖ < 1 := lt_of_le_of_ne (iD i) hi
    refine ⟨sD, ?_⟩
    rw [ehb i]
    exact t_hess eaO ebO edO (eXO i) (eYO i) sD
  have softC : ∀ i, ∃ z : O7, (z : C7) = b * (θ * B) - (a + Xc i) * (θ * C) ∧
      res z = res bO * res uO - hbar i * res vO := by
    intro i
    obtain ⟨z, hz1, hz2⟩ := t_soft ebO euO evO eaO (eXO i)
    exact ⟨z, hz1, by rw [hz2, ehb i]⟩
  have cubC : ∀ i, ∃ z : O7, (z : C7) = qcub a b d (a + Xc i) ∧
      res z = k3 (res dO) * hbar i ^ 3 + k2 (res bO) (res dO) * hbar i ^ 2 +
        k1 (res aO) (res bO) * hbar i + k0 (res aO) (res bO) := by
    intro i
    obtain ⟨z, hz1, hz2⟩ := t_qcub eaO ebO edO (eXO i)
    exact ⟨z, hz1, by rw [hz2, ehb i]⟩
  -- a nonsoft place with a small determinant
  have keyN : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      res bO * res uO ≠ hbar i * res vO → IfaceFacts a b d B C θ r (Xc i) (Yc i) := by
    intro i hi hns
    obtain ⟨sD, -⟩ := keyD i hi
    obtain ⟨z, hz1, hz2⟩ := softC i
    have hS : ‖b * (θ * B) - (a + Xc i) * (θ * C)‖ = 1 := by
      rw [← hz1]
      apply res_ne_zero.mp
      rw [hz2]
      exact sub_ne_zero.mpr hns
    exact nonsoft_iface ia ub id hdisc hβ hθ hB hC (hpt i).uX (hpt i).uX1
      (le_of_eq (hpt i).uY) (hpt i).hD0 sD (hpt i).h1 (fun j hj => (hpt i).hl j (mem234 hj)) hS
  have rootN : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      res bO * res uO ≠ hbar i * res vO →
      k3 (res dO) * hbar i ^ 3 + k2 (res bO) (res dO) * hbar i ^ 2 +
        k1 (res aO) (res bO) * hbar i + k0 (res aO) (res bO) = 0 := by
    intro i hi hns
    have F := keyN i hi hns
    obtain ⟨z, hz1, hz2⟩ := cubC i
    rw [← hz2]
    exact res_small (lt_of_eq_of_lt (congrArg norm hz1) F.sq)
  have congX : ∀ i j, hbar i = hbar j → ‖Xc i - Xc j‖ < 1 := by
    intro i j e
    have e1 : res (XO i) = res (XO j) := by
      rw [ehb i, ehb j] at e
      exact add_left_cancel e
    have e2 := res_eq.mp e1
    rw [eXO i, eXO j] at e2
    exact e2
  have injN : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      res bO * res uO ≠ hbar i * res vO → ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 →
      res bO * res uO ≠ hbar j * res vO → hbar i = hbar j → i = j := by
    intro i j hi hni hj hnj e
    have Fi := keyN i hi hni
    have Fj := keyN j hj hnj
    have uhi : ‖a + Xc i‖ = 1 :=
      unit_h ia ub id (le_of_eq (hpt i).uX) (le_of_eq (hpt i).uY) (keyD i hi).1
    have uhj : ‖a + Xc j‖ = 1 :=
      unit_h ia ub id (le_of_eq (hpt j).uX) (le_of_eq (hpt j).uY) (keyD j hj).1
    have hcl : ‖(a + Xc i) - (a + Xc j)‖ < 1 := by
      have e3 : (a + Xc i) - (a + Xc j) = Xc i - Xc j := by ring
      rw [e3]
      exact congX i j e
    obtain ⟨eX, eY⟩ := iface_unique ia ub id hθ hB hC uhi uhj Fi Fj hcl
    have hXj : Xc i * (1 - xc j) = xc j := by
      rw [eX]
      exact (hpt j).hXx
    have hYj : Yc i * (1 - yc j) = yc j := by
      rw [eY]
      exact (hpt j).hYy
    exact hinj i j (x_of_X (hpt i).hXx hXj (hpt i).uX1) (x_of_X (hpt i).hYy hYj (hpt i).uY1)
  -- the soft places
  have vne : ∀ i, res bO * res uO = hbar i * res vO → res vO ≠ 0 := by
    intro i hi hv0
    rw [hv0, mul_zero] at hi
    have hu0 : res uO = 0 := by
      rcases mul_eq_zero.mp hi with h | h
      · exact absurd h rb0
      · exact h
    rcases hprim with h | h
    · have hu1 : ‖(uO : C7)‖ = 1 := by
        rw [euO]
        exact h
      exact res_ne_zero.mpr hu1 hu0
    · have hv1 : ‖(vO : C7)‖ = 1 := by
        rw [evO]
        exact h
      exact res_ne_zero.mpr hv1 hv0
  have softEq : ∀ i j, res bO * res uO = hbar i * res vO →
      res bO * res uO = hbar j * res vO → hbar i = hbar j := by
    intro i j hi hj
    have e : (hbar i - hbar j) * res vO = 0 := by linear_combination hj - hi
    rcases mul_eq_zero.mp e with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (vne i hi)
  have softCount : ∀ j, ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 →
      res bO * res uO = hbar j * res vO → ∀ S : Finset ι,
      (∀ i ∈ S, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ res bO * res uO = hbar i * res vO) →
      j ∈ S → S.card ≤ 3 ∧
        (k3 (res dO) * hbar j ^ 3 + k2 (res bO) (res dO) * hbar j ^ 2 +
          k1 (res aO) (res bO) * hbar j + k0 (res aO) (res bO) ≠ 0 → S.card ≤ 2) := by
    intro j hj hsj S hS hjS
    obtain ⟨sDj, hessj⟩ := keyD j hj
    have hbj : hbar j ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hessj
      have e0 : res bO * res bO = 0 := by
        rw [← pow_two]
        exact hessj.symm
      rcases mul_eq_zero.mp e0 with h | h
      · exact rb0 h
      · exact rb0 h
    -- the points
    obtain ⟨P, hPdef⟩ : ∃ P : Finset (C7 × C7), P = S.image fun i => (xc i, yc i) := ⟨_, rfl⟩
    have cardP : P.card = S.card := by
      rw [hPdef]
      exact Finset.card_image_of_injOn fun i _ i' _ e =>
        hinj i i' (congrArg Prod.fst e) (congrArg Prod.snd e)
    have hp0 : (xc j, yc j) ∈ P := by
      rw [hPdef]
      exact Finset.mem_image.mpr ⟨j, hjS, rfl⟩
    have hP : ∀ p ∈ P, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
        (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
        ‖p.1 - xc j‖ < 1 ∧ ‖p.2 - yc j‖ < 1 := by
      intro p hp
      rw [hPdef] at hp
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hDi, hsi⟩ := hS i hiS
      obtain ⟨sDi, hessi⟩ := keyD i hDi
      have eh : hbar i = hbar j := softEq i j hsi hsj
      have cX : ‖Xc i - Xc j‖ < 1 := congX i j eh
      have cY : ‖Yc i - Yc j‖ < 1 := by
        rw [eh] at hessi
        have e : hbar j * (res (YO i) - res (YO j)) = 0 := by linear_combination hessi - hessj
        have e1 : res (YO i) = res (YO j) := by
          rcases mul_eq_zero.mp e with h | h
          · exact absurd h hbj
          · exact sub_eq_zero.mp h
        have e2 := res_eq.mp e1
        rw [eYO i, eYO j] at e2
        exact e2
      exact ⟨(hpt i).ux, (hpt i).u1x, (hpt i).uy, (hpt i).u1y, (hpt i).E1, (hpt i).E2,
        x_cong (hpt i).hXx (hpt j).hXx (hpt i).uX1 (hpt j).uX1 cX,
        x_cong (hpt i).hYy (hpt j).hYy (hpt i).uY1 (hpt j).uY1 cY⟩
    have sc := Soft22.soft_core hm hβ1 ha hb hd P (xc j) (yc j) hp0 hP (hpt j).hXx (hpt j).hYy
      sDj
    obtain ⟨z, hz1, hz2⟩ := cubC j
    have iq : ‖qcub a b d (a + Xc j)‖ ≤ 1 := by
      rw [← hz1]
      exact z.2
    have ihj : ‖a + Xc j‖ ≤ 1 := i_add ia (le_of_eq (hpt j).uX)
    refine ⟨?_, ?_⟩
    · rw [← cardP]
      rcases lt_or_eq_of_le iq with hlt | heq
      · exact sc.2 (Cubic22.simple_root_q ia ib id ihj hdisc hlt) hlt
      · exact le_trans (sc.1 heq) (by norm_num)
    · intro hne
      rw [← cardP]
      refine sc.1 ?_
      rw [← hz1]
      apply res_ne_zero.mp
      rw [hz2]
      exact hne
  by_cases hN : ∃ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ res bO * res uO ≠ hbar i * res vO
  · -- there is a nonsoft place: no place has a unit determinant
    obtain ⟨i0, hi0, hn0⟩ := hN
    have F0 := keyN i0 hi0 hn0
    have allD : ∀ j, ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 := fun j hj =>
      unit_excl ia ib id hβ hθ hB hC iu iv F0 (hpt j).uX (hpt j).uY hj (hpt j).h1
    obtain ⟨N, hNdef⟩ : ∃ N : Finset ι, ∀ i, i ∈ N ↔ res bO * res uO ≠ hbar i * res vO :=
      ⟨Finset.univ.filter fun i => res bO * res uO ≠ hbar i * res vO, fun i => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
    obtain ⟨S, hSdef⟩ : ∃ S : Finset ι, ∀ i, i ∈ S ↔ res bO * res uO = hbar i * res vO :=
      ⟨Finset.univ.filter fun i => res bO * res uO = hbar i * res vO, fun i => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
    have hSall : ∀ i ∈ S, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧
        res bO * res uO = hbar i * res vO := fun i hi => ⟨allD i, (hSdef i).mp hi⟩
    have hS3 : S.card ≤ 3 := by
      rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
      · rw [h, Finset.card_empty]
        norm_num
      · exact (softCount j (allD j) ((hSdef j).mp hj) S hSall hj).1
    have hS2 : ∀ j ∈ S, k3 (res dO) * hbar j ^ 3 + k2 (res bO) (res dO) * hbar j ^ 2 +
        k1 (res aO) (res bO) * hbar j + k0 (res aO) (res bO) ≠ 0 → S.card ≤ 2 :=
      fun j hj hne => (softCount j (allD j) ((hSdef j).mp hj) S hSall hj).2 hne
    obtain ⟨T, j, hjS, hT3, hTc, hTroot, hTinj, hTsoft⟩ := Norm5.count5 hc hbar N S
      (fun i => by
        by_cases h : res bO * res uO = hbar i * res vO
        · exact Or.inr ((hSdef i).mpr h)
        · exact Or.inl ((hNdef i).mpr h))
      (fun i hi => rootN i (allD i) ((hNdef i).mp hi))
      (fun i hi i' hi' e => injN i i' (allD i) ((hNdef i).mp hi) (allD i') ((hNdef i').mp hi') e)
      (fun i hi i' hi' e => (hNdef i).mp hi (by rw [e]; exact (hSdef i').mp hi'))
      (fun i hi i' hi' => softEq i i' ((hSdef i).mp hi) ((hSdef i').mp hi')) hS3 hS2 h5
    -- the soft residue comes from `𝔽₇`
    have hsj : res bO * res uO = hbar j * res vO := (hSdef j).mp hjS
    have hv : res vO ≠ 0 := vne j hsj
    have hv0z : (v0 : ZMod 7) ≠ 0 := by
      intro h0
      rw [rv, h0, RingHom.map_zero φ7] at hv
      exact hv rfl
    have ez : (b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5 * (v0 : ZMod 7) =
        (b0 : ZMod 7) * (u0 : ZMod 7) := by
      rw [mul_assoc, fermat7 (v0 : ZMod 7) hv0z, mul_one]
    have e1 : φ7 ((b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5) * res vO =
        res bO * res uO := by
      rw [rv, rb, ru, ← RingHom.map_mul φ7, ← RingHom.map_mul φ7, ez]
    have hs : hbar j = φ7 ((b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5) := by
      have e : (hbar j - φ7 ((b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5)) * res vO = 0 := by
        linear_combination (-1 : k7) * hsj - e1
      rcases mul_eq_zero.mp e with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hv
    -- the norms
    have p1 := t_prod XO Xc eXO nX
    have p2 : ∏ i, (1 + res (XO i)) = 1 ∨ ∏ i, (1 + res (XO i)) = -1 := by
      have h := t_prod (fun i => 1 + XO i) (fun i => 1 + Xc i)
        (fun i => (show ((1 + XO i : O7) : C7) = 1 + (XO i : C7) from rfl).trans
          (by rw [eXO i])) nX1
      have h' : ∏ i, res (1 + XO i) = 1 ∨ ∏ i, res (1 + XO i) = -1 := h
      have ec : ∏ i, res (1 + XO i) = ∏ i, (1 + res (XO i)) :=
        Finset.prod_congr rfl fun i _ => by rw [RingHom.map_add res, RingHom.map_one res]
      rw [ec] at h'
      exact h'
    have p3 := t_prod YO Yc eYO nY
    have p4 : ∏ i, (1 + res (YO i)) = 1 ∨ ∏ i, (1 + res (YO i)) = -1 := by
      have h := t_prod (fun i => 1 + YO i) (fun i => 1 + Yc i)
        (fun i => (show ((1 + YO i : O7) : C7) = 1 + (YO i : C7) from rfl).trans
          (by rw [eYO i])) nY1
      have h' : ∏ i, res (1 + YO i) = 1 ∨ ∏ i, res (1 + YO i) = -1 := h
      have ec : ∏ i, res (1 + YO i) = ∏ i, (1 + res (YO i)) :=
        Finset.prod_congr rfl fun i _ => by rw [RingHom.map_add res, RingHom.map_one res]
      rw [ec] at h'
      exact h'
    refine Norm5.norm5 φ7 φ7_injective hreg hbar (fun i => res (XO i)) (fun i => res (YO i))
      (fun i => ?_) (fun i => ?_) T hT3 hTc (fun i hi => ?_) hTinj
      (fun i hi => (hTsoft i hi).trans hs) p1 p2 p3 p4
    · show res (XO i) = hbar i - φ7 (a0 : ZMod 7)
      rw [ehb i, ra]
      ring
    · have h := (keyD i (allD i)).2
      rw [rd, rb] at h
      exact h
    · have h := hTroot i hi
      rw [ra, rb, rd] at h
      exact h
  · -- every place with a small determinant is soft
    have hall : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
        res bO * res uO = hbar i * res vO := by
      intro i hi
      by_contra hns
      exact hN ⟨i, hi, hns⟩
    obtain ⟨U, hUdef⟩ : ∃ U : Finset ι, ∀ i, i ∈ U ↔ ‖hessDet a b d (Xc i) (Yc i)‖ = 1 :=
      ⟨Finset.univ.filter fun i => ‖hessDet a b d (Xc i) (Yc i)‖ = 1, fun i => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
    obtain ⟨S, hSdef⟩ : ∃ S : Finset ι, ∀ i, i ∈ S ↔ ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 :=
      ⟨Finset.univ.filter fun i => ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1, fun i => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
    have hU1 : U.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
      hunit i j ((hUdef i).mp hi) ((hUdef j).mp hj)
    have hS3 : S.card ≤ 3 := by
      rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
      · rw [h, Finset.card_empty]
        norm_num
      · have hDj := (hSdef j).mp hj
        exact (softCount j hDj (hall j hDj) S
          (fun i hi => ⟨(hSdef i).mp hi, hall i ((hSdef i).mp hi)⟩) hj).1
    have hcard : Fintype.card ι ≤ U.card + S.card := by
      have hsub : (Finset.univ : Finset ι) ⊆ U ∪ S := by
        intro i _
        by_cases h : ‖hessDet a b d (Xc i) (Yc i)‖ = 1
        · exact Finset.mem_union_left _ ((hUdef i).mpr h)
        · exact Finset.mem_union_right _ ((hSdef i).mpr h)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_univ] at h1
      exact le_trans h1 (Finset.card_union_le U S)
    omega

end NahmDR.Asm22
