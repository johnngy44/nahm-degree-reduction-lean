import NahmDR.NCen
import NahmDR.Mod9

/-!
# The two cubic fibres of row `E1b.n.int` (Lemma 12.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 12.1,
Lemma 12.4 at the fibres `(1, 0, 3; 1, 3; 6)` and `(1, 0, 5; 1, 1; 6)`. The stripped elimination
has the single leaf `(X² − X + 1, G)` (`NInt.cubA`, `NInt.cubB`), so a residue point has
`X = 3` or `X = 5` (`roots161`) and `Y` a root of the cubic `G(X, Y)`. At `X = 3`, `X = 5` the
characters `ℓ³⁸` of the four letters are `ζ^{uᵢ}`, `ζ = 4` (`certOK38`: `Y³⁸` and `(1 + Y)³⁸`
modulo the cubic), and the rows `u(3)`, `u(5)` have `ω(u(3), u(5)) = 2`. By Lemma 12.4
(`Mod9.mod9_obstruction`) the places cannot have both values of `X`, so all residue points
lie on one leaf `(X − 3, G)` or `(X − 5, G)` with at most three points: `[K : ℚ] ≤ 3`
(`cub_card`; the fibres: `cub_census`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.NInt

open FPoly BPoly Elim14 Kap14 NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Asm22
  NahmDR.DU14 NahmDR.DUZ

/-! ## Evaluation at a point of `𝔽₇` -/

theorem ev1_phi (a : ZMod 7) : ∀ c : FP, ev1 φκ (φκ a) c = φκ (fevZ c a)
  | [] => by
    rw [ev1_nil]
    show (0 : κ7) = φκ 0
    rw [map_zero]
  | t :: l => by
    rw [ev1_cons, ev1_phi a l]
    show φκ t + φκ a * φκ (fevZ l a) = φκ (t + a * fevZ l a)
    rw [map_add, map_mul]

theorem ev2_phi (a : ZMod 7) (y : κ7) : ∀ A : BP, ev2 φκ (φκ a) y A = ev1 φκ y (bspec A a)
  | [] => by
    rw [ev2_nil]
    show (0 : κ7) = ev1 φκ y []
    rw [ev1_nil]
  | c :: l => by
    rw [ev2_cons, ev2_phi a y l, ev1_phi]
    show φκ (fevZ c a) + y * ev1 φκ y (bspec l a) = ev1 φκ y (fevZ c a :: bspec l a)
    rw [ev1_cons]

/-- **The certificates**: `Y³⁸ = s`, `(1 + Y)³⁸ = t` at a root of `g`. -/
theorem chars_of_cert {g : FP} {s t : ZMod 7} (hc : certOK38 g s t = true) {Y : κ7}
    (hY : ev1 φκ Y g = 0) : Y ^ 38 = φκ s ∧ (1 + Y) ^ 38 = φκ t := by
  rw [certOK38, Bool.and_eq_true] at hc
  have e1 : ev1 φκ Y [0, 1] = Y := by simp [ev1_cons]
  have e2 : ev1 φκ Y [1, 1] = 1 + Y := by simp [ev1_cons]
  have e3 : ∀ c : ZMod 7, ev1 φκ Y [c] = φκ c := fun c => by simp [ev1_cons]
  constructor
  · calc Y ^ 38 = ev1 φκ Y (fpow [0, 1] 38) := by rw [ev1_fpow, e1]
      _ = ev1 φκ Y (fmd (fpow [0, 1] 38) g) := (ev1_fmd φκ Y hY _).symm
      _ = ev1 φκ Y [s] := ev1_of_feq φκ Y hc.1
      _ = φκ s := e3 s
  · calc (1 + Y) ^ 38 = ev1 φκ Y (fpow [1, 1] 38) := by rw [ev1_fpow, e2]
      _ = ev1 φκ Y (fmd (fpow [1, 1] 38) g) := (ev1_fmd φκ Y hY _).symm
      _ = ev1 φκ Y [t] := ev1_of_feq φκ Y hc.2
      _ = φκ t := e3 t

/-- The roots of `X² − X + 1` in `κ₇` are `3` and `5`. -/
theorem roots161 {X : κ7} (h : ev1 φκ X [1, 6, 1] = 0) : X = φκ 3 ∨ X = φκ 5 := by
  rw [ev1_cons, ev1_cons, ev1_cons, ev1_nil] at h
  have e1 : (φκ 1 : κ7) = 1 := map_one φκ
  have e35 : (φκ 3 : κ7) + φκ 5 + φκ 6 = 0 := by
    rw [← map_add, ← map_add]
    have h0 : (3 + 5 + 6 : ZMod 7) = 0 := by decide
    rw [h0, map_zero]
  have e15 : (φκ 3 : κ7) * φκ 5 = φκ 1 := by
    rw [← map_mul]
    have h0 : (3 * 5 : ZMod 7) = 1 := by decide
    rw [h0]
  have hp : (X - φκ 3) * (X - φκ 5) = 0 := by
    linear_combination h - X * e35 + e15 - X ^ 2 * e1
  rcases mul_eq_zero.mp hp with h3 | h5
  · exact Or.inl (sub_eq_zero.mp h3)
  · exact Or.inr (sub_eq_zero.mp h5)

theorem inv_phi {t t' : ZMod 7} (h : t * t' = 1) : (φκ t : κ7)⁻¹ = φκ t' :=
  inv_eq_of_mul_eq_one_right (by rw [← map_mul, h, map_one])

/-! ## The letters at a place -/

/-- `x = X/(1 + X)`, `1 - x = 1/(1 + X)`. -/
theorem letters_of {x X : C7} (hXx : X * (1 - x) = x) :
    x = X * (1 + X)⁻¹ ∧ 1 - x = (1 + X)⁻¹ := by
  have h1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have e : 1 - x = (1 + X)⁻¹ := eq_inv_of_mul_eq_one_right h1
  exact ⟨by rw [← e, hXx], e⟩

/-- The residues of `X/(1 + X)` and `1/(1 + X)` at `X ≡ a`. -/
theorem res_x_letters {X : C7} {a c ac : ZMod 7} (rX : RK (φκ a) X) (n1X : ‖1 + X‖ = 1)
    (hc : (1 + a) * c = 1) (hac : a * c = ac) :
    RK (φκ ac) (X * (1 + X)⁻¹) ∧ RK (φκ c) ((1 + X)⁻¹) := by
  have ri := Sec16.T163.rk_inv (RK.one.add rX) n1X
  have e : (1 + φκ a : κ7)⁻¹ = φκ c := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_one φκ, ← map_add, ← map_mul, hc]
  rw [e] at ri
  refine ⟨?_, ri⟩
  rw [← hac, map_mul]
  exact rX.mul ri

/-- The residues of `Y/(1 + Y)` and `1/(1 + Y)`. -/
theorem res_y_letters {Y : C7} {z : κ7} (rY : RK z Y) (n1Y : ‖1 + Y‖ = 1) :
    RK (z * (1 + z)⁻¹) (Y * (1 + Y)⁻¹) ∧ RK ((1 + z)⁻¹) ((1 + Y)⁻¹) := by
  have ri := Sec16.T163.rk_inv (RK.one.add rY) n1Y
  exact ⟨rY.mul ri, ri⟩

variable {K : Type*} [Field K] [CharZero K]

/-- **The four residues and characters at a place over `X = a`.** -/
theorem place_chars {x y : K} (σ : K →ₐ[ℚ] PadicAlgCl 7) {m : ℕ} {α β δ : ℤ}
    {a' b' d' B' C' r' : C7}
    (P : PtFacts a' b' d' B' C' r' m α β δ (emb σ x) (emb σ y) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))))
    {a c ac s t t' : ZMod 7} (hX : res (emb σ (x / (1 - x))) = φκ a)
    (hc : (1 + a) * c = 1) (hac : a * c = ac) (hY38 : res (emb σ (y / (1 - y))) ^ 38 = φκ s)
    (hY138 : (1 + res (emb σ (y / (1 - y)))) ^ 38 = φκ t) (ht : t * t' = 1)
    {u0 u1 u2 u3 : ℕ} (hu : ac ^ 38 = 4 ^ u0 ∧ s * t' = 4 ^ u1 ∧ c ^ 38 = 4 ^ u2 ∧
      t' = 4 ^ u3) :
    ∃ z0 z1 z2 z3 : κ7, RK z0 (emb σ x) ∧ RK z1 (emb σ y) ∧ RK z2 (emb σ (1 - x)) ∧
      RK z3 (emb σ (1 - y)) ∧ z0 ^ 38 = φκ 4 ^ u0 ∧ z1 ^ 38 = φκ 4 ^ u1 ∧
      z2 ^ 38 = φκ 4 ^ u2 ∧ z3 ^ 38 = φκ 4 ^ u3 := by
  obtain ⟨ex, e1x⟩ := letters_of P.hXx
  obtain ⟨ey, e1y⟩ := letters_of P.hYy
  have rX : RK (φκ a) (emb σ (x / (1 - x))) := by
    rw [← hX]
    exact RK_res P.uX.le
  obtain ⟨rx, r1x⟩ := res_x_letters rX P.uX1 hc hac
  obtain ⟨ry, r1y⟩ := res_y_letters (RK_res P.uY.le) P.uY1
  refine ⟨φκ ac, res (emb σ (y / (1 - y))) * (1 + res (emb σ (y / (1 - y))))⁻¹, φκ c,
    (1 + res (emb σ (y / (1 - y))))⁻¹, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex]
    exact rx
  · rw [ey]
    exact ry
  · rw [map_sub, map_one, e1x]
    exact r1x
  · rw [map_sub, map_one, e1y]
    exact r1y
  · rw [← map_pow, hu.1, map_pow]
  · rw [mul_pow, inv_pow, hY38, hY138, inv_phi ht, ← map_mul, hu.2.1, map_pow]
  · rw [← map_pow, hu.2.2.1, map_pow]
  · rw [inv_pow, hY138, inv_phi ht, hu.2.2.2, map_pow]

/-- **A cubic fibre has at most three places** (Lemma 12.4). The fibre `v` has the single
cubic leaf `(X² − X + 1, G)`; at `X = 3` and `X = 5` the characters give the rows `u`, `v`
with `ω(u, v) ≠ 0`. -/
theorem cub_card [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {v : Sec16.R6} (F : Sec16.T163.KF a b d B C r x y v) {G : BP}
    (hcub : cubOK v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 G = true)
    {s3 t3 s5 t5 t3' t5' : ZMod 7}
    (hc3 : certOK38 (bspec G 3) s3 t3 = true) (hc5 : certOK38 (bspec G 5) s5 t5 = true)
    (ht3 : t3 * t3' = 1) (ht5 : t5 * t5' = 1)
    {u0 u1 u2 u3 v0 v1 v2 v3 : ℕ}
    (hu : (6 : ZMod 7) ^ 38 = 4 ^ u0 ∧ s3 * t3' = 4 ^ u1 ∧ (2 : ZMod 7) ^ 38 = 4 ^ u2 ∧
      t3' = 4 ^ u3)
    (hv : (2 : ZMod 7) ^ 38 = 4 ^ v0 ∧ s5 * t5' = 4 ^ v1 ∧ (6 : ZMod 7) ^ 38 = 4 ^ v2 ∧
      t5' = 4 ^ v3)
    (hom : Lag3.om (Mod9.uvec u0 u1 u2 u3) (Mod9.uvec v0 v1 v2 v3) ≠ 0)
    (hl3 : leafOK ([4, 1], G) = true ∧ leafB ([4, 1], G) ≤ 3)
    (hl5 : leafOK ([2, 1], G) = true ∧ leafB ([2, 1], G) ≤ 3) :
    Module.finrank ℚ K ≤ 3 := by
  classical
  obtain ⟨va, vb, vd, vB, vC, vr⟩ := v
  obtain ⟨m, α, β, δ, hm7, -, -, -, E1, E2⟩ := F.nahm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm7 (by decide)
  obtain ⟨m', α', β', δ', hm', haC, hbC, hdC, hpt, hDu⟩ := Sec16.T163.kfacts_places F
  have e1 := ZMod.natCast_zmod_val va
  have e2 := ZMod.natCast_zmod_val vb
  have e3 := ZMod.natCast_zmod_val vd
  have e4 := ZMod.natCast_zmod_val vB
  have e5 := ZMod.natCast_zmod_val vC
  have e6 := ZMod.natCast_zmod_val vr
  have hcub' : cubOK ((va.val : ℕ) : ZMod 7) ((vb.val : ℕ) : ZMod 7) ((vd.val : ℕ) : ZMod 7)
      ((vB.val : ℕ) : ZMod 7) ((vC.val : ℕ) : ZMod 7) ((vr.val : ℕ) : ZMod 7) G = true := by
    rw [e1, e2, e3, e4, e5, e6]
    exact hcub
  have ca := Sec16.T163.rk_close F.ra _ e1.symm
  have cb := Sec16.T163.rk_close F.rb _ e2.symm
  have cd := Sec16.T163.rk_close F.rd _ e3.symm
  have cB := Sec16.T163.rk_close F.rB _ e4.symm
  have cC := Sec16.T163.rk_close F.rC _ e5.symm
  have cr := Sec16.T163.rk_close F.rr _ e6.symm
  -- the residue points
  have hf := res_injective hm' haC hbC hdC (fun σ => emb σ x) (fun σ => emb σ y)
    (fun σ => emb σ (x / (1 - x))) (fun σ => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext F.hgen hx hy) hDu
  -- every residue point is on the cubic leaf
  have hleaf : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ev1 φκ (res (emb σ (x / (1 - x)))) [1, 6, 1] = 0 ∧
        ev2 φκ (res (emb σ (x / (1 - x)))) (res (emb σ (y / (1 - y)))) G = 0 := by
    intro σ
    obtain ⟨p, hp, h1, h2⟩ := leaf_of_pt ca cb cd cB cC cr (hpt σ) (hDu σ)
    have hc := List.all_eq_true.mp hcub' p hp
    rw [Bool.and_eq_true] at hc
    have hm : ev1 φκ (res (emb σ (x / (1 - x)))) [1, 6, 1] = 0 := by
      rw [← ev1_of_feq φκ _ hc.1]
      exact h1
    refine ⟨hm, ?_⟩
    have e := ev2_of_bzero φκ (res (emb σ (x / (1 - x)))) (res (emb σ (y / (1 - y)))) hc.2
    rw [ev2_bred φκ _ _ hm, ev2_bsub, h2, zero_sub, neg_eq_zero] at e
    exact e
  have hX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      res (emb σ (x / (1 - x))) = φκ 3 ∨ res (emb σ (x / (1 - x))) = φκ 5 :=
    fun σ => roots161 (hleaf σ).1
  -- the characters at `X = a`
  have hY : ∀ (σ : K →ₐ[ℚ] PadicAlgCl 7) (a : ZMod 7) {s t : ZMod 7},
      res (emb σ (x / (1 - x))) = φκ a → certOK38 (bspec G a) s t = true →
      res (emb σ (y / (1 - y))) ^ 38 = φκ s ∧ (1 + res (emb σ (y / (1 - y)))) ^ 38 = φκ t := by
    intro σ a s t ha hc
    have h := (hleaf σ).2
    rw [ha, ev2_phi] at h
    exact chars_of_cert hc h
  -- Lemma 12.4: not both `X = 3` and `X = 5`
  have hnot : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7, res (emb σ (x / (1 - x))) = φκ 3 →
      res (emb τ (x / (1 - x))) = φκ 5 → False := by
    intro σ τ h3 h5
    obtain ⟨y3, y13⟩ := hY σ 3 h3 hc3
    obtain ⟨y5, y15⟩ := hY τ 5 h5 hc5
    obtain ⟨z0, z1, z2, z3, r0, r1, r2, r3, c0, c1, c2, c3⟩ := place_chars σ (hpt σ) h3
      (by decide : (1 + 3 : ZMod 7) * 2 = 1) (by decide : (3 * 2 : ZMod 7) = 6) y3 y13 ht3 hu
    obtain ⟨w0, w1, w2, w3, s0, s1, s2, s3, d0, d1, d2, d3⟩ := place_chars τ (hpt τ) h5
      (by decide : (1 + 5 : ZMod 7) * 6 = 1) (by decide : (5 * 6 : ZMod 7) = 2) y5 y15 ht5 hv
    obtain ⟨hσx, hσ1x, hσy, hσ1y⟩ := F.hU σ
    obtain ⟨hτx, hτ1x, hτy, hτ1y⟩ := F.hU τ
    exact Mod9.mod9_obstruction ρ hm0 F.hx0 F.hy0 E1 E2 σ τ hσx hσy hσ1x hσ1y hτx hτy hτ1x
      hτ1y r0 r1 r2 r3 s0 s1 s2 s3 c0 c1 c2 c3 d0 d1 d2 d3 hom
  -- the count
  rw [← Branch7.card_embeddings, ← Finset.card_univ, ← Finset.card_image_of_injective _ hf]
  by_cases h3 : ∃ σ : K →ₐ[ℚ] PadicAlgCl 7, res (emb σ (x / (1 - x))) = φκ 3
  · obtain ⟨σ3, hσ3⟩ := h3
    have hall : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, res (emb σ (x / (1 - x))) = φκ 3 := fun σ =>
      (hX σ).resolve_right fun h5 => hnot σ3 σ hσ3 h5
    refine (leaf_card φκ hl3.1 _ fun z hz => ?_).trans hl3.2
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨?_, (hleaf σ).2⟩
    show ev1 φκ (res (emb σ (x / (1 - x)))) [4, 1] = 0
    rw [hall σ, ev1_phi]
    have h0 : fevZ [4, 1] (3 : ZMod 7) = 0 := by decide
    rw [h0, map_zero]
  · have hall : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, res (emb σ (x / (1 - x))) = φκ 5 := fun σ =>
      (hX σ).resolve_left fun h => h3 ⟨σ, h⟩
    refine (leaf_card φκ hl5.1 _ fun z hz => ?_).trans hl5.2
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨?_, (hleaf σ).2⟩
    show ev1 φκ (res (emb σ (x / (1 - x)))) [2, 1] = 0
    rw [hall σ, ev1_phi]
    have h0 : fevZ [2, 1] (5 : ZMod 7) = 0 := by decide
    rw [h0, map_zero]

/-- The fibre `(1, 0, 3, 1, 3, 6)`. -/
theorem cubA_card [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    (F : Sec16.T163.KF a b d B C r x y (1, 0, 3, 1, 3, 6)) : Module.finrank ℚ K ≤ 3 :=
  cub_card ρ F cubA certA3 certA5 (t3' := 2) (t5' := 1) (by decide) (by decide)
    (u0 := 0) (u1 := 1) (u2 := 1) (u3 := 2) (v0 := 1) (v1 := 0) (v2 := 0) (v3 := 0)
    (by decide) (by decide) (by decide) leafA3 leafA5

/-- The fibre `(1, 0, 5, 1, 1, 6)`. -/
theorem cubB_card [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    (F : Sec16.T163.KF a b d B C r x y (1, 0, 5, 1, 1, 6)) : Module.finrank ℚ K ≤ 3 :=
  cub_card ρ F cubB certB3 certB5 (t3' := 1) (t5' := 4) (by decide) (by decide)
    (u0 := 0) (u1 := 0) (u2 := 1) (u3 := 0) (v0 := 1) (v1 := 2) (v2 := 0) (v3 := 1)
    (by decide) (by decide) (by decide) leafB3 leafB5

/-- **The cubic fibres: `[K : ℚ] ≤ 3`.** -/
theorem cub_census [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {v : Sec16.R6} (hv : v ∈ cubFibs) (F : Sec16.T163.KF a b d B C r x y v) :
    Module.finrank ℚ K ≤ 3 := by
  simp only [cubFibs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | rfl
  · exact cubA_card ρ F
  · exact cubB_card ρ F

end NahmDR.NInt
