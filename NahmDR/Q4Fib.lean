import NahmDR.Q4Sem
import NahmDR.U1S
import NahmDR.Rep14Sem
import NahmDR.Q4C1
import NahmDR.Q4C2

/-!
# The canonical five-point fibres (Section 11.4, Lemma 11.2(i))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the four bound-five
fibres `(a, b, d, B, C; r) ≡ (1, 6, d₀, 4, C₀; 1)` of the canonical census (Lemma 11.2(i)),
with `a = 1` exactly, integral shifts and scalar, and only the two canonical global units.
The leaves of `Elim14.solve` at the fibre (`U1S.fibL`) are: the rational leaf `m = X - 1`, the
quartic leaf `m = c · f̄`, `f̄ = (T² − t₀T − n₀)² + 4(t₁T + n₁)²`, on which `(θ, Y')` lies, and
leaves without points (`fibQ`). The refinement of `Q4Sem` excludes the quartic leaf
(`quartic_place`), so every determinant-unit place lies over the rational point and there is
at most one (`five_canon`).

* The residue tower `RW E = 𝔽₇[ι][θ]` and its evaluation `homR` at `(ῑ, X̄)` (`qhomG` twice).
* `quartic_place`: the roots `ιO` (`ιO² = -4`) and `θO` (`θO² = n + tθO`, `θ̄O = X̄`) in `O₇`, the
  lift `(X', Y')` in the residue disc of the place, and `Q4.quartic_false`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace NahmDR.Q4

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Brg14 NahmDR.Brg14Q NahmDR.JetL NahmDR.Mix14 FPoly BPoly Elim14 Kap14
  NahmDR.Asm22

/-! ## The evaluation at the residues -/

section Hom

variable (E : QE) {ib xb : κ7} (hi : ib * ib = φκ (-((4 : ℕ) : ZMod 7)) + φκ 0 * ib)

/-- `𝔽₇[ι] → κ₇`, `ι ↦ ῑ`. -/
def homI : RI →+* κ7 := qhomG φκ ib hi

theorem homI_apply (z : RI) : homI hi z = φκ z.re + φκ z.im * ib := rfl

theorem homI_nR : homI hi (nR E) = φκ (E.n0 : ZMod 7) + φκ (E.n1 : ZMod 7) * ib := rfl
theorem homI_tR : homI hi (tR E) = φκ (E.t0 : ZMod 7) + φκ (E.t1 : ZMod 7) * ib := rfl

variable (hx : xb * xb = homI hi (nR E) + homI hi (tR E) * xb)

/-- `𝔽₇[ι][θ] → κ₇`, `θ ↦ X̄`. -/
def homR : RW E →+* κ7 := qhomG (homI hi) xb hx

theorem homR_apply (z : RW E) : homR E hi hx z = homI hi z.re + homI hi z.im * xb := rfl

theorem homR_cR (a : ZMod 7) : homR E hi hx (cR a) = φκ a := by
  rw [homR_apply]
  show homI hi ⟨a, 0⟩ + homI hi 0 * xb = φκ a
  rw [map_zero, zero_mul, add_zero, homI_apply]
  show φκ a + φκ 0 * ib = φκ a
  rw [map_zero, zero_mul, add_zero]

theorem homR_thR : homR E hi hx thR = xb := by
  rw [homR_apply]
  show homI hi 0 + homI hi 1 * xb = xb
  rw [map_zero, map_one, zero_add, one_mul]

theorem homR_mkR (p : ℕ × ℕ × ℕ × ℕ) :
    homR E hi hx (mkR p) = φκ (p.1 : ZMod 7) + φκ (p.2.1 : ZMod 7) * ib +
      (φκ (p.2.2.1 : ZMod 7) + φκ (p.2.2.2 : ZMod 7) * ib) * xb := rfl

theorem homR_ev1R (z : RW E) : ∀ l : FP, homR E hi hx (ev1R z l) = ev1 φκ (homR E hi hx z) l
  | [] => by
    show homR E hi hx 0 = ev1 φκ (homR E hi hx z) []
    rw [map_zero, ev1_nil]
  | a :: l => by
    show homR E hi hx (cR a + z * ev1R z l) = ev1 φκ (homR E hi hx z) (a :: l)
    rw [map_add, map_mul, homR_cR, homR_ev1R z l, ev1_cons]

theorem homR_ev2R (z w : RW E) :
    ∀ G : BP, homR E hi hx (ev2R z w G) = ev2 φκ (homR E hi hx z) (homR E hi hx w) G
  | [] => by
    show homR E hi hx 0 = ev2 φκ (homR E hi hx z) (homR E hi hx w) []
    rw [map_zero, ev2_nil]
  | c :: l => by
    show homR E hi hx (ev1R z c + w * ev2R z w l) =
      ev2 φκ (homR E hi hx z) (homR E hi hx w) (c :: l)
    rw [map_add, map_mul, homR_ev1R, homR_ev2R z w l, ev2_cons]

end Hom

/-- `f̄(x) = A² + 4B²`, `A = x² − t₀x − n₀`, `B = t₁x + n₁`. -/
theorem ev1_fquart (E : QE) (x : κ7) :
    ev1 φκ x (fquart E) =
      (x * x - φκ (E.t0 : ZMod 7) * x - φκ (E.n0 : ZMod 7)) ^ 2 +
        φκ 4 * (φκ (E.t1 : ZMod 7) * x + φκ (E.n1 : ZMod 7)) ^ 2 := by
  simp only [fquart, ev1_fadd, ev1_fsmul, ev1_fmul, ev1_cons, ev1_nil, map_neg, map_one]
  ring

/-! ## Roots in `O₇` -/

/-- A root of `ι² = -4` in `O₇`. -/
theorem exists_iota : ∃ ιO : O7, ιO * ιO = -((4 : ℕ) : O7) ∧ ∃ κ : PadicAlgCl 7,
    ((ιO : O7) : C7) = Branch7.ιA κ ∧ κ * κ = -4 := by
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (-(4 : PadicAlgCl 7)) (by norm_num : 0 < 2)
  have hκ2 : κ * κ = -4 := by rw [← sq, hκ]
  have h2 : Branch7.ιA κ * Branch7.ιA κ = -((4 : ℕ) : C7) := by
    rw [← map_mul, hκ2, map_neg, map_ofNat, Nat.cast_ofNat]
  have nι : ‖Branch7.ιA κ‖ = 1 := by
    have h := congrArg norm h2
    rw [norm_mul, norm_neg, Branch7.C7.norm_natCast_eq_one (by decide : Nat.Coprime 7 4)] at h
    refine (mul_self_eq_one_iff.mp h).resolve_right fun h' => ?_
    have := norm_nonneg (Branch7.ιA κ)
    linarith
  refine ⟨⟨_, mem_O7.mpr nι.le⟩, ?_, κ, rfl, hκ2⟩
  apply Subtype.ext
  rw [MulMemClass.coe_mul, NegMemClass.coe_neg, Subring.coe_natCast]
  exact h2

/-- A root of `θ² = n + tθ` in `O₇` with a given residue root. -/
theorem exists_theta (E : QE) {ιO : O7} {κ : PadicAlgCl 7} (hικ : ((ιO : O7) : C7) = Branch7.ιA κ)
    {xb : κ7}
    (hx : xb * xb = πκ (nO E ιO) + πκ (tO E ιO) * xb) :
    ∃ θO : O7, θO * θO = nO E ιO + tO E ιO * θO ∧ πκ θO = xb := by
  -- the two roots in the algebraic closure
  obtain ⟨tk, htk⟩ : ∃ s : PadicAlgCl 7, s = (E.t0 : PadicAlgCl 7) + (E.t1 : PadicAlgCl 7) * κ :=
    ⟨_, rfl⟩
  obtain ⟨nk, hnk⟩ : ∃ s : PadicAlgCl 7, s = (E.n0 : PadicAlgCl 7) + (E.n1 : PadicAlgCl 7) * κ :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (tk * tk + 4 * nk) (by norm_num : 0 < 2)
  have ht : ((tO E ιO : O7) : C7) = Branch7.ιA tk := by
    rw [htk, tO, AddMemClass.coe_add, MulMemClass.coe_mul, Subring.coe_natCast,
      Subring.coe_natCast, hικ, map_add, map_mul, map_natCast, map_natCast]
  have hn : ((nO E ιO : O7) : C7) = Branch7.ιA nk := by
    rw [hnk, nO, AddMemClass.coe_add, MulMemClass.coe_mul, Subring.coe_natCast,
      Subring.coe_natCast, hικ, map_add, map_mul, map_natCast, map_natCast]
  have nt : ‖Branch7.ιA tk‖ ≤ 1 := by rw [← ht]; exact mem_O7.mp (tO E ιO).2
  have nn : ‖Branch7.ιA nk‖ ≤ 1 := by rw [← hn]; exact mem_O7.mp (nO E ιO).2
  -- a root of `θ² = n + tθ` is integral
  have integ : ∀ θ : C7, θ * θ = Branch7.ιA nk + Branch7.ιA tk * θ → ‖θ‖ ≤ 1 := by
    intro θ hθ
    by_contra hgt
    push_neg at hgt
    have h1 : ‖Branch7.ιA nk + Branch7.ιA tk * θ‖ ≤ ‖θ‖ := by
      refine nle_add (nn.trans hgt.le) ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) nt
    rw [← hθ, norm_mul] at h1
    have h2 : ‖θ‖ * ‖θ‖ > ‖θ‖ := by nlinarith
    linarith
  obtain ⟨h, hh⟩ : ∃ h : PadicAlgCl 7, 2 * h = 1 :=
    ⟨(2 : PadicAlgCl 7)⁻¹, mul_inv_cancel₀ two_ne_zero⟩
  obtain ⟨r1, hr1⟩ : ∃ r : PadicAlgCl 7, r = (tk + w) * h := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r : PadicAlgCl 7, r = (tk - w) * h := ⟨_, rfl⟩
  have hw2 : w * w = tk * tk + 4 * nk := by rw [← sq, hw]
  have er1 : r1 * r1 = nk + tk * r1 := by
    rw [hr1]
    linear_combination (h ^ 2) * hw2 + (h * tk ^ 2 + h * tk * w + (2 * h + 1) * nk) * hh
  have er2 : r2 * r2 = nk + tk * r2 := by
    rw [hr2]
    linear_combination (h ^ 2) * hw2 + (h * tk ^ 2 - h * tk * w + (2 * h + 1) * nk) * hh
  have hsum : r1 + r2 = tk := by
    rw [hr1, hr2]
    linear_combination tk * hh
  have er1C : Branch7.ιA r1 * Branch7.ιA r1 = Branch7.ιA nk + Branch7.ιA tk * Branch7.ιA r1 := by
    rw [← map_mul, er1, map_add, map_mul]
  have er2C : Branch7.ιA r2 * Branch7.ιA r2 = Branch7.ιA nk + Branch7.ιA tk * Branch7.ιA r2 := by
    rw [← map_mul, er2, map_add, map_mul]
  obtain ⟨θ1, hθ1⟩ : ∃ θ : O7, (θ : C7) = Branch7.ιA r1 := ⟨⟨_, mem_O7.mpr (integ _ er1C)⟩, rfl⟩
  obtain ⟨θ2, hθ2⟩ : ∃ θ : O7, (θ : C7) = Branch7.ιA r2 := ⟨⟨_, mem_O7.mpr (integ _ er2C)⟩, rfl⟩
  have e1 : θ1 * θ1 = nO E ιO + tO E ιO * θ1 := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, AddMemClass.coe_add, MulMemClass.coe_mul, hθ1, ht, hn]
    exact er1C
  have e2 : θ2 * θ2 = nO E ιO + tO E ιO * θ2 := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, AddMemClass.coe_add, MulMemClass.coe_mul, hθ2, ht, hn]
    exact er2C
  have es : θ1 + θ2 = tO E ιO := by
    apply Subtype.ext
    rw [AddMemClass.coe_add, hθ1, hθ2, ht, ← map_add, hsum]
  -- one of them has the residue `xb`
  have key : (xb - πκ θ1) * (xb - πκ θ2) = 0 := by
    have h1 := congrArg πκ e1
    have hs := congrArg πκ es
    rw [map_mul, map_add, map_mul] at h1
    rw [map_add] at hs
    rw [← hs] at hx h1
    linear_combination hx - h1
  rcases mul_eq_zero.mp key with h | h
  · exact ⟨θ1, e1, (sub_eq_zero.mp h).symm⟩
  · exact ⟨θ2, e2, (sub_eq_zero.mp h).symm⟩

/-! ## The quartic leaf is empty -/

theorem q4Fib_spec {E : QE} (h : q4Fib E = true) :
    q4OK E = true ∧ fibQ E = true ∧ liftRes E = true := by
  unfold q4Fib at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

/-- The residue of a natural number modulo `7`. -/
theorem κ_nat_mod (n : ℕ) : (n : κ7) = ((n % 7 : ℕ) : κ7) := by
  have h : ((n : ZMod 7) : ZMod 7) = ((n % 7 : ℕ) : ZMod 7) := by
    rw [ZMod.natCast_mod]
  have e1 : φκ (n : ZMod 7) = (n : κ7) := map_natCast φκ n
  have e2 : φκ ((n % 7 : ℕ) : ZMod 7) = ((n % 7 : ℕ) : κ7) := map_natCast φκ _
  rw [← e1, ← e2, h]

set_option maxHeartbeats 4000000 in
/-- **No determinant-unit place on the quartic leaf** (Section 11.4). -/
theorem quartic_place (E : QE) (hE : q4Fib E = true) {p : FP × BP}
    (hpL : p ∈ fibE E) (hq : quartLeaf E p = true)
    (hlin : U1S.linLeaf p = true) (hd0 : E.d0 < 7) (hC0 : E.C0 < 7)
    {bq dq Bq Cq rq : ℚ} (cb : ‖(bq : C7) - ((6 : ℕ) : C7)‖ < 1)
    (cd : ‖(dq : C7) - ((E.d0 : ℕ) : C7)‖ < 1) (cB : ‖(Bq : C7) - ((4 : ℕ) : C7)‖ < 1)
    (cC : ‖(Cq : C7) - ((E.C0 : ℕ) : C7)‖ < 1) (cr : ‖(rq : C7) - ((1 : ℕ) : C7)‖ < 1)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : ((1 : ℚ) : C7) * m = α)
    (hb : (bq : C7) * m = β) (hd : (dq : C7) * m = δ)
    {x y X Y : C7} (P : PtFacts ((1 : ℚ) : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7)
      m α β δ x y X Y)
    (hDu : ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) X Y‖ = 1)
    (hon : OnLeaf φκ (res X) (res Y) p) : False := by
  obtain ⟨hok, hfib, hlr⟩ := q4Fib_spec hE
  -- the leaf
  have hsh := hfib
  simp only [fibQ, Bool.and_eq_true] at hsh
  obtain ⟨⟨hshape, -⟩, -⟩ := hsh
  have hp1 := List.all_eq_true.mp hshape p hpL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1
  have hleaf : leafOK p = true := hp1.1
  have hlin2 : (btr p.2).length = 2 := by simpa [U1S.linLeaf] using hlin
  simp only [quartLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨⟨hc0, hmq⟩, hG⟩ := hq
  -- the residues of the place
  have nX : ‖X‖ = 1 := P.uX
  have nY : ‖Y‖ = 1 := P.uY
  obtain ⟨xb, hxb⟩ : ∃ z : κ7, z = res X := ⟨_, rfl⟩
  have hm0 : ev1 φκ xb p.1 = 0 := by rw [hxb]; exact hon.1
  -- `f̄(X̄) = 0`
  have hf : ev1 φκ xb (fquart E) = 0 := by
    have e1 : ev1 φκ xb p.1 = φκ (flc p.1) * ev1 φκ xb (fquart E) := by
      rw [← ev1_ftr φκ (x := xb) p.1, hmq, ev1_ftr, ev1_fsmul]
    rw [e1] at hm0
    have hne : φκ (flc p.1) ≠ 0 := fun h0 => hc0 (φκ.injective (by rw [h0, map_zero]))
    exact (mul_eq_zero.mp hm0).resolve_left hne
  rw [ev1_fquart] at hf
  -- `ι` with `ι² = -4`, and the sign with `A = ±ιB`
  obtain ⟨ιO, hιO, κ, hικ, hκ⟩ := exists_iota
  have hι2 : πκ ιO * πκ ιO = -4 := by
    rw [← map_mul, hιO, map_neg, map_natCast, Nat.cast_ofNat]
  have h4 : φκ 4 = (4 : κ7) := map_ofNat φκ 4
  rw [h4] at hf
  obtain ⟨A, hA⟩ : ∃ z : κ7, z = xb * xb - φκ (E.t0 : ZMod 7) * xb - φκ (E.n0 : ZMod 7) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ z : κ7, z = φκ (E.t1 : ZMod 7) * xb + φκ (E.n1 : ZMod 7) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hf
  have hfac : (A - πκ ιO * B) * (A + πκ ιO * B) = 0 := by
    linear_combination hf - B ^ 2 * hι2
  -- the root `ι₁ = ±ιO` and its preimage in the algebraic closure
  obtain ⟨ι1, κ1, hι1, hικ1, hAB⟩ : ∃ (ι1 : O7) (κ1 : PadicAlgCl 7),
      ι1 * ι1 = -((4 : ℕ) : O7) ∧ ((ι1 : O7) : C7) = Branch7.ιA κ1 ∧ A - πκ ι1 * B = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact ⟨ιO, κ, hιO, hικ, h⟩
    · refine ⟨-ιO, -κ, by rw [neg_mul_neg]; exact hιO, ?_, ?_⟩
      · rw [NegMemClass.coe_neg, hικ, map_neg]
      · rw [map_neg]
        linear_combination h
  -- `θO` with residue `X̄`
  have hxq : xb * xb = πκ (nO E ι1) + πκ (tO E ι1) * xb := by
    have en : πκ (nO E ι1) = φκ (E.n0 : ZMod 7) + φκ (E.n1 : ZMod 7) * πκ ι1 := by
      simp only [nO, map_add, map_mul, map_natCast]
    have et : πκ (tO E ι1) = φκ (E.t0 : ZMod 7) + φκ (E.t1 : ZMod 7) * πκ ι1 := by
      simp only [tO, map_add, map_mul, map_natCast]
    rw [en, et]
    rw [hA, hB] at hAB
    linear_combination hAB
  obtain ⟨θO, hθO, hθres⟩ := exists_theta E hικ1 hxq
  -- the lift in the residue disc of the place
  simp only [liftRes, Bool.and_eq_true, decide_eq_true_eq] at hlr
  obtain ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩ := hlr
  have hXres : πκ (mkO E.X ι1 θO) = xb := by
    rw [mkO]
    simp only [map_add, map_mul, map_natCast]
    rw [κ_nat_mod E.X.1, κ_nat_mod E.X.2.1, κ_nat_mod E.X.2.2.1, κ_nat_mod E.X.2.2.2, l0, l1, l2,
      l3, hθres]
    simp
  have cXX : ‖X - ((mkO E.X ι1 θO : O7) : C7)‖ < 1 := by
    have h := (RK_res nX.le).sub (⟨mkO E.X ι1 θO, rfl, hXres.trans hxb⟩ : RK (res X)
      ((mkO E.X ι1 θO : O7) : C7))
    rw [sub_self] at h
    exact h.eq_zero_iff.mp rfl
  -- the second coordinate, from the leaf
  have hi : πκ ι1 * πκ ι1 = φκ (-((4 : ℕ) : ZMod 7)) + φκ 0 * πκ ι1 := by
    rw [map_zero, zero_mul, add_zero, map_neg, map_natCast, ← map_mul, hι1, map_neg,
      map_natCast]
  have hx' : xb * xb = homI hi (nR E) + homI hi (tR E) * xb := by
    rw [homI_nR, homI_tR]
    have en : φκ (E.n0 : ZMod 7) + φκ (E.n1 : ZMod 7) * πκ ι1 = πκ (nO E ι1) := by
      simp only [nO, map_add, map_mul, map_natCast]
    have et : φκ (E.t0 : ZMod 7) + φκ (E.t1 : ZMod 7) * πκ ι1 = πκ (tO E ι1) := by
      simp only [tO, map_add, map_mul, map_natCast]
    rw [en, et]
    exact hxq
  have hYres : homR E hi hx' (mkR E.Y) = πκ (mkO E.Y ι1 θO) := by
    rw [homR_mkR, mkO]
    simp only [map_add, map_mul, map_natCast, hθres]
  have hon' : OnLeaf φκ xb (homR E hi hx' (mkR E.Y)) p := by
    refine ⟨hm0, ?_⟩
    have h := homR_ev2R E hi hx' thR (mkR E.Y) p.2
    rw [hG, map_zero, homR_thR] at h
    exact h.symm
  have honY : OnLeaf φκ xb (res Y) p := by
    rw [hxb]
    exact hon
  have hYeq : res Y = homR E hi hx' (mkR E.Y) := U1S.onLeaf_lin φκ hleaf hlin2 honY hon'
  have cYY : ‖Y - ((mkO E.Y ι1 θO : O7) : C7)‖ < 1 := by
    have h := (RK_res nY.le).sub (⟨mkO E.Y ι1 θO, rfl, (hYeq.trans hYres).symm⟩ : RK (res Y)
      ((mkO E.Y ι1 θO : O7) : C7))
    rw [sub_self] at h
    exact h.eq_zero_iff.mp rfl
  -- the parameters and the point
  obtain ⟨ib, db⟩ := Rep14.qmod2_digit (by norm_num : 6 < 7) cb
  obtain ⟨idd, dd⟩ := Rep14.qmod2_digit hd0 cd
  obtain ⟨iB, dB⟩ := Rep14.qmod2_digit (by norm_num : 4 < 7) cB
  obtain ⟨iC, dC⟩ := Rep14.qmod2_digit hC0 cC
  obtain ⟨ir, dr⟩ := Rep14.qmod2_digit (by norm_num : 1 < 7) cr
  have h1x : (1 : C7) - x ≠ 0 := Brg14.ne_zero_of_norm_one P.u1x
  have h1y : (1 : C7) - y ≠ 0 := Brg14.ne_zero_of_norm_one P.u1y
  have eX : x / (1 - x) = X := by rw [div_eq_iff h1x]; exact P.hXx.symm
  have eY : y / (1 - y) = Y := by rw [div_eq_iff h1y]; exact P.hYy.symm
  have h1 := Psi_one P.h1
  have h2 := Psi_zero (P.hl 2 (by decide))
  rw [← eX, ← eY] at h1 h2 hDu
  refine quartic_false E hι1 hθO hok ib idd iB iC ir db dd dB dC dr hm ha hb hd P.ux P.u1x P.uy
    P.u1y P.E1 P.E2 hDu (by rw [eX]; exact cXX) (by rw [eY]; exact cYY) ?_ h2
  rw [h1]
  ring

/-! ## At most one place -/

theorem list_le_one_eq {α : Type*} {l : List α} (h : l.length ≤ 1) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩
  · simp at ha
  · simp only [List.mem_singleton] at ha hb
    rw [ha, hb]
  · simp at h

set_option maxHeartbeats 4000000 in
/-- **The canonical five-point fibres** (Lemma 11.2(i), six-fibre refinement): at most one
determinant-unit place. -/
theorem five_canon (E : QE) (hE : q4Fib E = true) (hd0 : E.d0 < 7) (hC0 : E.C0 < 7)
    {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {bq dq Bq Cq rq : ℚ} (ha : ((1 : ℚ) : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ)
    (cb : ‖(bq : C7) - ((6 : ℕ) : C7)‖ < 1) (cd : ‖(dq : C7) - ((E.d0 : ℕ) : C7)‖ < 1)
    (cB : ‖(Bq : C7) - ((4 : ℕ) : C7)‖ < 1) (cC : ‖(Cq : C7) - ((E.C0 : ℕ) : C7)‖ < 1)
    (cr : ‖(rq : C7) - ((1 : ℕ) : C7)‖ < 1)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts ((1 : ℚ) : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7)
      (rq : C7) m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 1 := by
  classical
  obtain ⟨hok, hfib, hlr⟩ := q4Fib_spec hE
  have hfib' := hfib
  simp only [fibQ, Bool.and_eq_true, decide_eq_true_eq] at hfib'
  obtain ⟨⟨hshape, hall⟩, hone⟩ := hfib'
  have hshape' : (fibE E).all (fun p => leafOK p && decide ((btr p.2).length ≤ 2)) = true :=
    hshape
  have ca : ‖((1 : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_one, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  -- each place lies on the linear rational leaf
  have leaf : ∀ i, ∃ p ∈ (fibE E).filter (fun p => U1S.linLeaf p && ratLeaf1 p),
      OnLeaf φκ (res (X i)) (res (Y i)) p := by
    intro i
    have P := hpt i
    have hpf := DU14.point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) (Psi_one P.h1)
      (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
      (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)
    try dsimp only at hpf
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, -⟩ := hpf
    obtain ⟨p, hp, hon⟩ := solve_sound φκ h1 h2 h3 hx hx1 hy hy1 hD
    have hpL : p ∈ fibE E := hp
    have hp1 := List.all_eq_true.mp hshape' p hpL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1
    have hlin : U1S.linLeaf p = true := by
      by_contra hl
      have h2 : ¬ (btr p.2).length = 2 := by simpa [U1S.linLeaf] using hl
      exact U1S.not_onLeaf_const φκ hp1.1 (by omega) hon
    have hc := List.all_eq_true.mp hall p hpL
    simp only [hlin, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with hr | hq
    · exact ⟨p, List.mem_filter.mpr ⟨hpL, by simp [hlin, hr]⟩, hon⟩
    · exact (quartic_place E hE hpL hq hlin hd0 hC0 cb cd cB cC cr hm ha hb hd P (hDu i)
        hon).elim
  -- all places have the same residues
  have same : ∀ i j, res (X i) = res (X j) ∧ res (Y i) = res (Y j) := by
    intro i j
    obtain ⟨p, hp, hon⟩ := leaf i
    obtain ⟨q, hq, hon'⟩ := leaf j
    have hpq : p = q := list_le_one_eq hone hp hq
    subst hpq
    obtain ⟨hpL, hpr⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true] at hpr
    obtain ⟨hlin, hrat⟩ := hpr
    have hp1 := List.all_eq_true.mp hshape' p hpL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1
    have hlin2 : (btr p.2).length = 2 := by simpa [U1S.linLeaf] using hlin
    have hr : ftr p.1 = [6, 1] := by simpa [ratLeaf1] using hrat
    have xval : ∀ z w : κ7, OnLeaf φκ z w p → z = -φκ 6 := by
      intro z w hk
      have h := hk.1
      rw [← ev1_ftr, hr, ev1_cons, ev1_cons, ev1_nil, map_one] at h
      linear_combination h
    have ex : res (X i) = res (X j) := (xval _ _ hon).trans (xval _ _ hon').symm
    refine ⟨ex, ?_⟩
    have hon'' : OnLeaf φκ (res (X i)) (res (Y j)) p := by
      rw [ex]
      exact hon'
    exact U1S.onLeaf_lin φκ hp1.1 hlin2 hon hon''
  -- the points are determined by their residues
  have hinj' : ∀ i j : ι, i = j := by
    intro i j
    obtain ⟨e1, e2⟩ := same i j
    have P := hpt i
    have Q := hpt j
    have nXX : ‖X j - X i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uX.le Q.uX.le e1
    have nYY : ‖Y j - Y i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uY.le Q.uY.le e2
    have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
      linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
    have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
      linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
    have ndx : ‖x j - x i‖ < 1 := by
      rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
      exact nXX
    have ndy : ‖y j - y i‖ < 1 := by
      rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
      exact nYY
    obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1
      P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
    exact (hinj j i ex ey).symm
  exact Fintype.card_le_one_iff.mpr hinj'

end NahmDR.Q4
