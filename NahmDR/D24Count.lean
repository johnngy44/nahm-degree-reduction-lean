import Mathlib

/-!
# Lemma 4.24 in dimension form

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Lemma 4.24, in the form used by the Lean proof of Theorem 4.1. Let `k` be a field and let
`F, G ∈ k[X, Y]` be nonzero polynomials with no common factor of positive degree (`IsRelPrime`).
Let `p, q` be the degrees of `F` in `X` and in `Y`, and `w, h` those of `G`. Then
`k[X, Y] ⧸ (F, G)` is finite-dimensional over `k`, of dimension at most `p h + q w`
(`finrank_quot_le`).

The paper bounds the number of common zeros by `p h + q w`. The dimension of the quotient bounds
that number too, and it is the form needed for Theorem 4.1: there the quotient maps onto
`ℚ[X₀, Y₀]` for the Nahm point `(X₀, Y₀)`, so the degree of `ℚ(x, y)` is at most `p h + q w`,
with no use of embeddings or conjugates.

Proof (the paper's dimension count, without points). `V k m n` is the space of polynomials of
degree at most `m` in `X` and at most `n` in `Y`, of dimension `(m + 1)(n + 1)`. For `t ≥ 0`, the
subspaces `U = F · V (w + t) (h + t)` and `U' = G · V (p + t) (q + t)` of
`V (p + w + t) (q + h + t)` lie in the ideal `(F, G)`. Coprimality gives `U ⊓ U' ≤ F G · V t t`,
so the image of `V (p + w + t) (q + h + t)` in the quotient has dimension at most
`(p + w + t + 1)(q + h + t + 1) − (w + t + 1)(h + t + 1) − (p + t + 1)(q + t + 1) + (t + 1)²`,
which is `p h + q w` (`finrank_image_le`). Every element of the quotient lies in one of these
images, and they increase with `t`; an image of largest dimension is therefore the whole quotient.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

variable {k : Type*} [Field k]

/-! ## Polynomials of bounded degree in each variable -/

/-- Exponent vectors `s` with `s 0 ≤ m` and `s 1 ≤ n`. -/
def box (m n : ℕ) : Set (Fin 2 →₀ ℕ) := {s | s 0 ≤ m ∧ s 1 ≤ n}

theorem mem_box {m n : ℕ} {s : Fin 2 →₀ ℕ} : s ∈ box m n ↔ s 0 ≤ m ∧ s 1 ≤ n := Iff.rfl

theorem pair_apply_zero (i j : ℕ) :
    (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 0 = i := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero]

theorem pair_apply_one (i j : ℕ) :
    (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 1 = j := by
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Finsupp.single_eq_same, zero_add]

/-- The exponent vectors of `box m n` are the pairs `(i, j)` with `i ≤ m`, `j ≤ n`. -/
def boxEquiv (m n : ℕ) : box m n ≃ Fin (m + 1) × Fin (n + 1) where
  toFun s := (⟨s.1 0, Nat.lt_succ_of_le (mem_box.1 s.2).1⟩,
    ⟨s.1 1, Nat.lt_succ_of_le (mem_box.1 s.2).2⟩)
  invFun ij := ⟨Finsupp.single (0 : Fin 2) (ij.1 : ℕ) + Finsupp.single (1 : Fin 2) (ij.2 : ℕ), by
    refine mem_box.2 ⟨?_, ?_⟩
    · rw [pair_apply_zero]
      exact Nat.le_of_lt_succ ij.1.2
    · rw [pair_apply_one]
      exact Nat.le_of_lt_succ ij.2.2⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact pair_apply_zero _ _
    · exact pair_apply_one _ _
  right_inv ij := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact pair_apply_zero _ _
    · exact pair_apply_one _ _

instance (m n : ℕ) : Finite (box m n) := Finite.of_equiv _ (boxEquiv m n).symm

variable (k) in
/-- `V k m n`: the polynomials of degree at most `m` in `X 0` and at most `n` in `X 1`. -/
def V (m n : ℕ) : Submodule k (MvPolynomial (Fin 2) k) := restrictSupport k (box m n)

theorem mem_V {m n : ℕ} {f : MvPolynomial (Fin 2) k} :
    f ∈ V k m n ↔ degreeOf 0 f ≤ m ∧ degreeOf 1 f ≤ n := by
  rw [V, restrictSupport, Finsupp.mem_supported, degreeOf_le_iff, degreeOf_le_iff]
  constructor
  · intro hf
    exact ⟨fun s hs => (mem_box.1 (hf (Finset.mem_coe.2 hs))).1,
      fun s hs => (mem_box.1 (hf (Finset.mem_coe.2 hs))).2⟩
  · rintro ⟨h0, h1⟩ s hs
    exact mem_box.2 ⟨h0 s (Finset.mem_coe.1 hs), h1 s (Finset.mem_coe.1 hs)⟩

instance (m n : ℕ) : FiniteDimensional k (V k m n) :=
  Module.Finite.of_basis (basisRestrictSupport k (box m n))

theorem finrank_V (m n : ℕ) : Module.finrank k (V k m n) = (m + 1) * (n + 1) := by
  rw [show V k m n = restrictSupport k (box m n) from rfl,
    Module.finrank_eq_nat_card_basis (basisRestrictSupport k (box m n)),
    Nat.card_congr (boxEquiv m n)]
  simp

theorem V_mono {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') : V k m n ≤ V k m' n' := by
  intro f hf
  rw [mem_V] at hf ⊢
  exact ⟨hf.1.trans hm, hf.2.trans hn⟩

/-! ## Degrees add under multiplication -/

theorem degreeOf_zero_mul {n : ℕ} {f g : MvPolynomial (Fin (n + 1)) k} (hf : f ≠ 0)
    (hg : g ≠ 0) : degreeOf 0 (f * g) = degreeOf 0 f + degreeOf 0 g := by
  have hf' : finSuccEquiv k n f ≠ 0 := by simpa using hf
  have hg' : finSuccEquiv k n g ≠ 0 := by simpa using hg
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, map_mul,
    Polynomial.natDegree_mul hf' hg']

theorem degreeOf_zero_mul' {f g : MvPolynomial (Fin 2) k} (hf : f ≠ 0) (hg : g ≠ 0) :
    degreeOf 0 (f * g) = degreeOf 0 f + degreeOf 0 g :=
  degreeOf_zero_mul (n := 1) hf hg

theorem degreeOf_one_eq (p : MvPolynomial (Fin 2) k) :
    degreeOf 1 p = degreeOf 0 (rename (Equiv.swap (0 : Fin 2) 1) p) := by
  rw [← degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 1,
    Equiv.swap_apply_right]

theorem degreeOf_one_mul {f g : MvPolynomial (Fin 2) k} (hf : f ≠ 0) (hg : g ≠ 0) :
    degreeOf 1 (f * g) = degreeOf 1 f + degreeOf 1 g := by
  have hinj := rename_injective (R := k) _ (Equiv.swap (0 : Fin 2) 1).injective
  have hf' : rename (Equiv.swap (0 : Fin 2) 1) f ≠ 0 := fun h => hf (hinj (by rw [h, map_zero]))
  have hg' : rename (Equiv.swap (0 : Fin 2) 1) g ≠ 0 := fun h => hg (hinj (by rw [h, map_zero]))
  rw [degreeOf_one_eq, degreeOf_one_eq f, degreeOf_one_eq g, map_mul]
  exact degreeOf_zero_mul' hf' hg'

/-! ## The image of a box in the quotient -/

variable (k) in
/-- The quotient map `k[X, Y] → k[X, Y] ⧸ (F, G)`, as a `k`-linear map. -/
abbrev quotMap (F G : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k ⧸ Ideal.span {F, G} :=
  (Ideal.Quotient.mkₐ k (Ideal.span {F, G})).toLinearMap

variable (k) in
/-- `F · V k m n`. -/
abbrev mulV (F : MvPolynomial (Fin 2) k) (m n : ℕ) : Submodule k (MvPolynomial (Fin 2) k) :=
  (V k m n).map (LinearMap.mulLeft k F)

variable (k) in
/-- The image of the box `V (p + w + t) (q + h + t)` in `k[X, Y] ⧸ (F, G)`. -/
abbrev img (F G : MvPolynomial (Fin 2) k) (t : ℕ) :
    Submodule k (MvPolynomial (Fin 2) k ⧸ Ideal.span {F, G}) :=
  (V k (degreeOf 0 F + degreeOf 0 G + t) (degreeOf 1 F + degreeOf 1 G + t)).map (quotMap k F G)

theorem quotMap_mul_left {F G : MvPolynomial (Fin 2) k} (u : MvPolynomial (Fin 2) k) :
    quotMap k F G (F * u) = 0 := by
  show (Ideal.Quotient.mkₐ k (Ideal.span {F, G})).toLinearMap (F * u) = 0
  rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    mul_comm]
  exact Ideal.mul_mem_left _ u (Ideal.subset_span (Set.mem_insert F {G}))

theorem quotMap_mul_right {F G : MvPolynomial (Fin 2) k} (v : MvPolynomial (Fin 2) k) :
    quotMap k F G (G * v) = 0 := by
  show (Ideal.Quotient.mkₐ k (Ideal.span {F, G})).toLinearMap (G * v) = 0
  rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    mul_comm]
  exact Ideal.mul_mem_left _ v (Ideal.subset_span (Set.mem_insert_of_mem F (Set.mem_singleton G)))

theorem mulLeft_injective {F : MvPolynomial (Fin 2) k} (hF : F ≠ 0) :
    Function.Injective (LinearMap.mulLeft k F) := fun x y hxy => by
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at hxy
  exact mul_left_cancel₀ hF hxy

theorem finrank_mulV {F : MvPolynomial (Fin 2) k} (hF : F ≠ 0) (m n : ℕ) :
    Module.finrank k (mulV k F m n) = (m + 1) * (n + 1) := by
  rw [← (Submodule.equivMapOfInjective _ (mulLeft_injective hF) (V k m n)).finrank_eq, finrank_V]

/-- **Main estimate.** With `p, q, w, h` the degrees of `F` and `G` in the two variables, the image
of the box `V (p + w + t) (q + h + t)` in `k[X, Y] ⧸ (F, G)` has dimension at most `p h + q w`. -/
theorem finrank_image_le {F G : MvPolynomial (Fin 2) k} (hF : F ≠ 0) (hG : G ≠ 0)
    (hFG : IsRelPrime F G) (t : ℕ) :
    Module.finrank k (img k F G t) ≤
      degreeOf 0 F * degreeOf 1 G + degreeOf 1 F * degreeOf 0 G := by
  obtain ⟨p, hp⟩ : ∃ p, degreeOf 0 F = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, degreeOf 1 F = q := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, degreeOf 0 G = w := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, degreeOf 1 G = h := ⟨_, rfl⟩
  rw [img, hp, hq, hw, hh]
  -- `U = F · V (w + t) (h + t)` and `U' = G · V (p + t) (q + t)` lie in the box
  have hUV : mulV k F (w + t) (h + t) ≤ V k (p + w + t) (q + h + t) := by
    rintro x ⟨u, hu, rfl⟩
    have hu' := mem_V.1 hu
    rw [LinearMap.mulLeft_apply, mem_V]
    have h0 := degreeOf_mul_le 0 F u
    have h1 := degreeOf_mul_le 1 F u
    constructor <;> omega
  have hU'V : mulV k G (p + t) (q + t) ≤ V k (p + w + t) (q + h + t) := by
    rintro x ⟨v, hv, rfl⟩
    have hv' := mem_V.1 hv
    rw [LinearMap.mulLeft_apply, mem_V]
    have h0 := degreeOf_mul_le 0 G v
    have h1 := degreeOf_mul_le 1 G v
    constructor <;> omega
  -- their intersection consists of multiples of `F G`
  have hint : mulV k F (w + t) (h + t) ⊓ mulV k G (p + t) (q + t) ≤ mulV k (F * G) t t := by
    rintro x ⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩
    rw [LinearMap.mulLeft_apply] at hux hvx
    have hu' := mem_V.1 hu
    by_cases hu0 : u = 0
    · rw [hu0, mul_zero] at hux
      rw [← hux]
      exact Submodule.zero_mem _
    obtain ⟨u', rfl⟩ : G ∣ u := hFG.symm.dvd_of_dvd_mul_left ⟨v, by rw [hux, hvx]⟩
    have hu'0 : u' ≠ 0 := by
      rintro rfl
      exact hu0 (mul_zero G)
    have h0 := degreeOf_zero_mul' hG hu'0
    have h1 := degreeOf_one_mul hG hu'0
    refine Submodule.mem_map.2 ⟨u', mem_V.2 ⟨?_, ?_⟩, ?_⟩
    · have := hu'.1
      omega
    · have := hu'.2
      omega
    · rw [LinearMap.mulLeft_apply, ← hux, mul_assoc]
  -- both lie in the kernel of the quotient map
  have hker : mulV k F (w + t) (h + t) ⊔ mulV k G (p + t) (q + t) ≤
      LinearMap.ker (quotMap k F G) := by
    refine sup_le ?_ ?_
    · rintro x ⟨u, -, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]
      exact quotMap_mul_left u
    · rintro x ⟨v, -, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]
      exact quotMap_mul_right v
  -- rank-nullity for the quotient map restricted to the box
  have hrank := LinearMap.finrank_range_add_finrank_ker
    ((quotMap k F G).domRestrict (V k (p + w + t) (q + h + t)))
  rw [LinearMap.range_domRestrict] at hrank
  have hWV : mulV k F (w + t) (h + t) ⊔ mulV k G (p + t) (q + t) ≤ V k (p + w + t) (q + h + t) :=
    sup_le hUV hU'V
  have hWker : Submodule.comap (V k (p + w + t) (q + h + t)).subtype
      (mulV k F (w + t) (h + t) ⊔ mulV k G (p + t) (q + t)) ≤
      LinearMap.ker ((quotMap k F G).domRestrict (V k (p + w + t) (q + h + t))) := by
    intro y hy
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hy
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
    exact LinearMap.mem_ker.1 (hker hy)
  have hW : Module.finrank k
      (mulV k F (w + t) (h + t) ⊔ mulV k G (p + t) (q + t) : Submodule k _) ≤
      Module.finrank k (LinearMap.ker ((quotMap k F G).domRestrict (V k (p + w + t) (q + h + t)))) := by
    rw [← (Submodule.comapSubtypeEquivOfLe hWV).finrank_eq]
    exact Submodule.finrank_mono hWker
  -- the dimension of `U ⊔ U'`
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (mulV k F (w + t) (h + t))
    (mulV k G (p + t) (q + t))
  have hinf : Module.finrank k
      (mulV k F (w + t) (h + t) ⊓ mulV k G (p + t) (q + t) : Submodule k _) ≤ (t + 1) * (t + 1) := by
    rw [← finrank_mulV (mul_ne_zero hF hG) t t]
    exact Submodule.finrank_mono hint
  have hUdim : Module.finrank k (mulV k F (w + t) (h + t)) = (w + t + 1) * (h + t + 1) :=
    finrank_mulV hF _ _
  have hU'dim : Module.finrank k (mulV k G (p + t) (q + t)) = (p + t + 1) * (q + t + 1) :=
    finrank_mulV hG _ _
  have hVdim : Module.finrank k (V k (p + w + t) (q + h + t)) =
      (p + w + t + 1) * (q + h + t + 1) := finrank_V _ _
  have key : (p + w + t + 1) * (q + h + t + 1) + (t + 1) * (t + 1) =
      (w + t + 1) * (h + t + 1) + (p + t + 1) * (q + t + 1) + (p * h + q * w) := by ring
  rw [hUdim, hU'dim] at hsup
  rw [hVdim] at hrank
  omega

/-- **Lemma 4.24, dimension form.** If `F, G ∈ k[X, Y]` are nonzero and have no common factor of
positive degree, then `k[X, Y] ⧸ (F, G)` is finite-dimensional, of dimension at most
`deg_X F · deg_Y G + deg_Y F · deg_X G`. -/
theorem finrank_quot_le {F G : MvPolynomial (Fin 2) k} (hF : F ≠ 0) (hG : G ≠ 0)
    (hFG : IsRelPrime F G) :
    FiniteDimensional k (MvPolynomial (Fin 2) k ⧸ Ideal.span {F, G}) ∧
      Module.finrank k (MvPolynomial (Fin 2) k ⧸ Ideal.span {F, G}) ≤
        degreeOf 0 F * degreeOf 1 G + degreeOf 1 F * degreeOf 0 G := by
  have hle : ∀ t, Module.finrank k (img k F G t) ≤
      degreeOf 0 F * degreeOf 1 G + degreeOf 1 F * degreeOf 0 G :=
    fun t => finrank_image_le hF hG hFG t
  have hmono : ∀ {s t : ℕ}, s ≤ t → img k F G s ≤ img k F G t := fun hst =>
    Submodule.map_mono (V_mono (by omega) (by omega))
  have hcov : ∀ x, ∃ t, x ∈ img k F G t := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {F, G}) x
    exact ⟨degreeOf 0 f + degreeOf 1 f, Submodule.mem_map.2 ⟨f, mem_V.2 ⟨by omega, by omega⟩, rfl⟩⟩
  -- an image of largest dimension
  obtain ⟨t0, ht0⟩ : ∃ t0, ∀ t, Module.finrank k (img k F G t) ≤
      Module.finrank k (img k F G t0) := by
    have hS : BddAbove (Set.range fun t => Module.finrank k (img k F G t)) :=
      ⟨degreeOf 0 F * degreeOf 1 G + degreeOf 1 F * degreeOf 0 G, by
        rintro _ ⟨t, rfl⟩
        exact hle t⟩
    have hne : (Set.range fun t => Module.finrank k (img k F G t)).Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨t0, ht0⟩ := Nat.sSup_mem hne hS
    refine ⟨t0, fun t => ?_⟩
    have := le_csSup hS ⟨t, rfl⟩
    rw [← ht0] at this
    exact this
  -- it is the whole quotient
  have htop : img k F G t0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨t, ht⟩ := hcov x
    have h1 : img k F G t0 ≤ img k F G (max t t0) := hmono (le_max_right _ _)
    have h2 : img k F G t0 = img k F G (max t t0) :=
      Submodule.eq_of_le_of_finrank_eq h1 (le_antisymm (Submodule.finrank_mono h1) (ht0 _))
    rw [h2]
    exact hmono (le_max_left _ _) ht
  have htopfin :
      FiniteDimensional k (⊤ : Submodule k (MvPolynomial (Fin 2) k ⧸ Ideal.span {F, G})) := by
    rw [← htop]
    infer_instance
  have hfin : FiniteDimensional k (MvPolynomial (Fin 2) k ⧸ Ideal.span {F, G}) :=
    Module.Finite.equiv Submodule.topEquiv
  refine ⟨hfin, ?_⟩
  rw [← finrank_top k (MvPolynomial (Fin 2) k ⧸ Ideal.span {F, G}), ← htop]
  exact hle t0

end NahmDR.D24
