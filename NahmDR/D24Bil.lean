import NahmDR.D24Thin

/-!
# The bilinear case (bidegree (1,1)): the polynomial lemma over Q[kappa]

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, the common components of degree `(1, 1)`. This file uses the lemmas of `D24Thin`
(thin_simple_factor, thin_factor_dvd_Q, thin_cubic_trichotomy, thin_factor_degrees,
thin_jet_first, thin_factor_evals, thin_product_root_sum, ...).

Notation as in D24Thin: Q = cub c0 c1 c2 c3, Q' = cub1, Q'' = cub2, beta = b.
G has bidegree (1,1): g0 = kappa G0 + G1 has degree at most 2, g1 = G1.
f_r = G L with L of bidegree (2,2): l0 has degree at most 4.
sigma_2 = G J: j0, j1.  sigma_3 = G N: n0, n1.
h1, h2, h3 are the identities of thin_master (m0 is called j0 here); h4 and h6 have the right
sides of d2 and d3 in axis_master, now as product identities; h5 is new: the conic value of order 0
of sigma_3 lies in the ideal (Q, Q'^2), with arbitrary cofactors.

Proof sketch. By h1, deg g0 = 2 and deg l0 = 4. By thin_simple_factor every irreducible factor q
of g0 that does not divide Q' divides p, and q^2 does not divide g0.
(1) Q squarefree: every irreducible factor of g0 divides Q and p, and g0 is squarefree, so g0 | p
    and g0 | Q; deg g0 = 2 >= deg p gives p | g0, hence p | Q (the right alternative).
(2) Q = c3 (X - k)^2 (X - l). If k = 0 or p(k) = 0 this is the left alternative
    (p(0) = c0 = Q(0)). Otherwise there is a contradiction:
    (a) k = l: g0 = gamma (X - k)^2; (X - k)^3 divides the right side of h3, so j0(k) = 0, and h4
        at k reads 0 = -(1/8) beta^2 c3 k p(k)^3.
    (b) k ≠ l and (X - k)^2 | g0: then (X - k)^2 | l0, so (X - k)^2 divides the right side of h2,
        whose derivative at k is beta^3/8 * k * p(k) * Q''(k) ≠ 0 (thin_jet_first).
    (c) k ≠ l and X - k divides g0 exactly once: (X - k)^2 divides the right side of h5, so
        n0(k) = 0, and h6 at k reads 0 = -(21/640) beta^3 k p(k)^4 Q''(k)^2.
    (d) k ≠ l and X - k does not divide g0: g0 = gamma (X - l)^2 and X - l does not divide Q',
        contradicting thin_simple_factor.

The proofs were written and compiled by ChatGPT (Lean 4.24.0, Mathlib `f897ebcf`) from the
statements.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

lemma bil_factor_degrees {g0 l0 Q : ℚ[X]} {α : ℚ}
    (hg0 : g0.natDegree ≤ 2) (hl0 : l0.natDegree ≤ 4)
    (hQ : Q.natDegree = 3) (hα : α ≠ 0)
    (hprod : g0 * l0 = C α * Q ^ 2) :
    g0 ≠ 0 ∧ l0 ≠ 0 ∧ g0.natDegree = 2 ∧ l0.natDegree = 4 := by
  have hQne : Q ≠ 0 := by
    intro hz
    simp only [hz, natDegree_zero] at hQ
    omega
  have hprodne : g0 * l0 ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hQne)
  have hg0ne := left_ne_zero_of_mul hprodne
  have hl0ne := right_ne_zero_of_mul hprodne
  have hdeg := congrArg natDegree hprod
  rw [natDegree_mul hg0ne hl0ne, natDegree_C_mul hα, natDegree_pow, hQ] at hdeg
  exact ⟨hg0ne, hl0ne, by omega, by omega⟩

lemma bil_squarefree_divides {g0 j0 p Q Q' e U : ℚ[X]} {β : ℚ}
    (hg0 : g0.natDegree = 2) (hp : p.natDegree ≤ 2) (hpne : p ≠ 0)
    (hsq : Squarefree Q) (hder : derivative Q = Q') (hgQ : g0 ∣ Q ^ 2)
    (h3 : g0 * j0 = C (-5 / 21) * (C (7 * β / 10) * (p * Q' - e * Q)) ^ 2 + Q * U)
    (hβ : β ≠ 0)
    (cap : ∀ q : ℚ[X], Irreducible q → q ∣ g0 → ¬ q ∣ Q' → ¬ q ^ 2 ∣ g0) :
    p ∣ Q := by
  have hcop : IsCoprime Q Q' := by
    simpa only [Separable, hder] using
      (PerfectField.separable_iff_squarefree.mpr hsq)
  have hg0ne : g0 ≠ 0 := by
    intro hz
    simp only [hz, natDegree_zero] at hg0
    omega
  have hgsq : Squarefree g0 := (squarefree_iff_no_irreducibles hg0ne).mpr (by
    intro q hq hq2
    have hqg : q ∣ g0 := (dvd_mul_left q q).trans hq2
    have hqQ : q ∣ Q := hq.prime.dvd_of_dvd_pow (hqg.trans hgQ)
    have hqQ' : ¬ q ∣ Q' := fun hh => hq.not_isUnit (hcop.isUnit_of_dvd' hqQ hh)
    exact cap q hq hqg hqQ' (by simpa only [pow_two] using hq2))
  have hgQ1 : g0 ∣ Q := (hgsq.dvd_pow_iff_dvd two_ne_zero).mp hgQ
  have hu0 : IsUnit (C (-5 / 21 : ℚ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (-5 / 21 : ℚ) ≠ 0))
  have hb : (7 * β / 10 : ℚ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num : (7 : ℚ) ≠ 0) hβ) (by norm_num)
  have hu1 : IsUnit (C (7 * β / 10) : ℚ[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)
  have hd : g0 ∣ g0 * j0 := dvd_mul_right _ _
  rw [h3, dvd_add_left (dvd_mul_of_dvd_left hgQ1 U)] at hd
  have hs : g0 ∣ p * Q' - e * Q := hu1.dvd_mul_left.mp
    ((hgsq.dvd_pow_iff_dvd two_ne_zero).mp (hu0.dvd_mul_left.mp hd))
  have hpQ : g0 ∣ p * Q' := by
    simpa only [sub_add_cancel] using dvd_add hs (dvd_mul_of_dvd_right hgQ1 e)
  have hgp : g0 ∣ p :=
    (hcop.of_isCoprime_of_dvd_left hgQ1).dvd_of_dvd_mul_right hpQ
  have hassoc : Associated g0 p := associated_of_dvd_of_natDegree_le hgp hpne (by omega)
  exact hassoc.dvd'.trans hgQ1

lemma bil_root_of_product {g n : ℚ[X]} {k : ℚ} {m : ℕ}
    (hg : g ≠ 0) (hm : g.rootMultiplicity k = m)
    (hd : (X - C k) ^ (m + 1) ∣ g * n) : n.eval k = 0 := by
  by_contra hn
  have hqn : ¬ X - C k ∣ n := fun h => hn (dvd_iff_isRoot.mp h)
  have hcop : IsCoprime (X - C k) n :=
    ((irreducible_X_sub_C k).isCoprime_or_dvd n).resolve_right hqn
  have hpow : (X - C k) ^ (m + 1) ∣ g :=
    hcop.pow_left.dvd_of_dvd_mul_right hd
  have hle := (le_rootMultiplicity_iff hg).mpr hpow
  omega

lemma bil_repeated_contradiction
    {g0 g1 l0 l1 j0 j1 n0 n1 p e J0 U1 U2 V1 V2 V3 S3 T3 A3 B3 : ℚ[X]}
    {c0 c1 c2 c3 β k l : ℚ}
    (hg0d : g0.natDegree ≤ 2) (hl0d : l0.natDegree ≤ 4)
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h2 : g1 * l0 + g0 * l1 =
      C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 -
        C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0)
    (h3 : g0 * j0 =
      C (-5 / 21) * (C (7 * β / 10) *
        (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
      cub c0 c1 c2 c3 * (C (7 / 48 * β ^ 2) * p ^ 2 * cub2 c2 c3 +
        U1 * cub c0 c1 c2 c3 + U2 * cub1 c1 c2 c3))
    (h4 : g1 * j0 + g0 * j1 =
      -(C (1 / 8 * β ^ 2 * c3) * X * p ^ 3) + V1 * cub c0 c1 c2 c3 +
        V2 * cub1 c1 c2 c3 + V3 * cub2 c2 c3)
    (h5 : g0 * n0 = S3 * cub c0 c1 c2 c3 + T3 * cub1 c1 c2 c3 ^ 2)
    (h6 : g1 * n0 + g0 * n1 =
      -(C (21 / 640 * β ^ 3) * X * p ^ 4 * cub2 c2 c3 ^ 2) +
        A3 * cub c0 c1 c2 c3 + B3 * cub1 c1 c2 c3)
    (hβ : β ≠ 0) (hc3 : c3 ≠ 0)
    (hfac : cub c0 c1 c2 c3 = C c3 * (X - C k) ^ 2 * (X - C l))
    (hk : k ≠ 0) (hpk : p.eval k ≠ 0)
    (capacity : ∀ q : ℚ[X], Irreducible q → q ∣ g0 →
      ¬ q ∣ cub1 c1 c2 c3 → ¬ q ^ 2 ∣ g0) : False := by
  have hQ : cub c0 c1 c2 c3 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc3)
      (pow_ne_zero 2 (X_sub_C_ne_zero k))) (X_sub_C_ne_zero l)
  have hα : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)
  have hprod : g0 * l0 ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero 2 hQ)
  have hg0 : g0 ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hl0 : l0 ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hmg := (thin_root_bound hg0 k).trans hg0d
  have hml := (thin_root_bound hl0 k).trans hl0d
  have hsum := thin_product_root_sum (k := k) hα hQ h1
  rw [thin_factor_root_mult hc3 hfac] at hsum
  obtain ⟨hQ0, hQ1, hQ2, hQl⟩ := thin_factor_evals hfac
  have hTQ2 : (X - C k) ^ 2 ∣ cub c0 c1 c2 c3 := by
    rw [hfac]
    refine ⟨C c3 * (X - C l), ?_⟩
    ring
  by_cases hkl : k = l
  · have hm2 : g0.rootMultiplicity k = 2 := by
      simp only [if_pos hkl] at hsum
      omega
    have hgd : (X - C k) ^ 2 ∣ g0 := (le_rootMultiplicity_iff hg0).mp hm2.ge
    have hgk : g0.eval k = 0 :=
      dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hgd)
    have hTQ3 : (X - C k) ^ 3 ∣ cub c0 c1 c2 c3 := by
      rw [hfac, ← hkl]
      refine ⟨C c3, ?_⟩
      ring
    have hTQp2 : (X - C k) ^ 2 ∣ cub1 c1 c2 c3 := by
      simpa only [Nat.reduceSub, thin_cub_derivative] using
        pow_sub_one_dvd_derivative_of_pow_dvd hTQ3
    have hTi2 : (X - C k) ^ 2 ∣
        C (7 * β / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3) :=
      dvd_mul_of_dvd_right
        (dvd_sub (dvd_mul_of_dvd_right hTQp2 p) (dvd_mul_of_dvd_right hTQ2 e)) _
    have hTi4 : (X - C k) ^ 4 ∣
        (C (7 * β / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 := by
      simpa only [← pow_mul] using pow_dvd_pow_of_dvd hTi2 2
    have hTj : (X - C k) ^ 3 ∣ g0 * j0 := by
      rw [h3]
      exact dvd_add
        (dvd_mul_of_dvd_right
          ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans hTi4) _)
        (dvd_mul_of_dvd_left hTQ3 _)
    have hjk := bil_root_of_product hg0 hm2 hTj
    have hQ2z : (cub2 c2 c3).eval k = 0 := by simpa [hkl] using hQ2
    have hv := congrArg (fun f : ℚ[X] => f.eval k) h4
    simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_pow,
      hgk, hjk, hQ0, hQ1, hQ2z, mul_zero, zero_mul, add_zero] at hv
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hc3) hk)
      (pow_ne_zero 3 hpk))) hv.symm
  · have hQ2ne : (cub2 c2 c3).eval k ≠ 0 := by
      rw [hQ2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hc3) (sub_ne_zero.mpr hkl)
    by_cases hm2 : 2 ≤ g0.rootMultiplicity k
    · have hl2 : 2 ≤ l0.rootMultiplicity k := by
        simp only [if_neg hkl] at hsum
        omega
      have hgd : (X - C k) ^ 2 ∣ g0 := (le_rootMultiplicity_iff hg0).mp hm2
      have hld : (X - C k) ^ 2 ∣ l0 := (le_rootMultiplicity_iff hl0).mp hl2
      have hz : (g1 * l0 + g0 * l1).derivative.eval k = 0 :=
        thin_deriv_zero_of_sq
          (dvd_add (dvd_mul_of_dvd_right hld g1) (dvd_mul_of_dvd_left hgd l1))
      rw [h2, thin_jet_first hQ0 hQ1] at hz
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (div_ne_zero (pow_ne_zero 3 hβ) (by norm_num)) hk) hpk) hQ2ne) hz
    by_cases hm1 : 1 ≤ g0.rootMultiplicity k
    · have hm_eq : g0.rootMultiplicity k = 1 := by omega
      have hgd : X - C k ∣ g0 := by
        simpa only [pow_one] using (le_rootMultiplicity_iff hg0).mp hm1
      have hgk : g0.eval k = 0 := dvd_iff_isRoot.mp hgd
      have hTQp : X - C k ∣ cub1 c1 c2 c3 := dvd_iff_isRoot.mpr hQ1
      have hTn : (X - C k) ^ 2 ∣ g0 * n0 := by
        rw [h5]
        exact dvd_add (dvd_mul_of_dvd_right hTQ2 _)
          (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hTQp 2) _)
      have hnk := bil_root_of_product hg0 hm_eq hTn
      have hv := congrArg (fun f : ℚ[X] => f.eval k) h6
      simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_pow,
        hgk, hnk, hQ0, hQ1, mul_zero, zero_mul, add_zero] at hv
      exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)) hk) (pow_ne_zero 4 hpk))
        (pow_ne_zero 2 hQ2ne))) hv.symm
    · have hl4 : 4 ≤ l0.rootMultiplicity k := by
        simp only [if_neg hkl] at hsum
        omega
      have hlform : l0 = C l0.leadingCoeff * (X - C k) ^ 4 := by
        apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
          ((monic_X_sub_C k).pow 4)
        · exact (le_rootMultiplicity_iff hl0).mp hl4
        · simpa only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one] using hl0d
      have hlev : l0.eval l ≠ 0 := by
        rw [hlform]
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hl0)
          (pow_ne_zero 4 (sub_ne_zero.mpr (Ne.symm hkl)))
      have hql : ¬ X - C l ∣ l0 := fun hd => hlev (dvd_iff_isRoot.mp hd)
      have hqcop : IsCoprime (X - C l) l0 :=
        ((irreducible_X_sub_C l).isCoprime_or_dvd l0).resolve_right hql
      have hqQ : X - C l ∣ cub c0 c1 c2 c3 := by
        rw [hfac]
        exact dvd_mul_left _ _
      have hqprod : (X - C l) ^ 2 ∣ g0 * l0 := by
        rw [h1]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqQ 2) _
      have hqg2 : (X - C l) ^ 2 ∣ g0 :=
        hqcop.pow_left.dvd_of_dvd_mul_right hqprod
      have hqg : X - C l ∣ g0 :=
        (dvd_pow_self (X - C l) (by decide : 2 ≠ 0)).trans hqg2
      have hqQ1 : ¬ X - C l ∣ cub1 c1 c2 c3 := by
        intro hd
        have hz : (cub1 c1 c2 c3).eval l = 0 := dvd_iff_isRoot.mp hd
        rw [hQl] at hz
        exact (mul_ne_zero hc3 (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hkl)))) hz
      exact capacity (X - C l) (irreducible_X_sub_C l) hqg hqQ1 hqg2

/-- The bilinear case: either the cubic has a repeated rational root k with p(k) = 0, or p
divides the cubic. -/
theorem bil_master {g0 g1 l0 l1 j0 j1 n0 n1 p e J0 U1 U2 V1 V2 V3 S3 T3 A3 B3 : ℚ[X]}
    {c0 c1 c2 c3 β : ℚ}
    (hg0 : g0.natDegree ≤ 2) (hl0 : l0.natDegree ≤ 4)
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h2 : g1 * l0 + g0 * l1 =
      C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 - C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0)
    (h3 : g0 * j0 =
      C (-5 / 21) * (C (7 * β / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
        cub c0 c1 c2 c3 * (C (7 / 48 * β ^ 2) * p ^ 2 * cub2 c2 c3 + U1 * cub c0 c1 c2 c3 +
          U2 * cub1 c1 c2 c3))
    (h4 : g1 * j0 + g0 * j1 =
      -(C (1 / 8 * β ^ 2 * c3) * X * p ^ 3) + V1 * cub c0 c1 c2 c3 + V2 * cub1 c1 c2 c3 +
        V3 * cub2 c2 c3)
    (h5 : g0 * n0 = S3 * cub c0 c1 c2 c3 + T3 * cub1 c1 c2 c3 ^ 2)
    (h6 : g1 * n0 + g0 * n1 =
      -(C (21 / 640 * β ^ 3) * X * p ^ 4 * cub2 c2 c3 ^ 2) + A3 * cub c0 c1 c2 c3 +
        B3 * cub1 c1 c2 c3)
    (hβ : β ≠ 0) (hc3 : c3 ≠ 0) (hp : p.natDegree ≤ 2) (hpne : p ≠ 0)
    (hp0 : p.eval 0 = c0) (hJ0 : J0.eval 0 = 15 * c0)
    (prim : ∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ g0 → ¬ q ∣ g1)
    (prim0 : X ^ 2 ∣ g0 → ¬ X ^ 2 ∣ g1) :
    (∃ k : ℚ, c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0 = 0 ∧
      3 * c3 * k ^ 2 + 2 * c2 * k + c1 = 0 ∧ p.eval k = 0) ∨
      p ∣ cub c0 c1 c2 c3 := by
  have hder := thin_cub_derivative c0 c1 c2 c3
  have ha : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)
  obtain ⟨_, _, hg0d, _⟩ :=
    bil_factor_degrees hg0 hl0 (thin_cub_natDegree hc3) ha h1
  have hp0' : p.eval 0 = (cub c0 c1 c2 c3).eval 0 := by
    simpa only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] using hp0
  have hJ0' : J0.eval 0 = 15 * (cub c0 c1 c2 c3).eval 0 := by
    simpa only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] using hJ0
  have cap : ∀ q : ℚ[X], Irreducible q → q ∣ g0 → ¬ q ∣ cub1 c1 c2 c3 →
      q ∣ p ∧ ¬ q ^ 2 ∣ g0 := by
    intro q hq hd hqQ
    exact thin_simple_factor hder h1 h2 h3 hβ hp0' hJ0' prim prim0 hq hd hqQ
  rcases thin_cubic_trichotomy hc3 with hs | ⟨k, l, hfac⟩
  · apply Or.inr
    have hu : IsUnit (C (-5 / 24 * β ^ 3) : ℚ[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
    have hgQ : g0 ∣ cub c0 c1 c2 c3 ^ 2 := by
      apply hu.dvd_mul_left.mp
      rw [← h1]
      exact dvd_mul_right g0 l0
    exact bil_squarefree_divides hg0d hp hpne hs hder hgQ h3 hβ
      (fun q hq hd hqQ => (cap q hq hd hqQ).2)
  · have hk0 : (cub c0 c1 c2 c3).eval k = 0 := by
      rw [hfac]
      simp
    have hk1 : (cub1 c1 c2 c3).eval k = 0 := by
      rw [← hder, hfac]
      simp only [derivative_mul, derivative_C, derivative_pow, derivative_sub,
        derivative_X, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
        eval_zero, eval_one, sub_self, zero_mul, mul_zero, zero_add, add_zero,
        Nat.reduceSub, pow_one, zero_pow (by decide : 2 ≠ 0)]
    refine Or.inl ⟨k, ?_, ?_, ?_⟩
    · simpa only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hk0
    · simpa only [cub1, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hk1
    · by_cases hk : k = 0
      · subst k
        have hc0 : c0 = 0 := by simpa [cub] using hk0
        exact hp0.trans hc0
      · by_contra hpk
        exact bil_repeated_contradiction hg0 hl0 h1 h2 h3 h4 h5 h6 hβ hc3 hfac hk hpk
          (fun q hq hd hqQ => (cap q hq hd hqQ).2)

end NahmDR.D24
