# Proof map: Theorems 4.1 and 2.1 in Lean

Paper: *A complete classification of modular Nahm sums of rank two*, arXiv:2611.12868 (the first
version is titled *Classification of symmetric rank-two modular Nahm sums*). This file says
where each step of the Lean proof of Theorem 4.1 (the degree bound 24) is, and how Theorem 2.1
(the degree bound 4) follows. It is a map; the statements are in the files it names. The proof of
Theorem 2.2 has its own map, [`proof_map.md`](proof_map.md).

The proof of Theorem 4.1 was added on 7 December 2026. It consists of the 45 files
`NahmDR/D24*.lean`; with `StatementInitialProp.lean`, `DegreeFour.lean` and `InitialCheck.lean`
these are 48 new files. No file of the proof of Theorem 2.2 was changed.

Numbers of statements of the paper are those of its second version (source of 7 December 2026).
Comments in some of the Lean files `NahmDR/D24*.lean` quote other numbers for seven statements of
Section 4. They mean:

| In the Lean comments | In the paper | Statement |
|---|---|---|
| Lemma 4.20 | Lemma 4.11 | the first coefficient: `R₁` on the conic and on two lines, `f_r ≠ 0` |
| Lemma 4.21 | Lemma 4.12 | rank-one edge divisibility |
| Lemma 4.22 | Lemma 4.13 | width |
| Proposition 4.10 | Proposition 4.4 | edges |
| Proposition 4.17 | Proposition 4.18 | the decoupled case |
| Theorem 4.16 | Theorem 4.17 | sixfold cancellation |
| Theorem 4.18 | Theorem 4.19 | common components |

The numbers 4.1, 4.23, 4.24 and 4.25, and Theorem 4.17 where it is called a theorem, are quoted
correctly in the Lean comments.

## 1. The theorems

The statements to read are in `NahmDR/StatementInitialProp.lean`. Like the statement of
Theorem 2.2 it imports only `NahmDR/StatementDefs.lean` (`jointField`, `lamAt`), which imports only
`NahmDR/Coefficients.lean`, which imports only Mathlib.

```lean
def InitialBoundStatement : Prop :=
  ∀ (a b d B C : ℚ), 0 < a → 0 < a * d - b ^ 2 →
  ∀ (x y : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
    1 - x = x ^ (a : ℝ) * y ^ (b : ℝ) →
    1 - y = x ^ (b : ℝ) * y ^ (d : ℝ) →
    (∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ)) →
    (∀ j ∈ ({2, 3, 4} : Finset ℕ), lamAt a b d B C x y j = 0) →
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 24

def DegreeFourStatement : Prop :=
  ∀ (a b d B C : ℚ), 0 < a → 0 < a * d - b ^ 2 →
  ∀ (x y : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
    1 - x = x ^ (a : ℝ) * y ^ (b : ℝ) →
    1 - y = x ^ (b : ℝ) * y ^ (d : ℝ) →
    (∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ)) →
    (∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C x y j = 0) →
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 4
```

In the paper both theorems assume that the Nahm sum is modular. The Lean statements assume instead
the consequences of modularity that the proofs use: `λ₁ ∈ ℚ` and `λⱼ = 0` for `j = 2, 3, 4`
(and `j = 5` for Theorem 2.1). In the paper these are given by Lemma 3.1, which is not formalized.
Here the finiteness of `ℚ(x, y)` over `ℚ` is part of the conclusion, whereas in Theorem 2.2 it is
a hypothesis.

[`freeze_review_initial.md`](freeze_review_initial.md) compares the two statements with the paper
row by row. The author signed it off on 7 December 2026.

`NahmDR/InitialCheck.lean` proves

```lean
theorem initial_bound_holds : InitialBoundStatement
theorem degree_four_holds : DegreeFourStatement
```

and prints their axioms: `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`,
`Lean.trustCompiler`.

## 2. Theorem 2.1 from Theorems 4.1 and 2.2

`NahmDR/DegreeFour.lean`, `degree_four_of_initial`: Theorem 4.1 gives that `ℚ(x, y)` is a number
field of degree at most `24`; the hypotheses of Theorem 2.1 contain those of Theorem 2.2, which
lowers the bound to `4` (`degree_reduction_holds`).

## 3. Theorem 4.1: the count and the cases `j = 2, 3, 4`

Notation: `D` is the determinant, `Ψⱼ = D^{3j} λⱼ`, `R₁ = Ψ₁`, `f_r = R₁ - r D³` for the rational
number `r = λ₁`, and `P = (x/(1 - x), y/(1 - y))` is the Nahm point. Since `λ₁ = r`, the polynomial
`f_r` vanishes at `P`.

| Step | Files | Main declarations |
|---|---|---|
| Lemma 4.24 in dimension form: for coprime `F, G ∈ k[X, Y]` the quotient `k[X, Y]/(F, G)` has dimension at most `deg_X F · deg_Y G + deg_Y F · deg_X G` | `D24Count` | `finrank_quot_le` |
| Two coprime curves through `P` bound `[ℚ(x, y) : ℚ]` | `D24Field` | `jointField_finrank_le` |
| `D`, `Ψ₁`, `Ψ₂` in `ℚ[X, Y]`; Lemma 4.23 for `j = 2` | `D24Poly` (from `Div14`) | `Psi2xy_div` |
| `f_r ≠ 0` unless `b = 0`, `a = d = 1` (Lemma 4.11(d)); an irreducible factor `G` of `f_r` through `P` | `D24Fr` | `fr_ne_zero`, `exists_component` |
| Case `G ∤ Ψ₂`: `Ψ₂ = D² σ₂ + f_r Φ₂`, bound `3·4 + 3·4 = 24` | `D24J2` | `bound_j2` |
| Reduction of Theorem 4.1 to three cases with `G ∣ Ψ₂`; the degenerate case `x = y = 1/2` | `D24Cases` | `initial_bound_of_cases` |
| Lemma 4.12 (rank-one edge divisibility) | `D24Rk1Data`, `D24Rk1` | `edgediv` |
| Lemma 4.13 (width): if `G ∣ Ψ₂` then `G` has degree at most `2` in `X` and in `Y`, unless `b = 0` and `a = 1` or `d = 1` | `D24Width` | `widthJ2` |
| The decoupled cases `b = 0`, `a = 1` or `d = 1`: bound `3` | `D24Decoupled` | `decoupled_bound` |
| Case `G ∣ Ψ₂`, `G ∤ Ψ₃`: Lemma 4.23 for `j = 3`, bound `2·6 + 2·6 = 24` | `D24J3Data`, `D24J3`, `D24Width` | `bound_j3`, `caseJ3` |
| Case `G ∣ Ψ₂, Ψ₃`, `G ∤ Ψ₄`: Lemma 4.23 for `j = 4`; for degrees `w + h ≤ 3` the bound `8 (w + h) ≤ 24` | `D24J4Data`, `D24J4` | `bound_j4`, `caseJ4_of` |

Two cases remain after these steps: a component `G` of degree `(2, 2)` that divides `Ψ₂`
(Section 4 below), and a component that divides `Ψ₂`, `Ψ₃` and `Ψ₄` (Section 5).

## 4. Components of degree `(2, 2)`

An irreducible common factor of `f_r` and `Ψ₂` of degree `2` in `X` and in `Y` exists only on five
parameter loci (`core22`), and on each of them the Nahm equations give a relation of degree at most
`(1, 1)` at the Nahm point, which `G` cannot divide; the count then gives `[ℚ(x, y) : ℚ] ≤ 4`.

| Step | Files | Main declarations |
|---|---|---|
| The five loci `a = d`; `b = a`, `d = a + 1`; `b = d`, `a = d + 1`; `a = 1`, `b = -1`; `d = 1`, `b = -1`, and their Nahm relations | `D24Nahm` | `nahm_diag`, `nahm_stepY`, `nahm_stepX`, `nahm_a1`, `nahm_d1`, `bound_of_bil` |
| The determinant conic: in the chart `X = -a - b κ`, `Y = -d - b μ` the terms of order `0` and `1` along `κ μ = 1` are multiplicative, resp. satisfy the Leibniz rule | `D24Conic`, `D24Chart` | `con0_mul`, `con1_mul`, `chi` |
| `f_r` and `σ₂` along the conic, in terms of the cubic `Q̂` | `D24ConicData`, `D24Chart` | `conic_fr`, `conic_sigma2` |
| Roots of `Q̂`: a repeated root or a squarefree cubic lead to the five loci or to the family `a = 1`, `d = 1 + b²` | `D24Roots`, `D24Core` | `core22_generic` |
| The family `a = 1`, `d = 1 + b²`: the component would be a combination of `D²`, `X D`, `X²`, which is excluded on the pencil `D = T X` | `D24Endpoint`, `D24EndData`, `D24End` | `core22_endpoint` |
| `b = 0` | `D24ZeroData`, `D24Zero` | `core22_zero` |
| The exchange `(a, B, X) ↔ (d, C, Y)` and the assembly | `D24SwapData`, `D24Swap` | `core22`, `initial_bound_of_common` |

## 5. Common components

Let `G` divide `Ψ₂`, `Ψ₃` and `Ψ₄`. Outside the decoupled cases it has degree at most `2` in each
variable and divides `σ₂` and `σ₃` (`dvd_sigma2_of_point`, `dvd_sigma3_of_point`).

| Step | Files | Main declarations |
|---|---|---|
| The reduction to degree `(1, 1)` | `D24Common` | `caseCommon_of_bil` |
| `b = 0`: no common component of any degree | `D24ZeroAll`, `D24ZeroGenData`, `D24ZeroGen` | `zero_all` |
| Degree `(2, 2)`: Section 4 | `D24Swap` | `core22` |
| `σ₃` along the conic | `D24Sig3Data`, `D24BilData`, `D24Low`, `D24BilGen` | `con1_chi_sigma3`, `con0_chi_sigma3` |
| Degree `0` in one variable: no component through a point with positive coordinates | `D24Thin`, `D24Low`, `D24Common` | `axis_case`, `axis_y_case` |
| Degree `(2, 1)` or `(1, 2)`: the five loci | `D24Thin`, `D24Glue`, `D24Low`, `D24Common` | `thin_generic`, `thin_loci` |
| Degree `(1, 1)`: the five loci, or the family `a = 1`, `d = 1 + b²` (or its exchange) | `D24Bil`, `D24BilGen`, `D24BilCase` | `bil_master`, `bil_generic`, `bil_cases` |
| Degree `(1, 1)` on the five loci: `G` is not the Nahm relation | `D24Loci`, `D24BilGen`, `D24BilCase` | `bil_not_dvd_loci`, `bound_of_loci_rel` |
| Degree `(1, 1)` in the family `a = 1`, `d = 1 + b²`: `G` is a member `D = T X` of the pencil, `T ≠ 0`, `T ≠ b²` | `D24BilEnd`, `D24EndShape`, `D24EndB` | `bil_shape`, `pencil_of_shape` |
| `f_r` and `σ₂` vanish on that member; at its two base points this gives two polynomial equations `P₁ = P₂ = 0` at `(b, K, L₊)` and at `(-b, K, L₋)` | `D24EndBData`, `D24EndB` | `end_hom2_s2`, `endM2_ok`, `endP2_ok` |
| Two resultants: `R(b, K) = R(-b, K) = 0`, hence `F₄₀(b²) = 0` for a polynomial `F₄₀` of degree `40` | `D24EndBData`, `D24EndArith` | `res1_ok`, `res2_ok`, `endpoint_resultant` |
| `F₄₀` has no rational root (it has none modulo `11`) | `D24BilEnd` | `F40_ne_zero` |
| Theorem 4.1 | `D24EndB` | `bilEndpoint`, `initial_bound` |

## 6. Where the Lean proof differs from the written proof

* Lemma 4.24 is used in dimension form (`D24Count`): the dimension of `k[X, Y]/(F, G)` is bounded,
  not the number of common zeros, so the proof of Theorem 4.1 uses no embeddings or conjugates.
* The component of degree `(2, 2)` in the case `j = 4` is not treated by the sixfold cancellation
  along the determinant conic (Theorem 4.17 of the paper). Section 4 above uses only `G ∣ f_r`,
  `G ∣ Ψ₂` and the Nahm equations, and gives the bound `4` in that case.
* The common components (Section 5 above) are treated by the same method: the first two orders
  along the determinant conic, the five loci, and for degree `(1, 1)` the two resultants. The
  paper's analysis of common components is not formalized.
* Lemma 4.23 for `j = 3, 4` and the identities along the conic are polynomial identities with
  explicit cofactors stored as data and checked by compiled code.

## 7. Computations

The 48 new files contain 87 uses of `native_decide`, all in 14 data files (`D24*Data.lean`,
`D24Fr.lean`, `D24Poly.lean`, `D24Cases.lean`). Most of them check a polynomial identity between
explicit polynomials with rational coefficients, or which variables and exponents occur in such a
polynomial; three are finite checks modulo `5` (in `D24Rk1Data.lean`).
[`native_decide.md`](native_decide.md) lists them with the others.

The cofactors in the data files were found by computer algebra. Lean checks each identity in which
they occur, so the programs that found them are not part of what the proof trusts; they are not
included in this version of the repository.
