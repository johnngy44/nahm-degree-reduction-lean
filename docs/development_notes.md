# Development notes

This file was the README of the project until 4 December 2026. It records, file by file, how each
part of the proof was formalized, with the original plan and the checks made along the way. The
short overview is [`README.md`](../README.md). The build logs it mentions (`final3.log`,
`check1.log`, ...) are not part of the repository.

---

This project formalizes Theorem 2.2 of *Classification of symmetric rank-two modular Nahm sums*
(arXiv:2611.12868; page and section numbers refer to the version of 8 November 2026). If the joint
field `K = ℚ(x, y)` of the distinguished Nahm point has degree at most 24, `λ₁ ∈ ℚ` and
`λ₂ = λ₃ = λ₄ = λ₅ = 0`, then `[K : ℚ] ≤ 4`. It follows the plan in `lean_spec.pdf` (item T4):
first freeze the statement, then prove the assembly from precisely stated row bounds, then prove
the rows. **The theorem is proved** (4 December 2026). The statement to read is
`NahmDR/StatementProp.lean`; `docs/proof_map.md` is the map of the proof.

## Status

**Theorem 2.2 is proved (4 December 2026).** What Lean checks is Theorem 2.2 alone, the reduction
from degree 24 to degree 4. The classification (Theorem 2.1) also uses Theorem 4.1 and Lemma 3.1,
which supply the hypotheses of Theorem 2.2 and are not formalized here.

* **The statement** is `NahmDR.DegreeReductionStatement` in `NahmDR/StatementProp.lean`. That file
  imports only `StatementDefs.lean` (`jointField`, `lamAt`), which imports only `Coefficients.lean`
  (the `λ_j` of Section 3), which imports only Mathlib: about 200 lines, and no file of the proof.
  Its hypotheses and conclusion are those of the statement frozen on 15 November 2026
  (`docs/freeze_review.md`), in the same order and with the same text.
* **The proof**: `NahmDR/DegreeReduction.lean` proves `degree_reduction_proved`;
  `NahmDR/Statement.lean` (the frozen statement, `degree_reduction`) imports it and its proof is
  `degree_reduction_proved`; `NahmDR/StatementCheck.lean` proves
  `NahmDR.degree_reduction_holds : DegreeReductionStatement`. Lean accepts that last step only if
  the statement elaborated after the proof files agrees with the one elaborated without them.
* **Builds**: `final3.log` (4 December 2026, `Build completed successfully (7986 jobs)`, no error,
  no `sorry`) and `check1.log` (`StatementProp`, `StatementCheck`).
* **Axioms** (`StatementCheck.lean`, `AuditFinal.lean`): `propext`, `Classical.choice`,
  `Quot.sound`, and `Lean.ofReduceBool`, `Lean.trustCompiler`; no `sorryAx`. The last two come from
  the finite computations run by `native_decide` (415 of them; `docs/native_decide.md` lists each
  one). The kernel does not re-check these, so the proof also trusts the Lean compiler. See
  *Trust model* below.

The proof is the entry argument of Section 19 followed by the 29 rows of Table 6;
`docs/proof_map.md` says where each step is and lists the theorem of each row.

**The entry argument, Section 19 (4 December 2026).** Every datum of degree at most 24 enters a
row, and every row gives degree at most 4 (`Entry.main_abs`).

* `EntryVal.lean`: the valuation table of Section 19.2 at every finite place of `K = ℚ(x, y)`.
  Outside the five loci `E₁, …, E₅` the four letters `X, 1 + X, Y, 1 + Y` are global units
  (`four_units`); on the canonical domain `X` and `y` are global units and `1 + X`, `1 − y`, `1/x`
  are algebraic integers (`canon_units`, (19.4)). An element that is integral at every finite
  place is integral over `ℤ` (Mathlib's `mem_integers_of_valuation_le_one`).
* `EntryData.lean`: the datum `Entry.EData` (matrix, shifts, scalar, a point generating `K`, a
  real embedding `ρ`, the signed Nahm equations in logarithmic form at `ρ`, `D ≠ 0`, `λ₁ = r`,
  `λ₂ = … = λ₅ = 0`) and its exact transport under `S`, `J`, `T₁` and `I` (Proposition 19.1), with
  the four global units (`Entry.U4`). The logarithmic form has no sign condition on the point and
  no common denominator, so all moves preserve it.
* `EntryBase.lean`: from the hypotheses of the frozen statement to a datum over the subfield
  `ℚ(x, y)` of `ℝ` (`base_data`), and back from a datum with a positive point to the real format
  (`EData.rpow1`, `EData.rpow2`, `EData.lamAt_one`, `EData.lamAt_zero`). The `ℚ`-vector space
  structure of a field of characteristic zero is unique, so the degree is the same for the
  instance of an intermediate field and for the instance of a number field
  (`finrank_le_generic`, `finrank_generic_le`).
* `EntryExc.lean`: the five-locus split (`exc_route`). The words id, `S`, `I S`, `I`, `T₁ I S`
  take `E₂, E₃, E₄, E₅, E₁` to the canonical matrix `(1, −h; −h, τ)`; `b = 0`, `τ = 1`, `h = 1` and
  row sums one are the rows `E0`, `E1a.T`, `E1a.H`, `E1a.E1`.
* `EntryCanA.lean`, `EntryCanB.lean`, `EntryCanU.lean`, `EntryCanN.lean`, `EntryCanNeg.lean`,
  `EntryCan.lean`: the canonical route of Section 19.4 (`can_route`), by the valuation of
  `h = M/N` at `7`: the rows `E1b.u.*`, `R3.*` (`7 ∤ MN`), `E1b.n.*` (`7 ∣ M`) and, after the
  reciprocity, `E1b.neg->n.*` (`7 ∣ N`).
* `Graph7b.lean`, `EntryGen.lean`: the finite residue graph of Section 19.3 (`gen_route`). The
  194 covered residues reach the 100 regular ones by words in `S`, `J`, `T₁` alone
  (`Graph7.reaches3_of_covered`, a certificate checked by `decide +kernel`), so the inversion at
  matrices with `a = d = 0` is not needed. The datum is transported along the word to rows
  `U0.int`, `U0.spole`; the 149 uncovered residues are the rows `R1.int`, `R1.pole`,
  `U1.bzero.int`, `U1.repeated.int`, `U1.simple.int` and `R2`.
* `EntryNorm.lean`: the normalization at `7` in one step (`norm_case`: nothing, `I`, `T₁`, or
  `S` then `T₁`), and `gen_all`.
* `EntryMain.lean`: `units_off_loci` and `main_abs`. `DegreeReduction.lean`: the four rows in
  the real format for the transformed point (`realRows_joint`; its joint field is again
  `ℚ(x, y)`, `joint_datum`; `joint_le_generic` passes from the vector space structure of an
  intermediate field to that of a number field), and `degree_reduction_proved`.
* Two rows were restated for the entry, with one hypothesis about the real point replaced:
  `R2b.lean` (`r2_finrank`: row `R2` without `xy ≠ 1`, which can fail after the normalization by
  `T₁`; the exact sum families are excluded by the real signed equations and the global units)
  and `RowNegT2.lean` (`finrank_le_four_neg_tpole'`: on the route of `E₁` the second coordinate
  of the canonical point is negative). The texts are generated from the built proofs by
  `tools/entry/mk_r2b.py` and `tools/entry/mk_rownegt2.py`.

**Rows `E1b.n.tpole.*`, Sections 11.24 to 11.28 (3–4 December 2026): proved.**
`TPoleRow.tpole_finrank`: the canonical matrix `(1, −h; −h, τ)` with `v₇(h) = s > 0` and a pole of
`τ`, for all rational inverse shifts `J, K_sh` and inverse scalar `R` (the four rows of Table 6:
integral, `R` pole, `JK` pole balanced and nonbalanced). Every embedding into `ℚ̄₇` is a nonunit
place (`1 + X` small) or a unit place.

* The nonunit places (estimate (N)). `TPoleDefs.lean`, `TPoleData.lean`: the first-coefficient
  equation `24·F_pole = F_prin + E` with 269 error monomials (`pole_identity`, `Ecert_ok`).
  `TPoleGauss.lean`: every error monomial has Gauss weight strictly below the principal terms, in
  the three regimes, with margin `1/2` (`exponent_gt`, `norm_E24_lt`). `TPoleSer.lean` to
  `TPoleSer5.lean`: the power series in `t = v/c`, `‖c‖ = 7^{−7/24}`, and its evaluation.
  `TPoleCount.lean`: Strassmann's theorem on the closed disc gives at most 3 or 4 points
  (`tpole_card_le_three`, `tpole_card_le_four`, `tpole_card_le_three_int`).
  `TPoleBalData.lean`, `TPoleBalU.lean`, `TPoleBalR.lean`, `TPoleBal0.lean`: the balanced case
  (Proposition 11.20), where the cubic coefficient can cancel; the quintic one does not, since
  `u₂ − u₁² = (1 − h²)/12` is a unit.
* `TPoleVal.lean`: the degree entry (`val_ge_rho`: `v₇(1 − y) ≥ 7/24` at a nonunit place, from
  `[K : ℚ] ≤ 24`) and Lemma 11.18 (all nonunit places have the same valuation).
  `TPoleEmb.lean`: the counts over the number field (`Datum.nonunit_summary`: at most three; or
  at most four with `‖R‖ > 1, ‖J‖², ‖K‖²`; or at most four with `‖K‖ > 1, ‖J‖`).
* The unit places, in the inverse chart at the residue `(1, 0, 0)` (`TPoleInv.lean`).
  `TPoleTeich.lean`: Lemma 11.15 (b), `‖X + y‖ ≤ 7^{−(T+1)}` on the curve, proved from the two
  equations alone. `TPoleNorm.lean`: the norms of the global units `1/X` and `1/y` on the unit
  places. `TPoleCen*.lean`: the census with bound one on 320 fibres and the eight fibres with a
  quadratic point. `TPoleCur*.lean`, `TPoleGam*.lean`: Theorem 11.16 on the fifteen curve fibres
  (the line family, two isolated fibres, six gamma fibres). `TPoleUnitI.lean`: at most one unit
  place for integral `J, K_sh, R` (`unit_card_int`).
* `TPoleRowI.lean` (`tpole_int_finrank`: `3 + 1`), `TPoleRowP.lean` (`tpole_pole_finrank`: with a
  pole of `J`, `K_sh` or `R`, `3 + 1` or `4 + 0`; the unit places by Lemma 23.8, by the bound for
  `λ₁`, or by the leading census in the direction `(0 : 1)`), `TPoleRowC.lean` (the same with the
  two exact curves excluded by hypothesis, for the reciprocity rows).

**Rows `E1b.neg->n.*`, Section 19.4 (4 December 2026): proved.** For `v₇(h) < 0` the reciprocity
sends the canonical datum to `h* = N/M`, `τ* = (N²d + M²d − nN²)/(M²d)`,
`(x*, y*) = (y/(y − 1), x/(x − 1))` with `v₇(h*) > 0`. `Recip5.lean`: `λ₅* = 0` from the word
`T₁, T₂, I, S` (`Recip.lam_recip_zero`). `RowNegI.lean` (`finrank_le_four_neg_int`): integral `τ*`
and integral shifts, by row `E1b.n.int`. `RowNeg.lean` (`finrank_le_two_neg_pole`, 19 November):
a shift pole. `RowNegT.lean`, `RowNegT2.lean` (`finrank_le_four_neg_tpole'`): a pole of `τ*`, by
the four rows `E1b.n.tpole`; the second squared equation holds after a `7ʷ`-th root since `K` has
no `7`-torsion, and the exact curve `x* y* = 1` is `x + y = 1`, where `τ* = −2/h` has no pole.

**Row `U1.bzero.int`, Section 12 (4 December 2026): proved.** `BZ.finrank_le_four_bzero`
(`BZRow.lean`): `b ≡ 0` modulo `7`, any residues of `a, d`, integral shifts, four global units.
A place with a small determinant lies over the rank-zero centre `(X, Y) ≡ (−a, −d)`
(`small_det_centre`), and there are at most four such places (`cen_card4`). For a non-integral
scalar every place lies over the centre. For an integral scalar, words of moves take the fibre
to one of eleven representatives (`BZDefs.lean`, `BZChk.lean`): at `(1, 0, d)` the census of row
`E1b.n.int` applies; at `(2, 0, 2)`, `(2, 0, 3)`, `(3, 0, 3)`, `(3, 0, 5)` a census bounds the
places (`BZC1.lean` to `BZC4.lean`, `BZSem.lean`), at `(2, 0, 2)` with the parity of the number of
centre places (Lemma 12.2: `BZHalf.lean`, `half_norm`, `even_centre`).

**The fifth coefficient (19 November 2026):** rows `U0.spole` and `R1.pole` need `λ₅`.
`NahmDR/Univ5Defs.lean` runs the universal calculator to order five: `Ψ₁, …, Ψ₅` as polynomials in
28 formal variables (`Ψ₅` has 72,822 terms in this form; the fully expanded numerator of the paper
has 1,117,720). `Univ5Calc.lean` proves `eval_Psi5`: these polynomials evaluate to the frozen
`Psi … j` for `j = 1, …, 5`, for every matrix, shifts and point. `Univ5Data.lean` checks, in one
compiled run (920 s), the Gaussian degree condition and the denominator audit of Section 22.5:
`Ψ₅` has shift degree at most six, its terms of positive shift degree are `7`-integral, and its
shift-free part has exactly one power of `7` in its denominators. Built and audited (`audit8.log`).
This is the first step of row `U0.spole` (Theorem 22.1, regular matrices with a shift pole).

**The equations on the shift chart (19 November 2026):** the entry point to Lemma 22.3. For an
arbitrary matrix that is integral in `ℂ₇`, at a point with `X, Y` integral, `D ≠ 0` and a shift
pole (`‖B‖, ‖C‖ ≤ β`, `‖θ‖β = 1`, `(u, v) = (θB, θC)`), `NahmDR/Lead5.lean` proves
`psi_expand5`: `‖topⱼ(u, v) + θ·subⱼ(u, v) − θ^{j+1}Ψⱼ‖ ≤ ‖θ‖²` for `j = 1, …, 5` (with `β ≥ 7`
if `j = 5`). Here `topⱼ` and `subⱼ` are the parts of shift degree `j + 1` and `j` of the universal
`Ψⱼ`: the leading form and the first normal term of Section 22.5. Consequences:
`top_le_of_psi_zero` (`‖topⱼ(u, v)‖ ≤ ‖θ‖` if `Ψⱼ = 0`, `j = 2, …, 5`) and `top_one_le`
(`‖top₁(u, v) − θ²rD³‖ ≤ ‖θ‖` if `λ₁ = r`), the residue equations of the leading-support
calculation. The two parts are stored as text tables in `Top5Defs.lean` (3, 8, 29, 88, 247 and
8, 36, 138, 445, 1258 terms) and compared with the calculator's output in `Top5Data.lean`
(one compiled run, 686 s), which also checks that `Ψ₁` is `7`-integral and that `7c` is
`7`-integral for every coefficient `c` of `Ψ₅`. Built and audited (`audit8.log`, 19 November
2026: no `sorryAx` outside `degree_reduction`; the theorems that use the data files depend on
`Lean.ofReduceBool` and `Lean.trustCompiler` besides the standard axioms).

**The leading census of Lemma 22.3 (20 November 2026):** the leading-support calculation of
Section 22.4, for all 5600 fibres (100 regular matrix residues, 8 shift directions, 7 values of
`ρ = θ²r`). `NahmDR/Deriv7.lean` is a checker for residue derivations at an integral point of
`ℂ₇`: from a list of polynomials that are small at the point and a list of units, a small step
`∑ gᵢsᵢ ≡ c∏uᵢ^{eᵢ}·r^m` or a unit step `∑ gᵢsᵢ ≡ qr − c∏uᵢ^{eᵢ}` (modulo `7`) adds `r` to one
of the lists; `run_sound` is its soundness. `Cen22Defs.lean` puts `E₀ = Q₁,₂ − ρD`, `Q₂,₃`,
`Q₃,₄` and `D` in a chart with the parameters as variables, and contains a builder of
derivations (not trusted: only the checker is). `Cen22Data.censusAll_ok` is one compiled run
(214 s): every fibre is one of the 32 listed curve fibres, or its derivation is accepted and
ends with the constant `1` (no determinant-unit residue point) or with `X − x₀`, `Y − y₀` (one
point). `Cen22.leading_point` turns this into a statement about places: for a matrix that is
integral in `ℂ₇` with regular residue, a shift pole with `β ≥ 7`, and `λ₁ = r`, `λ₂ = λ₃ = 0`, if
the fibre of the residues is not a curve fibre, then every point with `X, 1 + X, Y, 1 + Y, D`
units is congruent to the point `(x₀, y₀)` of the fibre. Built and audited (`audit9.log`,
20 November 2026: no `sorryAx` outside `degree_reduction`). The Python prototype
(`tools/cen22/`) gives the table of Section 22.4: 5300 fibres without a point, 268 with one, 32
curve fibres.

**Uniqueness of the lift (20 November 2026, built):** `NahmDR/Unit22.lean`, for a
matrix `(α/m, β/m; β/m, δ/m)` with `m` prime to `7` and the Nahm equations
`(1 − x)^m = x^α y^β`, `(1 − y)^m = x^β y^δ`. `unit_unique`: two congruent solutions in `ℂ₇`
with `x, 1 − x, y, 1 − y` and `D` units are equal (the linear part of the equations between them
has determinant `m²D`). `unit_embeddings_le_one`: if all determinant-unit places of `K = ℚ(x, y)`
have the same residues of `X` and `Y`, there is at most one. With `leading_point` this bounds
the determinant-unit contribution by one outside the curve fibres.

**The normal census and Lemma 22.3 (20 November 2026, built):** on the 32 curve fibres the paper
expands the five equations to first order around three exact families (sum, product, dual sum),
in 400 directions per fibre. `tools/norm22/` does this in python-flint and reproduces the table
of Section 22.5 (with `Ψ₂, …, Ψ₅`: 12,788 directions without support, 12 with one point, none
with two; the equations vanish identically on the families). In Lean:

* `Trunc22.lean`: first-order expansion of a chain of substitutions, carried as a pair
  (order-0 part, order-1 part) in the small variables; `approx_substAllJ` bounds the error by
  `ε²`.
* `Norm22Defs.lean`: the normal chart (36 variables: `T`, `W = 1/T`, `a`, a second free
  parameter, the transverse coordinate `Ω` and the normal coordinates `n₁, n₂, n₃, n₄ = θ`), the
  three families, the five first-order equations divided by the scale, the builder of
  derivations (not trusted) and the check of a fibre.
* `Norm22Sum.lean`, `Norm22Prod.lean`, `Norm22Dual.lean`: one compiled run per family
  (`famAll_sum`, `famAll_prod`, `famAll_dual`, about 19 minutes each): the generic checks and
  the census of all 32 fibres × 400 directions. `Norm22Data.lean` adds the side checks and
  `curveChk_ok`: on every curve fibre `E₀` is modulo `7` a nonzero constant times the curve of
  its family (`X + Y + 1`, `XY − 1` or `XY + X + Y`).
* `Norm22.lean`: from the directions to the places. `normal_dir`: for a normalized direction the
  checked derivation ends with `T − t₀`, and `T ≡ t₀`. `phaseA`: the transverse coordinate cannot
  be larger than all normal coordinates. `Norm22Fam.lean` states this for the three families in
  the variables of a place (`sum_point`, `prod_point`, `dual_point`).
* `Lemma223.lean`: the assembly. All data of the chart are rational, so the fibre, the scale
  and the direction are the same at every place (`select_dir`); `ρ = θ² r` is integral
  (`rho_int`); any two determinant-unit places have the same residues of `X` and `Y`
  (`place_pair`: `Cen22.leading_point` outside the curve fibres, the normal census on them).
  With `Unit22.unit_embeddings_le_one` this gives **Lemma 22.3**,
  `Lemma223.det_unit_embeddings_le_one`: for a regular matrix with a shift pole and
  `λ₁ ∈ ℚ`, `λ₂ = … = λ₅ = 0`, the field `K = ℚ(x, y)` has at most one embedding into `ℚ̄₇` at
  which `x, 1 − x, y, 1 − y` and `D` are units.

Built and audited (`audit10.log`, 20 November 2026: no `sorryAx` outside `degree_reduction`;
the theorems of the normal census and Lemma 22.3 show the `native_decide` axioms, as expected).

**Theorem 22.1: row `U0.spole` (21 November 2026):** `Thm221.finrank_le_four`. Let
`K = ℚ(x, y)` with the Nahm equations of a matrix `(α/m, β/m; β/m, δ/m)`, `m` prime to `7`,
whose residue matrix modulo `7` is regular; let the rational shifts have a pole at `7`
(`max(‖B‖, ‖C‖) ≥ 7`); let `X = x/(1 − x)`, `1 + X`, `Y = y/(1 − y)`, `1 + Y` be global units
(`Thm221.IsGlobalUnit z`: `z ≠ 0`, and `z`, `1/z` are integral over `ℤ`) and `D ≠ 0`. If
`λ₁ ∈ ℚ` and `λ₂ = … = λ₅ = 0`, then `[K : ℚ] ≤ 4`. The parts, in the order of Section 22:

* **The weighted forms (Section 22.2).** `Wt22Defs.lean`, `Wt22Data.lean`, `Wt22.lean`: at a
  point with `h = a + X ≠ 0`, `D ≠ 0`, in the chart `Y₀ = Y − D/h`, `U = DB`, `V = DC`,
  `q = h³Y₀(1 + Y₀) − b³X(1 + X)`, `L = h(bU − hV)`, `T = q/6`, `W = HD`:
  `Wt22.weighted`, `h^{3j}Ψⱼ = Cⱼ(L, T, W) + Eⱼ` for `j = 1, …, 4`, and `Wt22.err_le`, the
  bound for `Eⱼ` from the weights of its terms (every term contains `D`, has weight at least
  `2j + 1` and degree at most `j + 1` in `U, V`). The checks are one compiled run.
* **Lemma 22.2 (Section 22.3): no nonsoft place with `v(D) > k`.** `Deep22Defs.lean`,
  `Deep22Data.lean`, `Deep22.lean`: `deep_abs`, the four cases (`T` dominant, `W` dominant,
  `L` dominant, the ramified boundary `‖T‖² = ‖W‖` with its Newton polygons). `Deep22Pt.lean`:
  the statement at a point (`deep_chart`; `deep_chart49` for `k ≥ 2`). `Bdry22Defs.lean`,
  `Bdry22Data.lean`, `Bdry22.lean`: the case `k = 1`, where the weights of `E₄` are not enough
  on the ramified boundary: the shift-free part of weight nine of `E₄` is, after the
  substitution `W = ζT²`, `ζ ≡ 1`, a polynomial that is small where `q` is small (one compiled
  run on the 38,948 terms of `E₄`, about 7 minutes). `Bdry22.deep_chart7`: Lemma 22.2 for
  every `k ≥ 1`.
* **The cubic.** `Cubic22.lean`: `q(h)` of Section 22.2, its discriminant as a combination
  `Aq + Bq'` with integer polynomial coefficients (no leading coefficient is inverted), and
  `simple_root_q`: for a regular matrix a root of `q` modulo `7` is simple.
* **The local lengths (Sections 22.2, 23.9).** `Soft22.lean`, `soft_core`: the solutions of
  the Nahm equations in one residue disc on which `D` is small number at most two if `q(h)` is
  a unit and at most three if `q(h)` is small. Proof: the second coordinate is eliminated by
  unique roots of principal units, the first is a zero of a power series whose coefficients
  `G₂, G₃` are computed (`J2`, `J3`), and Strassmann's theorem counts the zeros.
* **Shallow and interface places (Section 22.2).** `Iface22Defs.lean`, `Iface22Data.lean`,
  `Iface22.lean`, `Iface22Pt.lean`. `shallow_chart`: no nonsoft place with `0 < v(D) < k`
  (in `C₂` the term `L³T` dominates unless the point is cubic, and then `L⁴W` dominates in
  `C₃`; this replaces the paper's Hensel argument against the branch `D = 0`).
  `iface_point`: a nonsoft place with `v(D) = k` is cubic, and `v₇(r) = −3k`. `iface_unique`:
  two such places with the same residue of `h` are equal (the first-order parts of the first
  two equations have a unit determinant).
* **The whole-field assembly (Section 22.6).** `Res22.lean`: the residue ring `k7` of the unit
  disc of `ℂ₇`, a domain of characteristic `7`, so that congruences become equations.
  `Norm5Defs.lean`, `Norm5Data.lean`, `Norm5.lean`: `count5`, five places force three nonsoft
  places on the three roots of the cubic and two soft places; `norm5`, in that configuration
  the norms of `X, 1 + X, Y, 1 + Y` are not all `±1` (the check runs over the 82 regular
  residue matrices with a cubic of degree three and the seven soft residues: 574
  configurations, none passes). `Asm22.lean`, `core_le_four`: the places are a finite family
  of points of `ℂ₇²`; a nonsoft place with small `D` lies on the interface (`nonsoft_iface`)
  and excludes the places
  with `D` a unit (`unit_excl`, by `Lemma223.rho_int`); so there are at most `1 + 3` places, or
  at most five, and five is excluded by the norms.
* **The field.** `Thm221.lean`: an element of `ℂ₇` integral over `ℤ` has norm at most one
  (`norm_le_one_of_isIntegral`); a global unit has norm one at every embedding and the product
  of its conjugates is `±1` (`unit_norm_emb`, `unit_prod_emb`, from Mathlib's
  `Algebra.norm_eq_prod_embeddings`); `embeddings_core` applies `Asm22.core_le_four` to the
  embeddings `K → ℚ̄₇`, with Lemma 22.3 for the places with `D` a unit.

The paper's count of Section 22.6 (800 configurations, with residue degrees) is replaced by a
simpler one, which is all the theorem needs: at most one place with `D` a unit, none if there
is a nonsoft place; the nonsoft places have distinct residues of `h` among the roots of the
cubic; the soft places share one residue and number at most three. Python prototypes:
`tools/soft22/`, `tools/iface22/`, `tools/bdry22/`, `tools/norm5/`.

Built and audited (`audit13.log`, 21 November 2026: 292 declarations; no `sorryAx` outside
`degree_reduction`; `Thm221.finrank_le_four` shows the standard axioms and the two
`native_decide` axioms, as expected). Still to do for row `U0.spole` inside Theorem 2.2: the
entry from the hypotheses of Theorem 2.2 (the chart, the global units, `D ≠ 0`).

**Row `R1.pole`, Section 24 (21–25 November 2026): Theorem 24.8 is proved.**
`Asm24.zero_cubic_pole` (residue `A₀ = (0 1; 1 0)`) and `Asm24.zero_cubic_pole_J` (residue
`I − A₀`): for `K = ℚ(x, y)` of degree at most `41` with the Nahm equations of a rational
matrix in one of the two zero-cubic residue classes modulo `7`, denominator prime to `7`,
rational shifts with a pole at `7`, the four global units, `D ≠ 0`, `λ₁ ∈ ℚ`,
`λ₂ = λ₃ = λ₄ = 0` and a real embedding, `[K : ℚ] ≤ 4`. Built and audited 25 November 2026
(`audit26.log`: 518 declarations, no `sorryAx` outside `degree_reduction`). The fifth
coefficient and the hypothesis `42 ∤ e_𝔭` of the paper are not used: the degree bound `41`
takes the place of the latter. The parts follow, in the order in which they were built.

The first four are for the rank-one chart: the matrix `(t(z² + ε), 1 + tz; 1 + tz, t)` with
`0 < ‖t‖ < 1`, `z` and `1 + z` units, `ε` small, common denominator `m` prime to `7`. They are
built and audited
(`audit15.log`, 21 November 2026: 343 declarations; `audit16.log`, 22 November 2026: 355
declarations; no `sorryAx` outside `degree_reduction`):

* **Theorem 24.4, the endpoint gap (Sections 24.7–24.9).** `Val7.lean`: valuations on `ℂ₇`
  and seventh powers of principal units. `End24a.lean`, `End24b.lean`: the deep solutions
  (`Deep`), the integer data of the exponents, and `depth`: if `0 < v(w) < 1/2`,
  `w = X − z`, then `v(w) = 1/(12·7ʰ)`, `ε ≠ 0`, `v(ε) = n₀ ∈ ℕ` and
  `v(σ) − v(t) = n₀ − h − 5/12 − v(w)`. `M24Defs.lean`, `M24Data.lean`, `M24.lean`: the
  polynomial certificate of Section 24.9 (`N4 = 24q²X⁴D³λ₁` by a 16-term division-free
  formula, `t² ∣ N4`, and two remainder checks by `native_decide`). `End24c.lean`,
  `endpoint_gap`: `‖X − z‖² ≤ 1/7`.
* **The deep count (Sections 24.11–24.12).** `Deep24.lean`, `deep_count`: at most three
  solutions with `‖x + y − 1‖ < ‖t‖` and `‖X − z‖² ≤ 1/7`. The series of `Soft22` around one of
  them; the exponents are within `‖t‖` of `0` or `1`, so `‖Gₙ‖ρⁿ ≤ ‖t‖ρ⁴` for `n ≥ 4` on a disc
  of radius `ρ`, `ρ² ≤ 1/7` (from `n C(f, n) = f C(f − 1, n − 1)` and
  `2v₇(n) + min(n, 4) ≤ n`); `‖G₃‖ = ‖t‖` by `Soft22.J3`, since the first-order cubic has the
  simple root `h = z`; Strassmann's theorem on the disc of the largest zero.
* **The exact conic (Section 24.10).** `Conic24.lean`, `conic_finrank`: if `σ = 0` (so
  `XY = 1`), `ε = 0`, `D ≠ 0` and `λ₁ = r ∈ ℚ`, then `P(w) = 24tw⁴(λ₁ − r)` is a rational
  quartic with `P(0) = 36z²(z + 1)²(1 + tz) ≠ 0`, and `[K : ℚ] ≤ 4`.
* **Theorem 24.1, soft-point reduction.** `Thm241.lean`, `soft_point_reduction`: at a point of
  the conic chart with `‖a‖, ‖b − 1‖, ‖d‖ ≤ u < 1`, `h, 1 + h, V` units, `0 < ‖D‖, ‖π‖ < 1`,
  `‖Z‖ < 1`, the vanishing of `Ψ₂, Ψ₃, Ψ₄` forces `‖D‖ < u` and
  `‖(2h + 1)a + (h − h²)(b − 1) − (h³ + 2h²)d‖ < u`. `Soft24Defs.lean`: the records
  `(n, l, i, t)`, the generators of the order ideal above the hull of the five vertices, and
  the truncated `Pⱼ = π^{j+1}b^{j+1}h^{3j}Ψⱼ` in two stages (first with `X, Y` as variables,
  then truncated Horner substitution; about six million term products for `j = 4`).
  `Soft24Data.lean`, `Soft24Data4.lean`: the truncated `Pⱼ` equals the boundary form
  (`native_decide`, about 80 minutes). `Soft24Approx.lean`: the dropped terms are below the
  largest generator. `Soft24Wt.lean`: generator and boundary weight certificates.
  `Soft24Face.lean`: the thirteen faces and their mod-7 certificates `Σ Aⱼ Nⱼ = y^α + 7E`.
  `Thm241.lean`: the 32-branch case analysis on the lightest vertices of `P₂`.

* **The boundary pairs (Sections 24.15–24.19): no number field.** Built 22–24 November 2026;
  audited (`audit18.log`, 24 November 2026: 412 declarations; no `sorryAx` outside
  `degree_reduction`). The matrix is `(a b; b t)` with
  `a = t(ℓ² + εa)`, `b = 1 + t(ℓ + εb)`, `τ = 1/C`, `u = (B − 1)/C` or `B/C + 1`, `ℓ = u` or
  `u − 1`, `εR = tτ²r − (1/2 + tτ²/24)`, `Q = (XY − 1)/t`, and `p = (εa, εb, εR, uτ)`.
  - *Computations* (`BPPsi`, `BP24Defs`, `BP24Lit`, `BP24Data`, `BP24Data2`, `BP24Data3`,
    `BP24Data4`, `BP24Census`; `native_decide`): the normalized equations
    `Eⱼ₋₁ = τ^{j+1}X^{3j}Ψⱼ/t^{2j}` (minus `R X³(D/t)³` for `j = 1`), their first-order
    coefficients modulo `7`, and the census of the six wedges for the 400 directions `η`.
  - *Local approximation* (`BP24Rem`, `BP24Val`, `BP24Base`, `BP24Lin`, `BP24Est`, `BP24Pt`,
    `BP24Loc`): at a `Place`, each equation is its first-order part up to `μ s`
    (`Place.local_approx`).
  - *Lemma 24.7* (`BP24Red`, `BP24Res`, `BP24Four`, `BP24Dec`, `BP24Two`, `BP24Der`, `BP24Tay`,
    `BP24Uniq`): the residue of `X` is a root of the support `S_η` (`residue_root`), the normal
    variable is at most the direction (`normal_dominant`), and two places with the same
    parameters and the same residue of `X` coincide (`lift_unique`).
  - *Section 24.19* (`BP24Asm`, `BP24Fld`): the supports are a nonzero constant, linear, or one
    of two quadratics excluded by the norms of `X` and `1 + X` (`simpleChk_ok`, `bp_core`).
    `bp_field`: for `K = ℚ(x, y)` with the Nahm equations, the four global units, `λ₁ ∈ ℚ`,
    `λ₂ = λ₃ = λ₄ = 0` and a real embedding, **if every embedding of `K` into `ℚ̄₇` is in the
    controlled chart** (`Chart`), there is a contradiction; this includes `p = 0`
    (`XY = 1`, `x + y = 1`, then `y = ±1` or `x = ±y` at the real embedding).
  `bp_field_swap` is the same statement after exchanging the two coordinates (`lam_swap`); for
  `z = 0` it is the third boundary pair.
  - *Section 24.16, the entry table* (`BP24EntData`, `BP24Ent`, `BP24Fin`): the hypothesis in
    bold is proved. At a place with `X`, `1 + X`, `Y`, `1 + Y` units, `p ≡ z`, `q ≡ −z`,
    `τB ≡ −z`, `Ψ₂ = Ψ₃ = 0` and `λ₁ = r`:
    `v(D) = 0` is impossible (`ent_unit`: the leading forms of Section 22.4 at the central
    matrix `A₀ = (0 1; 1 0)` have no determinant-unit point in the directions `(0 : 1)` and
    `(1 : −1)`; 14 fibres, `a0Chk_ok`);
    `‖t‖ ≤ ‖D‖ < 1` forces `‖D‖ = ‖t‖` and `‖XY − 1‖ < ‖t‖` (`ent_mid`: the forms of weight
    `2j` of `Ψ₂, Ψ₃`, scaled by `D`, are `u₂ Sℓ G³` and `u₃ S(3G + ℓe) G⁴` modulo `7` with
    `G`, `u₂`, `u₃` units, so `S = (XY − 1)/D` is small; `entChk_ok`);
    then `tτ²r ≡ 1/2` (`ent_R`, from `Ψ₁`);
    and `‖D‖ < ‖t‖` is the deep row of the next item.
    Only `Ψ₂`, `Ψ₃` and `λ₁` are used. `chart_emb`: every embedding is in the controlled chart.
  **`bp_closed`**: for `K = ℚ(x, y)` of degree at most `41` with the Nahm equations of
  `(a b; b t) = (α/m, β/m; β/m, δ/m)`, `7 ∤ m`, the four global units, `λ₁ ∈ ℚ`,
  `λ₂ = λ₃ = λ₄ = 0`, a real embedding, and rational data with `‖t‖ < 1`, `‖1/C‖ < 1` and
  `u`, `εa`, `εb` in the open unit disc of `ℚ₇`, there is a contradiction. No hypothesis on the
  places remains. `bp_closed_swap` is the transposed statement; for `z = 0` it is the third
  boundary pair. The assembly (Theorem 24.8, at the end of this list) supplies these
  hypotheses.

* **Lemmas 24.2 and 24.3, and no deep place for the boundary directions (Sections 24.4–24.6,
  last row of the entry table of Section 24.16).** Built and audited 23 November 2026
  (`audit17.log`, again in `audit18.log`); standard axioms only, no `native_decide`.
  - *Lemma 24.2* (`Ram24`): for a principal unit `W ≠ 1` of `ℂ₇` with `v(W^{7^k} − 1) = k`,
    `k ≥ 1`, either `v(W − 1) = 1/7` or `7^i v(W − 1) = 1/6` for some `i ≥ 1` (`ram_alt`). The
    paper's condition "`42 ∤ e`" is replaced by a bound on denominators: if `n · v(W − 1)` is an
    integer for some `1 ≤ n ≤ 41`, then `v(W − 1) = 1/7` (`ram_seventh`); and for `w` in a
    number field `K`, `n · v(σ w) ∈ ℤ` for some `1 ≤ n ≤ [K : ℚ]` (`val_denom_emb`, from two
    terms of the minimal polynomial of equal least valuation; no ramification theory).
  - *Lemma 24.3* (`Frob24a`, `Frob24b`): for units `x, y` with `‖x + y − 1‖ = 7^{-(k+1)}` and
    `W₁ = x^A y^B`, `W₂ = x^B y^D` with `Wᵢ^{7^{k+1}} = (1 − σ/y)^m, (1 − σ/x)^m` and
    `v(Wᵢ − 1) = 1/7`: `‖y(Ay − Bx)⁷ − x(By − Dx)⁷‖ < 1` (`frob_restriction`). In the residue
    field this is `γH⁸ − β(H⁷ + H) + α = 0` for `H = x̄/ȳ`. The paper expands around a lift of
    `x̄` in the maximal unramified subfield; here the base point is `x^{7^f}`, where `f ≥ 1` is
    a period of `x̄` under `u ↦ u⁷`, so no unramified extension is needed. The period exists for
    an integral `x` (`Per24`: the iterates of `x̄` are roots of the reduced minimal polynomial).
  - *No deep place* (`BP24Deep`): for the matrix `a = tp`, `b = 1 + tq`, `d = t` with direction
    `(p̄ : q̄ : 1) = (0 : 0 : 1)` or `(1 : −1 : 1)`, `D = (XY − 1) + tL₀ + t²(p − q²)` with `L₀`
    a unit, so a deep point (`‖D‖ < ‖t‖`) has `‖x + y − 1‖ = ‖t‖`; then Lemma 24.3 applies and
    its expression is a unit. `deep_emb`: for a number field of degree at most `41` with the
    Nahm equations (`m` prime to `7`) and the four global units, `‖t‖ ≤ ‖D‖` at every
    embedding into `ℚ̄₇`. Theorem 24.1 is not used for these directions. The third boundary
    direction `(1 : 0 : 0)` is the transpose of the first; it is covered by `bp_closed_swap`,
    which exchanges the two coordinates before `deep_emb` is applied.

* **The entry calculation of Section 24.3 for all directions, first part.** Built and audited
  24 November 2026 (`audit19.log`: 425 declarations; no `sorryAx` outside `degree_reduction`).
  The matrix is `(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ < 1` and `p, q, g` integral, the shift has
  a pole, `X`, `1 + X`, `Y`, `1 + Y` are units and `D` is the determinant. Nothing here depends
  on the direction of the matrix or of the shift.
  - *Row `v(D) = 0`* (`Ent24Unit`): `unit_row`, `‖D‖ < 1` for every rational shift with a pole.
    None of the 56 fibres of the central matrix (eight shift directions, seven residues) has a
    determinant-unit point (`a0Chk8_ok`).
  - *"The division is exact"* (`Ent24MidData`, `Ent24RedData`): modulo `7`, the weight-`2j`
    form of `τ^{j+1} X^{3j} Ψⱼ` at `τ = 0` is `X^{eⱼ} G₀^{j+1} Rⱼ` with
    `G₀ = A₄ X + A₁ − 2 A₂ X + A₃ X²` the determinant form, and `Rⱼ = (X − τB)² R′ⱼ`
    (`midChk_ok`, `redChk_ok`). `R₁ = 4 (X − τB)²`; `R′₂` is linear in the small variables
    `A₁ = a`, `A₂ = b − 1`, `A₃ = d`, `A₄ = XY − 1`, `R′₃` is quadratic and `R′₄` cubic.
  - *Rows `0 < v(D) ≤ k`* (`Ent24Mid`, `Ent24Soft`): at a place with `‖t‖ ≤ ‖D‖ < 1` and
    `Ψ₂ = Ψ₃ = Ψ₄ = 0`, put `T = t/D`, `S = (XY − 1)/D`. Then the place is not soft,
    `‖X − τB‖ = 1` (`soft_excluded`, by Theorem 24.1), and
    `S X + T (p − 2qX + gX²) ≡ X`, `R′ⱼ(pT, qT, gT, S; X, τB) ≡ 0` for `j = 2, 3, 4`
    (`mid_forms`, `mid_reduced`).
    What is left of these rows is the solution set of the reduced system over `𝔽₇`, one pair
    of directions at a time: the next item.
  - *A second embedding* (`Conj24`, standard axioms only): `two_conj_val`. If `w ∈ K` has
    valuation `1/7` at an embedding into `ℚ̄₇`, another embedding takes `w` to a different
    element of the same norm (a second root of the minimal polynomial over `ℚ₇`; the norm of
    `ℚ̄₇` is the spectral norm). This is for the 108 isolated points, in place of the paper's
    "unique unramified lifts": an equal-depth place has an element of valuation `1/7` (Lemma
    24.2), so there are two embeddings at the one isolated point of the pair. The uniqueness of
    the point over its residue is the third part below, and the exclusion that joins the two
    is the fourth part.

* **The entry calculation of Section 24.3 for all directions, second part: the 399 pairs.**
  Built and audited 24 November 2026 (`audit20.log`: 436 declarations; no `sorryAx` outside
  `degree_reduction`). A pair is `(α, β, γ; u)`: one of the 57 normalized directions
  `(p, q, g) ≡ (α, β, γ)` of the matrix and the residue `τB ≡ u ∈ 𝔽₇` of the shift (`τ = 1/C`;
  the eighth shift direction is the swap `x ↔ y`). `Ent24Pair.mid_row`: at a place with
  `‖t‖ ≤ ‖D‖ < 1`, `Ψ₂ = Ψ₃ = Ψ₄ = 0` and `X`, `1 + X`, `Y` units, `T = t/D` is a unit (so
  `‖D‖ = ‖t‖`), and the outcome of the pair holds at `(X, T, S)`:
  - *The shallow rows `0 < v(D) < k`* (`shallow_empty`): for `T` small, `S ≡ 1` and the
    reduced equations become `c₂ = A`, `c₃`, `c₄` in `𝔽₇[X, U]`, the coefficients of `S`,
    `S²`, `S³`. The ideal they generate contains `X³(X + 1)²` (`shChk_ok`, one identity for
    all directions), so there is no such place.
  - *The linear elimination* (`Ent24ElimData`, `Ent24Elim.elim_forms`): with
    `A = X² + (2U + 2)X + U`, `β̃ = 3A₁ + 4(X + U)A₂ + 3UXA₃`, `Λ = A₁ − 2A₂X + A₃X²` and
    `Δ̃ = AΛ − X(X + 1)β̃`, modulo `7`: `R′₂ = A S + (X + 1)β̃`,
    `A²R′₃ = R′₂K₃ + 5(X + 1)(X − U)Δ̃Φ₃` and `A³R′₄ = R′₂K₄ + 2(X + 1)(X − U)Δ̃²Φ₄` with
    `Φ₃`, `Φ₄` linear in `(A₁, A₂, A₃)` (`elimChk_ok`). At a place: `Δ̃ ≡ A X`, `A Φ₃ ≡ 0`,
    `A²Φ₄ ≡ 0`.
  - *The pairs* (`Ent24PairDefs`, `Ent24PairData.prChk_ok`, `Ent24Pair.pair_unit`): for `T` a
    unit, two branches, each a derivation in the format of `Deriv7.lean` that Lean builds
    itself and `Deriv7.run` checks. If `A(X, u)` is a unit: `Φ₃ = T F₃(X)`, `Φ₄ = T F₄(X)`
    and `gcd(F₃, F₄)` in `𝔽₇[X]` give no point, or `X ≡ x₀`, then `T` from `Δ̃ ≡ A X` and `S`
    from the determinant relation. If `A(X, u)` is small: `R′₂` gives `b(X) ≡ 0` for
    `β̃ = T b(X)`, then `gcd(A, b)`, and on the line `X = x₀` the gcd of `R′₃`, `R′₄` in
    `𝔽₇[T]`. The outcomes (`pairOut`; `prCount_ok`): **284 pairs without a place, the 7 flat
    pairs with `S ≡ 0`** (the two boundary pairs and the five pairs `(H² : H : 1)`, `τB ≡ H`;
    for `H = 1, 3, 5`, where `A` is irreducible, by three literal certificates), **and 108
    pairs with one residue point** `(X, T, S) ≡ (x₀, T₀, S₀)`, rational over `𝔽₇`, with `S₀`
    and `T₀` units (96 with `A` a unit and 12 with `x₀` a root of `A`). `need_empty`,
    `need_flat`, `need_point` read off the three cases.

* **The entry calculation of Section 24.3 for all directions, third part: uniqueness at the
  108 isolated points.** Built and audited 24 November 2026 (`audit21.log`: 449 declarations;
  no `sorryAx` outside `degree_reduction`). `Ent24Uniq.entry_unique`: for a pair with a point, one matrix and one
  shift, there is **at most one place** with `Ψ₂ = Ψ₃ = Ψ₄ = 0`, `X`, `1 + X`, `Y` units and
  `‖t‖ ≤ ‖D‖ < 1`. Two such places differ only in `X` and in `σ = (XY − 1)/t = S/T`, both
  over the residue point `(x₀, σ₀)`, `σ₀ = S₀/T₀`. Let `ρ = max(‖X − X′‖, ‖σ − σ′‖)`.
  - *The form `KA j` at two places* (`Ent24Two.ka_two`): `τ^{j+1} X^{3j} Ψⱼ` is `KA j` plus a
    remainder of weight at least `2j + 1` that is the same polynomial at both places
    (`BP24Val.val_KA` for a family of two points), so the values of `KA j` at the two scaled
    points differ by at most `‖t‖ρ`.
  - *The reduced forms* (`Ent24TwoData.twoChk_ok`, `Ent24Two.red_two`): modulo `7`,
    `KA j ≡ X^{eⱼ} G₀^{j+1} (X − τB)² R′ⱼ + τ (KA j)_τ`. A congruence modulo `7` moves a
    difference by at most `7⁻¹ρ`, the terms in `τ` by at most `‖τ‖ρ`, and the unit factor is
    divided out: `‖R′ⱼ(z) − R′ⱼ(z′)‖ < ρ` when `ρ > 0`.
  - *Divided differences* (`Ent24JacDefs.ddq`, `ddChk_ok`, `Ent24Two.dd_eval`, `two_lin`):
    exactly, `R′ⱼ(σ, X) − R′ⱼ(σ′, X′) = (σ − σ′) Q₃ⱼ + (X − X′) Q₆ⱼ`, so
    `‖(σ − σ′) Q₃ⱼ + (X − X′) Q₆ⱼ‖ < ρ` for `j = 2, 3, 4`.
  - *The Jacobian test* (`jacChk_ok`, `jacCount_ok`, `Ent24Uniq.res_spJ`, `cramer_lt`): at the
    residue point of each of the 108 pairs the determinant `Q₃ᵢ Q₆₄ − Q₃₄ Q₆ᵢ` is not
    divisible by `7`, with `i = 2` at 96 pairs and `i = 3` at the other 12. Cramer's rule gives
    `‖σ − σ′‖ < ρ` and `‖X − X′‖ < ρ`, so `ρ = 0`.

* **The entry calculation of Section 24.3 for all directions, fourth part: the 108 isolated
  points are excluded.** Built and audited 25 November 2026 (`Conj24b`, `Ent24ExclData`,
  `Ent24Excl`; `audit22.log`: 455 declarations, no `sorryAx` outside `degree_reduction`; the
  embedding lemmas of `Conj24b` use the standard axioms only). `Ent24Excl.iso_excluded`:
  for a pair with a point, a number field `K` of degree at most `41` with a solution of the
  first Nahm equation and `λ₂ = λ₃ = λ₄ = 0` has **no embedding into `ℚ̄₇` with a place in the
  rows `0 < v(D) ≤ v(t)`** (`X`, `1 + X`, `Y`, `1 + Y` units). This replaces the paper's "unique
  unramified lifts" by two embeddings.
  - *Equal depth* (`Ent24ExclData.sUnitChk_ok`, `native_decide`): at each of the 108 points
    `S₀` is not divisible by `7`, so `S` is a unit and `‖x + y − 1‖ = ‖XY − 1‖ = ‖t‖`.
  - *An element of valuation `1/7`* (`Ent24Excl.EqPl.seventh`): the first Nahm equation gives
    `W^{7^{k+1}} = (1 − (x + y − 1)/y)^m` for `W = x^A y^B`, and Lemma 24.2
    (`BPDeep.val_seventh`, denominators of valuations at most the degree of `K`) gives
    `v(W − 1) = 1/7`.
  - *A second embedding with the same norms* (`Conj24b.two_conj_isom_val`): `σ₁ = g ∘ σ₀` for a
    homomorphism `g` of `ℚ̄₇` over `ℚ₇` that moves `σ₀(W − 1)`; `g` preserves the spectral norm,
    so `‖σ₁ z‖ = ‖σ₀ z‖` for every `z ∈ K`, and `σ₁` is a place of the same pair in the same
    rows.
  - *Uniqueness* (`entry_unique`) gives `σ₁ X = σ₀ X` and `σ₁ Y = σ₀ Y`, hence `σ₁ W = σ₀ W`:
    a contradiction.

* **The entry calculation of Section 24.3 for all directions, fifth part: the deep row
  (Section 24.6).** Built and audited 25 November 2026 (`Seg24Defs`, `Seg24Data`, `Seg24Approx`,
  `Seg24`, `Ent24Deep`; `audit23.log`: 471 declarations, no `sorryAx` outside
  `degree_reduction`). `Ent24Deep.deep_row_emb`: for a number field
  `K` of degree at most `41` with a solution of the two Nahm equations, `X`, `1 + X`, `Y`,
  `1 + Y` global units, `D ≠ 0` and `λ₂ = λ₃ = λ₄ = 0`, **an embedding into `ℚ̄₇` with
  `‖D‖ < ‖t‖` exists only for the five rank-one directions `(H², H, 1)`, `H = 1, …, 5`, and
  there `gX ≡ q` and `‖x + y − 1‖ < ‖t‖`.** For the other 52 directions there is no deep
  place. (The last conclusion, the "deep-entry conclusion" of Section 24.6, was added after
  `audit23`; it is in `audit24.log`.)
  - *The cusp equation* (`Ent24Deep.deep_cusp`): `F(h) ≡ 0` for `h = tp + X`, with
    `F = (2H + 1)α + (H − H²)β − (H³ + 2H²)γ`. At a soft point (`Z = bτB − h` small) this is
    Theorem 24.1. At the other points (`Z` a unit) it is the support calculation of
    Section 24.6, `Seg24.nonsoft_deep`: the truncation of `P₂`, `P₃` to the segment
    `(2j, 0, j + 1) — (2j, j + 1, 0)` is checked by `native_decide` (`Seg24Data.deepChk_two`,
    `deepChk_three`; generator list `gensD`, a second copy of the truncated calculator of
    Theorem 24.1 with the generators as a parameter), and the two numerators
    `15x³ + 30x²y + 24xy² + 8y³` and `1105x⁴ + 2160x³y + 1800x²y² + 768xy³ + 144y⁴`
    (`x = Fπ`, `y = hZD`) have no common zero modulo `7` (`Seg24.no_common`, by the identity
    `x⁴ = 4y N₂ + 6 N₃ − 7E`).
  - *The determinant* (`deep_det`): `D = (XY − 1) + t L₀ + t²(pg − q²)` with
    `L₀ = pY + gX − 2q` and `X L₀ ≡ L(X)`, `L = α − 2βH + γH²`. So either
    `‖XY − 1‖ = ‖t‖` and `L(X)` is a unit, or `‖XY − 1‖ < ‖t‖` and `L(X) ≡ 0`. The first
    case is impossible: Lemma 24.3 and the algebra below give `L(H) = 0`.
  - *Lemma 24.3* (`deep_frob`): if `‖XY − 1‖ = ‖t‖`, then `‖x + y − 1‖ = ‖t‖`, the two units
    `x^A y^B`, `x^B y^D` have `v(W − 1) = 1/7` (Lemma 24.2), and
    `y(py − qx)⁷ − x(qy − gx)⁷ ≡ 0`, that is `N(H) = (α − βH)⁷ − H(β − γH)⁷ = 0` for the
    residue `H` of `X`.
  - *The algebra over the residue ring* (a domain of characteristic `7`): `alg_frob`,
    `F(H) = N(H) = 0` forces `M(H) = L(H) = 0` (`M = γH − β`), from
    `4((2H + 1)N − F) ≡ H(H + 1)(H³ + 4H + 6)(H³ + 3H² + 6)M` and the resultants of `F` with
    the two cubics, which are prime to `7` for all 57 directions (`dirChk_ok`,
    `native_decide`); `alg_cusp`, `F = (2H + 1)L − 3H(H + 1)M`; `alg_dir`, `M(H) = L(H) = 0`
    with `H ≠ 0, −1` leaves the five rank-one directions. All polynomial identities were
    generated and checked with sympy before they were given to `ring`.

* **The deep places of the five rank-one directions (Sections 24.6, 24.7, 24.12).** Built
  and audited 25 November 2026 (`Ent24Rank`; `audit24.log`: 473 declarations, no `sorryAx`
  outside `degree_reduction`).
  `Ent24Rank.deep_card_le_three`: if `K = ℚ(x, y)` has degree at most `41`, `x + y ≠ 1`,
  `λ₁ = r ∈ ℚ` and `λ₂ = λ₃ = λ₄ = 0`, then **at most three embeddings `K → ℚ̄₇` have
  `‖D‖ < ‖t‖`**. For a rank-one direction put `t′ = tg`, `z = q/g`, `ε = p/g − z²`; the
  matrix is `(t′(z² + ε), 1 + t′z; 1 + t′z, t′)` with `z`, `1 + z` units and `ε` small
  (`rank_norms`), a deep place has `X ≡ z` and `‖x + y − 1‖ < ‖t′‖` (`deep_row_emb`), so
  Theorem 24.4 (`End24.endpoint_gap`) gives `‖X − z‖² ≤ 1/7` and the deep count
  (`Deep24.deep_count`) allows three points; an embedding is determined by the images of
  `x` and `y`.

* **The five flat pairs `z̄ = 1, …, 5` (Sections 24.13, 24.14, 24.20).** Built and audited
  25 November 2026 (`audit25.log`: 507 declarations, no `sorryAx` outside
  `degree_reduction`; the lemmas of the log step use the standard axioms only). The
  family is that of the boundary pair `z = −1` with `−1` replaced by `c`: `ℓ = B/C = u + c`,
  `a = t(ℓ² + εa)`, `b = 1 + t(ℓ + εb)`, `d = t`, `τB = ℓ`, `R = 1/2 + εR`. On the conic the
  base equations are divisible by `t^{2j} τ` for every `ℓ` (not by `u`), so the transverse
  parameters are `(εa, εb, εR, τ)`.
  - *Computations* (`FP24Defs`, `FP24Lit`, `FP24Chk`, `FP24Data0`–`FP24Data3`, `FP24Census`;
    `native_decide`, one run for each equation): the census of the 400 directions (`397/2/1`
    for `c = 1, 3, 5` and `396/4/0` for `c = 2, 4`) and the kernels of Section 24.20: only
    `(c, h̄) = (2, 4)`, `η = (1 : 4 : 5 : 3)` and `(4, 2)`, `η = (1 : 0 : 2 : 4)`.
  - *Local approximation* (`FP24Base`, `FP24Lin`, `FP24Est`, `FP24Pt`, `FP24Loc`):
    `FP.Place.local_approx`, `Eᵢ = τ K̄ᵢ(X) + Q N̄ᵢ + εa L̄aᵢ + εb L̄bᵢ + εR L̄Rᵢ` up to `μ s`.
  - *Theorem 24.5* (`FP24Red`, `FP24Res`, `FP24Dec`, `FP24Two`, `FP24Der`, `FP24Tay`,
    `FP24Uniq`, `FP24Root`): `FP.residue_root`, the residue of `X` is a root of the support of
    the direction of `(εa, εb, εR, τ)` (the normal derivative is `n̄₀ = 3x(x − c)⁴`);
    `FP.lift_unique`, two places with the same residue of `X` coincide (generated from the
    boundary-pair files by `tools/fp24/gen*.py`); `FP.root_nat`, the roots of the supports are
    in `𝔽₇` (`rootChkF_ok`); `FP.ker_cases`, the kernels in the residue ring.
  - *Section 24.20* (`FP24Asm`, `FP24Log`, `FP24Fld`): the chart, with `εR` bounded from the
    first equation (no hypothesis `R ≡ 1/2`), and the frame of the transverse vector. An
    embedding whose point is not in `ℚ₇` has a conjugate with the same norms
    (`Conj24.two_conj_isom`), which is the same place by `lift_unique`; so the completion is
    `ℚ₇`, Fermat gives `‖x⁶ − 1‖ ≤ 1/7`, and the extra Nahm order, taken multiplicatively, is
    `‖x + y − 1‖ ≤ ‖t‖ ‖ε‖ / 7` (`End24.log_step`). Then `Q` is below the frame and only the
    kernels remain (`FP.Frame.kernel_unique`).
    **`FP.flat_card_le_one`**: for `K = ℚ(x, y)`, `x + y ≠ 1`, a rank-one direction and its
    flat shift direction, at most one embedding `K → ℚ̄₇` has `‖t‖ ≤ ‖D‖`. With
    `Ent24.deep_card_le_three` this is the bound four; the paper's norm argument (`d₀ = 1`)
    is not needed for it.

  The python-flint prototype `tools/fp24/` confirms the tables of the paper; at `c = −1` it
  reproduces the boundary-pair data.

* **Theorem 24.8 in the chart of one pair of directions (`Asm24`).** Built and audited
  25 November 2026 (`audit26.log`; `conic_closed` uses the standard axioms only).
  `Asm24.pair_finrank`: for the matrix `(tp, 1 + tq; 1 + tq, tg)` with
  `‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of the 57 directions, a pole of `C` and
  `B/C ≡ u ∈ 𝔽₇`, a field `K = ℚ(x, y)` of degree at most `41` with the Nahm equations, the
  four global units, `D ≠ 0`, `λ₁ ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0` and a real embedding has
  `[K : ℚ] ≤ 4`. On the conic `x + y = 1` (`conic_closed`, Section 24.10): at the real
  embedding the Nahm equations give `x^{αδ − n²} = 1` with `n = m − β`, so the matrix of the
  exponents is singular (a real root of unity is `±1`, which the units `1 + X`, `1 + Y`
  exclude); in the same way `g ≠ 0`, `q ≠ 0`, `q ≠ −g`, and `Conic24.conic_finrank` applies.
  Off the conic: the flat pairs are the two boundary pairs (no field, `BP.bp_closed`) and the
  five pairs of a rank-one direction (three deep embeddings and one other); for every other
  pair all embeddings are deep (`mid_none`), so there are at most three for a rank-one
  direction and none otherwise. `flat7Chk_ok`: the list of the flat pairs, one compiled check
  of the 399 pairs.

* **Theorem 24.8 (`Norm24`, `Thm248`).** Built and audited 25 November 2026 (`audit26.log`;
  `centre_false` and `nahm_reflect` use the standard axioms only).
  - *The chart* (`Norm24.normalize`): a rational matrix with `a ≡ 0`, `b ≡ 1`, `d ≡ 0` at `7`
    and `A ≠ A₀` is `(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ = 7^{-(k+1)}` and `(p, q, g)`
    congruent to one of the 57 directions: `t = wλ` for an entry `w` of `(a, b − 1, d)` of the
    largest norm and an integer `1 ≤ λ ≤ 6` (`scale_tab`, one compiled check: every nonzero
    vector of `𝔽₇³` is a unit multiple of a direction).
  - *The centre* (`Thm248.centre_false`): for `A = A₀` the Nahm equations are
    `(1 − x)^m = y^m`, `(1 − y)^m = x^m`; at the real embedding both quotients are `±1`, and the
    only consistent signs give `x + y = 1`, `D = XY − 1 = 0`.
  - **`Asm24.zero_cubic_pole`**: for `K = ℚ(x, y)` of degree at most `41` with the Nahm
    equations of `(a b; b d) = (α/m, β/m; β/m, δ/m)`, `7 ∤ m`, `a ≡ 0`, `b ≡ 1`, `d ≡ 0` at
    `7`, rational shifts with a pole at `7`, the four global units, `D ≠ 0`, `λ₁ ∈ ℚ`,
    `λ₂ = λ₃ = λ₄ = 0` and a real embedding: `[K : ℚ] ≤ 4`. If `‖B‖ ≤ ‖C‖` the shift direction
    is the residue of `B/C` and `pair_finrank` applies; otherwise (the eighth shift direction)
    the two coordinates are exchanged first (`lam_swap`).
  - **`Asm24.zero_cubic_pole_J`**: the same for the residue `(1, −1, 1)`, by the reflection
    `J : (A, B, C; x, y) ↦ (I − A, 1/2 − B, 1/2 − C; 1/x, 1/y)`: `X′ = −1 − X`, `1 + X′ = −X`,
    `D′ = D`, `λ₁′ = 1/6 − λ₁`, `λⱼ′ = (−1)ʲ λⱼ` (`lam_reflect`), `ℚ(1/x, 1/y) = ℚ(x, y)`. The
    Nahm equations of the reflected datum hold with the sign `(−1)^m`; the denominator `2m`
    removes it (`nahm_reflect`).

Still to do for row `R1.pole` inside Theorem 2.2: the entry from the hypotheses of
Theorem 2.2 (the residue of the matrix, the global units, `D ≠ 0`, the real embedding). Only `λ₁, …, λ₄` are used in this row. Python
checks: `tools/r1pole/`, `tools/bp24/`, `tools/ent24/`, `tools/deep24/`, `tools/fp24/`.

**Row `R1.int`, Sections 15, 17 and 20 (26–27 November 2026): proved for the residues `A₀` and
`I − A₀`, up to the entry from the hypotheses of Theorem 2.2.** The setting is that of row
`R1.pole` with `7`-integral rational shifts in place of a shift pole: the matrix
`(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ = 7^{-(k+1)}` and `(p, q, g)` congruent to one of the 57
directions, `K = ℚ(x, y)` of degree at most `41`, the four global units, `D ≠ 0`, `λ₁ = r ∈ ℚ`,
`λ₂ = λ₃ = λ₄ = 0`. The deep places and the negative scalar branch were built and audited
26 November 2026 (`audit27.log`: 540 declarations, no `sorryAx` outside `degree_reduction`). The
places that are not deep (Section 17) and `Thm24Int.lean` were built and audited 27 November 2026
(`audit28.log`: 614 declarations, no `sorryAx` outside `degree_reduction`).

* **`Ent24.deep_card_le_three_int`** (Proposition 15.6(ii), Theorem 15.10 and Section 20.1): if
  `x + y ≠ 1`, at most three embeddings `K → ℚ̄₇` are deep (`‖D‖ < ‖t‖`), and none is deep when
  `v(r) ≥ −v(t)`.
* **`Asm24.neg_finrank`** (Theorem 15.12): if `v(r) < −v(t)` then `[K : ℚ] ≤ 4`. On the exact
  conic this is `conic_closed`; otherwise every embedding is deep, because a place that is not
  deep has `‖Ψ₁‖ ≤ ‖D‖²` and so `‖t r‖ ≤ 1` (`Cusp24.nondeep_r`, Lemma 15.7).
* **`Asm24.pos_finrank`** (Section 17): if `v(r) ≥ −v(t)` then `[K : ℚ] ≤ 4`. On the exact
  conic this is `conic_closed`; otherwise no embedding is deep, and the images `(σx, σy)` of the
  embeddings are at most four points (`Con24.pos_card`).
* **`Asm24.int_finrank`**: the row in the chart, `[K : ℚ] ≤ 4` (`neg_finrank` or `pos_finrank`).
* **`Asm24.zero_cubic_int`**, **`Asm24.zero_cubic_int_J`** (`Thm24Int.lean`): the residues `A₀`
  and `I − A₀` with integral shifts give `[K : ℚ] ≤ 4`: the centre `A = A₀` (`centre_false`),
  otherwise the chart of `Norm24.normalize` and `int_finrank`; for `I − A₀` the reflection `J`
  of `Thm248.lean`.

The parts:

* **Section 20.1 (`Cusp24Defs` … `Cusp24`).** In the rank-one chart `a = tα`, `b = 1 + tz`,
  `d = t` put `h = a + X`, `q = h³Y₀(1 + Y₀) − b³X(1 + X) = tS`, `D = tS²u`. The Lean proof does
  not follow the certificate of the paper (12005 records, `7⁶` second-digit vectors each, Newton
  polygons along the cusp curve). It uses that the endpoint gap already gives `v(X − z) ≥ 1/2`,
  and that then the first and the third equation alone are contradictory:
  `h³Ψ₁ = (5/24)q² + D K̃₁₁ + D² K̃₁₂ + D³ K̃₁₃` (`psi1_id`) with `K̃₁₁ = tK₁₁ + …`, `K₁₁` a unit,
  gives `‖D‖ = ‖t‖‖S‖²`, `u` a unit and `5/24 + uK₁₁ ≡ 0` (`first_eq`); and
  `h⁹Ψ₃ = t⁶S⁶ Γ₃ + (terms at most ‖t‖⁶‖S‖⁶/49)` (`psi3_id`, `third_eq`), where in each of the
  245 classes `(H, B̄, C̄)` (`z ≡ H ∈ {1, …, 5}`, shifts modulo `7`) `Γ₃ − 385/864` has only terms
  divisible by `49`, or divisible by `7` and of positive weight in `h − H` (weight one) and the
  other increments (weight two), so `‖Γ₃‖ = 1/7` (`cls_core`). One compiled check
  (`Cusp24Data.allChk_ok`) covers the shapes of `K̃` and all classes. **`Cusp24.cusp_false`**:
  no point with `‖h − H‖² ≤ 1/7`, `0 < ‖D‖ < ‖t‖`, `‖t r‖ ≤ 1`, `Ψ₁ = rD³`, `Ψ₃ = 0`.
* **Lemma 15.9 (`M24IntDefs`, `M24IntData`, `M24Int`, `End24d`).** For integral shifts
  (`q = 1`, `U = B`, `V = C` in the chart of `M24Defs`) `M4 = 36z³(1 + z)²w² + Rem3`, and every
  term of `Rem3` contains `w³`, `t`, `ε` or `S`, or has a coefficient divisible by `7`
  (`chk3_ok`). With `End24.depth` this gives `v(tr) = −4v(w) ∉ ℤ` in the shallow regime, so
  **`End24.endpoint_gap_int`**: `v(w) > 0` implies `v(w) ≥ 1/2`.
* **`Cusp24.deep_int_excl`** (`Cusp24Deep`): in the situation of `End24.Deep` with integral
  shifts, `‖t r‖ ≤ 1`, `λ₁ = r`, `λ₃ = 0`: no place with `v(X − z) > 0`.
* **The deep row for integral shifts (`Int24Defs`, `Int24Data`, `Int24Cusp`, `Int24Deep`,
  `Int24Rank`).** `h⁶Ψ₂ = (5/16)q⁴ + Dq²K̃₂₁ + D²K̃₂₂ + D³K̃₂₃ + D⁴K̃₂₄ + …` with `K̃₂ₘ` of order
  `1, 2, 1, 0` in `a, b − 1, d` (`allChk2_ok`, `psi2_id`); at a deep place all terms but the
  first are smaller than `‖t‖⁴`, so `‖q‖ < ‖t‖`, which is the cusp equation `F(h) ≡ 0`
  (`deep_cusp_int`; no shift pole and only `Ψ₂`). `deep_row_int`, `deep_row_emb_int` and
  `deep_card_le_three_int` are the proofs of `Ent24Deep.lean` and `Ent24Rank.lean` with this
  cusp equation, the endpoint gap `endpoint_gap_int`, and `deep_int_excl`.

* **Section 17 (`Con24*`, `Uch24*`, `UCen24*`, `GaussN7`, `Flat24*`, `UPl24`, `UCnt24`,
  `Pos24C`, `Pos24Thm`).** At an embedding with `‖D‖ ≥ ‖t‖` every point is a determinant-unit
  place (`‖D‖ = 1`) or a conic place (`‖D‖ = ‖t‖`, `‖XY − 1‖ < ‖t‖`) (`Con24.classify`): the row
  `R2` (`‖t‖ < ‖D‖ < 1`, Proposition 15.5) is empty (`R2.excluded`, with the gap `R2.gap` and the
  census `R2.census_r2`), and so is the row `R1` (`‖D‖ = ‖XY − 1‖ = ‖t‖`, `R1.PlR.excluded`, with
  the census `R1.census_r1`). At a determinant-unit place `r` is integral (`UC.u_int`), the
  residue point determines the place (`UC.u_inj`, by `Unit22.unit_unique`), and the residue
  points satisfy the census equations and, at the six exact centres, the rank conditions of
  Section 20.2 (`UC.u_rankC`); the census `UC.uCenOK_ok` gives at most two such points
  (`UC.fib_card`, `UC.u_count`). Off the 24 flat fibres the residue of `h = tα + X` at a conic
  place is a root of the census polynomial and determines the place (`conic_count`,
  `Pl.unique`). In a flat fibre (Section 15.3) there is no conic place on the exact locus
  (`Flat.flat_none`, Lemma 15.17), and off it the residue of `h` is a root of a polynomial of
  degree at most two and determines the place (`Flat.flat_trans_count`, `Flat.flat_unique`;
  Proposition 15.16, Lemma 15.15). So there are at most `bnd r̄` conic places (`g1_count`: `2` if
  `r̄ = 0`, else `4`), `r̄ = 0` when there is a determinant-unit place, and at most four points in
  all (`Con24.pos_card`).

Still to do for row `R1.int` inside Theorem 2.2: the entry from the hypotheses of Theorem 2.2
(the residue of the matrix, the global units, `D ≠ 0`, the real embedding). Python checks:
`tools/cusp24/`, `tools/r1int/`.

**Row `U0.int`, Section 14 (28–29 November 2026): proved for the 100 regular matrix residues,
up to the entry from the hypotheses of Theorem 2.2.** The setting is (H1)–(H4) of Section 14.1:
`a, b, d` rational with residue one of the 100 regular residues (`Cen22.regular`, Section 19.3),
`7`-integral rational shifts `B, C`, the four global units, `D ≠ 0`, `λ₁ = r ∈ ℚ`,
`λ₂ = λ₃ = λ₄ = λ₅ = 0`. Built 29 November 2026 (`u0l.log`, `u0n.log`); audited (`audit29.log`: standard
axioms, plus `Lean.ofReduceBool` and `Lean.trustCompiler` where `native_decide` is used).

* **`Int14.finrank_le_four_int`** (Proposition 14.7 and the determinant-unit spectrum): if `r` is
  integral, no embedding has `‖D‖ < 1` (`Int14.no_small_int`: the point lies in the residue disc
  of a centre (`Loc14.locate`), and the jet census `Cen14J` together with `Val14.integral` rules
  out every configuration), and the determinant-unit embeddings are at most four
  (`DU14.du_card`, from the census `DU14.census_all` of the 34,300 fibres `(B̄, C̄, r̄)`; one
  embedding per residue point by `Unit22.unit_unique`).
* **`Pole14.finrank_le_four_pole`** (Proposition 14.8, Corollary 14.9, Theorem 14.20): if `r` has a
  pole, `‖r‖·‖D‖³ = ‖Ψ₁‖ ≤ 1` gives `‖D‖ < 1` at every embedding (`pole_small`), so every
  embedding lies in the disc of a centre. Proposition 14.8 (`Val14.pole`) gives `‖r‖ = 7`,
  `‖t‖³ = 1/7` and the congruences `Q(ζ) ≡ 0`, `k₀₀rD₂² + ζc(ζ) ≡ 0`, which the mask of the jet
  census excludes (`Ent14.cfg_generic`). A centre flagged non-Eisenstein has `‖ε‖ ≤ 1/49`
  (`Cen14N`, `Eis14N.noneis_eps`), hence `‖t‖² ≤ 1/7` (`Ctr14.tau_cases`), a contradiction; a
  killed shift residue gives `Ψ₂ ≠ 0` (`Eis14N.kill_rat`, `Eis14N.kill_q`: the single-point tests
  `T₂`, `Tr` of `Cen14`, `Cen14Q`). The census allows at most one open centre at each
  configuration `(B̄, C̄, 7r mod 7)`, and it is rational (`covOK`): all embeddings lie in its disc,
  it is Eisenstein, and `Ctr14.tau_cases` gives at most three of them. The box search of
  Theorem 14.20 is not needed in this form.
* **`Pole14.finrank_le_four_reg`**: the row, `[K : ℚ] ≤ 4` for every rational scalar.

The parts: `Elim14` (verified elimination over `F₇`: gcds, square-free parts, resultants),
`DU14*` (determinant-unit census), `Cen14J*` (jet census of the 100 matrices: centres, jets,
masks, kills, flags), `Ent14` (residue rings of the centres, the configurations), `Loc14`
(location of a point in a residue disc), `Root14` (the exact root of `q` near a centre),
`Chart14*`, `Val14` (the valuation calculus of Propositions 14.7 and 14.8), `Disc14`, `Ctr14`
(the Eisenstein dichotomy at a centre), `Cen14*`, `Brg14*`, `SemTr14`, `Eis14` (the tests `T₂`,
`Tr` and the Eisenstein check), `Cen14N`, `Eis14N`, `Int14`, `Pole14`.

Still to do for row `U0.int` inside Theorem 2.2: the entry from the hypotheses of Theorem 2.2
(the graph words of Section 19.3 from the 194 covered residues, the global units, `D ≠ 0`).
Python checks: `tools/cen14j/`, `tools/val14/`, `tools/disc14/`.

**Transport under `T₁` and `I`, orders one to five (29 November 2026):** Proposition 19.1 for
the two moves that are not involutions of the Gaussian data. For `a ≠ 0`, `X ≠ 0`,
`D = hessDet a b d X Y ≠ 0`, the move `T₁` (`a' = (a - 1)/a`, `b' = -b/a`, `d' = (ad - b²)/a`,
`B' = 1/2 - B/a`, `C' = C - bB/a`, `X' = -1 - 1/X`, `Y' = Y`) has `D' = -D/(aX)` and

* **`T1.lam_T1`**: `λⱼ' = λⱼ` for `j = 2, 3, 4, 5`; **`T1.lam_T1_one`**: `λ₁' = λ₁ - B²/(2a) + 1/24`.

The proof checks `Ψⱼ' = (-1)ʲ (aX)^{-3j} Ψⱼ` (and the formula for `Ψ₁'`) on the universal `Ψⱼ`
of `Univ5Defs.lean`, in a chart with the variables `a` (or `1/a`), `X` (or `1/X`), `d + Y`, `-b`,
`B`, `C` and the untouched `P_k(Y)`: both sides first eliminate `𝔇 = s₂₂s₁₁ - s₁₂²`, the
transformed side substitutes its datum in an order in which no replacement contains a variable
that is substituted later (`T1.seqOK_orig`, `T1.seqOK_star`, semantics `T1.eval_substAll_seq`,
`T1.seqPt_facts`), and the factor `(aX)^{-3j}` is the reversal of the exponents of `a` and `X`
(`T1.eval_revT`). `T1Data4.t1Chk_le4` checks `Ψ₁, …, Ψ₄` (the literals of `BPPsi.lean`);
`Ψ₅` (72,822 terms) is written out in five parts, unions of classes of equal `Y`-exponents
(`T1Lit5.lean`), with `T1Lit5Data.psi5Parts_ok` (the parts add up to `Univ5.Psi5s`) and one check
per part (`T1Data5a` … `T1Data5e`, about 29 minutes each). The same identities hold in the
Python mirror `tools/t1/t1ref.py` of the exact `QPoly` algorithms. Then

* **`InvI.lam_I`**, **`InvI.lam_I_one`**: `I = J ∘ T₂ ∘ T₁` with `T₂ = S ∘ T₁ ∘ S` on the data, so
  for `a ≠ 0`, `Δ = ad - b² ≠ 0`, `X, Y ≠ 0`, `D ≠ 0`: `λⱼ(I D) = (-1)ʲ λⱼ(D)` (`j = 2, …, 5`) and
  `λ₁(I D) = 1/12 + (dB² - 2bBC + aC²)/(2Δ) - λ₁(D)`; `InvI.lam_I_swap`, `InvI.lam_I_one_swap`
  are the same with `d ≠ 0` in place of `a ≠ 0`.

Together with `S` (`lam_swap`) and `J` (`lam_reflect`) this is Proposition 19.1 for every move
of the entry through order five (the case `a = d = 0` of `I` is not covered). Built 29 November
2026 (`t1probe.log`, `t1data1.log`, `t1sem.log`); audited (`audit30.log`: standard axioms, plus
`Lean.ofReduceBool` and `Lean.trustCompiler` where `native_decide` is used).

**Row `R2`: Theorem 23.1 (30 November – 1 December 2026):** for the 147 residue rows of
Section 23 (`Cen23.M23`: all `(a, 0, d)` and the table of Section 23.7), rational shifts with a
pole at `7`, `λ₁ = r ∈ ℚ` and `λ₂ = λ₃ = λ₄ = λ₅ = 0`, the degree is at most four.

* **`Lemma238.det_unit_embeddings_le_one23`** (Lemma 23.8): at most one place with a unit
  determinant. The leading census `Cen23.census23All_ok` (8232 fibres, 81 of them curve fibres)
  and `Cen23.leading_point23`; the normal censuses of the curve fibres on the sum, product and
  dual families (`Norm23Data`, `Norm23Sum`, `Norm23Prod`, `Norm23Dual`); the 38 flat fibres in a
  mixed chart with `Ψ₅` (`Trunc23`, `Mix23*`); the exchange `S` for the twelve fibres with
  direction `(0 : 1)` (`Pair23`); and the exact families, excluded at the real point
  (`Lemma238.exact_pair`).
* **`Con23.fold_point`, `Con23.barrier_point`** (Lemmas 23.5 and 23.6): at a place with
  `‖D‖ < 1` and `q_A(h)` a unit, `‖bU − hV‖ ≤ ‖D‖`, `1 ≤ ‖D‖²β` and `h·θ²r ≡ (θB)²/2`; with
  `bU − hV` a unit, `‖D‖β ≤ 1`. `FoldX23.fold_excl23` (census `FoldX23.foldX23_ok`): a fold
  excludes a determinant-unit place.
* **Local lengths:** `Cap23.soft_cap` (at most `N` places in a residue disc when the `N`-th
  coefficient is a unit), `Cap23.crit_res` (the critical root of `q̄_A`) and the row checks
  `Cap23.capAll_ok`, `Cap23.sixChk_ok` (the cap is at most five, and five exactly at the six rows
  `Cap23.six23`); for `b ≡ 0`, `B0Loc.fold_count` (two) and `B0Loc.rank_zero_count` (four), by
  the Weierstrass counts `Wst2.count_one`, `Wst2.count_two`.
* **Theorem 23.4** (`R2.norm_depth`, `Ndc23.depth_compare`): with four critical places at a
  cap-five row and a fold at the opposite cyclotomic pair, some critical place has `‖D‖` at
  least that of the fold. The proof is pointwise, in the coordinate `u = x/ξ − 1` at the
  cyclotomic point `ξ`, with the series and interpolation identities of `R2Ser`, `R2Int`,
  `R2Jet`, `R2Tay`; the six rows are reduced to `(4, 6, 4)` by the moves `T` and `S`.
* **Lemma 23.9** (`Cyc23`, `Asm23a`, `Asm23b`, `Asm23c`): the cyclotomic removal
  (`Cyc23.cyc_removal`, `Cyc23.unit_not_cyc`), the norm table and the configuration count
  (`Cyc23.config_le_four`), the assembly `Asm23.assemble`, and the two cases
  `Asm23.core_bunit` (`b ≢ 0`) and `Asm23.core_bzero` (`b ≡ 0`).
* **`Thm231.finrank_le_four23`**: the row, from global units `X, 1 + X, Y, 1 + Y`, `D ≠ 0` and
  the facts of the real point (`ad − b² ≠ −1`, `xy ≠ 1`, `(1 − x)(1 − y) ≠ 1`, the exact product
  family, `x² − x + 1 ≠ 0`, `y² − y + 1 ≠ 0`).

Still to do for row `R2` inside Theorem 2.2: the entry from the hypotheses of Theorem 2.2.
Built 1 December 2026 (`thm231.log`, no `sorry`); audited (`audit31.log`: 731 rows, standard
axioms plus `Lean.ofReduceBool` and `Lean.trustCompiler` for the `native_decide` steps; only the
frozen `degree_reduction` uses `sorryAx`).

**Theorem 16.3: the 428 integral curve fibres (30 November – 1 December 2026):** the curve fibres
of the determinant-unit census (`loc.curves`), used by the rows `U1.*` and, through Theorem 11.3,
by `E1b.u.int`. `NahmDR/Thm163.lean` proves `Sec16.T163.thm163`: let `K = ℚ(x, y)` be a number
field with a real embedding, `(x, y)` a solution of the Nahm equations of the rational matrix
`(a, b; b, d)` (denominator prime to `7`) with rational shifts `B, C`, `D ≠ 0`, `λ₁ = r ∈ ℚ`,
`λ₂ = λ₃ = λ₄ = λ₅ = 0`, and the letters `x, 1 − x, y, 1 − y` and the determinant units at every
embedding of `K` into `ℚ̄₇` (`T163.KFacts`). If the residues of `(a, b, d, B, C, r)` modulo `7` are
one of the 428 curve fibres (`Sec16.fibs428`), then `[K : ℚ] ≤ 4`.

* **The 24 representatives** (Section 16.1): `Sec16.fibWords_ok` (`Thm163Res.lean`) — each fibre
  goes to one of the 24 representatives by a word in the legal moves `S`, `J`, `T₁` (`T₁` only
  where `a ≢ 0`).
* **The moves of a field datum** (Proposition 19.1): `T163.kfacts_swap`, `T163.kfacts_refl`
  (`x ↦ 1/x`, denominator `2m`), `T163.kfacts_t1` (`x ↦ 1/(1 − x)`, denominator `2α²m`) and
  `T163.kf_word` (`Thm163Move.lean`): the field `K` and all the hypotheses are kept.
* **The representatives** (Sections 16.1–16.5): first-order censuses on the charts of the four
  exact loci and of the zero centre (`Sec16L3`, `Sec16WL1`, `Sec16WL3`, `Sec16XL2`, `Sec16XL4`,
  `Sec16XZC`), with the truncated substitution chain of `Trunc16` (`T·W = 1` cancelled after each
  step); the half-shift representatives (`Sec16HS0`, `Sec16HS4`, `Sec16HS3`, and `Sec16HS3d` for
  the second order at `p₀′`); Lemma 16.2 and Section 16.5 at `p₀` (`Lem162`, `Sec165`). The card
  lemmas `Sec16.card_L1`, `card_L2`, `card_L3`, `card_L4`, `card_ZC`, `card_HS`, `card_HS3`,
  `card_p0` bound the places, with the finite checks of `Thm163Chk.lean`.
* **The exact loci:** on the exact parameter loci the point is `(2, −1)` or `(2, 2)` at the real
  embedding, so `K = ℚ` (`T163.ex_XY1`, `T163.ex_G`, `T163.ex_zero`, `T163.finrank_le_rat`).

Still to do: the P3 argument of Section 21 for the curve fibres of the canonical charts
(Lemma 11.2), and the entry. Built 1 December 2026 (`thm163b.log`, no `sorry`); audited
(`audit32.log`: 769 rows, `sorryAx` only in the frozen `degree_reduction`; `native_decide` steps
(`Lean.ofReduceBool`) in the censuses, the checks, the `T₁` transport and the theorems built on
them; Lemma 16.2, the truncation, the moves `S`, `J` and the exact loci use only the standard axioms).

**Row `U1.simple.int`, Section 14 (1–2 December 2026): proved for the 76 uncovered residues of
the simple-root stratum, up to the entry from the hypotheses of Theorem 2.2.** The setting is
(H1)–(H4) of Section 14.1 with the residue `(a₀, b₀, d₀)` one of the 76 residues of `Graph7` that
are not covered and lie in the simple-root stratum (`U1S.mats76`, `U1S.mat76_of`): `7`-integral
rational shifts `B, C`, the four global units, `D ≠ 0`, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = λ₅ = 0`.

* **`U1S.finrank_le_four_int76`** (`r` integral): every place has a unit determinant
  (Proposition 14.7: `Int14S.no_small_int'` with the census of the centres `mats76`). Of the
  `76 · 343` fibres, 368 are curve fibres of Theorem 16.3 (`Sec16.T163.thm163`); 32 carry five
  determinant-unit points (`U1S.five32`) and are excluded by the norms of `X` and `1 + X`
  (`U1S.five_card`, `U1S.five_norm`); every other fibre goes by a word of moves to a fibre of one
  of five representatives (`U1S.transOK_ok`, `Sec16.T163.kf_word`), where the census
  `DU14.fibOK` gives at most four points (`U1S.cen76_1` … `U1S.cen76_5`, `U1S.kf_census`).
* **`U1S.finrank_le_four_pole76`** (a scalar pole, Proposition 14.8): every embedding lies in the
  disc of a centre (`Pole14S.pole_place'`); the coverage census `U1S.mats76_cov` leaves one open
  centre at each configuration, rational and Eisenstein, so at most three embeddings
  (`Ctr14.tau_cases`).
* **`U1S.finrank_le_four_simple76`**: the row.

Python: `tools/u1s/ents76.py` (the centres of `mats76`), `tools/u1s/trans76.py` (the words of
moves and the transport check). Built 2 December 2026; audited (`audit33.log`).

**Row `U1.repeated.int`, Section 14 (2 December 2026): proved for the 22 uncovered residues of
the repeated-root stratum, up to the entry from the hypotheses of Theorem 2.2.** The setting is
that of `U1.simple.int`, with the residue one of the 22 residues of `Rep14.rep22`
(`Rep14.rep22_of`): 16 whose critical root has multiplicity two (local Nahm length four) and six
with multiplicity three (local length five).

* **The centre** (Propositions 14.11, 14.12): at a place with a small determinant,
  `Loc14.R_small`, `Loc14.q_small` and `Cap23.crit_gen` (over `κ₇`) put the point over the
  critical point `(critX, critY)` of `Cap23` (`Rep14.cen_res`), and there are at most `capZ`
  such places (`Rep14.cen_card`, by `Cap23.soft_cap`): four at the 16 residues, five at the six.
* **The determinant-unit places:** on the leaves of `Elim14.solve` or of their refinement by `Ψ₄`
  (`DU14.refine4`). The census `Rep14.repOK` at the representatives `(1, 3, 5)` and `(4, 6, 4)`
  (`Rep14.rep_ok1`, `Rep14.rep_ok2`; all 343 fibres of each) checks that every leaf is good, that
  at most one leaf is linear in `Y`, and the norm tests: the point of that leaf is rational
  (`Rep14.rat_point`, at most one place) or, at the three mixed fibres of `Mix14.mixEnts`, the
  quadratic point `xr ± xi θ` with `θ² = −340` (`Rep14.quad_point`, at most two places); with the
  norms `±1` of `X, 1 + X, Y, 1 + Y` there are at most four places (`Rep14.rep_count`), except four
  centre places with a place on the quadratic leaf.
* **Proposition 14.15** (`Mix14.mix_false`): that exception is impossible. The determinant-unit
  place forces the coordinates of `Ψ₂, Ψ₃, Ψ₄` at the census lift (in `ℤ[θ]` modulo `49`) to
  vanish at the second digits of `a, b, d, B, C` (`Mix14.du_sys`); the four centre places force
  the comparison `G₁J₄ − G₅J₀` to vanish modulo `49` (`Mix14.cen_cmp`); the tables `finalOK`
  (`Mix14.mix_final1` … `mix_final3`) show that no digit vector satisfies both.
* **Transport:** `Rep14.RFacts` is `T163.KFacts` with the four global units in place of the
  determinant units; the moves `Rep14.rfacts_swap`, `rfacts_refl`, `rfacts_t1` and `Rep14.rf_word`;
  the words `Rep14.words22` take every fibre of the 22 residues to a fibre of a representative
  (`Rep14.transOK22_ok`).
* **`Rep14.finrank_le_four_rep_int`** (`r` integral), **`Rep14.finrank_le_four_rep_pole`** (a
  scalar pole: `Ψ₁ = D³r` with `Ψ₁` integral gives a small determinant at every place, so at most
  `capZ ≤ 5` places, and five are excluded by the norms, `Rep14.poleOK22_ok`), and
  **`Rep14.finrank_le_four_repeated22`**: the row.

Python: `tools/u1r/rep22.py` (the residues and the centre checks), `tools/u1r/words22.py` (the
words), `tools/u1r/pole22.py` (`poleOK22`), `tools/u1r/chk4.py` (the verdict `leavesOK` on the
leaves `tools/u1r/leaves_rep.json`). Built 2 December 2026 (`mix14d.log`, `rep14a.log`,
`rep14d.log`, no `sorry`); audited (`audit33.log`).

**Rows `R3.int` and `R3.pole`, Sections 11.29–11.47 and 21 (2 December 2026): proved, up to
the entry from the hypotheses of Theorem 2.2.** The canonical matrix `(1, −h; −h, τ)` with
`h ≡ τ ≡ 1` at `7`, `h ≠ 1`, any rational shifts and scalar, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0`,
`D ≠ 0`, `[K : ℚ] ≤ 41`, a real embedding, the four letters local units at every embedding into
`ℚ̄₇` and `1/x`, `1/y` integral (only `X` and `y` are global units here). The paper treats these
rows by a separate analysis; here they are reduced to the zero-cubic chart of Section 24:

* the reflection `J` takes the datum to `(0, h; h, 1 − τ)`, with residue `A₀` and `a = 0`
  exactly, at the point `(1/x, 1/y)` of the same field (`Thm248.refl_point`,
  `Thm248.nahm_reflect`, `lam_reflect_one`, `lam_reflect_ne_one`);
* the proofs of Section 24 (shift poles) and of row `R1.int` (integral shifts) use the four
  global units only through the local units at every embedding and the integrality of `x`,
  except at the norm step of the boundary pairs (Section 24.19) and at the exact conic
  (Section 24.10). The local-unit copies are `LUBP.lean`, `LUEnt.lean`, `LUAsm.lean`: with
  `a = 0` the only boundary pair left is `((0 : 0 : 1), 0)`, where the support has degree at most
  two and the residues of the places are distinct roots of it (`BP.bp_countL`, `bp_field_count0`,
  `bp_closed_count0`: at most two embeddings, no norms); on the conic a rational point gives
  `[K : ℚ] = 1` (`Asm24.conic_closedL`); the rank-one flat directions need `α ≠ 0`, impossible
  for `a = 0` (`Asm24.pair_finrank0L`);
* **`Asm24.r3_finrank`**: `[K : ℚ] ≤ 4` for both rows (`zero_cubic_le0L`, `zero_cubic_pole0L`,
  `zero_cubic_int0L`).

Built 2 December 2026 (`r3b.log`: `LUBP` 422 s, `LUAsm` 171 s, `R3` 127 s; `LUEnt` in `r3a.log`;
no `sorry`); audited (`audit34.log`).

**Row `E1b.u.pole`, Sections 11.17–11.19 (2 December 2026): proved, up to the entry from the
hypotheses of Theorem 2.2.** The canonical matrix `(1, −h; −h, τ)` (`b = −h`, `d = τ`) with `h` a
seven-unit, `(h̄, τ̄) ≠ (1, 1)`, a rational shift pole, `λ₁ = r ∈ ℚ`, `λ₂ = … = λ₅ = 0`, `D ≠ 0`,
the four letters local units at every embedding into `ℚ̄₇` (Proposition 11.1) and only `X`, `y`
global units.

* **Proposition 11.4** (`CanU.ucountC`): at most one embedding with a unit determinant. Every
  residue is moved to a census that is already proved: 22 residues reach a regular residue by `J`
  or `T₁` (Lemma 22.3 at the moved datum, `CanU.ucount_J`, `CanU.ucount_T`); the other 19 lie in
  the set `M` of Section 23.7 (Lemma 23.8, `CanU.ucount_M`), whose exact families are excluded at
  the real point (`CanU.exact_noneC`); `CanU.route3` covers the 41 residues.
* **Simple residues** (39 of 41): a certificate `A q + B q′ = Fᴺ` over `𝔽₇` (`CanU.certs_ok`,
  `CanU.dq_unit`) makes `q′(h)` a unit where `q(h)` is small; no nonsoft place with `v(D) > 0`
  (`CanU.nonsoft_none`, with the interface `v(D) = k` by `CanU.iface_cubic_none`); the soft places
  lie in one residue disc (`Soft22.soft_core`, at most three), so at most `3 + 1` places
  (`CanU.core_le_fourC`, `CanU.simple_finrank`).
* **Repeated residues** `(1, 3, 5)`, `(1, 5, 6)` (Proposition 11.13): at most four places above the
  critical point (`Cap23.soft_cap`, `CanU.rep_chk`), at most two folds, at most one unit place; the
  norms `±1` of `X` and `y` put every place above the critical point (`CanU.core_le_fourR`,
  `CanU.repeated_finrank`).
* **`CanU.canon_pole_finrank`**: the row.

Python: `tools/canu/` (`simple.py`, `cert.py`, `words.py`, `cap.py`). Built 2 December 2026
(`canu1.log`, `canu2.log`, no `sorry`); audited (`audit34.log`).

**Row `E1b.u.int`, Section 11 (2–3 December 2026): proved, up to the entry from the hypotheses of
Theorem 2.2.** The canonical matrix with `h` a seven-unit, `(h̄, τ̄) ≠ (1, 1)`, integral rational
shifts `B, C`, any rational scalar `r`, `D ≠ 0`, the four letters local units and `X`, `y` global
units. The 41 residues split (`CanU.int3`):

* **22 residues** reach a regular residue by one move, `J` (18) or `T₁` (4), with `a = 0`, integral
  shifts and the same field (`CanU.finrank_J`, `CanU.finrank_T`); the regular-residue bound holds
  with local units (`Pole14.finrank_le_four_regL`, a copy of `Pole14.finrank_le_four_reg` with
  `hU` in place of the four global units; likewise `Int14.finrank_le_four_intL`,
  `Pole14.finrank_le_four_poleL`, `U1S.finrank_le_four_pole76L`).
* **17 uncovered simple residues** (`U1S.finrank_le_four_simple76C`): as in row `U1.simple.int`;
  with `a ≡ 1` the five-point fibres are the four fibres `(1, 6, d₀, 4, C₀; 1)`, `d₀ ∈ {4, 5}`,
  `C₀ ∈ {3, 4}` (`U1S.canon5`). There the leaves of `Elim14.solve` are a rational leaf and a
  quartic leaf, and **the six-fibre refinement of Section 11.4** excludes the quartic leaf
  (`Q4.quartic_place`): over the residue field `𝔽₇⁴ = 𝔽₄₉[θ]` the lift `(X′, Y′)` of the quartic
  point solves the Nahm equations modulo `49` (`Q4.q4_close`, by `Q4.close49`), and at every
  second-digit vector of `r, b, d, B, C` one coordinate of `Ψ₁ − rD³` or `Ψ₂` is a unit modulo
  `49` (`Q4.q4_ok1` … `Q4.q4_ok4`, `Q4.quartic_false`); so at most one place
  (`Q4.five_canon`).
* **The two repeated residues** `(1, 3, 5)`, `(1, 5, 6)`: the census of `Rep14` with the two norms
  of `X` and `y = Y/(1 + Y)` in place of four (`Rep2.rep2_ok1`, `Rep2.rep2_ok2`,
  `Rep2.rep_card2`); for a scalar pole every place is a centre place and the cap is four
  (`Rep2.rep_pole2`).
* **`CanU.canon_int_finrank`**: the row.

Built 2–3 December 2026 (`cani1.log` … `cani5.log`, no `sorry`); audited (`audit34.log`).

**Row `E1b.u.tpole`, Section 11.23 (2–3 December 2026): proved, up to the entry from the
hypotheses of Theorem 2.2.** The canonical matrix with `h` a seven-unit and a pole of `τ`, any
rational shifts and scalar, `D ≠ 0`, the four letters local units, a real embedding with
`0 < x < 1`, `y < 1`, and `h ≠ 1`.

* **The move `I`** (`CanT.nahm_I`): `A⁻¹ = (τ, h; h, 1)/(τ − h²)` is integral with residue
  `diag(1, 0)`; at `(1 − x, 1 − y)`, in the same field, the Nahm equations hold with the
  denominator `2D` (`D` a denominator of `A⁻¹`; the squares remove the signs at the real
  embedding, `CanT.zpow_inj_sq`); the coefficients transport by `InvI.lam_I`, `InvI.lam_I_one`,
  and `D(A⁻¹; X⁻¹, Y⁻¹) = D(A; X, Y)/((τ − h²)XY)` (`CanT.hessDet_I`) is a unit at every place
  (`D(A)` has the pole of `τ`, `CanT.hD_norm`).
* **Integral transformed shifts and scalar:** the census at `(1, 0, 0)` (Lemma 11.2(iii)). There
  `b ≡ 0` makes the coefficient equations divisible by powers of `D ≡ (1 + X)(0 + Y)`; at a
  determinant-unit place the factor is stripped first (`DUZ.stripD`, checked by `DUZ.stepOK`;
  `DUZ.ev2_stripD`), and the stripped census `CanT.matz100` gives at most four points at every
  fibre except the 15 curve fibres of Theorem 16.3 (`DUZ.kf_censusz`, `Sec16.T163.thm163`); no
  fibre is a five-point fibre (`CanT.no5`).
* **A transformed scalar pole:** `Ψ₁ = D³R` with `Ψ₁` integral contradicts `‖D‖ = 1`.
* **A transformed shift pole:** Lemma 23.8 at `(1, 0, 0) ∈ M` (`CanT.inM100`), with its global
  hypotheses at the real point (the dual-sum curve by `CanU.exact_noneC`).
* **`CanT.canon_tpole_finrank`**: the row.

Built 3 December 2026 (`cani3.log`, `cani4.log`, no `sorry`); audited (`audit34.log`).

**Row `E1b.n.int`, Theorem 11.3 (ii) and Lemma 12.4 (3 December 2026): proved, up to the entry
from the hypotheses of Theorem 2.2.** The canonical matrix `(1, −h; −h, τ)` with `v₇(h) > 0`
(`h = M/N`, `M = 7ˢM₀`), integral `τ = n/d` and integral shifts `B, C`, any rational scalar, `D ≠ 0`,
`λ₂ = … = λ₅ = 0`, the squared Nahm equations, and a real embedding (the data of
`HPos.finrank_le_two_of_ucap`).

* **No `T` place:** at a place with unit letters and `‖D‖ < 1`, `TPlace.tplace_at` gives
  `1 < ‖B‖`.
* **A `U` place** (unit letters and determinant) excludes every nonunit place
  (`NUInt.no_nonunit_of_unit_place_int`), so every place is `U`; then `Ψ₁ = D³r` is integral
  (`Int14.int_vals`) and so is `r`. The facts of Theorem 16.3 hold at the residues
  `(1, 0, τ̄, B̄, C̄, r̄)` with the Nahm exponents `m = 2Nd`, `α = 2Nd`, `β = −2Md`, `δ = 2nN`.
  The stripped census (`DUZ`) at `(1, 0, d)` (`NInt.matn_all`, all seven `d`) bounds every fibre
  by four except the curve fibres (Theorem 16.3) and **two cubic fibres** `(1, 0, 3; 1, 3; 6)`,
  `(1, 0, 5; 1, 1; 6)`, whose single leaf is `(X² − X + 1, G)` with `G` cubic in `Y`
  (`NInt.cubA`, `NInt.cubB`).
* **Lemma 12.4** (`Mod9.mod9_obstruction`, the linear algebra `Lag3.lag3`): for `w` in the
  relation lattice `S = V ∩ ℤ⁴` the monomial `U(w)` satisfies `U(w)^m = 1`, hence `U(w) = ±1` in
  the real field; at a place with residue field `𝔽₃₄₃` the characters `ℓ³⁸` of the letters are
  cube roots of unity `ζ^{uᵢ}`, so `u` annihilates `S` modulo three (`Mod9.perp_place`). `S` is
  saturated of rank two (`Lag3.basis_mod3`, `Lag3.sv_li`, via `Submodule.basisOfPid`), its
  reduction is Lagrangian, and two annihilating rows have `ω = 0` (`Lag3.lag3`). At `X = 3` and
  `X = 5` the rows (from `Y³⁸`, `(1 + Y)³⁸` modulo the cubic, `NInt.certOK38`) have `ω = 2`, so
  all places lie over one value of `X` and there are at most three (`NInt.cub_card`,
  `NInt.cub_census`).
* **Otherwise** every place is nonunit and there are at most two
  (`Units7.nonunit_embeddings_le_two'`).
* **`NInt.n_int_finrank`**: the row.

Python cross-checks (the census mirror; not yet packaged in `tools/`): every fibre at the seven
`(1, 0, d)` passes except the curve fibres and the two cubic fibres; the cubic leaf, the characters
and the rows as above. Built 3 December 2026 (`nint1.log`, `nint2.log`, no `sorry`); audited (`audit34.log`).

**Row `E1a.T`, Section 7 (3 December 2026): proved.** `QuintT.famT_finrank_le_four`: the matrix
`(1, −h; −h, 1)` with `0 < h < 1`, rational shifts `B, C`, `λ₁ = r` rational and
`λ₂ = λ₃ = λ₄ = 0` give `[K : ℚ] ≤ 4`. Instead of the paper's digit refinement we use the quintic
`F_T` of Section 7.1: if `[K : ℚ] = 5` then the minimal polynomial `μ ∈ ℤ[X]` of the algebraic
integer `X` is `F_T/c₅` (`QuintT.quint_setup`), and `μ = H + ψ W` with `H = (1 + X + h)²(1 + X − h)³`
and `W` free of `r` (`QuintTDefs`).

* **Matrix pole** (`7 ∣ den h`, `QuintT.caseII`): two identities between the coefficients of `F_T`
  in `Y = 1 + X` (`idI`, `idII`) and a comparison of `7`-adic norms.
* **Integral chart** (`QuintT.caseZero`): outside the eleven classes this is
  `FamilyT.famT_int_depth0`; on them `W̄ = 0` is impossible (`case0_wnz`) and `μ̄ = H̄ + ψ̄ W̄` is
  incompatible with `Q̄₂, Q̄₃, Q̄₄` (`case0_table`).
* **Shift pole** (`QuintT.caseI`): with the least scale `B̂ = 7ᵏB`, `Ĉ = 7ᵏC`, `ψ` is integral and
  `μ̄ = H̄ + ψ̄ W̄₀` is incompatible with the top forms of `Q₂, Q₃, Q₄` in `B, C` (`top_dvd`), or has
  a triple root, which `Xᵏ(X + 1)ᴹ − 1` does not have modulo seven (`no_triple`).

The tables (`QuintTTab.lean`) are `native_decide` checks; the Python cross-checks (table mirrors and
the identities `idI`, `idII`) are not yet packaged in `tools/`. Built 3 December 2026 (`qt3.log`,
no `sorry`).

**Row `E1a.H`, Section 7 (3 December 2026): proved.** `FamilyH.famH_finrank_le_four`: the matrix
`(1, −1; −1, τ)` with `τ > 1`, rational shifts `B, C`, `λ₁ = r` rational and `λ₂ = λ₃ = 0` give
`[K : ℚ] ≤ 4`. With `X = y` and `τ − 1 = m/n`, `X` is an algebraic integer with
`(1 − X)ⁿ = Xᵐ(1 + X)ⁿ` (`FamilyHRel`), `F_H(X) = 0` (degree six, Section 7.1) and
`Q₂(X) = Q₃(X) = 0` (`FamilyHQ`, `FamilyHRoot`: the identities
`(1 − X)^{3j} Ψⱼ = facⱼ Qⱼ + ((1 − X)Y − X) Wⱼ` are checked by the verified calculator). If
`[K : ℚ] ≥ 5`:

* **Pole of `τ`** (`FamilyHPole.famH_tpole`): the key identity `11 = λ Π(λ, s₁/u, s₂/u, d₂₁/u)`
  for the coefficients of `F_H` and `7`-adic norms.
* **Integral chart** (`FamilyHAsm.HDat.intChart`): `μ̄` divides a member of the pencil spanned by
  the reductions of `24 l² F_H` and `D_N³`, and `Q̄₂`; checked gcd certificates give degree at most
  four in all classes (`FamilyHTab.int_tab`).
* **Shift pole, Case I** (`FamilyHAsm.HDat.caseI`): the pencil at `l = 0` and the top forms of
  `Q₂, Q₃` in `B, C` give degree at most four, or a cube factor (impossible: `μ̄` is cube-free since
  `D̄_N` is separable), except on two orbit classes where `μ̄ = φ̄ψ̄²` (`FamilyHTab.caseI_tab`).
* **The orbit classes** (`FamilyHOrb.orbFalse`, the analogue of Proposition 6.1): at the base points
  `(τ₀, B/C) = (−2, 1)` and `(4, −1/2)`, a root `z ∈ ℂ₇` of `μ` above a root of `φ̄` satisfies
  `‖φ(z)‖ ≤ ‖τ − τ₀‖/7` (Newton's step and the Nahm relation through `A = z³(z ∓ 1)/(1 ± z)`,
  `z¹⁶ ≡ 1`); the first-order expansion of `(πŵ)^{j+1} Qⱼ` at the base point
  (`FamilyHOrbTab.orb_check`) and the residue equations (`lin_check`, only the trivial solution
  over `𝔽₇`) then force all first-order coordinates to vanish, a contradiction.

The tables (`FamilyHTab.lean`, `FamilyHOrbTab.lean`) are `native_decide` checks; the Python
cross-checks (table mirrors, the orbit decompositions and the identities `X¹⁶ − 1 = φ q₁₆ + 7(±141X + 87)`)
are not yet packaged in `tools/`. Built 3 December 2026 (`fh1.log` … `fh3.log`, no `sorry`).

**Reciprocity, `v₇(h) < 0` with a shift pole (19 November 2026):** `NahmDR/RowNeg.lean` proves
`finrank_le_two_neg_pole` (row `E1b.neg->n.pole`): for the matrix `(1, −h; −h, τ)` with
`v₇(h) < 0`, if the transformed `τ* = 1 + (1 − τ)/h²` is `7`-integral and a transformed shift has
a pole at 7, then `λ₁ ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0` give `[K : ℚ] ≤ 2`. The canonical reciprocity
(`h* = 1/h`, `X* = −y`, `Y* = −x`, and the shifts `B*, C*`) is checked directly on the universal
`Ψ₁, …, Ψ₄` by one compiled run (`RecipData.lean`), without the single moves:
`Ψⱼ* = ((1 − x)(1 − y)/h²)^{3j} Ψⱼ` for `j = 2, 3, 4`, so `λⱼ = 0` gives `λⱼ* = 0`, and
`λ₁* = κ − λ₁` with an explicit rational `κ` (`Recip.lean`). The row then applies
`UProd.finrank_le_two_pole_all` to the transformed datum. When `7ᵗ` divides the denominator of
`τ`, the second transformed Nahm equation needs a `7ᵗ`-th root, so the theorem assumes that `K`
has no `7`-torsion (`z⁷ = 1 ⟹ z = 1`; in Theorem 2.2 the field `K` is real). Like the theorem
below it is stated for prepared data; the wrapper from the hypotheses of Theorem 2.2 is still
to do. Audit (19 Nov 2026, `audit7.log`): no `sorryAx`; `finrank_le_two_neg_pole`, `Recip.Psi_recip`,
`Recip.lam_recip` and `Recip.lam_recip_one` use the standard axioms plus `Lean.ofReduceBool` and
`Lean.trustCompiler` (the `native_decide` checks), and `Recip.hessDet_recip`, `Recip.eval_cancel3`,
`RowNeg.star_E2`, `RowNeg.adjoin_star` use the standard axioms alone.

**Shift pole, `v₇(h) > 0` (19 November 2026):** `NahmDR/UProd.lean` proves
`finrank_le_two_pole_all`: for the matrix `(1, −h; −h, τ)` with `v₇(h) > 0`, `7`-integral `τ` and a
shift pole at 7, the hypotheses `λ₁ ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0` give `[K : ℚ] ≤ 2`, for every residue
class of `(τ, C/B, r/B²)`. The two curve classes are done on charts of a universal calculator
(`UnivDefs.lean`: `Ψ₁, …, Ψ₄` as polynomials in formal variables): the flat class `(0, 1, 0)` in
`UFlat.lean` and the product class `(1, −1, 4)` in `UProd.lean`, which reduces to the same linear
system at `X' = 1/X`. Lemma `canx:up:lem:extra` is proved for both curves (`FlatExtra.lean`,
`ProdExtra.lean`). The theorem is stated for the prepared data (integers `M, N, n, d` and the
squared Nahm equations); the wrapper from the hypotheses of Theorem 2.2 (row `E1b.n.pole`) is
still to do. Audit (19 Nov 2026, `audit6.log`): no `sorryAx`; `finrank_le_two_pole_all` and the
chart theorems use the standard axioms plus `Lean.ofReduceBool` and `Lean.trustCompiler` (the
`native_decide` checks), and `Univ.eval_PsiU`, `FlatExtra.flat_extra`, `ProdExtra.prod_extra`,
`UProd.eval_cancelXW` use the standard axioms alone.

**Family T, integral chart at depth zero (17 November 2026):** `NahmDR/FamilyTInt.lean` proves
`famT_int_depth0`: for `0 < h < 1` and `7`-integral `h, B, C` whose residue class mod 7 is not one of
eleven exceptional classes, `λ₂ = λ₃ = λ₄ = 0` gives `[K : ℚ] ≤ 4`. The count of Section 7.2 is done
without places or completions: `X` is an algebraic integer (`X^{N−M}(1 + X)^M = 1`), the reduction
of its minimal polynomial modulo 7 divides the reductions of `Q₂, Q₃, Q₄` (`Residue7.lean`) and is
coprime to `X` and `X + 1`, and a checked gcd certificate bounds its degree for each of the 332
classes (`FPoly.lean`). `Ψ₂ = (1 + X + h)²X(1 + X)Q₂`, and likewise for `Ψ₃, Ψ₄`, is checked by
running the verified calculator (`FamilyTQ.lean`, about 19 minutes). The checks use `native_decide`;
the audit (17 Nov 2026) shows exactly the standard axioms plus `Lean.ofReduceBool` and
`Lean.trustCompiler` for them, and the standard axioms alone for `Residue7` and `FPoly`.
The other charts of row E1a.T (the eleven classes, the shift and matrix poles) were completed on
3 December 2026 by a different route; see the row `E1a.T` section above.

**Families T and H, first step (17 November 2026):** `NahmDR/FamilyOne.lean` proves the bounds
`[K : ℚ] ≤ 5` (family T) and `[K : ℚ] ≤ 6` (family H) of Section 7.1 from `λ₁ ∈ ℚ` alone. The `Ψ₁`
identities are computed by the verified calculator and checked by Lean's kernel (`decide +kernel`),
so these results use only the standard axioms. Both bounds are lowered to four in the rows `E1a.T`
and `E1a.H` above (3 December 2026).

**Calculator (17 November 2026):** `NahmDR/Calc.lean` computes `Ψⱼ` as an explicit polynomial
(exact rational arithmetic, `NahmDR/QPoly.lean`), and `NahmDR/CalcCorrect.lean` proves
`PsiL_correct`: its output evaluates to the frozen `Psi` at every point of every field of
characteristic zero. Identities found by the calculator can then be checked by the kernel, or, for
large ones, by compiled evaluation (`native_decide`, which adds the axiom `Lean.ofReduceBool`; the
audit shows which results use it).

**Transport (16 November 2026):** the coefficient identities of Proposition 19.1 are proved for
every order under `S` and `J`, where the paper checks `j ≤ 5` by expansion. `I = J ∘ T₂ ∘ T₁` on the
data, so `T₁` is the one move left; it is a genuine duality, proved here for `j ≤ 5` by an exact
check on the universal `Ψⱼ` (29 November 2026, see above).

**Builds cleanly (15 November 2026, before the proof):** `lake build` completes with 7356 jobs
against the pinned Mathlib, with one expected warning (`sorry` in `degree_reduction`, since proved). `lake build NahmDR.Audit`
prints the axioms each result uses.

| File | Content | Status |
|---|---|---|
| `NahmDR/Coefficients.lean` | `λⱼ` and `Ψⱼ` exactly as in Section 3 (`Pn`, `U`, Wick expectation, `exp`, `log`) | **frozen** 15 Nov 2026, compiles |
| `NahmDR/StatementDefs.lean` | `jointField` and `lamAt`, moved without change from the frozen `Statement.lean` | **frozen** 15 Nov 2026 (moved 4 Dec 2026), built |
| `NahmDR/StatementProp.lean` | **the statement to read**: Theorem 2.2 as the proposition `DegreeReductionStatement`; imports no file of the proof | **built** 4 Dec 2026 |
| `NahmDR/Statement.lean` | Theorem 2.2 as `degree_reduction`, the frozen statement (text unchanged); imports the proof, and its proof is `degree_reduction_proved` | statement **frozen** 15 Nov 2026; proof added 4 Dec 2026 with the author's approval (`docs/freeze_review.md`, addendum B), built |
| `NahmDR/StatementCheck.lean` | `degree_reduction_holds : DegreeReductionStatement`, from `degree_reduction`; `#print axioms` | **built** 4 Dec 2026 |
| `NahmDR/FreezeCheck.lean` | `@degree_reduction = @degree_reduction_proved` by `rfl`; first built against the frozen file (`final2.log`), kept as a record | **built** 4 Dec 2026 |
| `NahmDR/DegreeReduction.lean` | the proof of Theorem 2.2: `degree_reduction_proved`, with the frozen statement word for word; `Entry.realRows_joint` | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/EntryVal.lean`, `NahmDR/EntryData.lean`, `NahmDR/EntryBase.lean` | the entry argument (Section 19): the valuation table and the global units (`four_units`, `canon_units`); the datum `Entry.EData` and its transport under `S`, `J`, `T₁`, `I`; the bridge from the real statement (`base_data`) | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/EntryCanA.lean`, `NahmDR/EntryCanB.lean`, `NahmDR/EntryCanU.lean`, `NahmDR/EntryCanN.lean`, `NahmDR/EntryCanNeg.lean`, `NahmDR/EntryCan.lean`, `NahmDR/EntryExc.lean` | the five loci and the canonical route (Sections 19.2, 19.4): `exc_route`, `can_route` | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/Graph7b.lean`, `NahmDR/EntryGen.lean`, `NahmDR/EntryNorm.lean`, `NahmDR/EntryMain.lean` | the residue graph with the moves `S`, `J`, `T₁` (Section 19.3), the normalization at `7`, and `Entry.main_abs` | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/R2b.lean`, `NahmDR/RowNegT2.lean` | rows `R2` and `E1b.neg->n.tpole` restated for the entry argument (`r2_finrank`, `finrank_le_four_neg_tpole'`) | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/TPole*.lean`, `NahmDR/NewtonC.lean` | rows `E1b.n.tpole.*`: `TPoleRow.tpole_finrank` | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/Recip5.lean`, `NahmDR/RowNegI.lean`, `NahmDR/RowNegT.lean` | rows `E1b.neg->n.int` and `E1b.neg->n.tpole.*` after the reciprocity | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/BZDefs.lean`, `NahmDR/BZHalf.lean`, `NahmDR/BZSem.lean`, `NahmDR/BZC1.lean` … `NahmDR/BZC4.lean`, `NahmDR/BZChk.lean`, `NahmDR/BZRow.lean` | row `U1.bzero.int`: `BZ.finrank_le_four_bzero` | **built** 4 Dec 2026 (no `sorry`) |
| `NahmDR/AuditFinal.lean` | `#print axioms` for `degree_reduction`, `degree_reduction_proved` and the three routes of the entry argument | **built** 4 Dec 2026 |
| `docs/proof_map.md` | where each step of the proof is: the datum and the moves, the entry argument, the theorem of each of the 29 rows, the uses of `native_decide`, the files outside the proof | — |
| `docs/native_decide.md` | every statement proved by `native_decide`, with file, line and statement | — |
| `docs/paper_vs_lean.md` | where the Lean proof of Theorem 2.2 differs from the paper's: section by section and row by row, the hypotheses each row uses, the methods, and the parts of the paper that Lean does not use | first version, 4 Dec 2026 |
| `docs/scan_constructs.md` | text scan of all Lean files for constructs that could change a statement or the trust base (`sorry`, axioms, `implemented_by`, notation, macros, instances, `#eval`, file access, …) | — |
| `tools/audit/` | the scripts that produce the two files above (text scans, no Lean code run) | — |
| `tools/entry/` | the generators of `Graph7b.lean`, `R2b.lean`, `RowNegT2.lean` and the checks of the identities of the entry files | — |
| `NahmDR/Rows.lean` | Table 6: the 29 rows with caps, coefficient orders and D24 flags; the paper's counts by `decide` | complete, checked by `decide` |
| `NahmDR/Assembly.lean` | the Section 25 step "every row has cap ≤ 4, so the degree is ≤ 4", for any entry map | proved |
| `NahmDR/LamOne.lean` | first check of the definitions: `λ₁` in closed form, `T₀ = 1`, two rational points against the mirror; linearity of `wick` | **built and checked** 15 Nov 2026 (no `sorry`) |
| `NahmDR/Graph7.lean` | the residue graph at 7 (Section 19.3, Appendix B.2): all counts of the B.2 table, certificate of the 194 covered residues, reversibility of the moves | **built and checked** 15 Nov 2026 (no `sorry`) |
| `NahmDR/RowE0.lean` | row E0 of Table 6 (Proposition 8.1): `a = 1`, `b = 0` and `λ₁ ∈ ℚ` give `[K : ℚ] ≤ 3` | **built and checked** 15 Nov 2026 (no `sorry`) |
| `NahmDR/NahmPoint.lean` | uniqueness of the Nahm point in `(0, 1)²` for positive-definite `A` (the "distinguished" point of the statement); `a = d` gives `x = y` | **built and checked** 16 Nov 2026 (no `sorry`) |
| `NahmDR/RowE1.lean` | row E1a.E1 of Table 6: row sums one give the point `(1/2, 1/2)` and `[K : ℚ] ≤ 1` | **built and checked** 16 Nov 2026 (no `sorry`) |
| `NahmDR/Transport.lean` | transport of `λⱼ` under `S` (exchange of coordinates), all `j` | **built and checked** 16 Nov 2026 (no `sorry`) |
| `NahmDR/Naturality.lean` | `λⱼ` commutes with field maps (`map_lam`); the substitution `z ↦ κz` scales the Gaussian covariance by `κ²` | **built and checked** 16 Nov 2026 (no `sorry`) |
| `NahmDR/Series.lean` | `cpow`, `expSeq`, `logSeq` as Mathlib power series: `exp(f+g) = exp f · exp g`, `log` of a product, rescaling, `log(exp(ct)) = ct`, `exp(cs²)` | **built and checked** 16 Nov 2026 (no `sorry`) |
| `NahmDR/ReflectJ.lean` | transport under `J` (Prop. 19.1), all `j`: `λⱼ(JD) = (−1)ʲλⱼ(D) + [j = 1]/6`, and `Ψⱼ(JD) = (−1)ʲΨⱼ(D)` for `j ≠ 1` | **built and checked** 16 Nov 2026 (no `sorry`) |
| `NahmDR/T1Defs.lean` | the `T₁` checks on the universal `Ψⱼ`: chart, substitution lists in order (`seqOK`), reversal `revT`, `t1Chk`, `t1Chk1` | **built** 29 Nov 2026 |
| `NahmDR/T1Lit5.lean`, `NahmDR/T1Lit5Data.lean` | the universal `Ψ₅` as five string literals (unions of classes of equal `Y`-exponents); `psi5Parts_ok`: they add up to `Univ5.Psi5s` (`native_decide`) | **built** 29 Nov 2026 |
| `NahmDR/T1Data4.lean`, `NahmDR/T1Data5a.lean` … `NahmDR/T1Data5e.lean` | `t1Chk_le4` (`Ψ₁, …, Ψ₄`), `t1Chk5_1` … `t1Chk5_5` (the parts of `Ψ₅`), `native_decide` | **built** 29 Nov 2026 |
| `NahmDR/T1.lean` | Proposition 19.1 for `T₁`, `j ≤ 5`: `hessDet_T1`, `Psi_T1`, `Psi_T1_one`, `lam_T1`, `lam_T1_one` | **built** 29 Nov 2026 (no `sorry`) |
| `NahmDR/InvI.lean` | Proposition 19.1 for `I = J ∘ T₂ ∘ T₁`, `j ≤ 5`: `lam_I`, `lam_I_one` (`a ≠ 0`), `lam_I_swap`, `lam_I_one_swap` (`d ≠ 0`) | **built** 29 Nov 2026 (no `sorry`) |
| `NahmDR/T1Probe.lean` | timing probe for the `T₁` checks (not part of the proof) | built 29 Nov 2026 |
| `tools/t1/` | Python mirror of the `QPoly` algorithms and of the `T₁` checks, the partition of `Ψ₅`, the generator and checker of `T1Lit5.lean` | — |
| `NahmDR/Cen23Defs.lean`, `NahmDR/Cen23Data.lean`, `NahmDR/Cen23.lean` | the leading census of Lemma 23.8 (8232 fibres, 81 curve fibres): `census23All_ok` (`native_decide`), `leading_point23` | **built** 30 Nov 2026 |
| `NahmDR/Norm23*.lean`, `NahmDR/Trunc23*.lean`, `NahmDR/Mix23*.lean`, `NahmDR/Pair23.lean` | the normal censuses of the curve fibres of Section 23 (sum, product and dual families; the 38 flat fibres in a mixed chart with `Ψ₅`), and the exchange `S` | **built** 30 Nov 2026 |
| `NahmDR/Lemma238.lean` | **Lemma 23.8** (`det_unit_embeddings_le_one23`): at most one determinant-unit place; `exact_pair` (the exact families at the real point) | **built** 30 Nov 2026 (no `sorry`) |
| `NahmDR/Con23Defs.lean`, `NahmDR/Con23Data.lean`, `NahmDR/Con23.lean`, `NahmDR/FoldX23*.lean` | Lemmas 23.5 and 23.6 (`fold_point`, `barrier_point`); a fold excludes a determinant-unit place (`fold_excl23`) | **built** 30 Nov 2026 |
| `NahmDR/Cap23Defs.lean`, `NahmDR/Cap23Data.lean`, `NahmDR/Cap23.lean`, `NahmDR/Wst2.lean`, `NahmDR/B0Loc.lean` | the local lengths: `soft_cap`, `crit_res`, `capAll_ok`, `sixChk_ok`; for `b ≡ 0`, `fold_count` and `rank_zero_count` (the Weierstrass counts `count_one`, `count_two`) | **built** 30 Nov 2026 |
| `NahmDR/R2Ser.lean`, `NahmDR/R2Int.lean`, `NahmDR/R2Jet.lean`, `NahmDR/R2Tay.lean`, `NahmDR/R2Ndc.lean`, `NahmDR/Ndc23.lean` | **Theorem 23.4** (`norm_depth`, `depth_compare`): the norm–depth comparison in the coordinate `u = x/ξ − 1` | **built** 30 Nov 2026 |
| `NahmDR/Cyc23.lean`, `NahmDR/Asm23a.lean`, `NahmDR/Asm23b.lean`, `NahmDR/Asm23c.lean` | **Lemma 23.9**: cyclotomic removal, norm table, `config_le_four`, `assemble`, `core_bunit` (`b ≢ 0`), `core_bzero` (`b ≡ 0`) | **built** 1 Dec 2026 (no `sorry`) |
| `NahmDR/Thm231.lean` | **Theorem 23.1** (`finrank_le_four23`, row `R2`), `embeddings_core23`, `core23` | **built and audited** 1 Dec 2026 (`audit31`) |
| `NahmDR/LUBP.lean`, `NahmDR/LUEnt.lean`, `NahmDR/LUAsm.lean`, `NahmDR/R3.lean` | rows `R3.int`, `R3.pole`: the Section 24 / `R1.int` bounds with local units at the zero-cubic chart (`Asm24.r3_finrank`) | **built** 2 Dec 2026 (no `sorry`) |
| `NahmDR/CanU1.lean` … `NahmDR/CanU5.lean` | row `E1b.u.pole`: no nonsoft place (`nonsoft_none`), certificates (`certs_ok`, `dq_unit`), Proposition 11.4 (`ucountC`), the repeated residues (`repeated_finrank`), `canon_pole_finrank` | **built** 2 Dec 2026 (no `sorry`) |
| `NahmDR/CanI1.lean` … `NahmDR/CanI4.lean`, `NahmDR/Rep2*.lean`, `NahmDR/Q4*.lean` | row `E1b.u.int`: local-unit copies, the moves `J`/`T₁`, the 17 simple residues (`finrank_le_four_simple76C`), the six-fibre refinement (`Q4.five_canon`), the repeated residues with two norms (`Rep2`), `canon_int_finrank` | **built** 3 Dec 2026 (no `sorry`) |
| `NahmDR/CanT1.lean`, `NahmDR/CanT2.lean`, `NahmDR/CanTC.lean`, `NahmDR/DUZDefs.lean`, `NahmDR/DUZ.lean` | row `E1b.u.tpole`: the move `I` (`nahm_I`, `hessDet_I`), the stripped census at `(1, 0, 0)` (`matz100`, `kf_censusz`), `canon_tpole_finrank` | **built** 3 Dec 2026 (no `sorry`) |
| `NahmDR/Lag3.lean`, `NahmDR/Mod9.lean`, `NahmDR/NDefs.lean`, `NahmDR/NC.lean`, `NahmDR/NCen.lean`, `NahmDR/NCub.lean`, `NahmDR/NInt.lean` | row `E1b.n.int`: Lemma 12.4 (`lag3`, `mod9_obstruction`), the stripped census at `(1, 0, d)` with the cubic fibres excluded (`matn_all`, `kf_censusN`), the two cubic fibres (`cub_card`), `n_int_finrank` | **built** 3 Dec 2026 (no `sorry`) |
| `NahmDR/QuintTTab.lean`, `NahmDR/QuintTDefs.lean`, `NahmDR/QuintT.lean` | row `E1a.T`: the quintic `F_T` as minimal polynomial (`quint_setup`), the three charts (`caseII`, `caseZero`, `caseI`), `famT_finrank_le_four` | **built** 3 Dec 2026 (no `sorry`) |
| `NahmDR/FamilyHQ.lean`, `NahmDR/FamilyHRoot.lean`, `NahmDR/FamilyHRel.lean`, `NahmDR/FamilyHPole.lean`, `NahmDR/FamilyHTab.lean`, `NahmDR/FamilyHCert.lean`, `NahmDR/FamilyHAsm.lean`, `NahmDR/FamilyHOrbTab.lean`, `NahmDR/FamilyHOrb.lean`, `NahmDR/FamilyH.lean` | row `E1a.H`: `Q₂, Q₃` at the Nahm point, the pole of `τ`, the integral chart and Case I (tables), the two orbit classes (`orbFalse`), `famH_finrank_le_four` | **built** 3 Dec 2026 (no `sorry`) |
| `NahmDR/QPoly.lean`, `NahmDR/QPolyEval.lean` | exact sparse polynomials over `ℚ` (sorted term lists) and their evaluation in any `ℚ`-algebra; `eval` is additive and multiplicative | **built and checked** 16 Nov 2026 (no `sorry`) |
| `NahmDR/Calc.lean` | the calculator for `Ψⱼ`: `U_n`, `exp`, the Wick step, `log`, all on `QPoly`; Bernoulli numbers from a table | **built** 16 Nov 2026 |
| `NahmDR/CalcCorrect.lean` | `PsiL_correct`: the calculator computes `Psi` (frozen definition) at every point; `bernTab_eq` | **built and checked** 17 Nov 2026 (no `sorry`) |
| `NahmDR/FamilyOne.lean` | Section 7.1: `P₁ − rD³ = (1 + X + h) F_T` and `(1 − X)³Ψ₁ − r D_N³ = F_H` (kernel-checked via the calculator), `F_T ≠ 0` (no rational `B² + C² = 1/6`), `F_H ≠ 0` (certificate for `τ − 1`); hence `[K : ℚ] ≤ 5` for family T and `≤ 6` for family H | **built and checked** 17 Nov 2026 (no `sorry`) |
| `NahmDR/FPoly.lean` | polynomials over `𝔽₇` as coefficient lists; gcd certificates (`certOK`) and the degree bound they give (`natDegree_le_of_certOK`); the Euclidean algorithm that produces them is untrusted | **built** 17 Nov 2026 (no `sorry`) |
| `NahmDR/Residue7.lean` | reduction modulo 7: `ℚ ∩ ℤ₇` and its residue map, `μ̄ ∣ Q̄` for the minimal polynomial `μ` of an algebraic integer (`minpoly_map_dvd`), and `[ℚ(X) : ℚ] ≤ n` from a certificate (`finrank_le_of_checkPs`) | **built** 17 Nov 2026 (no `sorry`) |
| `NahmDR/FamilyTQ.lean` | `Q₂, Q₃, Q₄` of family T (313, 1328, 3618 terms); `Ψⱼ = (1 + X + h)ʲX(1 + X)Qⱼ`, the degree condition, `7`-integrality (`native_decide`) | **built** 17 Nov 2026 (19 min) |
| `NahmDR/FamilyTInt.lean` | family T, integral chart, depth 0: the Nahm relation, the table of 343 classes (332 with bound 4), `famT_int_depth0` | **built** 17 Nov 2026 (no `sorry`) |
| `NahmDR/Strassmann.lean` | Strassmann's bound from Mathlib's Weierstrass preparation: a power series over `ℤ₇` whose reduction has order `w` has at most `w` zeros on the open unit disc of `ℤ₇` and of `ℂ₇` (`card_roots_O7_le`); `C7` is `ℂ₇` with only its normed-field structure (the full Mathlib import gives `ℂ₇` a second, completion norm) | **built** 17 Nov 2026 (no `sorry`); first layer of the 7-adic analysis |
| `NahmDR/StrassmannC.lean` | Strassmann's theorem over any complete ultrametric field, by the classical division argument: if `‖aₙ‖ → 0` and `N` is the last index of largest `‖aₙ‖`, then `∑ aₙxⁿ` has at most `N` zeros with `‖x‖ ≤ 1` (`card_zeros_le`); any closed disc `‖x‖ ≤ ‖c‖` (`card_zeros_le_of_radius`); coefficients in `ℂ₇` (`card_zeros_C7_le`). This is the form used in Sections 10.1, 11.15 and 24.12 | **built** 17 Nov 2026 (no `sorry`) |
| `NahmDR/Branch7.lean` | principal units of `ℂ₇` have unique `N`-th roots for `7 ∤ N` (`eq_of_pow_eq_pow`); the principal branch `(1 + ξ)ʰ`, `h ∈ ℤ₇`, from Mathlib's binomial series, with `((1 + ξ)ʰ)ᴺ = (1 + ξ)ᴹ` when `Nh = M` and uniqueness (`br_pow`, `eq_br`); value = sum of the series (`coe_eval₂Hom_eq_ev`); `[K : ℚ]` embeddings into `ℚ̄₇`, determined by `x, y` when `K = ℚ(x, y)` (`card_embeddings`, `embedding_ext`, `finrank_le_card`) | **built** 17 Nov 2026 (no `sorry`) |
| `NahmDR/Gauss7.lean` | the coefficients `uₙ = (−1)ⁿC(h−1, n)/(n+1)` of `U`: `‖uₙ‖ ≤ 7^{v₇(n+1)}`, `6 v₇(n+1) ≤ n`, so `‖uₙcⁿ‖ < 1` for `n ≥ 1` when `7‖c‖⁶ < 1` (`norm_uCoeff_mul_lt`); `1 − (1 − v)ʰ = h v U(v)` on the principal branch (`one_sub_br`) | **built** 17 Nov 2026 (no `sorry`) |
| `NahmDR/Disc7.lean` | series over `O₇` with small coefficients after the constant term, an ideal (`smallIdeal`); evaluation as a ring map on the open disc (`evO`, `coe_evO_eq_ev`); `U(c t)` with `U − 1` small (`Useries_sub_one_mem`); Strassmann with principal terms (`card_zeros_le_of_principal`) | **built** 17 Nov 2026 (no `sorry`) |
| `NahmDR/Shift11.lean` | (11.6) on the nonunit chart: `v h D₀³ λ₁ = P` with `[B²]P = ½LD₀²`, `[BC]P = hvD₀²`, `[C²]P = ½hv²UD₀²`, `[C]P = hv·q_C/2`, and the rest given by integer polynomials vanishing at `(v, U, h, L, D₀) = (0, 1, 0, 1, 1)` up to `−1/24` (`lamOne_free`); `λ₁ = r ⇒ P − rhvD₀³ = 0` (`first_eq`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Geom7.lean` | series with `‖aₙ‖ ≤ θⁿ` form a subring (`geomRing`), and `U(c t)` lies in it; the norms of `ℂ₇` are dense (`exists_norm_btwn`); `‖F_B‖ ≥ max(1, ‖B‖²)` since `3` is not a square mod `7` (`norm_FB_ge`); `‖C‖ > 1 ⇒ ‖C‖ ≥ 7`; the AM-GM step | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Lemma11.lean` | Lemma 11.11, analytic core (`nonunit_card_le_two`): at most two points `v` with `v₇(v) > 1/6` carry a solution of `λ₁ = r` on the principal branch; the domination estimates (`eSeq_lt`) and the value at a point (`ev_aSeq`). The entry `v₇(v) > 1/6` is Theorem 11.14 (`Thm1114.lean`); the count over embeddings is `Ncap.lean` | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Depth11.lean` | Theorem 11.14, reduction to two coordinate ranges (Section 11.20): `v(a⁷ − 1) = 7t` for `t < 1/6` and `1 + t` for `t > 1/6` (`pow7_val_lt`, `pow7_val_gt`); `‖(1 + ξ)^{h₀} − 1‖ = ‖ξ‖` for a unit `h₀` (`norm_br_sub_one_eq`); if `w ≤ 1/6` then `0 < u − w < 2s` with `u, u + w, w ∉ ℤ`, or `u − w > 2s` with `u − 2w, u − w, u, u + w, w ∉ ℤ` (`depth_cases`; the relation `w = h u` is a hypothesis) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Chart1Data.lean` | Section 11.21: the 152 monomials of `24E` as integer data, the certificate `a + c ≤ 2`, `i + 2ℓ ≥ 0`, `i + 2j − c ≥ 0`, `n − c ≥ 0` (one strict) checked by `decide` (`Ecert_ok`); `24P = U²(12B² − 1 + 12tv²C² + 24E)` with `t = hU`, `R = h/U` (`chart1_identity`, `field_simp; ring`); the chart equation (`chart1_eq`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Chart1.lean` | Section 11.21: every error monomial lies strictly above the principal minimum (`exponent_gt`, `norm_E24_lt`); three principal terms with pairwise different norms cannot cancel (`sum_ne_zero_of_unique`); the first outer chart `0 < α < 2s` is empty (`chart1_absurd`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Chart2Data.lean` | Section 11.22: with `Z = U/h`, `J = (B − 1/2)/h + 1/2` and `q₀ = ((τ − 1)/2)(J − 1/2)² + (J − 1/2)(C − 1/2) − 1/6`, `24P + 24h⁴q₀v(ZL − 1)³ = h⁴(12J² − 1) + 3h²Z(1 − 2hvC)² + 24h⁴E` (`chart2_identity`, `push_cast; ring`); the 201 monomials of `24h⁴E` as integer data, with the certificate `a + c + δ ≤ 2`, `c + δ ≤ 2ℓ`, `c ≤ n`, `δ = max(0, −i)` (one of `i > 0`, `c + δ < 2ℓ`, `c < n` strict) checked by `decide` (`Gcert_ok`); the chart equation with `ρ = r + q₀` (`chart2_eq`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Chart2.lean` | Section 11.22: every error monomial lies strictly above `min(4s, 4s + 2j₀, 2s + ζ, 4s + ζ + 2w + 2c₀)` (`exponent2_gt`, `norm_G24_lt`); four principal terms with pairwise different norms cannot cancel (`sum4_ne_zero`); the second outer chart `u − w > 2s` is empty (`chart2_absurd`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Thm1114.lean` | Theorem 11.14: with `h = M/N`, `M = 7ˢM₀`, `s ≥ 1`, `7 ∤ M₀N`, a nonunit point carrying a solution of `λ₁ = r` on the principal branch has `v₇(v) > 1/6` (`w_gt_sixth`), i.e. `7‖v‖⁶ < 1` (`seven_mul_norm_pow_six_lt`), the hypothesis of Lemma 11.11. The canonical valuation relation `N w = M u` is a hypothesis here; `Units7.lean` derives it from the signed equations | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Ncap.lean` | the total nonunit contribution `n_N ≤ 2` (`nonunit_embeddings_le_two`): for `K = ℚ(x, y)`, `X = x/(1 − x)`, `Y = y/(1 − y)`, at most two embeddings `σ : K → ℚ̄₇` have `‖1 + σX‖ < 1`, given `(−X)ᴺ = yᴹ`, `D ≠ 0`, `λ₁ = r` in `K` and the valuation relation at each nonunit embedding. Proof: `v = σ(1 − y)` satisfies Theorem 11.14 and the hypotheses of Lemma 11.11 (`map_lam`), and distinct embeddings give distinct `v` (unique `N`-th roots of principal units, `embedding_ext`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Units7.lean` | the proposition on canonical units at the embeddings into `ℂ₇`: with `h = M/N`, `τ = n/d`, the signed equations as identities `(1 − x)^{2N}y^{2M} = x^{2N}`, `(1 − y)^{2Nd}x^{2Md} = y^{2nN}` give `‖y‖ = 1`, `‖x‖ ≥ 1` and `‖1 − y‖ᴺ‖1 − x‖ᴹ = 1` when `τ ≠ 1`, `τ ≠ h²` (`norm_rel_of_eqs`, via the case analysis `log_relation`); the sign `(−X)ᴺ = +yᴹ` at a nonunit place; the relation and the sign as lemmas in `K` (`rel_of_eqs`, `branch_of_eqs`); `n_N ≤ 2` from these identities alone (`nonunit_embeddings_le_two'`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/Excl7.lean` | the nonunit step shared by the two incompatibility lemmas: on the nonunit chart `24P = U²L³(12B² − 1) + hQ` with `Q` integral of shift degree ≤ 2 (`pfree_split`, from `e₁₀ = hD₀(−XL + (1 − v)(D₀ − U))` and `e₀₀ = −U²L³ + hE₀₀ʰ`); the first equation fails at a nonunit point when `‖B‖ > 1`, `‖C‖ ≤ ‖B‖`, `‖r‖ ≤ ‖B‖²` and `U` is a unit (`nonunit_point_absurd`); `v(1 + X) = s + w` once `w > 1/6` (`norm_one_add_X_eq`); so under these bounds on the rational data there is no nonunit place (`no_nonunit_of_shift_bounds`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/UData.lean` | for `A = (1, −h; −h, τ)`: `Ψ₁ = Σ_{a+c≤2} BᵃCᶜP1_ac` and `Ψ₂ = Σ_{a+c≤3} BᵃCᶜP2_ac` (176 and 3141 terms; `psi_split`), the axis coefficients `P2_30 = −X(1+X)⁴(τ+Y)⁶/6 + hR₃₀`, `P2_03 = −Y(1+Y)(1+X)⁶(τ+Y)³/6 + hR₀₃` (`top_split`), and 7-integral coefficient polynomials in `X, Y, h, τ` (`lists_ok`), checked against the verified calculator with `native_decide` | **built** 18 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/UPlace.lean` | integral polynomials take integral values (`norm_eval_le_one`); at a `U` point (letters and `D` units) `λ₂ = 0` forces `‖B‖ = ‖C‖`, since otherwise `‖Ψ₂‖` is the larger pole cubed (`upoint_shift`), and `‖Ψ₁‖ ≤ max(‖B‖, ‖C‖)²` (`upoint_psi1_le`); so a `U` place and a nonunit place cannot coexist when the shifts have a pole (`no_nonunit_of_unit_place`) | **built** 18 Nov 2026 (no `sorry`; uses `UData`) |
| `NahmDR/TData.lean` | for `A = (1, −h; −h, τ)`: `Ψ₃` by a balanced sum of the Wick terms and `T₃ − T₁T₂ + T₁³/3` (`psi3_eval`); in the coordinates `H = 1 + X`, `D = (1 + X)(τ + Y) − h²`, `W = (1 + X)C + hB`, `q = τ(τ − 1)`: `H⁴Ψ₁`, `H⁸Ψ₂`, `H¹²Ψ₃` equal explicit boundary forms plus remainders whose monomials satisfy `ℓ ≥ 2u + v` (`tid`, `rok`), checked against the verified calculator with `native_decide` | **built** 18 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/TPoint.lean` | the boundary estimate at a `T` point (letters units, `0 < ‖D‖ < 1`, `‖h‖ < 1`, `τ, τ − 1` units): `λ₂ = λ₃ = 0` and `λ₁ = r` force `‖B‖ > 1`, `‖C‖ < ‖B‖` and `‖2(1 + X)r − B²‖ < ‖B‖²` (`tpoint_bounds`); case I (`‖B‖‖D‖² < 1`, `‖W‖‖D‖ ≤ 1`) dies on `p₃ + 18s p₂`, case II (`‖W‖‖D‖ > 1`) on the `(DW)³` term | **built** 18 Nov 2026 (no `sorry`; uses `TData`) |
| `NahmDR/TCount.lean` | Lemma `canx:close:lem:det`, local part: near a `T` point, with `y/y₀ = (1 + u)ᴺ` and `X/X₀ = (1 + u)ᴹ`, the second equation is a power series in `u` with zero constant term and unit `u²`-coefficient `N²ατ(1 − τ)/2 + …`, so it has at most two zeros in the disc (`card_le_two`, Strassmann); hence at most two solutions per residue disc (`tcore`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/TPlace.lean` | `n_T ≤ 2` over embeddings (`t_embeddings_le_two`): every `T` place satisfies `tpoint_bounds`, all `T` places lie in one disc, and `tcore` counts them; a `T` place excludes nonunit places (`no_nonunit_of_tplace`, via `Excl7.no_nonunit_of_shift_bounds`) and `U` places (`no_unit_of_tplace`, via `UPlace.upoint_shift`) | **built** 18 Nov 2026 (no `sorry`; uses `TData`) |
| `NahmDR/NUInt.lean` | Lemma `canx:tau:lem:NU` with integral shifts: at a `U` place `‖r‖ ≤ 1` (`UPlace.upoint_psi1_le` with `M = 1`); at a nonunit place `24P = U²L³(12B² − 1) + hQ` with `12B² − 1` a unit and `Q` integral, so the first equation fails (`nonunit_point_absurd_int`); hence no nonunit place beside a `U` place (`no_nonunit_of_unit_place_int`) | **built** 18 Nov 2026 (no `sorry`; uses `UData`, `TData`) |
| `NahmDR/HPos.lean` | Theorem 2.2 (i) for `v₇(h) > 0`, given at most two `U` places: every place is `N`, `T` or `U` (`place_trichotomy`); a `T` place excludes the other two kinds, a `U` place excludes `N`, so `[K : ℚ] ≤ 2` (`finrank_le_two_of_ucap`). The hypothesis `hUcap` stands for Prop. `canx:up:prop:unitpart`, not yet formalized | **built** 18 Nov 2026 (no `sorry`; uses `UData`, `TData`) |
| `NahmDR/UCount.lean` | at most one determinant-unit place over a residue point: as in `TCount`, but the linear coefficient `-αN(Y₀ + τ)` of the second equation is a unit, so Strassmann gives one zero (`ucore`); hence at most one unit place when all have the same residues of `X` and `y` (`u_embeddings_le_one`) | **built** 18 Nov 2026 (no `sorry`) |
| `NahmDR/UTopData.lean` | for `A = (1, −h; −h, τ)`: `Ψⱼ − mainⱼ` (`j = 1, 2, 3`), with `mainⱼ` the top shift forms at `h = 0` (where `λⱼ` splits into a `B`-part in `X` and a `C`-part in `Y`), has only `7`-integral terms of shift degree `≤ j` or `j + 1` with a factor `h` (`rem12_ok`, `rem3_ok`; `native_decide` on the calculator's `Ψⱼ`, no literals) | **built** 18 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/UTop.lean` | at a unit place with `‖B‖ = ‖C‖ > 1`: `‖Ψⱼ − mainⱼ‖ < ‖B‖^{j+1}` (`upoint_top`), and with `p = 1/(1 + X)`, `q = 1/(τ + Y)`, `t = C/B`, `ρ = r/B²` the three residue equations `p + t²q ≡ 2ρ`, `p(p − 1) ≡ t³q(qτ − 1)(qτ − q − 1)`, `2p − 1 + t(3τ²q² − 3τq² − 4τq + 2q + 1) ≡ 0` (`upoint_residue`) | **built** 18 Nov 2026 (no `sorry`; uses `UTopData`) |
| `NahmDR/UCensusData.lean` | Lemma `canx:census` for `h̄ = 0`: mod-7 Bezout certificates for the 292 residue classes `(τ̄, t̄, ρ̄)` other than the curve classes `(0, 1, 0)` and `(1, −1, 4)`: 270 classes have no admissible residue point, 22 have exactly one (`certs_ok`, `native_decide`) | **built** 18 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/UCensus.lean` | the census at a point: outside the curve classes, `q` is congruent to the root of the class certificate, or there is no unit place (`census_point`) | **built** 18 Nov 2026 (no `sorry`; uses `UCensusData`) |
| `NahmDR/UCapFacts.lean` | at a determinant-unit place with a shift pole: `‖B‖ = ‖C‖`, `ρ` integral, the units and the three residue equations (`ufacts`) | **built** 19 Nov 2026 (no `sorry`) |
| `NahmDR/UCap.lean` | Prop. `canx:up:prop:unitpart` for `v₇(h) > 0` outside the curve classes: at most one unit place (`u_card_le_one`); with `HPos`, **Theorem 2.2 (i) for `v₇(h) > 0` with a shift pole: `[K : ℚ] ≤ 2`**, unless `(τ, C/B, r/B²) ≡ (0, 1, 0)` or `(1, −1, 4)` mod 7 (`finrank_le_two_pole`) | **built** 19 Nov 2026 (no `sorry`) |
| `NahmDR/UnivDefs.lean` | the universal calculator: `Ψ₁, …, Ψ₄` as polynomials in 31 formal variables (`𝔇`, the covariance numerators, `B`, `C`, `P_k(X)`, `P_k(Y)` and the chart letters), substitution and `e`-homogenization of polynomials, the flat chart (`flatSubs`, `Lflat`, `flatOK`) and the checks as Boolean functions | **built** 19 Nov 2026 (definitions only) |
| `NahmDR/UnivData.lean` | one compiled run (`allChecks_ok`, 338 s): the Gaussian degree condition; `Ψ₂, Ψ₃, Ψ₄` are `7`-integral of shift degree `≤ j + 1`; on the flat chart `δ = τ + 2h`, `e = 1/B`, `σ = C/B − 1 − e/2`, `ε = 0`, the difference `e^{j+1}Ψⱼ − Lⱼ(δ, eh, σ)` consists of remainder terms (`flatChk`) | **built** 19 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/UnivCalc.lean` | `eval_PsiU`: the universal `Ψⱼ` (`j ≤ 4`) evaluates to the frozen `Psi` for every matrix, shifts and point | **built** 19 Nov 2026 (no `sorry`) |
| `NahmDR/USubst.lean` | substitution is evaluation at the substituted point (`eval_substAll`), homogenization (`eval_eHomog`), the Lipschitz bound for `7`-integral polynomials (`norm_eval_sub_le`), and the remainder bound `< μ = max(‖δ‖, ‖eh‖, ‖σ‖)` on the flat chart (`norm_flat_lt`) | **built** 19 Nov 2026 (no `sorry`) |
| `NahmDR/FlatExtra.lean` | Lemma `canx:up:lem:extra` for the flat class: at a unit point with `xy ≡ 1`, either `xy = 1` or `‖xy − 1‖ < ‖2nN + 4Md‖ = ‖τ + 2h‖` (`flat_extra`). Elementary proof: `y = ζν` with `ζ` of order prime to 7 and `ν` a principal unit (`teich_root`), Frobenius on `ℤ[ζ]` (`frob_root`, `unram_bound`), binomial expansion of the two Nahm equations | **built** 19 Nov 2026 (no `sorry`; standard axioms) |
| `NahmDR/UFlat.lean` | the flat curve class `(τ, C/B, r/B²) ≡ (0, 1, 0)`: `λ₂ = λ₃ = λ₄ = 0` give `‖Lⱼ(δ, eh, σ)‖ < μ` (`flat_row`); the reduced matrix has determinant `X²(X − 1)(X + 1)/576` and an integral adjugate (`redChk`), so `X ≡ 1` (`lin_alg`) and `y ≡ 2` at every unit place (`flat_point`, `flat_place`); at most one unit place (`u_card_le_one_flat`). **Theorem 2.2 (i) for `v₇(h) > 0` with a shift pole: `[K : ℚ] ≤ 2`, unless `(τ, C/B, r/B²) ≡ (1, −1, 4)` mod 7** (`finrank_le_two_pole'`; uses `λ₄ = 0`) | **built** 19 Nov 2026 (no `sorry`; uses `UnivData`) |
| `NahmDR/ProdExtra.lean` | Lemma `canx:up:lem:extra` (2) for the product curve `x + y = 1`: at a unit point with `x + y ≡ 1`, either `x + y = 1` or `‖1 − x − y‖ < ‖2nN² − 2(N + M)²d‖ = ‖τ − (1 + h)²‖` (`prod_extra`); the unramified bound near `(1 − ζ, ζ)` (`unram_bound_prod`), integer-exponent binomial expansion (`binom_zpow`) | **built** 19 Nov 2026 (no `sorry`; standard axioms) |
| `NahmDR/UnivProdDefs.lean` | the product chart of the universal `Ψⱼ`: `W = 1/X` in the unused variable `0`, `δ = τ − (1 + h)²`, `e = 1/B`, `σ = C/B + 1 + h`; substitutions `prodSubs`, cancellation of `WX = 1` (`cancelXW`), and the linear part `Lprod j = −X^{3j} Lⱼ(δ, −eh, σ; W)` built from the flat chart's `Lflat` | **built** 19 Nov 2026 (definitions only) |
| `NahmDR/UnivProdData.lean` | one compiled run (`prodChecks_ok`, 640 s): on the product chart `e^{j+1}Ψⱼ − Lprod j` consists of remainder terms (`prodChk`) | **built** 19 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/UProd.lean` | the product curve class `(τ, C/B, r/B²) ≡ (1, −1, 4)`: `eval_cancelXW`, `prod_row`, and via `UFlat.lin_alg` at `X := W`: `X ≡ 1`, `y ≡ 4` at every unit place (`prod_point`, `prod_place`); at most one unit place (`u_card_le_one_prod`, `u_card_le_one_all`). **Theorem 2.2 (i) for `v₇(h) > 0` with a shift pole: `[K : ℚ] ≤ 2`, without exception** (`finrank_le_two_pole_all`; uses `λ₄ = 0`) | **built** 19 Nov 2026 (no `sorry`; uses `UnivData`, `UnivProdData`) |
| `NahmDR/RecipDefs.lean` | the reciprocity chart of the universal `Ψⱼ`: nine variables `1 − x`, `1 − y`, `1 + X`, `1 + Y`, `h`, `1/h`, `τ`, `B`, `C` (monomials padded to length 33), the substitutions of the original and of the transformed datum (`origSubs`, `starSubs`), cancellation of the three monomial relations (`cancel3`), the factor `((1 − x)(1 − y)/h²)^{3j}` and the constant `κ` | **built** 19 Nov 2026 (definitions only) |
| `NahmDR/RecipData.lean` | one compiled run (`recipChecks_ok`, 601 s): `Ψⱼ* = ((1 − x)(1 − y)/h²)^{3j} Ψⱼ` for `j = 2, 3, 4` and `Ψ₁* = ((1 − x)(1 − y)/h²)³ (Ψ₁ − κ D³)` as polynomial identities on the chart | **built** 19 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/Recip.lean` | the canonical reciprocity for a field of characteristic 0: `D* = −((1 − x)(1 − y)/h²) D` (`hessDet_recip`), `Ψⱼ*` in terms of `Ψⱼ` (`Psi_recip`, `Psi_recip_one`), `λⱼ = 0 ⟹ λⱼ* = 0` for `j = 2, 3, 4` (`lam_recip`) and `λ₁* = κ − λ₁` (`lam_recip_one`); evaluation of the chart (`eval_cancel3`, `eval_origPoly`, `eval_starPoly`) | **built** 19 Nov 2026 (no `sorry`; uses `UnivData`, `RecipData`) |
| `NahmDR/RowNeg.lean` | row `E1b.neg->n.pole`: the transformed squared Nahm equations (`e1_aux`; `star_E2`, with a `7ᵗ`-th root and no `7`-torsion in `K`), `ℚ(x*, y*) = ℚ(x, y)` (`adjoin_star`), and **Theorem 2.2 (i) for `v₇(h) < 0` when the transformed datum has `7`-integral `τ*` and a shift pole: `[K : ℚ] ≤ 2`** (`finrank_le_two_neg_pole`, by `UProd.finrank_le_two_pole_all`) | **built** 19 Nov 2026 (no `sorry`) |
| `NahmDR/Univ5Defs.lean` | the universal calculator through order five: `Ψ₁, …, Ψ₅` in the variables `𝔇`, `s₁₁ s₁₂ s₂₂`, `B C`, `P_k(X)`, `P_k(Y)` (`k ≤ 10`), multiplication by halving (`mulL`), and the checks `degChk5`, `intChk5`, `denChk5`, `den7Occurs` | **built** 19 Nov 2026 (definitions only) |
| `NahmDR/Univ5Data.lean` | one compiled run (`univ5Checks_ok`, 920 s): the Gaussian degree condition for `j ≤ 5`; `Ψ₂, Ψ₃, Ψ₄` are `7`-integral of shift degree `≤ j + 1`; the denominator audit of `Ψ₅` (Section 22.5): shift degree `≤ 6`, no `49` in a denominator, a `7` only in shift degree zero, and it occurs | **built** 19 Nov 2026 (no `sorry`; `native_decide`) |
| `NahmDR/Univ5Calc.lean` | `eval_Psi5`: the universal `Ψⱼ` (`j ≤ 5`) evaluates to the frozen `Psi` for every matrix, shifts and point; `lam_five` (`λ₅ = T₅ − T₁T₄ − T₂T₃ + T₁²T₃ + T₁T₂² − T₁³T₂ + T₁⁵/5`) | **built** 19 Nov 2026 (no `sorry`) |
| `NahmDR/Top5.lean` | the part of a polynomial of given shift degree (`sPart`), its homogeneity under scaling of the shifts (`eval_scaleBC_sPart`), the point `uval5` of the universal calculator, and `psi_top_le`: at a determinant-unit point with a shift pole, `Ψⱼ = 0` (`j = 2, 3, 4`) makes the top shift form at `(θB, θC)` at most `‖θ‖` | **built** 19 Nov 2026 (no `sorry`; uses `Univ5Data`) |
| `NahmDR/Top5Defs.lean` | the parts of shift degree `j + 1` and `j` of the universal `Ψⱼ` (`j ≤ 5`) as text tables with a reader (`polyOf`), and the checks `partChk`, `int1Chk`, `den5Chk` | **built** 19 Nov 2026 (definitions; `tables_len` is a quick `native_decide` test of the reader) |
| `NahmDR/Top5Data.lean` | one compiled run (`top5Checks_ok`, 686 s): the tables are these parts of the calculator's output; `Ψ₁` is `7`-integral of shift degree `≤ 2`; `7c` is `7`-integral for every coefficient `c` of `Ψ₅` | **built** 19 Nov 2026 (`native_decide`) |
| `NahmDR/Lead5.lean` | the equations of orders one to five on the shift chart: `psi_expand5` (`topⱼ + θ·subⱼ − θ^{j+1}Ψⱼ` is at most `‖θ‖²`), `tops_sub_le`, `top_le_of_psi_zero`, `top_one_le` | **built** 19 Nov 2026 (no `sorry`; uses `Univ5Data`, `Top5Data`) |
| `NahmDR/Deriv7.lean` | a checker for residue derivations at an integral point of `ℂ₇` (lists of small polynomials and of units; small steps and unit steps, checked modulo `7`; any number of variables), with `run_sound`, `run_empty`, `run_point` | **built** 19 Nov 2026 (no `sorry`, standard axioms) |
| `NahmDR/Cen22Defs.lean` | the chart of the leading census of Lemma 22.3 (`cE0`, `cF2`, `cF3`, `Dch` in 36 variables), the specialization to a fibre, the builder of derivations (`build`, not trusted), the check of a fibre (`fibCheckW`), the 32 curve fibres (`curveFibs`) and the census (`censusAll`) | **built** 20 Nov 2026 (definitions) |
| `NahmDR/Cen22Data.lean` | two compiled runs: `censusAll_ok` (all 5600 fibres, 214 s) and `chartChk_ok` (side conditions of the chart) | **built** 20 Nov 2026 (`native_decide`) |
| `NahmDR/Cen22.lean` | from the fibres to the places: `eval_chartOf`, `fib_ok`, `fibre_point`, `chart_small`, and `leading_point` (outside the curve fibres every determinant-unit point is congruent to the point of its fibre) | **built** 20 Nov 2026 (no `sorry`; uses `Cen22Data`, `Univ5Data`, `Top5Data`) |
| `NahmDR/Cen22Probe.lean` | prints the census of the first 112 fibres (`[104, 7, 1, 0, 0, 0, 0]`); not part of the proof | built 19 Nov 2026 |
| `NahmDR/Unit22.lean` | uniqueness of the lift at a determinant-unit point for a matrix integral at `7` (`unit_unique`), and at most one determinant-unit place when all have the same residues (`unit_embeddings_le_one`) | **built** 20 Nov 2026 |
| `NahmDR/Trunc22.lean` | first-order expansion of substitutions with an error bound `ε²` (`approx_substAllJ`, `approx_subs0`) | **built** 20 Nov 2026 |
| `NahmDR/Norm22Defs.lean` | the normal chart of Section 22.5, the three families (`famSum`, `famProd`, `famDual`), the first-order equations (`eqT`, `postG`), the builder of derivations (`buildD`, not trusted) and the checks (`famChk`, `fibChkN`, `censusFam`, `famAll`) | **built** 20 Nov 2026 |
| `NahmDR/Norm22Sum.lean`, `NahmDR/Norm22Prod.lean`, `NahmDR/Norm22Dual.lean` | the normal census, one compiled run per family: `famAll_sum`, `famAll_prod`, `famAll_dual` (32 fibres × 400 directions in all) | **built** 20 Nov 2026 (`native_decide`, about 19 min each) |
| `NahmDR/Norm22Data.lean` | `baseChk_ok`, `famOfChk_ok`, the checks and the census of each family (`famChk_sum`, `census_sum`, …), and `curveChk_ok` (`E₀` is the curve of the family on the 32 curve fibres) | **built** 20 Nov 2026 (`native_decide`) |
| `NahmDR/Norm22.lean` | the normal census at a place for a family given by polynomials of the chart: `eqT_approx`, `fibre_small`, `normal_dir`, `phaseA` | **built** 20 Nov 2026 |
| `NahmDR/Norm22Fam.lean` | the three families at a place: `psi_hyps`, `curve_small`, `rep_sum`, `rep_prod`, `rep_dual`, `sum_point`, `prod_point`, `dual_point` | **built** 20 Nov 2026 |
| `NahmDR/Lemma223.lean` | **Lemma 22.3** (`det_unit_embeddings_le_one`): at most one determinant-unit place over `7` for a regular matrix with a shift pole; `select_dir`, `rho_int`, `sum_pair`, `prod_pair`, `dual_pair`, `place_pair` | **built** 20 Nov 2026 |
| `NahmDR/Wt22Defs.lean`, `NahmDR/Wt22Data.lean`, `NahmDR/Wt22.lean` | the weighted forms of Section 22.2: the chart `Y₀ = Y − D/h`, `U = DB`, `V = DC`, `q`, `L`, `T`, `W`; `Wt22.weighted` (`h^{3j}Ψⱼ = Cⱼ(L, T, W) + Eⱼ`, `j ≤ 4`) and `Wt22.err_le` (the weight bound for `Eⱼ`); the checks are one compiled run | **built** 21 Nov 2026 (`native_decide`) |
| `NahmDR/Deep22Defs.lean`, `NahmDR/Deep22Data.lean`, `NahmDR/Deep22.lean`, `NahmDR/Deep22Pt.lean` | **Lemma 22.2** for `k ≥ 2`: the scaled forms in two variables and their checks; `deep_abs` (`T`, `W` or `L` dominant, and the ramified boundary with its Newton polygons); `deep_chart`, `deep_chart49` (the statement at a point) | **built** 21 Nov 2026 (`native_decide`) |
| `NahmDR/Bdry22Defs.lean`, `NahmDR/Bdry22Data.lean`, `NahmDR/Bdry22.lean` | Lemma 22.2 for `k = 1` on the ramified boundary: the shift-free part of weight nine of `E₄` after `W = ζT²` (one compiled run on the 38,948 terms of `E₄`, about 7 minutes); `deep_chart7`: Lemma 22.2 for every `k ≥ 1` | **built** 21 Nov 2026 (`native_decide`) |
| `NahmDR/Cubic22.lean` | the cubic `q(h)` of Section 22.2, its discriminant as `Aq + Bq'` with integer polynomial coefficients (`disc_identity`), and `simple_root_q` | **built** 21 Nov 2026 |
| `NahmDR/Soft22.lean` | the local length at a soft point (Sections 22.2, 23.9): `soft_eq`, `J2`, `J3`, and `soft_core` (at most two solutions in a residue disc, three at a cubic point; Strassmann) | **built** 21 Nov 2026 |
| `NahmDR/Iface22Defs.lean`, `NahmDR/Iface22Data.lean`, `NahmDR/Iface22.lean`, `NahmDR/Iface22Pt.lean` | shallow and interface places: `shallow_chart` (no nonsoft place with `0 < v(D) < k`), `iface_point` (a nonsoft place with `v(D) = k` is cubic and `v₇(r) = −3k`), `iface_unique` | **built** 21 Nov 2026 (`native_decide`) |
| `NahmDR/Res22.lean` | the residue ring `k7` of the unit disc of `ℂ₇` (a domain of characteristic `7`), `res`, `res_eq`, the embedding `φ7 : 𝔽₇ → k7` | **built** 21 Nov 2026 |
| `NahmDR/Norm5Defs.lean`, `NahmDR/Norm5Data.lean`, `NahmDR/Norm5.lean` | five places: `count5` (three nonsoft places on the three roots of the cubic and two soft places) and `norm5` (then the norms of `X, 1 + X, Y, 1 + Y` are not all `±1`; 574 configurations) | **built** 21 Nov 2026 (`native_decide`) |
| `NahmDR/Asm22.lean` | the assembly for a finite family of points of `ℂ₇²`: `nonsoft_iface`, `unit_excl`, `core_le_four` | **built** 21 Nov 2026 |
| `NahmDR/Thm221.lean` | **Theorem 22.1** (`finrank_le_four`): `norm_le_one_of_isIntegral`, `IsGlobalUnit`, `unit_norm_emb`, `unit_prod_emb`, `shift_scale`, `embeddings_core` | **built** 21 Nov 2026; audited (`audit13.log`) |
| `NahmDR/Val7.lean` | valuations on `ℂ₇`, seventh powers of principal units (`pow7_low`, `pow7_high`, `pow7_tie`, `pow7_iter`, `exists_cross`, `binom_zpow2`, …) | **built** 21 Nov 2026 |
| `NahmDR/End24a.lean`, `NahmDR/End24b.lean` | Section 24.8: the deep solutions (`Deep`), `ints`, `first_id`, `second_id`, `norm_W`, `norm_G`, and `depth` | **built** 21 Nov 2026 |
| `NahmDR/M24Defs.lean`, `NahmDR/M24Data.lean`, `NahmDR/M24.lean` | Section 24.9: the polynomial `N4 = 24q²X⁴D³λ₁`, `M4 = N4/t²`, the two remainder checks (`chk1_ok`, `chk2_ok`), `M4_val`, `case1`, `case2` | **built** 21 Nov 2026 (`native_decide`) |
| `NahmDR/End24c.lean` | **Theorem 24.4** (`endpoint_gap`): `‖X − z‖² ≤ 1/7` at a deep solution | **built** 21 Nov 2026; audited (`audit14.log`) |
| `NahmDR/Deep24.lean` | Sections 24.11–24.12 (`deep_count`): at most three deep solutions; `tail_G`, `cubic_deep`, `det_deep`, `card_le_three_wt` | **built** 21 Nov 2026; audited (`audit15.log`) |
| `NahmDR/Conic24.lean` | Section 24.10 (`conic_finrank`): on the exact conic `[K : ℚ] ≤ 4` | **built** 21 Nov 2026; audited (`audit15.log`) |
| `NahmDR/Soft24Defs.lean`, `Soft24Data.lean`, `Soft24Data4.lean` | Theorem 24.1: two-stage truncated `Pⱼ` and the boundary-form checks (`native_decide`) | **built** 21 Nov 2026; audited (`audit16.log`) |
| `NahmDR/Soft24Approx.lean`, `Soft24Wt.lean`, `Soft24Face.lean` | Theorem 24.1: truncation error, weight certificates, face certificates | **built** 22 Nov 2026; audited (`audit16.log`) |
| `NahmDR/Thm241.lean` | Theorem 24.1 (`soft_point_reduction`): `v(D) > k`, `v(F) > k` at a soft point | **built** 22 Nov 2026; audited (`audit16.log`) |
| `NahmDR/BPPsi.lean`, `BPPsiData.lean`, `BP24Defs.lean`, `BP24Lit.lean`, `BP24Data.lean`, `BP24Data2.lean`, `BP24Data3.lean`, `BP24Data4.lean`, `BP24Census.lean` | Sections 24.17–24.18, boundary pairs `z = 0, −1`: the computations of the normalized equations, their coefficients modulo `7`, and the census of the wedges for 400 directions (`bpChk_ok`, `shapeChk_ok`, `resChk_ok`, `censusChk_ok`) | **built** 22–23 Nov 2026 (`native_decide`); audited (`audit17.log`), except `BP24Data3.lean` (`rangeChk_ok`), which the proof does not use and the audit does not import |
| `NahmDR/BP24Rem.lean`, `BP24Val.lean`, `BP24Base.lean`, `BP24Lin.lean`, `BP24Est.lean`, `BP24Pt.lean`, `BP24Loc.lean` | the value of the truncated computations with explicit remainders, the points at a place (`Place`), and the local approximation (`Place.local_approx`) | **built** 22–23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/BP24Red.lean`, `BP24Res.lean` | Lemma 24.7, location: the census at a residue (`fev`, `census_root`), `row_zero`, `normal_dominant`, `residue_root`, `exists_dir` | **built** 23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/BP24Four.lean`, `BP24Dec.lean`, `BP24Two.lean`, `BP24Der.lean`, `BP24Tay.lean`, `BP24Uniq.lean` | Lemma 24.7, uniqueness: second differences at four points, the decomposition for a family of places, `two_point`, simple roots of the supports (`simpleChk_ok`, `jac_zero`), the Taylor expansion of the reduced rows, **`lift_unique`** | **built** 23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/BP24Asm.lean`, `BP24Fld.lean` | Section 24.19: `Chart`, `bp_core` (no place for `p ≠ 0`), `eqn_of_lam`, `bp_places`, **`bp_field`** (no number field whose embeddings are all in the controlled chart; the entry table of Section 24.16 is a hypothesis here, removed in `BP24Fin.lean`), `bp_field_swap` (the transposed pairs) | **built** 23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/Ram24.lean` | **Lemma 24.2** (`ram_alt`, `ram_seventh`) and denominators of valuations in a number field (`val_denom`, `val_denom_emb`) | **built** 23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/Frob24a.lean`, `Frob24b.lean` | **Lemma 24.3** (`frob_restriction`, `frob_restriction_val`): integer powers near a base point (`fv_frob`, `fv_iter`, `fv_taylor`), the top of the tower (`pow_top`, `part_one`), the base point `x^{7^f}` (`base_point`, `pi_lin`) | **built** 23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/Per24.lean` | the residue of an integral element is fixed by an iterate of `u ↦ u⁷` (`exists_period`, `period_of_isIntegral`, `period_emb`) | **built** 23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/BP24Deep.lean` | Section 24.6 for the boundary directions, last row of the entry table of Section 24.16: `BDeep.ints`, `BDeep.not_deep`, **`deep_emb`** (`‖t‖ ≤ ‖D‖` at every embedding; degree at most `41`, `m` prime to `7`) | **built** 23 Nov 2026; audited (`audit17.log`) |
| `NahmDR/BP24EntData.lean` | Section 24.16, computed checks (`native_decide`): the 14 fibres of the central matrix `(0 1; 1 0)` in the directions `(0 : 1)`, `(1 : −1)` have no determinant-unit point (`a0Chk_ok`, with the fibre builder of `Cen22Defs.lean`); the forms `KA 1, 2, 3` at the model point `(zT, −zT, T, S)` equal `4u₁G²`, `u₂SℓG³`, `u₃S(3G + ℓe)G⁴` modulo `7` (`entChk_ok`) | **built** 23 Nov 2026; audited (`audit18.log`) |
| `NahmDR/BP24Ent.lean` | Section 24.16 at a place: `ent_unit` (row `v(D) = 0`), `ka_le`, `ka_scaled` (the form `KA j` at a point scaled by `D` or `t`, from `val_KA`), `model_at`, **`ent_mid`** (rows `0 < v(D) ≤ k`: `‖D‖ = ‖t‖`, `‖XY − 1‖ < ‖t‖`), **`ent_R`** (`tτ²r ≡ 1/2`) | **built** 24 Nov 2026; audited (`audit18.log`) |
| `NahmDR/BP24Fin.lean` | `dir_of`, `tauB_of`, `chart_pt`, `chart_emb` (every embedding is in the controlled chart), **`bp_closed`** (`bp_field` without the chart hypothesis: degree at most `41`, `7 ∤ m`, conditions on the rational data only), **`bp_closed_swap`** (the transposed pairs, including the third boundary pair) | **built** 24 Nov 2026; audited (`audit18.log`) |
| `NahmDR/Ent24Unit.lean` | Section 24.3, step 3: the 56 fibres of the central matrix (`a0Chk8_ok`, `native_decide`), `fibre_empty`, **`unit_row`** (`‖D‖ < 1` at every place, for every shift pole) | **built** 24 Nov 2026; audited (`audit19.log`) |
| `NahmDR/Ent24MidData.lean`, `NahmDR/Ent24RedData.lean` | Section 24.3, step 1, data: the quotients `Rⱼ` (`Rg`, 3 + 26 + 130 + 392 terms) and the reduced forms `R′ⱼ` (`Rr`, 12 + 77 + 244 terms), with `KA j ≡ X^{eⱼ} G₀^{j+1} Rⱼ` (`midChk_ok`) and `Rⱼ ≡ (X − τB)² R′ⱼ` (`redChk_ok`) modulo `7` (`native_decide`) | **built** 24 Nov 2026; audited (`audit19.log`) |
| `NahmDR/Ent24Mid.lean`, `NahmDR/Ent24Soft.lean` | the rows `0 < v(D) ≤ k` at a place, all directions: `mid_forms`, `soft_excluded` (no soft point, by Theorem 24.1), **`mid_reduced`** (the reduced leading equations) | **built** 24 Nov 2026; audited (`audit19.log`) |
| `NahmDR/Conj24.lean` | `exists_conj_root`, `two_conj`, `val_padic`, **`two_conj_val`** (a second embedding of the same norm at an element of valuation `1/7`) | **built** 24 Nov 2026; audited (`audit19.log`) |
| `NahmDR/Ent24ElimData.lean`, `NahmDR/Ent24Elim.lean` | Section 24.3, the linear elimination: `aP`, `btP`, `lamP`, `dtP`, `K3`, `K4`, `Phi3`, `Phi4`, `elimChk_ok` (`native_decide`), **`elim_forms`** | **built** 24 Nov 2026; audited (`audit20.log`) |
| `NahmDR/Ent24PairDefs.lean`, `NahmDR/Ent24PairData.lean`, `NahmDR/Ent24PairProbe.lean` | Section 24.3, the 399 pairs: the builders of the two branches (`mainB`, `degB`, not trusted), the check `prOK` with `Deriv7.run`, the shallow identity; `prChk_ok`, `shChk_ok`, `freeChk_ok`, `prCount_ok` (`native_decide`); the probe prints the unchecked pairs (none) and the counts | **built** 24 Nov 2026; audited (`audit20.log`) |
| `NahmDR/Ent24Pair.lean` | the rows `0 < v(D) ≤ k` for a pair: `cong_off`, `chkA_sound`, `need_flat`, `need_point`, `need_empty`, `shallow_empty`, **`pair_unit`**, **`mid_row`** | **built** 24 Nov 2026; audited (`audit20.log`) |
| `NahmDR/Ent24JacDefs.lean`, `NahmDR/Ent24JacData.lean`, `NahmDR/Ent24JacProbe.lean` | Section 24.3, the 108 isolated points: the divided differences `Q3`, `Q6` of `R′ⱼ` (`ddq`, `ddChk`), the residues at the residue point (`spJ`, `jc`, `congJ`) and the Jacobian test (`detJ`, `pickJ`, `jacO`); `ddChk_ok`, `jacChk_ok`, `jacCount_ok` (`native_decide`); the probe prints the pairs where the test fails (none) | **built** 24 Nov 2026; audited (`audit21.log`) |
| `NahmDR/Ent24TwoData.lean`, `NahmDR/Ent24Two.lean` | two places at one residue point: `tauQ`, `UF`, `twoChk_ok` (`native_decide`); `ka_two`, `red_two`, `dd_eval`, the structure `EqPl` of a place at equal depth, `two_bounds`, **`two_lin`** | **built** 24 Nov 2026; audited (`audit21.log`) |
| `NahmDR/Ent24Uniq.lean` | uniqueness at the 108 isolated points: `res_spJ`, `jac_ok`, `jac_facts`, `cramer_lt`, `place_point`, `point_unique`, **`entry_unique`** | **built** 24 Nov 2026; audited (`audit21.log`) |
| `NahmDR/Conj24b.lean` | a second embedding with the same norms: `exists_isom_move` (a homomorphism of `ℚ̄₇` over `ℚ₇` that moves a given element; it preserves the spectral norm), `two_conj_isom`, `not_padic_of_val`, **`two_conj_isom_val`** | **built** 25 Nov 2026; audited (`audit22.log`) |
| `NahmDR/Ent24ExclData.lean`, `NahmDR/Ent24Excl.lean` | the 108 isolated points are excluded: `sUnitChk_ok` (`native_decide`: `S₀` prime to `7`), `s_unit`, `EqPl.seventh` (Lemma 24.2 at an equal-depth place), **`iso_excluded`** | **built** 25 Nov 2026; audited (`audit22.log`) |
| `NahmDR/Seg24Defs.lean`, `NahmDR/Seg24Data.lean`, `NahmDR/Seg24Approx.lean`, `NahmDR/Seg24.lean` | the support calculation of Section 24.6 at a deep point that is not soft: the truncated calculator with a generator list as parameter (`TS`), `gensD`, `bdD`, `deepChk`; `deepChk_two`, `deepChk_three` (`native_decide`); `approx_TS`; `no_common`, `seg_bound`, **`nonsoft_deep`** (`‖Z‖ = 1`, `0 < ‖D‖ < u`, `Ψ₂ = Ψ₃ = 0` give `‖F‖ < u`) | **built** 25 Nov 2026; audited (`audit23.log`) |
| `NahmDR/Ent24Deep.lean` | the deep row for all 57 directions: `dirChk_ok` (`native_decide`), `alg_core`, `alg_frob`, `alg_cusp`, `alg_dir`, `deep_cusp`, `deep_det`, `deep_frob`, `deep_row`, **`deep_row_emb`** | **built** 25 Nov 2026; audited (`audit23.log`) |
| `NahmDR/Ent24Rank.lean` | the deep places of the five rank-one directions: `rk5_facts`, `rank_norms`, **`deep_card_le_three`** (at most three embeddings with `‖D‖ < ‖t‖` when `x + y ≠ 1`) | **built** 25 Nov 2026; audited (`audit24.log`) |
| `NahmDR/FP24Defs.lean`, `NahmDR/FP24Lit.lean`, `NahmDR/FP24Chk.lean`, `NahmDR/FP24Data0.lean`–`NahmDR/FP24Data3.lean`, `NahmDR/FP24Census.lean` | the five flat pairs: the equations and their checks (`fpChk_0`–`fpChk_3`), the census (`censusChkF_ok`) and the kernels (`kerChkF_ok`) | **built** 25 Nov 2026; audited (`audit25.log`) |
| `NahmDR/FP24Base.lean`, `NahmDR/FP24Lin.lean`, `NahmDR/FP24Est.lean`, `NahmDR/FP24Pt.lean`, `NahmDR/FP24Loc.lean` | the local approximation at a place of a flat pair: **`FP.Place.local_approx`** | **built** 25 Nov 2026; audited (`audit25.log`) |
| `NahmDR/FP24Red.lean`, `NahmDR/FP24Res.lean`, `NahmDR/FP24Dec.lean`, `NahmDR/FP24Two.lean`, `NahmDR/FP24Der.lean`, `NahmDR/FP24Tay.lean`, `NahmDR/FP24Uniq.lean`, `NahmDR/FP24Root.lean` | Theorem 24.5: `FP.residue_root`, **`FP.lift_unique`**, `FP.root_nat`, `FP.ker_cases` | **built** 25 Nov 2026; audited (`audit25.log`) |
| `NahmDR/FP24Asm.lean`, `NahmDR/FP24Log.lean`, `NahmDR/FP24Fld.lean` | Section 24.20: the chart and the frame, `End24.log_step`, **`FP.flat_card_le_one`** (at most one embedding with `‖t‖ ≤ ‖D‖`) | **built** 25 Nov 2026; audited (`audit25.log`) |
| `NahmDR/Asm24.lean` | Theorem 24.8 in the chart of one pair of directions: `flat7Chk_ok`, `conic_closed`, `mid_none`, **`pair_finrank`** | **built** 25 Nov 2026; audited (`audit26.log`) |
| `NahmDR/Norm24.lean` | the chart of a matrix `A ≡ A₀`, `A ≠ A₀`: `scale_tab`, `rat_norm_pow`, **`normalize`** | **built** 25 Nov 2026; audited (`audit26.log`) |
| `NahmDR/Thm248.lean` | Theorem 24.8: `centre_false`, `nahm_reflect`, **`zero_cubic_pole`** (residue `A₀`), **`zero_cubic_pole_J`** (residue `I − A₀`) | **built** 25 Nov 2026; audited (`audit26.log`) |
| `NahmDR/Cusp24Defs.lean`, `NahmDR/Cusp24Data.lean`, `NahmDR/Cusp24Probe.lean` | Section 20.1: `K̃_{j,m}` from the normal forms of `h³Ψ₁`, `h⁹Ψ₃`, the scaling, the 245 classes; `allChk_ok` (one compiled check); the probe prints sizes and three classes and is not part of the proof | **built** 26 Nov 2026; audited (`audit27.log`) |
| `NahmDR/Cusp24Alg.lean`, `NahmDR/Cusp24Cls.lean`, `NahmDR/Cusp24.lean` | `psi1_id`, `psi3_id`, the scaling `eval_scK`, the bounds; the classes (`cls_K`, `cls_core`); `first_eq`, `third_eq`, **`cusp_false`** | **built** 26 Nov 2026; audited (`audit27.log`) |
| `NahmDR/M24IntDefs.lean`, `NahmDR/M24IntData.lean`, `NahmDR/M24Int.lean`, `NahmDR/End24d.lean` | Lemma 15.9: `chk3_ok`, `case3` (`‖M4‖ = ‖w‖²`), `Ctx.case_int`, **`endpoint_gap_int`** | **built** 26 Nov 2026; audited (`audit27.log`) |
| `NahmDR/Cusp24Deep.lean` | **`deep_int_excl`**: no deep place over the rank-one cusp for integral shifts and `v(r) ≥ −v(t)` | **built** 26 Nov 2026; audited (`audit27.log`) |
| `NahmDR/Int24Defs.lean`, `NahmDR/Int24Data.lean`, `NahmDR/Int24Cusp.lean` | `allChk2_ok`, `psi2_id`, `second_eq`, **`deep_cusp_int`** (the cusp equation at a deep place from `Ψ₂ = 0`) | **built** 26 Nov 2026; audited (`audit27.log`) |
| `NahmDR/Int24Deep.lean`, `NahmDR/Int24Rank.lean` | `deep_row_int`, `deep_row_emb_int`, **`deep_card_le_three_int`** (generated from `Ent24Deep.lean`, `Ent24Rank.lean`) | **built** 26 Nov 2026; audited (`audit27.log`) |
| `NahmDR/Int24Neg.lean`, `NahmDR/Int24Thm.lean` | Lemma 15.7 (`nondeep_r`) and Theorem 15.12 (**`neg_finrank`**) | **built** 26 Nov 2026; audited (`audit27.log`) |
| `NahmDR/Con24*.lean` | Section 17: the conic census (`censusOK_ok`, `Pl.gp_root`, `Pl.unique`, `conic_unique`), the leading and two-variable literals (`chkP1_ok` … `chkP4_ok`, `chk2H1_ok` … `chk2H4_ok`), the rows `R1` (`r1OK_ok`, `R1.census_r1`, **`R1.PlR.excluded`**) and `R2` (`R2.gap`, `R2.census_r2`, **`R2.excluded`**) | **built** 27 Nov 2026; audited (`audit28.log`) |
| `NahmDR/Uch24*.lean`, `NahmDR/UCen24*.lean`, `NahmDR/UPl24.lean`, `NahmDR/UCnt24.lean` | the determinant-unit places: the chart (`ucChk_ok`, `u_chart`), the census (`uCenOK_ok`, `fib_point`, `fib_point_rank`, **`fib_card`**), `PlU.ueq`, `u_rank`, `u_int`, `u_inj`, `u_rankC`, **`u_count`** | **built** 27 Nov 2026; audited (`audit28.log`) |
| `NahmDR/GaussN7.lean`, `NahmDR/Flat24*.lean` | the 24 flat fibres: `flatOK_ok`, `jacOK_ok`, `locusOK_ok`, `line_red`, `flat_sys`, `flat_root`, `flat_exact`, `curve_red`, **`flat_unique`**, `flat_dg`, `normalize5`, `flat_none`, `flat_trans_count`, `flat_count_all`, `conic_count`, **`g1_count`** | **built** 27 Nov 2026; audited (`audit28.log`) |
| `NahmDR/Pos24C.lean`, `NahmDR/Pos24Thm.lean` | `classify`, **`pos_card`**, `npt_emb`, **`pos_finrank`**, **`int_finrank`** | **built** 27 Nov 2026; audited (`audit28.log`) |
| `NahmDR/Thm24Int.lean` | **`zero_cubic_int`** (residue `A₀`), `int_half`, **`zero_cubic_int_J`** (residue `I − A₀`) | **built** 27 Nov 2026; audited (`audit28.log`) |
| `tools/cusp24/`, `tools/r1int/` | python-flint prototypes of the checks of `Cusp24Data`, `M24IntData`, `Int24Data` | — |
| `NahmDR/Norm22Probe.lean` | timed runs of the normal census on three fibres; not part of the proof | built 20 Nov 2026 (before the last change of `Norm22Defs.lean`) |
| `tools/chart1/` | scripts that regenerate the 152 monomials from `Pfree` and emit the Lean list | — |
| `tools/chart2/` | scripts that regenerate the 201 monomials of Section 11.22 from `Pfree`, check the certificate and the identity, and emit the Lean list | — |
| `tools/uplace/` | scripts that compute `Ψ₁`, `Ψ₂` for the canonical matrix with the Python mirror, split them by shift monomials, check the axis coefficients and emit the literals of `UData.lean` | — |
| `tools/tplace/` | scripts that compute `Ψ₃` with a `python-flint` port of the calculator, build the boundary forms and remainders in the `T` coordinates, check the identities and the monomial bounds, and emit the literals of `TData.lean` | — |
| `tools/ucap/` | the `h = 0` top forms (`top0.py`, `fg.py`), the remainder check of `UTopData` (`remcheck.py`), the residue census (`census.py`, `lc.py`) and the certificate generator of `UCensusData` (`certs.py`) | — |
| `tools/uflat/` | the universal `Ψⱼ` in python-flint (`univ_psi.py`), the flat-chart check (`flat_check.py`), the reduced matrix and its adjugate (`lred_check.py`, `adj_check.py`) and a Python mirror of `UFlat.redChk` (`redchk_sim.py`) | — |
| `tools/uprod/` | the product-chart check in python-flint (`prod_check.py`) | — |
| `tools/urecip/` | the reciprocity check on the universal `Ψ₁, …, Ψ₄` in python-flint (`recip_check.py`) | — |
| `tools/univ5/` | the universal `Ψ₅` in python-flint (`univ5_psi.py`), its comparison with the Python mirror of `Coefficients.lean` and its `7`-denominators by shift degree (`univ5_test.py`); `Ψ₁, …, Ψ₅` and their profile by shift degree (`univ5_all.py`); the generator of `Top5Defs.lean` and a mirror of its reader (`gen_top5defs.py`, `check_top5defs.py`) | — |
| `tools/cen22/` | Python prototype of the leading census of Lemma 22.3: derivations in the format of `Deriv7.lean` for all 5600 fibres (5300 empty, 268 with one point, 32 curve fibres) | — |
| `tools/norm22/` | Python prototype of the normal census of Section 22.5: first-order expansion of the five equations on the three families (`normal1.py`), the census of 32 fibres × 400 directions (`normal2.py`), the same census as derivations in the format of `Deriv7.lean` (`normal3.py`), mirrors of the Lean builder (`normal3b.py`, `normal3c.py`) and the check that `E₀` is the curve of the family on the curve fibres (`curvechk.py`) | — |
| `tools/wt22/` | Python prototype of the weighted forms of Section 22.2 (`wt3.py`, `wt4.py`, `wt5.py`; see its `README.md`) | — |
| `tools/deep22/` | Python version of the checks of Lemma 22.2 (`deep22.py`) | — |
| `tools/bdry22/` | the case `k = 1` of Lemma 22.2 on the ramified boundary (`v2.py`) | — |
| `tools/soft22/` | the discriminant identity of the cubic and the series coefficients of the soft equation (`disc1.py`, `disc2.py`, `soft1.py`, …, `soft4.py`) | — |
| `tools/iface22/` | the interface chart and the uniqueness determinant (`chart1.py`, `uniq1.py`), and the polynomial identities used in `Iface22Pt.lean` (`lean_ids.py`) | — |
| `tools/norm5/` | the count of five places and the norm test over the regular residue matrices (`norm5.py`, `vieta_chk.py`) | — |
| `tools/r1pole/` | Section 24: the polynomial `N4` and its remainder checks in python-flint (`n4.py`, `n4b.py`, `n4sym.py`), the closed forms of `M24.lean` checked with sympy (`chk_lean.py`), `norm_G` (`g24b.py`), the identities and congruence terms of `Deep24.lean` (`deep24_ids.py`, `deep24_cg.py`, `deep24_gen.py`) and the conic quartic (`conic24.py`) | — |
| `tools/bp24/` | Python prototypes for the boundary pairs (python-flint; they read the pickled `Ψⱼ` and `KA j` of the working directory, whose paths are hard-coded): the computations and census of Sections 24.17–24.18 (`bp.py`, `census.py`, …), and for the entry table of Section 24.16 the top shift part at the central matrix (`a0.py`; its 14 fibres are run by `tools/cen22/a0fib.py`, with the fibre builder of that folder), the coefficients of the rows `0 < v(D) < k` and `v(D) = k` (`eb.py`, `ec.py`), and the literals of `BP24EntData.lean` (`lits.py`, `lits2.py`) | — |
| `tools/ent24/` | Python prototypes for the entry calculation of Section 24.3 (python-flint and Singular; the paths of the pickled `KA j` are hard-coded): the leading forms of all 399 pairs (`entry.py`, `mk_sing.py`, `summ.py`), the 56 fibres of the central matrix (`a0all.py`, with the fibre builder of `tools/cen22/`), the generic quotients `Rⱼ` (`generic.py`) and reduced forms `R′ⱼ` (`red.py`), the solution sets of the reduced system (`red2.py`), a first linear elimination (`lin.py`), the generic elimination (`gen2.py`, `gen3.py`), and the pairs: a mirror of the Lean builders and of `Deriv7.run` (`proto.py`, `mirror.py`, `mirror_run.py`), the shallow identity (`shallow.py`), the three flat certificates (`flat49.py`), the literal tables (`emit_pair.py`), and the Jacobian test at the 108 points (`jac3.py`; the determinant of the pair `(2, 3)` vanishes at all of them, which is why `R′₄` is used) | — |
| `tools/deep24/` | Python prototype of the support calculation of Section 24.6 (python-flint): the exact and the truncated `P₂`, `P₃` in the conic chart (`deep.py`), the segment parts and their factorization (`seg.py`) | — |
| `tools/family_t/` | scripts for `Q₂, Q₃, Q₄`, the Lean literals, and a Python port of the `𝔽₇` checker | — |
| `NahmDR/CalcCheck.lean`, `NahmDR/QPolyBench.lean`, `NahmDR/KBench*.lean` | sanity checks of the calculator against the Python mirror, and speed benchmarks of the kernel; not part of the proof (`CalcCheck` uses `native_decide`) | built |
| `tools/family_one/` | the scripts that produced the polynomial data of `FamilyOne.lean` | — |
| `docs/freeze_review.md` | row-by-row comparison of the two frozen files with Theorem 2.2 and Section 3 | signed off by the author, 15 Nov 2026 |
| `blueprint.json` | dependency graph: 58 nodes, including the 29 rows, their local inputs, library gaps and the scripts that check each finite claim; every node now has its final status and every row the theorem that the entry argument calls | updated 4 Dec 2026 |
| `tools/lean_mirror.py`, `tools/test_mirror.py` | Python mirror of `Coefficients.lean`, compared with the reference implementation | **passes**: `Ψ₁…Ψ₅` agree exactly at random rational points |

The mirror test shows that the Lean definition, transcribed line by line, computes the same `Ψⱼ`
as the code behind the paper's companion. It does not show that the definition matches the paper;
that needs the review below.

## Build

```
lake exe cache get                  # Mathlib build cache for the pinned commit
lake build                          # the whole project, including the proof (632 files for the proof)
lake build NahmDR.StatementCheck    # the statement, the proof, the check and its axioms
lake build NahmDR.AuditFinal        # the axioms of the main steps
python3 tools/test_mirror.py 2026 5   # needs python-flint
python3 -I tools/audit/scan_constructs.py . NahmDR.StatementCheck docs/scan_constructs.md
```

A build from scratch takes many hours: the finite censuses are compiled runs of several minutes
each. A build compiles and runs code (`native_decide` and four
`#eval` blocks that print timings), so a reviewer who does not trust the authors should build in a
sandbox: a virtual machine, a container, or a rented server.

The toolchain (`leanprover/lean4:v4.24.0`) and Mathlib commit (`f897ebcf…`) are those of the pilot
(`nahm_lean_pilot`), so the two projects can be merged later.

## Freeze the statement first

Before any proof work, a person compares the two frozen files with the paper and tags the commit.
The main risk in AI formalization is a correct proof of a slightly wrong statement.
The comparison is written out in `docs/freeze_review.md`; the checklist below is its summary.

**Frozen on 15 November 2026** (signed off by the author). SHA-256 of the frozen files:
`Statement.lean` `ae3380d075fd8818…`, `Coefficients.lean` `532a082d56ec9dad…` (full values in the review).
On 4 December 2026, with the author's approval, the two definitions moved without change to
`StatementDefs.lean`, `Statement.lean` was made to import the proof, and `StatementProp.lean` was
added; the theorem's text is unchanged (`docs/freeze_review.md`, addendum B; the frozen file is
kept as `docs/Statement_frozen_2026-11-15.lean.txt`).

Coefficients (Section 3, p. 11):
- [x] `Pn`: `P₀ = u`, `P_{n+1} = u(1 + u)P_n'`.
- [x] `U`: sum over `0 ≤ j ≤ ⌊(n+2)/2⌋`; factor `B_j(−1)^{n−2j+2}/(j!(n−2j+2)!)`; `P_{n−j}` at `X` and
  `Y`; the minus sign in front; the term `−(Bz₁ + Cz₂)` only for `n = 1`; Mathlib's `bernoulli` has
  `B₁ = −1/2`, as in the paper.
- [x] Covariance `(A + diag(X, Y))⁻¹ = D⁻¹(d + Y, −b; −b, a + X)` in `Tcoeff`.
- [x] `T_j` is the coefficient of `s^{2j}`; `λ_j` is the coefficient of `t^j` in `log ∑ T_j t^j`.

Theorem 2.2 (pp. 10–11):
- [x] Positive definite: `0 < a` and `0 < ad − b²`; shifts `B, C` rational.
- [x] Nahm equations `1 − x = x^a y^b`, `1 − y = x^b y^d` with `x, y ∈ (0, 1)` (real powers).
- [x] `K = ℚ(x, y) ⊆ ℝ`; `FiniteDimensional` is a separate hypothesis because `finrank` is 0 for an
  infinite-dimensional space.
- [x] `λ₁ ∈ ℚ` is `∃ r : ℚ, λ₁ = r`; `λ₂ = … = λ₅ = 0`; conclusion `finrank ≤ 4`.

## Trust model

As in `lean_spec.pdf`: computer algebra only finds certificates; Lean checks them. What a reader has
to trust, and what has been checked:

* **The statement.** Read `Coefficients.lean`, `StatementDefs.lean` and `StatementProp.lean` (about
  200 lines, Mathlib definitions otherwise) and compare them with Theorem 2.2 and Section 3 of the
  paper; `docs/freeze_review.md` is the author's comparison. A second reader is welcome.
* **That the proof proves that statement.** `StatementCheck.lean` derives `DegreeReductionStatement`,
  elaborated in a file that imports no proof, from the proved theorem. A text scan of all files
  (`docs/scan_constructs.md`) finds no `sorry`, no `axiom`, no `implemented_by`/`extern`/`unsafe`, no
  notation, syntax or elaborator, no attribute change, two tactic abbreviations (`macro`), and 43
  instances, all on types defined in the project.
* **Axioms.** `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`,
  `Lean.trustCompiler`. The last two mean that 415 finite computations (`docs/native_decide.md`) are
  run as compiled code and trusted, not re-checked by the kernel: the proof trusts the Lean compiler
  and its runtime as well as the kernel. The kernel alone cannot run the large ones: it ran out of
  memory on the square of a polynomial with 210 terms (`QPolyBench.lean`; `KBench*.lean` are the
  kernel benchmarks). Many of the finite claims also have independent Python checks (`tools/`, and
  the release `degree-reduction-checks-2026-11-14`); `blueprint.json` names them node by node.
* **What is not available.** Tools that re-check a proof with other kernels (`lean4checker`,
  `lake comparator` with `--paranoid`) cannot check proofs that use `native_decide`, and
  `lake comparator` accepts only the three standard axioms by default. They have not been run.
* **The paper.** The Lean proof follows the paper's case division (the entry argument of Section 19
  and the 29 rows of Table 6). A correct Lean proof does not by itself make the written proof
  correct; `docs/paper_vs_lean.md` lists the places where the two differ.

Inputs used as published stay outside the statement: Theorem 2.2 takes the coefficient conditions
and the degree-24 bound as hypotheses, so the Vlasenko–Zwegers expansion and Theorem 4.1 are not
needed.

The largest computations need a plan before they start:
- `Ψ₅` has 1 117 720 terms. Prove identities through a verified polynomial checker, not `ring`.
  Done in universal form (19 Nov 2026): `Univ5Defs.lean` keeps `P_k(X)`, `P_k(Y)`, `𝔇` and the
  covariance numerators as variables, which leaves 72,822 terms; one evaluation takes about 8 minutes.
- The R1.int certificate is 1 412 376 245 tests. Each output is affine in the second digits modulo
  49, so a Lean version can check 7 evaluations per record (12 005 records) and then prove
  non-survival for the affine forms, instead of enumerating every vector.

## The plan (see `blueprint.json`)

All layers are complete (4 December 2026). The list below is the plan of 15 November.

1. **Layer 0, frozen:** `lam`, `jointField`, `Row`, `degree_reduction`.
2. **Layer 1, entry and assembly:** transport invariance (Prop. 19.1), the residue graph at 7
   (Sec. 19.3, 343 residues), the case tree with exactly 29 leaves (Secs. 19.2–19.4) and degree
   counting `[K : ℚ] = ∑ e_𝔭 f_𝔭` (9.1). Then `degree_reduction` follows from `assembly`.
3. **Layer 2, local inputs:** canonical charts (Secs. 10–11), cusp analysis (Sec. 14), Taylor
   estimates and box search (Thm 18.5, Thm 14.20), zero coupling (Sec. 12), curve fibres,
   zero-cubic residues (Secs. 15–17, 20), shift poles (Secs. 22–24), exact families (Secs. 6–8).
4. **Layer 3, the 29 rows:** each cites its local inputs, cap, coefficient order and D24 use.
5. **Library gaps:** two-variable Hensel, Weierstrass preparation in the form used, Newton
   polygons and local intersection length, verified interval arithmetic.

Each finite claim already has a separately written Python check in `degree_reduction_checks`
(GitHub release `degree-reduction-checks-2026-11-14`); `blueprint.json` names the script for each
node. The row-to-section links come from Table 6, the overview on p. 10 and that README; confirm
them against Section 25 when a row is started.

## First test (one to two weeks)

| Days | Task | What it measures |
|---|---|---|
| 1 | `lake build`; fix API drift; run `tools/test_mirror.py` | toolchain and definitions (**done**: clean build, no API fixes needed) |
| 2–3 | human review of the checklist above; tag `statement-frozen` | the statement (**done**, 15 Nov) |
| 3–4 | prove `lam` at one rational point equals the mirror's value, for `j = 1` | that the definitions compute (`LamOne.lean`: closed form and two points) |
| 4–5 | the residue graph at 7 (343 residues) as a checked computation | cost of a small finite claim |
| 5–7 | row **E0** end to end (Section 8; cap 3; uses only `λ₁`) | calibration on an easy row |
| 7–12 | row **R2** end to end (Section 23, Theorem 23.1; cap 3; no D24) | rate on a representative hard row |
| 12–14 | the R1.int certificate through the affine reduction | cost of the largest computation |

**Go or no-go:** multiply the time for R2 by the number of hard rows, add the computation layer,
and choose between one agent and many. If a library gap blocks a row for more than a few days,
state it as a hypothesis and move on; the assembly still checks.

## Before a Mathlib upgrade

Check at the pinned commit what exists for: `Ideal.sum_ramification_inertia` (degree counting),
Hensel's lemma (`hensels_lemma`, `HenselianLocalRing`), Weierstrass preparation, Newton polygons,
`IntermediateField.adjoin` finrank lemmas, and `bernoulli`.
