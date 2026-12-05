# tools/norm22

Python prototype of the normal census of Sections 22.4 and 22.5 (the 32 curve fibres of the
leading census of Lemma 22.3). Not part of the proof; it fixes the coordinates and the
first-order equations that the Lean files check (`NahmDR/Norm22Defs.lean` and the files built
on it).

* `normal1.py path/to/univ5all.pkl`: for the three exact families (sum, product, dual sum) it
  expands the five equations of the shift chart to first order around the family curve and
  writes `normal1.pkl`. The equations are `c₁(top₁ + θ·sub₁) - ρ'·D³` and `topⱼ + θ·subⱼ`
  (`j = 2, …, 5`), where `topⱼ`, `subⱼ` are the parts of shift degree `j + 1` and `j` of the
  universal `Ψⱼ` (`Top5Defs.lean`). It prints the number of terms of the constant part (which
  must be `0`: the equations vanish identically on the family curve), of the coefficient of the
  transverse coordinate `Ω = Y - Y_c` and of the coefficient of the scale `π` of the normal
  coordinates.
* `normal2.py`: the census. For each of the 32 curve fibres and each of the 400 normalized
  directions `(0, …, 0, 1, *, …, *)` of the four normal coordinates it eliminates the transverse
  coordinate with the first equation and takes the gcd of the other equations, after removing
  the factors supported on `X(1 + X)D = 0`.

* `normal3.py`: the same census as derivations in the format of `NahmDR/Deriv7.lean` (a mirror
  of the builder planned for Lean), each checked by the mirror of the checker in
  `tools/cen22/deriv.py`: 12,788 derivations end with the constant `1`, 12 with `T - t₀`.

* `normal3b.py fix` (or `bug`): the builder in the order of `NahmDR/Norm22Defs.lean` (the four
  elimination steps first, then the gcd chain). Mode `bug` reproduces the rejected derivations
  of the first Lean run; mode `fix` is the corrected placement of the cofactors.
* `normal3c.py min` (or `16`): the same with the power of `T` that clears `W = 1/T` chosen per
  polynomial, as in `Norm22Defs.clearW`. This is the version checked in Lean
  (`Norm22.famAll_sum`, `famAll_prod`, `famAll_dual`): 12,788 derivations end with `1`, 12 with
  `T - t₀`.
* `curvechk.py` (run from `tools/cen22`): on the 32 curve fibres `E₀` is modulo `7` a nonzero
  constant times the curve of its family (`X + Y + 1`, `XY - 1`, `XY + X + Y`); in Lean,
  `Norm22Data.curveChk_ok`.

Coordinates (free parameters `a, f`; `π` is the first normal coordinate of least valuation):

| family | curve | parameters |
|---|---|---|
| sum (`f = b`) | `X = T`, `Y_c = -1 - T` | `d = 1 + 2f - a + πν₁`, `v = 1 + πν₂`, `ρ = πν₃`, `θ = πν₄` |
| product (`f = v`) | `X = T`, `Y_c = 1/T` | `b = 1 + af + πν₁`, `d = af² + πν₂`, `2aρ = 1 + πν₃`, `θ = πν₄` |
| dual sum (`f = v`) | `X = T - 1`, `Y_c = 1/T - 1` | `b = f(a - 1) - 1 + πν₁`, `d = 1 + f²(a - 1) + πν₂`, `2(a - 1)ρ = 1 + πν₃`, `θ = πν₄` |

For the dual sum the paper takes `a, b` as free parameters; the two systems of normal
coordinates differ by an invertible linear map modulo `7`, so the census is the same.

Output of 20 November 2026 (python-flint 0.9.0): all constant parts are `0`; 13 sum, 11 dual-sum
and 8 product fibres; with `Ψ₂, Ψ₃, Ψ₄`: 12,692 directions without support, 88 with one point,
20 with two points; with `Ψ₂, …, Ψ₅`: 12,788 without support, 12 with one point, none with two.
This is the table of Section 22.5.
