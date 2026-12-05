# tools/cen14j

Python mirrors of two compiled checks of row `U0.int` (Section 14 of arXiv:2611.12868).

* `j5.py`: the jet ring `J5` of `NahmDR/Jet14.lean` (second-order jets in five symbols over
  `ℤ/343`), used by `nchk.py`.
* `nchk.py`: `Cen14N.nChk` at the twelve non-Eisenstein rational centres of `Cen14N.nonEnts`
  (lift `H = (7 - m₀) % 7`): the lift is a unit, `1 + X₀` and `1 + Y₀` are invertible, `x₀⁶ - 1`,
  `y₀⁶ - 1`, `(1 - x₀)⁶ - 1`, `(1 - y₀)⁶ - 1` vanish modulo `7`, the Eisenstein quantity
  `b(aξₓ + bξᵧ - ξ₁ₓ) - H(bξₓ + dξᵧ - ξ₁ᵧ)` vanishes modulo `49` at every second digit vector, and
  the centre conditions `cChk` hold. Prints `ALL OK`.
* `bridge.py PATH/TO/NahmDR`: `Cen14N.bridge_ok`, read from the Lean sources as text: every
  non-Eisenstein flag of `Cen14J.mats` is an entry of `nonEnts`, every kill at a rational centre an
  entry of `Cen14.ratEnts` with `H = (7 - m₀) % 7`, every kill at a quadratic centre an entry of
  `Cen14Q.qEnts` with `(h₀, h₁) = (m₀, m₁)`. Prints `bad 0` and the numbers of entries used
  (all 54 rational and all 234 quadratic entries).
