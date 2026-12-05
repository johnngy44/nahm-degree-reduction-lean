# tools/r1int

python-flint checks for the integral zero-cubic rows (Section 15 of arXiv:2611.12868).

* `m4int.py`: Lemma 15.9. `M4 - 36 z³ (1 + z)² w² q²` has 1488 terms, each of which contains `w³`,
  `t`, `ε` or `S`, or has a coefficient divisible by 7 (`NahmDR/M24IntDefs.lean`, `M24.chk3_ok`).
* `chart2.py`: `h⁶ Ψ₂ = (5/16) q⁴ + D q² K̃₂₁ + D² K̃₂₂ + D³ K̃₂₃ + D⁴ K̃₂₄ + …` with `K̃₂ₘ` of order
  `1, 2, 1, 0` in `a, b - 1, d` (`NahmDR/Int24Defs.lean`, `Cusp24.allChk2_ok`).
