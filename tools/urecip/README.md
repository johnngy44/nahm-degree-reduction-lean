# tools/urecip

The script behind `NahmDR/RecipDefs.lean`, `RecipData.lean`, `Recip.lean` and `RowNeg.lean`
(the canonical reciprocity, row `E1b.neg->n.pole`).

`recip_check.py` (python-flint; needs `univ.pkl` and `univ_names.pkl` from
`tools/uflat/univ_psi.py`): on the chart `u = 1 + X`, `ub = 1 - x`, `w = 1 + Y`, `wb = 1 - y`,
`h`, `hb = 1/h`, `τ`, `B`, `C` (relations `u·ub = 1`, `w·wb = 1`, `h·hb = 1`), the universal
`Ψ_j` of the transformed datum

    h* = 1/h,  τ* = 1 + (1 - τ)/h²,  B* = 1/2 + (B - 1/2)/h,
    C* = (τ - 1)(B - 1/2)/h² + C/h + 1/2 - 1/(2h),  X* = -y,  Y* = -x

equals `((1 - x)(1 - y)/h²)^{3j} Ψ_j` for `j = 2, 3, 4`, and
`((1 - x)(1 - y)/h²)³ (Ψ₁ - κ D³)` for `j = 1`, with
`8h²κ = -4B²τ + 4B² - 8BCh + 4Bh + 4Bτ - 4B + 4Ch + 2h² - 2h - τ + 1`.
The script prints `diff 0` for `j = 1, 2, 3, 4`.

Run with `python3 -I recip_check.py` in the folder with `univ.pkl` (add `-v` for the sizes
during the substitution of `Ψ₄`).
