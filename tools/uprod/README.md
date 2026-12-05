# tools/uprod

The script behind `NahmDR/UnivProdDefs.lean`, `UnivProdData.lean` and `UProd.lean` (the product
curve class `(τ, C/B, r/B²) ≡ (1, -1, 4) mod 7`).

`prod_check.py` (python-flint; needs `univ.pkl` from `tools/uflat/univ_psi.py`): on the product
chart `W = 1/X`, `δ = τ - (1+h)²`, `e = 1/B`, `σ = C/B + 1 + h`, the polynomial
`e^{j+1}Ψ_j + X^{3j} L_j(δ, -eh, σ; W)` has only `flatOK` terms for `j = 2, 3, 4`, where `L_j` is
the linear part of the flat chart. Run with `python3 -I prod_check.py` in the folder with `univ.pkl`.
