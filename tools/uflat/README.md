# tools/uflat

Scripts behind `NahmDR/UnivDefs.lean`, `UnivData.lean` and `UFlat.lean` (the flat curve class
`(τ, C/B, r/B²) ≡ (0, 1, 0) mod 7`). Run each with `python3 -I <script>` from any scratch folder.

| script | what it checks | needs |
|---|---|---|
| `univ_psi.py` | the universal `Ψ_j`, `j ≤ 4`: `7`-integral, `deg_{B,C} ≤ j + 1`; writes `univ.pkl` | python-flint |
| `flat_check.py` | `flatChk`: after `e`-homogenization and the flat substitutions, `Ψ_j - L_j` has only `flatOK` terms | python-flint, `univ.pkl` |
| `lred_check.py` | `L_j = X(1+X)^{5j-1} L̃_j` | sympy |
| `adj_check.py` | `det L̃ = X²(X-1)(X+1)/576` and the adjugate | sympy |
| `redchk_sim.py` | `UFlat.redChk` with the exact `QPoly` algorithms | — |

`fpsi.py` is the python-flint port of the `Ψ` formulas used by `univ_psi.py`. The pickles hold only
integers, tuples and dicts, and `flat_check.py` loads them with an unpickler that refuses every
class.
