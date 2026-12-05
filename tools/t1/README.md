# tools/t1

The scripts behind `NahmDR/T1Defs.lean`, `T1Lit5.lean` and the checks `T1Data4.lean`,
`T1Data5a.lean` … `T1Data5e.lean`, `T1Lit5Data.lean`: the transport of the coefficients under the
move `T₁` of Proposition 19.1,

`a' = (a - 1)/a`, `b' = -b/a`, `d' = (ad - b²)/a`, `B' = 1/2 - B/a`, `C' = C - bB/a`,
`X' = -1 - 1/X`, `Y' = Y`,

with `Ψⱼ' = (-1/(aX))^{3j} Ψⱼ` for `2 ≤ j ≤ 5` and `Ψ₁' = -(aX)⁻³ Ψ₁ + D'³ (1/24 - B²/(2a))`.

All scripts need `univ5all.pkl`, the universal `Ψ₁, …, Ψ₅` in the 30 variables of
`Univ5Defs.lean`, written by `tools/univ5/univ5_all.py`. It is read with every pickle class
lookup refused (`safe_load.py`).

* `qmirror.py`: a line-by-line Python mirror of the `QPoly` operations used by the checks
  (`add` as a merge, `mul` as a right fold of `mulTerm`, Horner substitution `substVar`, `substAll`,
  `evalPQ`, `normalize`), with counters of the elementary steps.
* `t1ref.py J`: the checks `t1Chk1`, `t1Chk J` of `T1Defs.lean` in the mirror, on the universal
  `Ψ_J` (`J ≤ 4`); `t1ref.py 5 5` runs `t1Chk 5` on each of the 409 classes of terms of `Ψ₅` with
  equal exponents of the `Y`-side variables `19, …, 29` (all pass) and packs the classes into
  five parts of equal work (`parts5.json`). Set `UNIV5ALL` to the path of the pickle.
  Steps (merges plus monomial products): `J = 1, 2, 3, 4`: `1.1·10⁴`, `2.0·10⁵`, `2.8·10⁶`,
  `2.6·10⁷`; `J = 5`: `1.7·10⁸`, five parts of `3.3·10⁷`.
* `gen_lit5.py parts5.json ../../NahmDR/T1Lit5.lean univ5all.pkl`: writes the five parts of `Ψ₅`
  as string literals in the format of `BPPsi.lean`.
* `check_lit5.py ../../NahmDR/T1Lit5.lean univ5all.pkl`: a Python mirror of `BP.parsePoly` on the
  generated file; the parts together are exactly `Ψ₅`.

Run everything with `python3 -I` from this folder.
