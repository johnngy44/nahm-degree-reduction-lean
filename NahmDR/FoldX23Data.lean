import NahmDR.FoldX23Defs

/-!
# Section 23.9: a fold excludes the determinant-unit places (the computation)

One run of compiled code (`native_decide`) builds the 882 fold fibres `(a, b, d, 1, 2bρ, ρ)`,
`(a, b, d) ∈ M23`, `ρ = 1, …, 6`, of the leading census (`FoldX23Defs.lean`).
-/

namespace NahmDR

namespace FoldX23

theorem foldX23_ok : foldX23All = true := by native_decide

end FoldX23

end NahmDR
