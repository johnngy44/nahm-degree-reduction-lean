import Mathlib

/-!
# The twenty-nine terminal rows (Table 6)

Table 6 of arXiv:2611.12868 (version of 8 November 2026), pp. 156–157: each row has a cap on
`[K : ℚ]`, the highest coefficient order it uses, and whether it uses the initial bound
`[K : ℚ] ≤ 24` (column D24). The theorems below are the counts stated in the paper, checked by
`decide`. They pin the table down; the row statements themselves are not yet formalized
(see BLUEPRINT.md).

STATUS: not yet compiled.
-/

namespace NahmDR

/-- The rows of Table 6. `neg` stands for the paper's `neg→n` (reciprocal canonical chart). -/
inductive Row
  | E0
  | E1a_T | E1a_H | E1a_E1
  | E1b_u_int | E1b_u_pole | E1b_u_tpole
  | E1b_n_int | E1b_n_pole | E1b_n_tpole_int | E1b_n_tpole_Rpole
  | E1b_n_tpole_JKpole_nonbalanced | E1b_n_tpole_JKpole_balanced
  | E1b_neg_n_int | E1b_neg_n_pole | E1b_neg_n_tpole_int | E1b_neg_n_tpole_Rpole
  | E1b_neg_n_tpole_JK_nonbalanced | E1b_neg_n_tpole_JK_balanced
  | R3_int | R3_pole
  | U0_int | U0_spole
  | U1_simple_int | U1_repeated_int | U1_bzero_int
  | R1_int | R1_pole
  | R2
  deriving DecidableEq, Fintype, Repr

namespace Row

/-- The cap on `[K : ℚ]` in each row (Table 6, column "Cap"). -/
def cap : Row → ℕ
  | E0 => 3
  | E1a_T => 4 | E1a_H => 4 | E1a_E1 => 1
  | E1b_u_int => 4 | E1b_u_pole => 4 | E1b_u_tpole => 4
  | E1b_n_int => 4 | E1b_n_pole => 2 | E1b_n_tpole_int => 4 | E1b_n_tpole_Rpole => 4
  | E1b_n_tpole_JKpole_nonbalanced => 4 | E1b_n_tpole_JKpole_balanced => 4
  | E1b_neg_n_int => 4 | E1b_neg_n_pole => 2 | E1b_neg_n_tpole_int => 4
  | E1b_neg_n_tpole_Rpole => 4
  | E1b_neg_n_tpole_JK_nonbalanced => 4 | E1b_neg_n_tpole_JK_balanced => 4
  | R3_int => 2 | R3_pole => 2
  | U0_int => 4 | U0_spole => 4
  | U1_simple_int => 4 | U1_repeated_int => 4 | U1_bzero_int => 4
  | R1_int => 4 | R1_pole => 4
  | R2 => 3

/-- The highest coefficient order `j` of `λ_j` used by each row (Table 6, column "Order"). -/
def order : Row → ℕ
  | U0_spole => 5
  | R1_pole => 5
  | _ => 4

/-- Whether the row uses the initial degree bound `[K : ℚ] ≤ 24` (Table 6, column "D24"). -/
def usesD24 : Row → Bool
  | E1b_u_tpole => true
  | E1b_n_int => true | E1b_n_tpole_int => true | E1b_n_tpole_Rpole => true
  | E1b_n_tpole_JKpole_nonbalanced => true | E1b_n_tpole_JKpole_balanced => true
  | E1b_neg_n_int => true | E1b_neg_n_tpole_int => true | E1b_neg_n_tpole_Rpole => true
  | E1b_neg_n_tpole_JK_nonbalanced => true | E1b_neg_n_tpole_JK_balanced => true
  | R3_int => true | R3_pole => true
  | R1_int => true | R1_pole => true
  | _ => false

end Row

open Row

/-- Table 6 has twenty-nine rows. -/
theorem card_rows : Fintype.card Row = 29 := by decide

/-- Every cap is at most four (the conclusion of Section 25). -/
theorem cap_le_four : ∀ r : Row, r.cap ≤ 4 := by decide

/-- Caps 4, 3, 2, 1 occur in 22, 2, 4 and 1 rows. -/
theorem cap_counts :
    (Finset.univ.filter fun r : Row => r.cap = 4).card = 22 ∧
    (Finset.univ.filter fun r : Row => r.cap = 3).card = 2 ∧
    (Finset.univ.filter fun r : Row => r.cap = 2).card = 4 ∧
    (Finset.univ.filter fun r : Row => r.cap = 1).card = 1 := by decide

/-- The fifth coefficient is used only by `U0.spole` and `R1.pole`. -/
theorem order_five_rows :
    (Finset.univ.filter fun r : Row => r.order = 5) = {U0_spole, R1_pole} := by decide

/-- Fifteen rows use the initial degree bound. -/
theorem d24_count : (Finset.univ.filter fun r : Row => r.usesD24 = true).card = 15 := by decide

end NahmDR
