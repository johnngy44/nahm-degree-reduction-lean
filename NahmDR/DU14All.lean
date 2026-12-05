import NahmDR.DU14
import NahmDR.DU14K01
import NahmDR.DU14K02
import NahmDR.DU14K03
import NahmDR.DU14K04
import NahmDR.DU14K05
import NahmDR.DU14K06
import NahmDR.DU14K07
import NahmDR.DU14K08
import NahmDR.DU14K09
import NahmDR.DU14K10
import NahmDR.DU14K11
import NahmDR.DU14K12
import NahmDR.DU14K13
import NahmDR.DU14K14
import NahmDR.DU14K15
import NahmDR.DU14K16
import NahmDR.DU14K17
import NahmDR.DU14K18
import NahmDR.DU14K19
import NahmDR.DU14K20

/-!
# The determinant-unit census over all regular residues (Proposition 14.13)

`census_all`: the twenty chunks of five residues cover the list `regs` of the regular matrix
residues; `matOK_regular`: every regular residue passes.
-/

namespace NahmDR.DU14

theorem census_all : chunkOK regs = true := by
  rw [← List.take_append_drop 5 (regs), chunkOK_append, du_k01, Bool.true_and,
    ← List.take_append_drop 5 (regs.drop 5), chunkOK_append, du_k02, Bool.true_and,
    ← List.take_append_drop 5 ((regs.drop 5).drop 5), chunkOK_append, du_k03, Bool.true_and,
    ← List.take_append_drop 5 (((regs.drop 5).drop 5).drop 5), chunkOK_append, du_k04, Bool.true_and,
    ← List.take_append_drop 5 ((((regs.drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k05, Bool.true_and,
    ← List.take_append_drop 5 (((((regs.drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k06, Bool.true_and,
    ← List.take_append_drop 5 ((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k07, Bool.true_and,
    ← List.take_append_drop 5 (((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k08, Bool.true_and,
    ← List.take_append_drop 5 ((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k09, Bool.true_and,
    ← List.take_append_drop 5 (((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k10, Bool.true_and,
    ← List.take_append_drop 5 ((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k11, Bool.true_and,
    ← List.take_append_drop 5 (((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k12, Bool.true_and,
    ← List.take_append_drop 5 ((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k13, Bool.true_and,
    ← List.take_append_drop 5 (((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k14, Bool.true_and,
    ← List.take_append_drop 5 ((((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k15, Bool.true_and,
    ← List.take_append_drop 5 (((((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k16, Bool.true_and,
    ← List.take_append_drop 5 ((((((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k17, Bool.true_and,
    ← List.take_append_drop 5 (((((((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k18, Bool.true_and,
    ← List.take_append_drop 5 ((((((((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5), chunkOK_append, du_k19, Bool.true_and]
  exact du_k20

theorem matOK_regular {a0 b0 d0 : ℕ} (ha : a0 < 7) (hb : b0 < 7) (hd : d0 < 7)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true) :
    matOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true :=
  matOK_of_chunk ha hb hd hreg census_all

end NahmDR.DU14
