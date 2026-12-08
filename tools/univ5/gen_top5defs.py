# Generates NahmDR/Top5Defs.lean: the parts of shift degree j+1 and j of the universal Psi_j (j <= 5),
# as text tables, from univ5all.pkl (written by univ5_all.py).
# Run: python3 -I gen_top5defs.py univ5all.pkl ../../NahmDR/Top5Defs.lean
# Each line of a table is one term:  num den  v1 e1  v2 e2 ...   (coefficient num/den, variables v_i^e_i).
import pickle,sys
from fractions import Fraction as F
class R(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
src=sys.argv[1]; out=sys.argv[2]
P=R(open(src,'rb')).load()
def part(j,i):
    return sorted(((m,F(p,q)) for m,(p,q) in P[j].items() if m[6]+m[7]==i),reverse=True)
def line(m,c):
    return f"{c.numerator} {c.denominator} "+" ".join(f"{i} {e}" for i,e in enumerate(m) if e)
def lit(name,doc,terms):
    return f"/-- {doc} -/\ndef {name} : String := \"\n"+"\n".join(line(m,c) for m,c in terms)+"\n\""
head='''import NahmDR.Top5

/-!
# The two leading shift parts of the universal `Ψ₁, …, Ψ₅`: tables

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 22.4 and
22.5. On the shift chart the equation of order `j` is `θ^{j+1} Ψⱼ`, and only its parts of shift
degree `j + 1` (the leading form) and `j` (the first normal term) enter the leading and the
normal census; the other parts are of order `θ²`.

This file lists these two parts of the universal `Ψⱼ` of `Univ5Defs.lean` for `j ≤ 5`
(`topSⱼ`: %s terms; `subSⱼ`: %s terms). Each table is a string, one term
per line, in the form

  `num den v₁ e₁ v₂ e₂ …`     for the term `(num/den) · ∏ x_{vᵢ}^{eᵢ}`,

read by `polyOf`. (List literals of this size are too slow to elaborate.) The tables were written
by `tools/univ5/gen_top5defs.py`. Neither the tables nor the reader are trusted: `partChk`
compares the polynomials read from them with the calculator's output, and `Top5Data.lean` runs it.

Further checks on the same output:
* `int1Chk`: `Ψ₁` is `7`-integral of shift degree at most `2`;
* `den5Chk`: `7c` is `7`-integral for every coefficient `c` of `Ψ₅`.
-/

namespace NahmDR

namespace Top5

open Calc QPoly Univ Univ5

/-! ## Reading a table

The reader is a single left fold over the characters, so that it runs in constant stack space. -/

/-- The state of the reader: the sign and digits of the number being read, the integers of the
current line (in reverse) and the finished lines (in reverse). -/
structure RState where
  neg : Bool
  n : ℕ
  has : Bool
  ints : List ℤ
  lines : List (List ℤ)

/-- End the number being read, if any. -/
def RState.flush (s : RState) : RState :=
  if s.has then
    ⟨false, 0, false, (if s.neg then -((s.n : ℕ) : ℤ) else ((s.n : ℕ) : ℤ)) :: s.ints, s.lines⟩
  else ⟨false, 0, false, s.ints, s.lines⟩

/-- Read one character: a digit, a sign, the end of a line, or a separator. -/
def RState.step (s : RState) (c : Char) : RState :=
  if c.isDigit then ⟨s.neg, 10 * s.n + (c.toNat - 48), true, s.ints, s.lines⟩
  else if c == '-' then ⟨true, s.n, s.has, s.ints, s.lines⟩
  else if c == '\\n' then
    let t := s.flush
    ⟨false, 0, false, [], t.ints.reverse :: t.lines⟩
  else s.flush

/-- The lines of a table, each as its list of integers. -/
def readInts (s : String) : List (List ℤ) :=
  let t := (s.foldl RState.step ⟨false, 0, false, [], []⟩).flush
  (t.ints.reverse :: t.lines).reverse

/-- `[v₁, e₁, v₂, e₂, …]` as `(variable, exponent)` pairs. -/
def pairsOf : List ℤ → List (ℕ × ℕ)
  | v :: e :: l => (v.toNat, e.toNat) :: pairsOf l
  | _ => []

/-- The monomial of the 30 variables with the given `(variable, exponent)` pairs. -/
def monOf (l : List (ℕ × ℕ)) : Mon := (List.range nv5).map fun i => (List.lookup i l).getD 0

/-- The term of one line `num den v₁ e₁ …` (no term for an empty line). -/
def termOf : List ℤ → Option (Mon × ℚ)
  | num :: den :: l => some (monOf (pairsOf l), (num : ℚ) / (den : ℚ))
  | _ => none

/-- The polynomial of a table, in normal form. -/
def polyOf (s : String) : QPoly := normalize ((readInts s).filterMap termOf)

/-! ## The tables -/

'''
tail='''
/-- `[_, top₁, …, top₅]`: the part of shift degree `j + 1` of `Ψⱼ`. -/
def tops : List QPoly :=
  [[], polyOf topS1, polyOf topS2, polyOf topS3, polyOf topS4, polyOf topS5]

/-- `[_, sub₁, …, sub₅]`: the part of shift degree `j` of `Ψⱼ`. -/
def subs : List QPoly :=
  [[], polyOf subS1, polyOf subS2, polyOf subS3, polyOf subS4, polyOf subS5]

/-- The reader finds the expected numbers of terms. This is only a quick test of the tables and
the reader; the check that matters is `partChk`. -/
theorem tables_len :
    tops.map List.length = [0, %s] ∧
      subs.map List.length = [0, %s] := by
  native_decide

/-! ## The checks -/

/-- The parts of shift degree `j + 1` and `j` of `Ψⱼ` are `tops`, `subs` (`j = 1, …, 5`). -/
def partChk (P : List QPoly) : Bool :=
  [1, 2, 3, 4, 5].all fun j =>
    decide (sub (sPart (j + 1) (get P j)) (get tops j) = []) &&
      decide (sub (sPart j (get P j)) (get subs j) = [])

/-- `Ψ₁` is `7`-integral of shift degree at most `2`. -/
def int1Chk (P : List QPoly) : Bool :=
  (get P 1).all fun t => decide (¬ 7 ∣ t.2.den) && decide (sdeg t.1 ≤ 2)

/-- `7c` is `7`-integral for every coefficient `c` of `Ψ₅`. -/
def den5Chk (P : List QPoly) : Bool :=
  (get P 5).all fun t => decide (¬ 7 ∣ (7 * t.2).den)

end Top5

end NahmDR
'''
tn=[len(part(j,j+1)) for j in range(1,6)]; sn=[len(part(j,j)) for j in range(1,6)]
body=[]
for j in range(1,6):
    body.append(lit(f"topS{j}",f"The part of shift degree `{j+1}` of `Ψ_{j}` ({tn[j-1]} terms).",part(j,j+1)))
    body.append(lit(f"subS{j}",f"The part of shift degree `{j}` of `Ψ_{j}` ({sn[j-1]} terms).",part(j,j)))
txt=head%(", ".join(map(str,tn)),", ".join(map(str,sn)))+"\n\n".join(body)+"\n"+tail%(", ".join(map(str,tn)),", ".join(map(str,sn)))
open(out,'w',encoding='utf-8',newline='\n').write(txt)
print(tn,sn,len(txt))
assert all(q%7 for m,(p,q) in P[1].items()) and all(m[6]+m[7]<=2 for m in P[1])
assert all((F(p,q)*7).denominator%7 for m,(p,q) in P[5].items())
