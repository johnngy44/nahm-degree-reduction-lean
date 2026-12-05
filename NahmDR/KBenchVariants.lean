import NahmDR.QPoly

/-!
# Representation variants for the kernel benchmarks (not part of the proof)

Unverified copies of the `QPoly` arithmetic with other data layouts, used only to measure where
the kernel spends its time:

* `ZPoly`: exponent lists, integer coefficients;
* `PZ`: exponents packed into one natural number (base 256), integer coefficients;
* `PQ`: packed exponents, rational coefficients;
* `mulB`: products summed in a balanced tree instead of a right fold.

The test polynomial is `(1 + x/2 + h/3 + B/5 + C/7)^6` (210 terms, as in `QPolyBench.lean`), or
`420^6` times it for the integer layouts.
-/

namespace NahmDR.KB

open NahmDR

/-! ## Exponent lists, integer coefficients -/

abbrev ZPoly := List (Mon × ℤ)

def zmerge : ℕ → ZPoly → ZPoly → ZPoly → ZPoly
  | 0, acc, p, q => acc.reverseAux (p ++ q)
  | _ + 1, acc, [], q => acc.reverseAux q
  | _ + 1, acc, p, [] => acc.reverseAux p
  | n + 1, acc, (m, c) :: p, (m', c') :: q =>
    match cmpMon m m' with
    | .gt => zmerge n ((m, c) :: acc) p ((m', c') :: q)
    | .lt => zmerge n ((m', c') :: acc) ((m, c) :: p) q
    | .eq =>
      if m = m' then
        if c + c' = 0 then zmerge n acc p q else zmerge n ((m, c + c') :: acc) p q
      else zmerge n ((m', c') :: (m, c) :: acc) p q

def zadd (p q : ZPoly) : ZPoly := zmerge (p.length + q.length) [] p q
def zmulTerm (m : Mon) (c : ℤ) (q : ZPoly) : ZPoly := q.map fun t => (mulMon m t.1, c * t.2)
def zmul (p q : ZPoly) : ZPoly := p.foldr (fun t acc => zadd (zmulTerm t.1 t.2 q) acc) []
def zconst (n : ℕ) (c : ℤ) : ZPoly := if c = 0 then [] else [(List.replicate n 0, c)]
def zvar (n i : ℕ) (c : ℤ) : ZPoly := [(List.replicate i 0 ++ 1 :: List.replicate (n - i - 1) 0, c)]
def zpow (n : ℕ) (p : ZPoly) : ℕ → ZPoly
  | 0 => zconst n 1
  | k + 1 => zmul (zpow n p k) p

def zlin : ZPoly :=
  zadd (zadd (zadd (zadd (zconst 4 420) (zvar 4 0 210)) (zvar 4 1 140)) (zvar 4 2 84)) (zvar 4 3 60)

def zP : ZPoly := zpow 4 zlin 6

/-! ## Packed exponents, integer coefficients -/

abbrev PZ := List (ℕ × ℤ)

def cmpN (m m' : ℕ) : Ordering := if m < m' then .lt else if m' < m then .gt else .eq

def pzmerge : ℕ → PZ → PZ → PZ → PZ
  | 0, acc, p, q => acc.reverseAux (p ++ q)
  | _ + 1, acc, [], q => acc.reverseAux q
  | _ + 1, acc, p, [] => acc.reverseAux p
  | n + 1, acc, (m, c) :: p, (m', c') :: q =>
    match cmpN m m' with
    | .gt => pzmerge n ((m, c) :: acc) p ((m', c') :: q)
    | .lt => pzmerge n ((m', c') :: acc) ((m, c) :: p) q
    | .eq =>
      if m = m' then
        if c + c' = 0 then pzmerge n acc p q else pzmerge n ((m, c + c') :: acc) p q
      else pzmerge n ((m', c') :: (m, c) :: acc) p q

def pzadd (p q : PZ) : PZ := pzmerge (p.length + q.length) [] p q
def pzmulTerm (m : ℕ) (c : ℤ) (q : PZ) : PZ := q.map fun t => (m + t.1, c * t.2)
def pzmul (p q : PZ) : PZ := p.foldr (fun t acc => pzadd (pzmulTerm t.1 t.2 q) acc) []
def pzpow (p : PZ) : ℕ → PZ
  | 0 => [(0, 1)]
  | k + 1 => pzmul (pzpow p k) p

def pairUp (f : PZ → PZ → PZ) : List PZ → List PZ
  | a :: b :: rest => f a b :: pairUp f rest
  | l => l

def sumTree : ℕ → List PZ → PZ
  | _, [] => []
  | _, [p] => p
  | 0, l => l.foldr pzadd []
  | n + 1, l => sumTree n (pairUp pzadd l)

def pzmulB (p q : PZ) : PZ := sumTree p.length (p.map fun t => pzmulTerm t.1 t.2 q)

def pzlin : PZ := [(16777216, 60), (65536, 84), (256, 140), (1, 210), (0, 420)]

def pzP : PZ := pzpow pzlin 6

/-! ## Packed exponents, rational coefficients -/

abbrev PQ := List (ℕ × ℚ)

def pqmerge : ℕ → PQ → PQ → PQ → PQ
  | 0, acc, p, q => acc.reverseAux (p ++ q)
  | _ + 1, acc, [], q => acc.reverseAux q
  | _ + 1, acc, p, [] => acc.reverseAux p
  | n + 1, acc, (m, c) :: p, (m', c') :: q =>
    match cmpN m m' with
    | .gt => pqmerge n ((m, c) :: acc) p ((m', c') :: q)
    | .lt => pqmerge n ((m', c') :: acc) ((m, c) :: p) q
    | .eq =>
      if m = m' then
        if c + c' = 0 then pqmerge n acc p q else pqmerge n ((m, c + c') :: acc) p q
      else pqmerge n ((m', c') :: (m, c) :: acc) p q

def pqadd (p q : PQ) : PQ := pqmerge (p.length + q.length) [] p q
def pqmulTerm (m : ℕ) (c : ℚ) (q : PQ) : PQ := q.map fun t => (m + t.1, c * t.2)
def pqmul (p q : PQ) : PQ := p.foldr (fun t acc => pqadd (pqmulTerm t.1 t.2 q) acc) []
def pqpow (p : PQ) : ℕ → PQ
  | 0 => [(0, 1)]
  | k + 1 => pqmul (pqpow p k) p

def pqlin : PQ := [(16777216, 1 / 7), (65536, 1 / 5), (256, 1 / 3), (1, 1 / 2), (0, 1)]

def pqP : PQ := pqpow pqlin 6

end NahmDR.KB
