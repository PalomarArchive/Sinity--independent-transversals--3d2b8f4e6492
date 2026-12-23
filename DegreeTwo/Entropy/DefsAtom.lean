module

public import DegreeTwo.Entropy.Defs

@[expose] public section

/-! # The value of an atom (core Lean): a port of `atom` in `fluxend/check.py` -/

namespace DegreeTwo.Entropy
open DegreeTwo.Cover (force force_eq)

/-- The digit of `W` at bit `b * i`, `b` bits wide. -/
def dig (W b i : Nat) : Nat := Nat.shiftRight W (b * i) % Nat.pow 2 b

/-- The sum of the entries of `l` weighted by the digits of `W` in base 256. -/
def dot : List Nat → Nat → Nat
  | [], _ => 0
  | g :: l, W => W % 256 * g + force (W / 256) (dot l)

/-- The weight received (`i = k`) or given (`j = k`) at the rank `r`, times `6 C`. -/
def flow (recv : Bool) (C k mv r : Nat) : List (Nat × Nat × List Nat × List Nat × List Nat) → Nat
  | [] => 0
  | (i, j, d, _, _) :: l =>
    cond (Nat.beq (cond recv i j) k) (C * dig mv 6 (cond recv j i) * d.getD r 0) 0 +
      flow recv C k mv r l

/-- Six times the linear terms subtracted for the interior volumes. -/
def taxOf (k mv r : Nat) : List (Nat × Nat × List Nat × List Nat × List Nat) → Int
  | [] => 0
  | (i, j, _, a, b) :: l =>
    cond (Nat.beq i k) (Int.ofNat (dig mv 6 j * a.getD r 0)) 0 -
      cond (Nat.beq j k) (Int.ofNat (dig mv 6 i * b.getD r 0)) 0
      + taxOf k mv r l

/-- The minimum of `c` and the values at the other vertices of the simplex of exterior volumes. -/
def vertices (t num den C k cap r : Nat) : List (Nat × Nat × List Nat × List Nat × List Nat) → Int →
    Int
  | [], c => c
  | (i, j, d, a, b) :: l, c =>
    vertices t num den C k cap r l
      (cond (Nat.beq i k)
        (min c (logLo t (num + 6 * C * cap * d.getD r 0) den - Int.ofNat (cap * a.getD r 0)))
        (cond (Nat.beq j k)
          (min c (logLo t (num - 6 * C * cap * d.getD r 0) den + Int.ofNat (cap * b.getD r 0))) c))

/-- The term of the rank `r`, without its probability. -/
def rankVal (t W C k mv cap r : Nat) : Int :=
  force (6 * dot (WEIGHT.getD r []) W + flow true C k mv r TRANSFERS -
    flow false C k mv r TRANSFERS) fun num =>
    force (12 * C * UNIT) fun den =>
      cond (Nat.beq cap 0) (logLo t num den)
        (vertices t num den C k cap r TRANSFERS (logLo t num den))
        + Int.ofNat UNIT - Int.ofNat ((WEIGHT.getD r []).getD (k-1) 0) -
          (taxOf k mv r TRANSFERS + 5) / 6

/-- Pascal's triangle. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

/-- `RR / (13 * C(12, r))` -/
def rankProb (r : Nat) : Nat :=
  [332640, 27720, 5040, 1512, 672, 420, 360, 420, 672, 1512, 5040, 27720, 332640].getD r 0

/-- Sum over the ranks below `r`. -/
def atomGo (t n e W C k mv cap : Nat) : Nat → Int
  | 0 => 0
  | r+1 => atomGo t n e W C k mv cap r +
      cond (Nat.ble e r && Nat.ble (r - e) (13 - n))
        (Int.ofNat (rankProb r * binom (13 - n) (r - e)) * rankVal t W C k mv cap r) 0

/-- `atom` of the checker, with `t` terms in the logarithm series. `W` packs the cell: digit `k - 1`
in base 256 is the number of fillings of state `k`, digit 11 the number of those with the root
selected. -/
def atomVal (t n e W k mv cap : Nat) : Int :=
  force (W % Nat.pow 256 11) fun H => force (W / Nat.pow 256 11) fun C =>
    atomGo t n e H C k mv cap 13

/-- The value of a packed key (`akey`). -/
def atomKey (t key : Nat) : Int :=
  force (key % Nat.pow 2 96) fun W => force (key / Nat.pow 2 96) fun q =>
    force (q % 16) fun k => force (q / 16 % 4) fun cap => force (q / 64 % 8) fun n =>
      force (q / 512 % 8) fun e =>
      force (q / 4096) fun mv => atomVal t n e W k mv cap

/-- The number of terms of the logarithm series used for the atoms. -/
def TERMS : Nat := 3

/-- The atom of a key, with `TERMS` terms of the logarithm series. -/
def atomQ : Nat → Int := atomKey TERMS

/-- An entry of the atom table is a lower bound. -/
def atomOK (key : Nat) (v : Int) : Bool := decide (v ≤ atomQ key)

end DegreeTwo.Entropy
