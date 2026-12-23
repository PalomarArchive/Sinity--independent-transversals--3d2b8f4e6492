module

@[expose] public section
/-!
# Certified lower bounds for logarithms: the computation

`logLo t a b` is a lower bound for `10^12 * log (a / b)`, computed with integers and `t` terms of
the series; `t = 19` is `loglo` of `fluxend/check.py`. Core Lean only; the proof is in
`LogCert.lean`.
-/

namespace DegreeTwo.Entropy

/-- The scale of the table of logarithms. -/
def UNIT : Nat := 10 ^ 12

/-- The scale of the terms of the series. -/
def INNER : Nat := 10 ^ 20

/-- `k` terms of the series, starting at the exponent `j` with the power `p`. -/
def seriesGo (a2 b2 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, j, p => 2 * (p / j) + seriesGo a2 b2 k (j + 2) (p * a2 / b2)

/-- A lower bound for `INNER * log ((b + a) / (b - a))`, with `t` terms. -/
def series (t a b : Nat) : Nat := seriesGo (a * a) (b * b) t 1 (INNER * a / b)

/-- `series 19 1 3` -/
def LOG2 : Nat := 69314718055994530928

/-- The bound after scaling: `b ≤ 2 a` and `e` counts the powers of two removed. -/
def logLoAt (t a b : Nat) (e : Int) : Int :=
  if a < b then
    (series t (2 * a - b) (2 * a + b) + (e - 1) * (LOG2 + if e - 1 < 0 then 100 else 0)) *
      UNIT / INNER
  else (series t (a - b) (a + b) + e * (LOG2 + if e < 0 then 100 else 0)) * UNIT / INNER

/-- The lower bound of `UNIT * log (a / b)` from `t` terms of the series. -/
def logLo (t a b : Nat) : Int :=
  let la := a.log2
  let lb := b.log2
  if lb ≤ la then logLoAt t a (b * 2 ^ (la - lb)) ((la - lb : Nat) : Int)
  else logLoAt t (a * 2 ^ (lb - la)) b (-((lb - la : Nat) : Int))

end DegreeTwo.Entropy
