module

public import DegreeTwo.Entropy.DefsAtom

@[expose] public section

/-! # The row inequality: the finite check (core Lean) -/

set_option maxRecDepth 100000

namespace DegreeTwo.Entropy

/-- Lower bounds of the logarithms of `PAST`. -/
def pastLog : List (List Int) := [
  [0, 3263457667, 33216830224, 157474495387, -16720025834, -26968943732, 31202414193, 112869006844,
    -12989287526, -80978085000, -26699926875],
  [-15993571885, -4929009920, 34795866599, 171362338162, -32119409910, -23978765714, 26416950362,
    115329074315, -18626870585, -84771280572, -126989746823],
  [-32247101393, -13189148810, 36372413549, 185059947675, -47759648869, -20997502213, 21608475706,
    117783104704, -24296416265, -88578919278, -238470357753],
  [-48769178987, -21518086273, 37946478910, 198572465144, -63648396787, -18025100231, 16776767860,
    120231127566, -29998289059, -92401111530, -363956563437],
  [-59729131089, -43816027776, 27765224736, 207976386186, -39764896707, -16847404507, 27904003532,
    145408757491, -27985839245, -78020064632, -361175291709],
  [-70810536089, -66622528856, 17479245479, 217292696738, -16438537593, -15671094118, 38908785156,
    169968011737, -25977431251, -63842903616, -358401734003],
  [-82016115943, -89961329939, 7086364309, 226523014171, 6356082467, -14496165809, 49793778609,
    193938538833, -23973048878, -49863928060, -355635847650],
  [-69002520120, -68541402113, 56132369323, 295367341979, 2336663704, -13519678293, 68650801691,
    232930926698, -16930497147, -30426787266, -322330792173],
  [-56156104684, -47570682406, 102884910757, 359775869295, -1698976005, -12544143374, 87158808707,
    270459795884, -9937196301, -11360256755, -290099304224],
  [-43472628663, -27030716037, 147548932282, 420285776646, -5750968118, -11569559196, 105330484788,
    306631045411, -2992462266, 7349532385, -258874328127],
  [-32183126425, -14341323491, 209217129394, 475272255595, -12281593247, -13040320567, 114139558711,
    333560348598, -1890572904, 7685029601, -179515574153],
  [-21019655540, -1810936055, 267302252336, 527392160009, -18855147951, -14513248263, 122871709975,
    359783440632, -789896366, 8020414297, -105994220582],
  [-9979433122, 10564381848, 322197907061, 576929621124, -25472200369, -15988348677, 131528270367,
    385336417192, 309570017, 8355686548, -37510030373]]

/-- Binomial coefficients. -/
def pascal : List (List Nat) := [
  [1],
  [1, 1],
  [1, 2, 1],
  [1, 3, 3, 1],
  [1, 4, 6, 4, 1],
  [1, 5, 10, 10, 5, 1],
  [1, 6, 15, 20, 15, 6, 1],
  [1, 7, 21, 35, 35, 21, 7, 1],
  [1, 8, 28, 56, 70, 56, 28, 8, 1],
  [1, 9, 36, 84, 126, 126, 84, 36, 9, 1],
  [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1],
  [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1],
  [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1]]

/-- The binomial coefficient, read from the table. -/
def pasc (n k : Nat) : Nat := (pascal.getD n []).getD k 0

/-- Sum of `f 0, ..., f (n - 1)`. -/
def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumN f n + f n

/-- The number of labels outside a mask. -/
def fr (m : Nat) : Nat :=
  cond (m.testBit 0) 0 1 +
    (cond (m.testBit 1) 0 1 + (cond (m.testBit 2) 0 1 + cond (m.testBit 3) 0 1))

/-- The mask has two labels. -/
def two (m : Nat) : Bool := Nat.beq (fr m) 2

/-- The state index, for a row of type 0 (`q = false`) or with donors. -/
def ix (q : Bool) (m u : Nat) : Nat :=
  cond q (cond (Nat.beq u 0) (4 + m) (cond (Nat.beq u 1) (8 + m) 11)) m

/-- `log c - g (c - 1)` at the rank `r`, past state `h`, full state `k`. -/
def pastTerm (k h r : Nat) : Int :=
  (pastLog.getD r []).getD (h-1) 0 -
    (Int.ofNat ((WEIGHT.getD r []).getD (k-1) 0) *
      (Int.ofNat ((PAST.getD r []).getD (h-1) 0) - Int.ofNat UNIT) + Int.ofNat UNIT - 1) /
      Int.ofNat UNIT

/-- The sum over the ranks, with `n` active contacts of which `e` are earlier. -/
def leaf (q : Bool) (k n acc u e : Nat) : Int :=
  Cover.force (ix q (fr acc) u) fun h =>
    sumN (fun i => Int.ofNat (rankProb (e+i) * pasc (12-n) i) * pastTerm k h (e+i)) (13-n)

/-- The sum over the subsets of the contacts listed by their masks. -/
def tree (φ : Nat → Nat → Nat → Int) : List Nat → Nat → Nat → Nat → Int
  | [], acc, u, e => φ acc u e
  | m :: l, acc, u, e => tree φ l acc u e +
      Cover.force (Nat.lor acc m) fun acc' => Cover.force (u + cond (two m) 1 0) fun u' =>
        tree φ l acc' u' (e+1)

/-- The union of the masks. -/
def accOf : List Nat → Nat
  | [] => 0
  | m :: l => Nat.lor m (accOf l)

/-- The number of masks with two labels. -/
def hitOf : List Nat → Nat
  | [] => 0
  | m :: l => cond (two m) 1 0 + hitOf l

/-- The number of contacts of the label `a`. -/
def cntOf (a : Nat) : List Nat → Nat
  | [] => 0
  | m :: l => cond (m.testBit a) 1 0 + cntOf a l

/-- The number of labels with two contacts. -/
def twices (l : List Nat) : Nat :=
  cond (Nat.beq (cntOf 0 l) 2) 1 0 + (cond (Nat.beq (cntOf 1 l) 2) 1 0 +
    (cond (Nat.beq (cntOf 2 l) 2) 1 0 + cond (Nat.beq (cntOf 3 l) 2) 1 0))

/-- The charges left at a row: `Layout.rowBias`. -/
def biasOf (q : Bool) (m u t : Nat) : Int :=
  cond q (pRow (m+4) u + Int.ofNat t * pTwice (m+4))
    (pTot m + Int.ofNat t * pTwice m +
      ((4 - Int.ofNat m) * pDon m 0 + (Int.ofNat m - 1) * pDon m 1 + pDon m 2))

/-- The row inequality for the active contacts with the masks `l`. -/
def rowOK (q : Bool) (l : List Nat) : Bool :=
  Cover.force (fr (accOf l)) fun m => Cover.force (hitOf l) fun u =>
    Nat.beq m 0 ||
      decide (-(RR * 10000) ≤ tree (leaf q (ix q m u) l.length) l 0 0 0 +
      RR * biasOf q m u (twices l))

/-- All lists with at most the given numbers of copies. -/
def allL : List (Nat × Nat) → (List Nat → Bool) → Bool
  | [], p => p []
  | (w, b) :: t, p => (List.range (b+1)).all fun n => allL t fun l => p (List.replicate n w ++ l)

/-- The masks that occur in a row of type `q` and their multiplicities. -/
def slotsOf (q : Nat) : List (Nat × Nat) :=
  match q with
  | 0 => [(1, 2), (2, 2), (4, 2), (8, 2)]
  | 2 => [(3, 1), (5, 1), (2, 1), (4, 1), (8, 2)]
  | _ => [(3, 1), (5, 1), (6, 1), (8, 2)]

theorem rows0 : allL (slotsOf 0) (rowOK false) = true := by decide +kernel
theorem rows2 : allL (slotsOf 2) (rowOK true) = true := by decide +kernel
theorem rows3 : allL (slotsOf 3) (rowOK true) = true := by decide +kernel

theorem pasc_eq : ∀ n < 13, ∀ k < 14, pasc n k = binom n k := by decide +kernel

theorem pastLog_ok : ((List.range 13).all fun r => (List.range 11).all fun k =>
    decide ((pastLog.getD r []).getD k 0 ≤ logLo 19 ((PAST.getD r []).getD k 0) UNIT) &&
      Nat.blt 0 ((PAST.getD r []).getD k 0)) = true := by decide +kernel

end DegreeTwo.Entropy
