module

public import DegreeTwo.Entropy.Data.Prices
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Deletion fees: the pairings and the finite checks

The slots of a deleted block are numbered; `bd` lists, for each slot, the mask of the labels it
blocks. A set of active slots is a mask `m`. The lists `fees2`, `fees3`, `feesC` give the pairings
of the slots with their weights, already averaged over the symmetries. The theorems compare them
with the fees in the price table, for every mask.
-/

namespace DegreeTwo.Entropy

/-- No pair of `π` has both slots active. -/
def survB (π : List (ℕ × ℕ)) (m : ℕ) : Bool := π.all fun p => !(m.testBit p.1 && m.testBit p.2)

/-- The number of ends of `π` at the slot `s`. -/
def cnt (π : List (ℕ × ℕ)) (s : ℕ) : ℕ :=
  (π.map fun p => (if p.1 = s then 1 else 0) + if p.2 = s then 1 else 0).sum

/-- The total weight, and the weight of the pairings that survive `m`. -/
def wtot (l : List (ℕ × List (ℕ × ℕ))) : ℕ := (l.map fun q => q.1).sum
def wsurv (l : List (ℕ × List (ℕ × ℕ))) (m : ℕ) : ℕ :=
  (l.map fun q => if survB q.2 m then q.1 else 0).sum

/-- Label `a` is blocked by no active slot. -/
def openB (bd : List ℕ) (m a : ℕ) : Bool :=
  (List.range bd.length).all fun s => !(m.testBit s && (bd.getD s 0).testBit a)

/-- The number of open labels of one row. -/
def free1 (bd : List ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin 4 => openB bd m a = true).card

/-- Bit `s` of `m`. -/
def bit (m s : ℕ) : ℕ := if m.testBit s = true then 1 else 0

/-- 1 if bit `s` or bit `t` of `m` is set. -/
def bit2 (m s t : ℕ) : ℕ := if m.testBit s = true ∨ m.testBit t = true then 1 else 0

/-! ## One row of type 2: slots donor 1, donor 2, second neighbour of wing 1, of wing 2, two
neighbours of the spare -/

/-- The labels that each slot meets. -/
def bd2 : List ℕ := [3, 5, 2, 4, 8, 8]

/-- The weighted pairings for a row with `h` three-edge links. -/
def fees2 : ℕ → List (ℕ × List (ℕ × ℕ))
  | 0 => [(56533024692, [(0, 1), (0, 3), (1, 4), (2, 5)]),
    (56533024692, [(0, 1), (0, 3), (1, 5), (2, 4)]),
      (56533024692, [(0, 1), (0, 4), (1, 2), (3, 5)]),
        (56533024692, [(0, 1), (0, 5), (1, 2), (3, 4)]),
      (57961315152, [(0, 2), (0, 3), (1, 4), (1, 5)]),
        (57961315152, [(0, 4), (0, 5), (1, 2), (1, 3)])]
  | 2 => [(64408851180, [(0, 1), (0, 3), (1, 4), (2, 5)]),
    (64408851180, [(0, 1), (0, 3), (1, 5), (2, 4)]),
      (64408851180, [(0, 1), (0, 4), (1, 2), (3, 5)]),
        (64408851180, [(0, 1), (0, 5), (1, 2), (3, 4)])]
  | _ => []

/-- The mask of `pFee` for a set of active slots. -/
def rec2 (m : ℕ) : ℕ := bit m 0 + 2 * bit m 1 + 4 * bit m 2 + 8 * bit m 3 + 16 * bit2 m 4 5

/-- A valid list of pairings: the slot `s` has at most as many ends as labels. -/
def pairsOK (bd : List ℕ) (l : List (ℕ × List (ℕ × ℕ))) : Bool :=
  l.all fun q => (q.2.all fun p => decide (p.1 < bd.length ∧ p.2 < bd.length ∧ p.1 ≠ p.2)) &&
    (List.range bd.length).all fun s =>
      decide (cnt q.2 s ≤ (Finset.univ.filter fun a : Fin 4 => (bd.getD s 0).testBit a = true).card)

theorem fees2_ok : ∀ h < 3, pairsOK bd2 (fees2 h) = true := by decide +kernel

theorem fees2_fin : ∀ h < 3, ∀ m < 64, 2 * (wsurv (fees2 h) m : ℤ) ≤
    wtot (fees2 h) * free1 bd2 m + free1 bd2 m * pFee h (rec2 m) := by decide +kernel

/-! ## One row of type 3: slots donors 1, 2, 3, two neighbours of the spare -/

/-- The labels that each slot meets. -/
def bd3 : List ℕ := [6, 5, 3, 8, 8]

/-- The weighted pairings. -/
def fees3 : List (ℕ × List (ℕ × ℕ)) :=
  [(75033260472, [(0, 1), (0, 2), (1, 3), (2, 4)]), (75033260472, [(0, 1), (0, 2), (1, 4), (2, 3)]),
   (75033260472, [(0, 1), (0, 3), (1, 2), (2, 4)]), (75033260472, [(0, 1), (0, 4), (1, 2), (2, 3)]),
   (75033260472, [(0, 2), (0, 3), (1, 2), (1, 4)]), (75033260472, [(0, 2), (0, 4), (1, 2), (1, 3)])]

/-- The mask of `pFee` for a set of active slots. -/
def rec3 (m : ℕ) : ℕ := 2 ^ (bit m 0 + bit m 1 + bit m 2) - 1 + 8 * bit2 m 3 4

theorem fees3_ok : pairsOK bd3 fees3 = true := by decide +kernel

theorem fees3_fin : ∀ m < 32, 2 * (wsurv fees3 m : ℤ) ≤
    wtot fees3 * free1 bd3 m + free1 bd3 m * pFee 3 (rec3 m) := by decide +kernel

/-! ## The two rows of a separate nine-cycle: slots `a`, `b`, `c`, two neighbours of either spare -/

/-- The labels that each slot meets in the first and in the second row. -/
def bdA : List ℕ := [5, 4, 0, 8, 8, 0, 0]
def bdB : List ℕ := [0, 4, 5, 0, 0, 8, 8]

/-- The edges between the two rows, in local labels. -/
def linkB (a b : ℕ) : Bool := (a == 1 && b == 1) || (a == 1 && b == 0) || (a == 0 && b == 1)

/-- The number of independent pairs of open labels. -/
def freeC (m : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin 4 × Fin 4 => linkB p.1 p.2 = false ∧ openB bdA m p.1 = true ∧
    openB bdB m p.2 = true).card

/-- The weighted pairings. -/
def feesC : List (ℕ × List (ℕ × ℕ)) :=
  [(299658692004, [(0, 1), (0, 3), (1, 4), (2, 5), (2, 6)]),
    (299658692004, [(0, 1), (0, 4), (1, 3), (2, 5), (2, 6)]),
   (153031135876, [(0, 2), (0, 3), (1, 5), (1, 6), (2, 4)]),
     (153031135876, [(0, 2), (0, 4), (1, 5), (1, 6), (2, 3)]),
   (153031135876, [(0, 2), (0, 5), (1, 3), (1, 4), (2, 6)]),
     (153031135876, [(0, 2), (0, 6), (1, 3), (1, 4), (2, 5)]),
   (299658692004, [(0, 3), (0, 4), (1, 2), (1, 5), (2, 6)]),
     (299658692004, [(0, 3), (0, 4), (1, 2), (1, 6), (2, 5)])]

/-- The mask of `pCyc` for a set of active slots. -/
def recC (m : ℕ) : ℕ := bit m 0 + 2 * bit m 1 + 4 * bit m 2 + 8 * bit2 m 3 4 + 16 * bit2 m 5 6

/-- An outside label can meet both spares, so pairs between slots of different spares are
excluded. -/
def pairsOKC : Bool :=
  feesC.all fun q => (q.2.all fun p => decide (p.1 < 7 ∧ p.2 < 7 ∧ p.1 ≠ p.2 ∧
      ¬ (3 ≤ p.1 ∧ p.1 < 5 ∧ 5 ≤ p.2) ∧ ¬ (3 ≤ p.2 ∧ p.2 < 5 ∧ 5 ≤ p.1))) &&
    (List.range 7).all fun s => decide (cnt q.2 s ≤ (if s < 3 then 2 else 1))

theorem feesC_ok : pairsOKC = true := by decide +kernel

theorem feesC_fin : ∀ m < 128, 4 * (wsurv feesC m : ℤ) ≤
    wtot feesC * freeC m + freeC m * (8 * (pCycCost (recC m) - pCyc (recC m))) := by decide +kernel

end DegreeTwo.Entropy
