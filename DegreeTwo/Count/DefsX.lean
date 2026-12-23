module

public import DegreeTwo.Count.Defs

@[expose] public section

/-!
# Computable definitions shared by orders 11 and 12

Hit counts of a mask, and pairings of the eight incidences of a row (the one-row deletion terms
of `qpfull/bivar/README.md`). Core Lean only.
-/

namespace DegreeTwo.Count

/-- The number of local labels that slot `s` meets. -/
def slotSize (q s : Nat) : Nat := popc 4 (lmask q s)

/-- The sum of the sizes of the active slots. -/
def hitsAux : List Nat → Nat → Nat
  | [], _ => 0
  | l :: ls, m => (if m % 2 == 1 then popc 4 l else 0) + hitsAux ls (m / 2)

/-- The number of hits on a row with mask `mask`: every active slot counts with its size. -/
def hitsM (q mask : Nat) : Nat := hitsAux (lmasks q) mask

/-- A pairing of the eight incidences of a row of type `q`: four pairs of different slots, every
slot used as often as it meets labels. -/
def pairingOK (q : Nat) (π : List (Nat × Nat)) : Bool :=
  π.length == 4 &&
  (π.all fun p => p.1 != p.2 && decide (p.1 < nslots q) && decide (p.2 < nslots q)) &&
  (List.range (nslots q)).all fun s =>
    (π.countP fun p => p.1 == s) + (π.countP fun p => p.2 == s) == slotSize q s

/-- No pair of the pairing has both slots active. -/
def survM (π : List (Nat × Nat)) (mask : Nat) : Bool :=
  π.all fun p => !(mask.testBit p.1 && mask.testBit p.2)

end DegreeTwo.Count
