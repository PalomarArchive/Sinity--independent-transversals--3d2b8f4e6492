module

public import DegreeTwo.Entropy.Defs

@[expose] public section

/-! # The test that a conflict mask has only labels of three rows (core Lean) -/

namespace DegreeTwo.Entropy

/-- The bits 12 to 15 in each of the first twelve groups of 16 bits. -/
def outerBits : Nat := 0xF000F000F000F000F000F000F000F000F000F000F000F000

/-- The mask `G` has no conflict with a label from 12 on. -/
def cleanOK (G : Nat) : Bool := Nat.blt G (Nat.pow 2 192) && Nat.beq (Nat.land G outerBits) 0

end DegreeTwo.Entropy
