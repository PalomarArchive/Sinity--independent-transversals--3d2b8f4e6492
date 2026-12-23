module

public import DegreeTwo.Cert.OneRowTable

@[expose] public section

/-!
# One deleted row: every slot pairing

Each label of the row has two incidence slots; slot `s` belongs to label
`s / 2`. A pairing `p` (a list of length 8) sends a slot to itself, or to the
other slot used by the same outside label. Boundary index = slot.
`enum 8 []` visits every pairing and checks that it is allowed or certified.
-/

namespace DegreeTwo.Cert.OneRow

/-- The slot joined to slot `s`, or `s` itself. -/
def partner (p : List Nat) (s : Nat) : Nat := p.getD s s

/-- Deleted neighbours of the outside label at slot `s` (listed at its smaller slot). -/
def slotD (p : List Nat) (s : Nat) : List Nat :=
  if partner p s == s then [s / 2]
  else if s < partner p s then [s / 2, partner p s / 2] else []

/-- The boundary of one deleted row with the pairing `p`. -/
def toB (p : List Nat) : Boundary := ⟨1, [], (List.range 8).map (slotD p), []⟩

/-- The pairs of labels hit by one outside label, smaller label first. -/
def pairsOf (p : List Nat) : List (Nat × Nat) :=
  ((List.range 8).filter fun s => s < partner p s).map fun s =>
    (min (s / 2) (partner p s / 2), max (s / 2) (partner p s / 2))

/-- No duplicate entries. -/
def nodupB : List (Nat × Nat) → Bool
  | [] => true
  | q :: qs => !qs.contains q && nodupB qs

/-- The number of labels `0, 1, 2, 3` met by some pair. -/
def labelsHit (ps : List (Nat × Nat)) : Nat :=
  ((List.range 4).filter fun a => ps.any fun q => q.1 == a || q.2 == a).length

/-- No pair; or two or three distinct pairs covering exactly three labels. -/
def allowedAbs (p : List Nat) : Bool :=
  (pairsOf p).isEmpty ||
  (((pairsOf p).length == 2 || (pairsOf p).length == 3) &&
    nodupB (pairsOf p) && labelsHit (pairsOf p) == 3)

/-- The pairing as a number in base 8. -/
def code (p : List Nat) : Nat := p.foldr (fun a c => a + 8 * c) 0

/-- The pairing is set aside or has a certificate. -/
def leaf (p : List Nat) : Bool :=
  allowedAbs p ||
  match table.lookup (code p) with
  | some (mv, opts, mm, W) => check (toB p) mv opts mm W
  | none => false

/-- `a` is a legitimate partner for the next slot `pre.length`, given the
earlier entries `pre`: a slot, itself or on another label, pointing back if
earlier, and no other earlier slot points to the next one. -/
def okNext (pre : List Nat) (a : Nat) : Bool :=
  decide (a < 8) && (a == pre.length || a / 2 != pre.length / 2) &&
    (decide (pre.length ≤ a) || pre.getD a 8 == pre.length) &&
    (List.range pre.length).all fun j => pre.getD j 8 != pre.length || j == a

/-- Visit every pairing that extends `pre` by `n` slots. -/
def enum : Nat → List Nat → Bool
  | 0, pre => leaf pre
  | n+1, pre => (List.range 8).all fun a => !okNext pre a || enum n (pre ++ [a])

end DegreeTwo.Cert.OneRow
