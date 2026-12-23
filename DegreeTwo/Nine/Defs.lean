module

public import DegreeTwo.Cover.GenDefs

@[expose] public section

/-!
# The nine-cycle exception: computable definitions

Pure `Nat`/`List` code evaluated by the kernel, shared by the five deletion
families of `nine/README.md` (`abc`, `ac`, `b`, `a`, `z`). Each family deletes
the rows `A = 0123`, `B = 4567` and a third row `8 9 10 11`; the literals of a
family (known conflicts, full labels, slot table, set-aside boundaries,
symmetries) are in the generated module `DegreeTwo.Nine.Fam`.
-/

namespace DegreeTwo.Nine
open DegreeTwo.Cert DegreeTwo.Cover

/-- At most two conflicts, or three conflicts forming a path: some first entry
and some second entry occur twice. -/
def pathShape (L : List (Nat × Nat)) : Bool :=
  decide (L.length ≤ 2) ||
    (L.length == 3 && (L.any fun e => decide (2 ≤ L.countP fun f => f.1 == e.1)) &&
      (L.any fun e => decide (2 ≤ L.countP fun f => f.2 == e.2)))

/-- The conflicts between any two of the `k` deleted rows have the shape allowed by
`link_cases`. -/
def linkFilter (k : Nat) (E : List (Nat × Nat)) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j =>
    decide (j ≤ i) || pathShape (E.filter fun e => e.1 / 4 == i && e.2 / 4 == j)

/-- Label 7 has at most one conflict with the third row. -/
def oneAtSeven (E : List (Nat × Nat)) : Bool :=
  decide ((E.filter fun e => e.1 == 7 && decide (8 ≤ e.2)).length ≤ 1)

/-- Status of a pair of deleted labels in a family: the pairs of `must` are conflicts; every
other pair inside the first two rows, or at a label of `full` (both of whose neighbours are
known), is not a conflict; the rest is open. -/
def stFam (must : List (Nat × Nat)) (full : List Nat) : Nat × Nat → Nat :=
  stOf must fun e => decide (e.2 < 8) || full.contains e.1 || full.contains e.2

/-- Branch condition of a family, a test of the extended prefix `q`: the partner of the slot
`t` just added is in the list that `tab` gives for `t` (if any), and, when `free` is set, a
slot of the third row is single or has its partner in the first two rows. -/
def alFam (tab : List (Nat × List Nat)) (free : Bool) (q : List Nat) : Bool :=
  force (q.length - 1) fun t => force (q.getD t 0) fun a =>
    (match tab.lookup t with
      | some l => l.contains a
      | none => true) &&
    (!free || decide (t < 16) || a == t || decide (a < 16))

theorem alFam_eq (tab : List (Nat × List Nat)) (free : Bool) (q : List Nat) :
    alFam tab free q =
      ((match tab.lookup (q.length - 1) with
        | some l => l.contains (q.getD (q.length - 1) 0)
        | none => true) &&
      (!free || decide (q.length - 1 < 16) || q.getD (q.length - 1) 0 == q.length - 1 ||
        decide (q.getD (q.length - 1) 0 < 16))) := by
  simp only [alFam, force_eq]

/-- Set-aside configurations of a family: the internal conflicts are exactly `E0` and the
boundary is one of `left`. -/
def spFam (E0 : List (Nat × Nat)) (left : List (List (List Nat))) (E : List (Nat × Nat))
    (T : List (List Nat)) : Bool :=
  E == E0 && left.contains T

end DegreeTwo.Nine
