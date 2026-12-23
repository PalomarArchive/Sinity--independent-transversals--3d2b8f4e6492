module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Std

@[expose] public section

/-!
# A prescribed label need not extend `d^(n-1)` ways

In a ring every label lies in exactly `d^(n-1)` of the `2 d^n` independent
transversals, so one might hope that in every instance each label extends in at
least `d^(n-1)` ways. This example refutes that for `d = 2`, `n = 3`.

Rows are `0, 1, 2`, each with labels `0, 1, 2, 3`. Label `(0,0)` conflicts with
label `3` of rows `1` and `2`. Labels `0, 1, 2` of row `1` conflict with the two
labels among `0, 1, 2` of row `2` that differ from them. Every label has at
most two neighbours and there are no edges inside a row. The label `(0,0)`
extends in only `3 < 4 = 2^(3-1)` ways; the other labels of row `0` extend in
`10` ways each, so the total is `33 ≥ 2·2^3`.

The example was described earlier by hjamet (Left to Solve, note 2885512); the Lean
proof is new here.
-/

namespace PinExample

/-- Labels of one row. -/
abbrev Label := Fin 4
/-- Vertices: (row, label). -/
abbrev V := Fin 3 × Label
/-- The directed edge list; `adj` symmetrizes it. -/
def edges (u v : V) : Bool :=
  (u == (0,0) && v.1 != 0 && v.2 == 3) ||
  (u.1 == 1 && v.1 == 2 && u.2 != 3 && v.2 != 3 && u.2 != v.2)
/-- The conflict relation. -/
def adj (u v : V) := edges u v || edges v u
/-- All twelve vertices. -/
def vs : List V := (List.finRange 3).flatMap fun i => (List.finRange 4).map fun j => (i,j)
/-- Number of independent transversals using label `a` in row `0`. -/
def count (a : Label) := ((List.finRange 4).flatMap fun b =>
  (List.finRange 4).filter fun c =>
    !(adj (0,a) (1,b) || adj (0,a) (2,c) || adj (1,b) (2,c))).length
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
/-- Maximum degree at most two, no edge inside a row, and the label `(0,0)`
extends in only three ways. -/
theorem counterexample :
    (∀ i : Fin 3, ∀ j : Fin 4, (vs.filter (adj (i,j))).length ≤ 2) ∧
    (∀ i : Fin 3, ∀ j k : Fin 4, adj (i,j) (i,k) = false) ∧
    (List.finRange 4).map count = [3,10,10,10] ∧ count 0 < 2^(3-1) := by
  decide +kernel
end PinExample
