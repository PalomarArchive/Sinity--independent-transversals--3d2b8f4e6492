module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Independent transversals

The rows form a finite type `R`, row `r` has the labels `L r`, and `G` is a graph on
all labels. Edges inside a row play no role.
-/

@[expose] public section

namespace RingExamples

variable {R : Type*} {L : R → Type*}

/-- No two labels chosen in different rows are adjacent. -/
def Independent (G : SimpleGraph (Σ r, L r)) (x : ∀ r, L r) : Prop :=
  ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩

/-- The number of independent transversals. -/
noncomputable def count (G : SimpleGraph (Σ r, L r)) : ℕ := {x | Independent G x}.ncard

/-- The number of neighbours of `v` in the other rows. -/
noncomputable def crossDegree (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : ℕ :=
  {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard

end RingExamples
