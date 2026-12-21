module

public import Transversals.Catalogue
public import Transversals.Uniform

@[expose] public section

/-!
# A uniform count at twice the maximum degree

The exponent of d is n for all n and d, with an absolute constant to
the power n. The same bound holds within each component under changes
in one row. This leaves the sharp bound in Conjecture 4 unresolved.
-/

namespace Transversals
open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical
noncomputable section

variable {n d : ℕ}

/-- Number of independent transversals with the original catalogue's convention. -/
theorem uniform_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d) :
    ((d : ℝ) / 20)^n ≤ (transversalCount n d G : ℝ) := by
  rw [← allStates_count]
  exact many_full hn hd hdeg (allStates_closed G) (allStates_nonempty G)

/-- Reachability through full independent transversals. One step replaces
the label of one row, and may keep the same label. -/
inductive Joined (G : SimpleGraph (V n d)) (X : State n d) : State n d → Prop
  | start : X ∈ full (allStates G) → Joined G X X
  | move {Y : State n d} (v : V n d) :
      Joined G X Y → put Y v ∈ full (allStates G) → Joined G X (put Y v)

def component (G : SimpleGraph (V n d)) (X : State n d) : Finset (State n d) :=
  (full (allStates G)).filter (Joined G X)

/-- The same lower bound holds starting at any full independent transversal,
even when only changes in one row at a time are allowed. -/
theorem component_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d)
    (X : State n d) (hx : X ∈ full (allStates G)) :
    ((d : ℝ) / 20)^n ≤ ((component G X).card : ℝ) := by
  have hf := closed_full (allStates_closed G)
  have hc : Closed G (component G X) := by
    constructor
    · intro Y hy
      exact hf.inj Y (mem_filter.mp hy).1
    · intro Y hy v hv
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      have hy3 := hf.change Y hy1 v hv
      exact mem_filter.mpr ⟨hy3, Joined.move v hy2 hy3⟩
  exact many hn hd hdeg hc (fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2)
    ⟨X,mem_filter.mpr ⟨hx,Joined.start hx⟩⟩

end
end Transversals
