module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Four labels per row, with edges only between distinct rows. -/
noncomputable section
open Classical
namespace DegreeTwo

/-- The four labels of a row. -/
abbrev Label := Fin 4

/-- A vertex: a row and one of its labels. -/
abbrev Vertex (R : Type) := R × Label

/-- A choice of one label in every row. -/
abbrev Choice (R : Type) := R → Label

/-- A graph on the vertices of the rows `R`: every vertex has at most two neighbours, and a
neighbour lies in another row or is absent. -/
structure Graph (R : Type) where
  adj : Vertex R → Vertex R → Prop
  symm : ∀ {x y}, adj x y → adj y x
  cross : ∀ {x y}, adj x y → x.1 ≠ y.1
  cap : ∀ x, {y | adj x y}.ncard ≤ 2

variable {R : Type}

/-- A choice is *legal* (an independent transversal) if no two chosen vertices are adjacent. -/
def Legal (G : Graph R) (x : Choice R) : Prop :=
  ∀ i j, ¬ G.adj (i, x i) (j, x j)

/-- The number of legal choices. -/
def count [Fintype R] (G : Graph R) : ℕ :=
  Fintype.card {x : Choice R // Legal G x}

/-- The permutation `σ` has one cycle. -/
def Cyclic (σ : Equiv.Perm R) : Prop :=
  ∀ i j, ∃ k : ℕ, (σ^[k]) i = j

/-- The *ring*: the rows form one cycle, the labels of each row are divided into two pairs, and the
first pair of every row is completely joined to the second pair of the next row. -/
def Ring (G : Graph R) : Prop :=
  ∃ (σ : Equiv.Perm R) (p : R → (Label ≃ Bool × Fin 2)),
    Cyclic σ ∧ ∀ i j a b, G.adj (i,a) (j,b) ↔
      (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
      (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

/-- The graph has at least `2 ^ (n + 1)` legal choices, `n` being the number of rows. -/
def Bound [Fintype R] (G : Graph R) : Prop :=
  2 ^ (Fintype.card R + 1) ≤ count G

/-- The graph has exactly `2 ^ (n + 1)` legal choices. -/
def Sharp [Fintype R] (G : Graph R) : Prop :=
  count G = 2 ^ (Fintype.card R + 1)

end DegreeTwo
