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

abbrev Label := Fin 4
abbrev Vertex (R : Type) := R × Label
abbrev Choice (R : Type) := R → Label

structure Graph (R : Type) where
  adj : Vertex R → Vertex R → Prop
  symm : ∀ {x y}, adj x y → adj y x
  cross : ∀ {x y}, adj x y → x.1 ≠ y.1
  cap : ∀ x, {y | adj x y}.ncard ≤ 2

variable {R : Type}

def Legal (G : Graph R) (x : Choice R) : Prop :=
  ∀ i j, ¬ G.adj (i, x i) (j, x j)

def count [Fintype R] (G : Graph R) : ℕ :=
  Fintype.card {x : Choice R // Legal G x}

def Cyclic (σ : Equiv.Perm R) : Prop :=
  ∀ i j, ∃ k : ℕ, (σ^[k]) i = j

def Ring (G : Graph R) : Prop :=
  ∃ (σ : Equiv.Perm R) (p : R → (Label ≃ Bool × Fin 2)),
    Cyclic σ ∧ ∀ i j a b, G.adj (i,a) (j,b) ↔
      (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
      (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

def Bound [Fintype R] (G : Graph R) : Prop :=
  2 ^ (Fintype.card R + 1) ≤ count G

def Sharp [Fintype R] (G : Graph R) : Prop :=
  count G = 2 ^ (Fintype.card R + 1)

end DegreeTwo
