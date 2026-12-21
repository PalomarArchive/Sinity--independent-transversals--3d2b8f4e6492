module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform lower bound for independent transversals

A state records at most one choice in each row. A closed collection of
states allows a single choice to be replaced by any unblocked vertex.
-/

namespace Transversals

open Finset
open scoped Classical
noncomputable section

abbrev V (n d : ℕ) := Fin n × Fin (2 * d)
abbrev State (n d : ℕ) := Finset (V n d)

variable {n d : ℕ}

def rows (X : State n d) : Finset (Fin n) := X.image Prod.fst

def put (X : State n d) (v : V n d) : State n d :=
  insert v (X.filter fun w => w.1 ≠ v.1)

def Free (G : SimpleGraph (V n d)) (X : State n d) (v : V n d) : Prop :=
  ∀ w ∈ X, ¬G.Adj v w

structure Closed (G : SimpleGraph (V n d)) (F : Finset (State n d)) : Prop where
  inj : ∀ X ∈ F, Set.InjOn Prod.fst (X : Set (V n d))
  change : ∀ X ∈ F, ∀ v, Free G X v → put X v ∈ F

def Bounded (G : SimpleGraph (V n d)) : Prop :=
  ∀ v, (univ.filter (G.Adj v)).card ≤ d

def uncovered (G : SimpleGraph (V n d)) (S : Finset (Fin n)) (D : State n d) : State n d :=
  univ.filter fun v => v.1 ∈ S ∧ Free G D v

def rate (j : ℕ) : ℝ := 180 * 3 ^ j
def delta (j : ℕ) : ℝ := (1/2 : ℝ) ^ (j+1) / 3
def err (j : ℕ) : ℝ := (1/6 : ℝ) * (1/2 : ℝ) ^ j
def prob (d j : ℕ) : ℝ := 1 - Real.exp (-(rate j / (2 * d)))

def bern {α : Type} [Fintype α] (p : ℝ) (P : Finset α) : ℝ :=
  p ^ P.card * (1-p) ^ (Fintype.card α - P.card)

def Reach (P X Y : State n d) : Prop := Y \ P ⊆ X

def Good (F : Finset (State n d)) (X : State n d) (j : ℕ) (P : State n d) : Prop :=
  ∃ Y ∈ F, Reach P X Y ∧ ((Y \ P).card : ℝ) ≤ delta j * n

def mass (F : Finset (State n d)) (w : V n d → ℝ) : ℝ :=
  ∑ T ∈ F, ∏ v ∈ T, w v

def mark (w : V n d → ℝ) (P : State n d) (v : V n d) : ℝ :=
  if v ∈ P then 1 else w v / 6

def offset (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 6 * (prob d j + offset d j)

end
end Transversals
