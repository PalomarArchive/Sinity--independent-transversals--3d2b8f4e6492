module

public import Transversals.Geometry

@[expose] public section

/-! Counting extensions with a prescribed set of agreements. -/
namespace Transversals
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ}

def extendsSet (F : Finset (State n d)) (D : State n d) : Finset (State n d) :=
  F.filter fun Y => D ⊆ Y

def agreement (F : Finset (State n d)) (X : State n d) (k : ℕ) : ℕ :=
  ∑ D ∈ X.powersetCard k, (extendsSet F D).card

def direct (G : SimpleGraph (V n d)) (D Y : State n d) :=
  uncovered G (rows D) Y

def blockedOut (G : SimpleGraph (V n d)) (D Y : State n d) : State n d :=
  univ.filter fun v => v.1 ∉ rows D ∧ ¬Free G Y v

def singles (G : SimpleGraph (V n d)) (D Y : State n d) :
    Finset (V n d × V n d) :=
  univ.filter fun z =>
    z.1.1 ∈ rows D ∧ z.2 ∈ Y ∧ z.2.1 ∉ rows D ∧
    G.Adj z.1 z.2 ∧ Free G (Y.erase z.2) z.1

def helpers (G : SimpleGraph (V n d)) (D Y : State n d) :
    Finset ((V n d × V n d) × V n d) :=
  (singles G D Y ×ˢ (univ : State n d)).filter fun z =>
    z.2.1 = z.1.2.1 ∧ Free G Y z.2 ∧ ¬G.Adj z.1.1 z.2

def layerMass (F : Finset (State n d)) (k : ℕ) (w : V n d → ℝ) : ℝ :=
  ∑ Y ∈ F, ∑ D ∈ Y.powersetCard k, ∏ v ∈ D, w v

end
end Transversals
