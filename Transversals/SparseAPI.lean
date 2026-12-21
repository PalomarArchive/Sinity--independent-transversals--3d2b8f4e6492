module

public import Transversals.Sparse
public import Transversals.Geometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! The finite estimates used by the small-local-degree proof. -/
namespace Transversals.Sparse
open Finset Transversals.Batch
open scoped Classical
noncomputable section

/-- Select a positive fraction of assignments avoiding binary conflicts
and exceeding none of the load thresholds. Empty supports are allowed. -/
def Selection (d : ℕ) (L : ℝ) : Prop :=
  ∀ {ι α κ τ : Type} [Fintype ι] [Fintype α] [Fintype κ] [Fintype τ] [Nonempty α]
    (Bad : κ → (ι → α) → Prop) (supp : κ → Finset ι) (w : τ → ι → α → ℝ)
    (T p : ℝ),
    (0 ≤ p ∧ p ≤ 1/4) →
    (∀ e, (supp e).Nonempty ∧ (supp e).card ≤ 2) →
    (∀ e (u v : ι → α), (∀ i ∈ supp e, u i = v i) → (Bad e u ↔ Bad e v)) →
    (∀ e, avg (fun u => if Bad e u then 1 else 0) ≤ p) →
    (∀ i, ((univ.filter fun e => i ∈ supp e).card : ℝ) * p ≤ 1/900) →
    (∀ j i a, 0 ≤ w j i a ∧ w j i a ≤ L) →
    (∀ j, avg (load (w j)) ≤ T) →
    (∀ i, (univ.filter fun j => ∃ a, w j i a ≠ 0).card ≤ 8192*d^2) →
    ∀ (H : ℝ), Real.exp h * T ≤ d → Real.exp h * T + gap*d ≤ H →
    (Fintype.card α * Real.exp (-h)) ^ Fintype.card ι ≤
       ((univ.filter fun u : ι → α =>
          (∀ e, ¬Bad e u) ∧ ∀ j, load (w j) u ≤ H).card : ℝ)

variable {n d : ℕ}
def Step (G : SimpleGraph (V n d)) (S : Finset (Fin n)) (t : ℕ) : Prop :=
  ∀ (p : Scheme S d t) (A : Fin n → Finset (Fin (2*d))), (∀ i, (A i).card ≤ t) →
    ((t : ℝ) * Real.exp (-h)) ^ S.card ≤
      ((univ.filter fun u => safeBatch G p A u).card : ℝ)

def completions (G : SimpleGraph (V n d)) (X : State n d) : Finset (State n d) :=
  (full (allStates G)).filter fun Y => X ⊆ Y

def factor (d j : ℕ) : ℝ := (slots d j : ℝ) * Real.exp (-h)

def spread (d j : ℕ) : ℝ := Real.log (d : ℝ) + Real.log 2 - h -
  51/100 * (1 + (j:ℝ)/K)/2 -
  23/100 * (1 + (j:ℝ)/K + ((j:ℝ)/K)^2)/3
end
end Transversals.Sparse
