module

public import Transversals.LoadMoment
public import Transversals.Catalogue

@[expose] public section

/-! Constants and finite sets for counting at small local degree. -/
namespace Transversals.Sparse
open Finset Transversals.Batch
open scoped Classical
noncomputable section
abbrev K : ℕ := 2048
def h : ℝ := 1/200
def gap : ℝ := 1/(1000*K)
def cap (d : ℕ) : ℝ := 101*(d:ℝ)/(100*K)
def loss (d : ℕ) : ℝ := 102*(d:ℝ)/(100*K)
def slots (d j : ℕ) : ℕ := 2*d - j*⌊loss d⌋₊
def tilt : ℝ := gap/4

/-- The exponential tail is cheap enough to charge at most 1/d⁴ per load. -/
structure Scale (d : ℕ) (L : ℝ) : Prop where
  large : 4096 ≤ d
  pos : 0 < L
  tail : Real.exp (-(gap*tilt/2)*d/L) ≤ 1/(d:ℝ)^4

variable {n d : ℕ}
def block (c : Fin n → Fin K) (k : Fin K) : Finset (Fin n) :=
  univ.filter fun i => c i = k

def nbrs (G : SimpleGraph (V n d)) (v : V n d) (i : Fin n) : Finset (Fin (2*d)) :=
  univ.filter fun x => G.Adj v (i,x)

def hits (G : SimpleGraph (V n d)) (v : V n d) (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, (nbrs G v i).card

def Local (G : SimpleGraph (V n d)) (L : ℝ) : Prop :=
  ∀ v i, ((nbrs G v i).card : ℝ) ≤ L

def Balanced (G : SimpleGraph (V n d)) (c : Fin n → Fin K) : Prop :=
  ∀ v k, (hits G v (block c k) : ℝ) ≤ cap d

variable {t : ℕ}
abbrev Scheme (S : Finset (Fin n)) (d t : ℕ) := ∀ _ : ↥S, Fin t ↪ Fin (2*d)
def pick {S : Finset (Fin n)} (p : Scheme S d t) (i : ↥S) (x : Fin t) : V n d :=
  (i.1, p i x)
def batchState {S : Finset (Fin n)} (p : Scheme S d t) (u : ↥S → Fin t) : State n d :=
  univ.image fun i => pick p i (u i)

def safeBatch (G : SimpleGraph (V n d)) {S : Finset (Fin n)} (p : Scheme S d t)
    (A : Fin n → Finset (Fin (2*d)))
    (u : ↥S → Fin t) : Prop :=
  (∀ i j : ↥S, i ≠ j → ¬G.Adj (pick p i (u i)) (pick p j (u j))) ∧
   ∀ r : Fin n, (∑ i : ↥S, (((A r).filter fun x => G.Adj (pick p i (u i)) (r,x)).card : ℝ)) ≤ loss d

def palettes (G : SimpleGraph (V n d)) (X : State n d) (i : Fin n) :
    Finset (Fin (2*d)) := univ.filter fun x => Free G X (i,x)
end
end Transversals.Sparse
