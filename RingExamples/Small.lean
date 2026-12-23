module

public import RingExamples.Basic
import Mathlib.Tactic

/-!
# Three small graphs of maximum degree two

Graphs with `3`, `4` and `5` rows of four labels that have `18`, `40` and `80`
independent transversals. The ring has `16`, `32` and `64`. The edges `(r, a, s, b)`
join label `a` of row `r` to label `b` of row `s`; a computer search found them.
-/

@[expose] public section

namespace RingExamples

/-- The graph with the listed edges. -/
def ofEdges (n : ℕ) (E : List (ℕ × ℕ × ℕ × ℕ)) : SimpleGraph (Σ _ : Fin n, Fin 4) where
  Adj u v := u ≠ v ∧ ((u.1.val, u.2.val, v.1.val, v.2.val) ∈ E ∨
    (v.1.val, v.2.val, u.1.val, u.2.val) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (E : List (ℕ × ℕ × ℕ × ℕ)) : DecidableRel (ofEdges n E).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def edges₃ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,1,1), (0,1,1,3), (0,3,1,1), (0,3,1,3), (0,0,2,1), (0,1,2,3), (0,2,2,1), (0,2,2,3),
    (1,0,2,0), (1,0,2,2), (1,2,2,0), (1,2,2,2)]

def edges₄ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,1,2), (0,0,2,1), (0,1,2,1), (0,1,2,3), (0,2,3,0), (0,2,3,1), (0,3,3,0), (0,3,3,1),
    (1,0,2,0), (1,0,2,2), (1,1,2,0), (1,1,2,2), (1,2,3,2), (1,3,3,2), (1,3,3,3), (2,3,3,3)]

def edges₅ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,1,2), (0,0,1,3), (0,1,1,2), (0,1,1,3), (0,2,2,2), (0,2,2,3), (0,3,4,0), (0,3,4,1),
    (1,1,2,2), (1,1,2,3), (1,0,4,0), (1,0,4,1), (2,0,3,2), (2,0,3,3), (2,1,3,2), (2,1,3,3),
    (3,0,4,2), (3,0,4,3), (3,1,4,2), (3,1,4,3)]

theorem count_ofEdges (n : ℕ) (E : List (ℕ × ℕ × ℕ × ℕ)) : count (ofEdges n E) =
    (Finset.univ.filter fun x : Fin n → Fin 4 =>
      ∀ r s, r ≠ s → ¬ (ofEdges n E).Adj ⟨r, x r⟩ ⟨s, x s⟩).card := by
  rw [count, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [Independent]

theorem crossDegree_ofEdges (n : ℕ) (E : List (ℕ × ℕ × ℕ × ℕ)) (v : Σ _ : Fin n, Fin 4) :
    crossDegree (ofEdges n E) v =
      (Finset.univ.filter fun u => u.1 ≠ v.1 ∧ (ofEdges n E).Adj v u).card := by
  rw [crossDegree, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem example₃ : (∀ v, crossDegree (ofEdges 3 edges₃) v ≤ 2) ∧
    count (ofEdges 3 edges₃) = 18 := by
  simp only [crossDegree_ofEdges, count_ofEdges]
  decide +kernel

theorem example₄ : (∀ v, crossDegree (ofEdges 4 edges₄) v ≤ 2) ∧
    count (ofEdges 4 edges₄) = 40 := by
  simp only [crossDegree_ofEdges, count_ofEdges]
  decide +kernel

theorem example₅ : (∀ v, crossDegree (ofEdges 5 edges₅) v ≤ 2) ∧
    count (ofEdges 5 edges₅) = 80 := by
  simp only [crossDegree_ofEdges, count_ofEdges]
  decide +kernel

end RingExamples
