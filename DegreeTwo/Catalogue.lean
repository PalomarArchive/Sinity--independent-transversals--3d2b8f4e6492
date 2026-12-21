module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import DegreeTwo.Basic
public import Catalogue

@[expose] public section

/-!
# The Left to Solve statement at `d = 2`

The two definitions are copied verbatim from
`statements/independent-transversals-count-at-twice-maximum-degree.lean`.
`catalogue_of_bound` reduces the catalogue inequality at `d = 2` to `Bound`.
-/


noncomputable section
open Classical
namespace DegreeTwo
open OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- Forget conflicts inside rows. -/
def ofSimple {n : ℕ} (G : SimpleGraph (Fin n × Fin (2 * 2))) (hdeg : ∀ v, degree G v ≤ 2) :
    Graph (Fin n) where
  adj x y := G.Adj x y ∧ x.1 ≠ y.1
  symm := fun h => ⟨h.1.symm, Ne.symm h.2⟩
  cross := fun h => h.2
  cap := by
    intro x
    have hd := hdeg x
    unfold degree at hd
    calc {y | G.Adj x y ∧ x.1 ≠ y.1}.ncard ≤ {y | G.Adj x y}.ncard :=
          Set.ncard_le_ncard (fun y hy => hy.1) (Set.toFinite _)
      _ = (Finset.univ.filter (G.Adj x)).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
      _ ≤ 2 := by convert hd

theorem count_ofSimple {n : ℕ} (G : SimpleGraph (Fin n × Fin (2 * 2)))
    (hdeg : ∀ v, degree G v ≤ 2) : count (ofSimple G hdeg) = transversalCount n 2 G := by
  unfold count transversalCount Legal
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i j hij hadj
    exact h i j ⟨hadj, hij⟩
  · rintro h i j ⟨hadj, hij⟩
    exact h i j hij hadj

/-- The catalogue inequality at `d = 2` follows from `Bound`. -/
theorem catalogue_of_bound {n : ℕ} (G : SimpleGraph (Fin n × Fin (2 * 2)))
    (hdeg : ∀ v, degree G v ≤ 2) (h : Bound (ofSimple G hdeg)) :
    2 * 2 ^ n ≤ transversalCount n 2 G := by
  have hb := h
  unfold Bound at hb
  rw [count_ofSimple, Fintype.card_fin, pow_succ] at hb
  linarith

end DegreeTwo
