module

public import Transversals.LocalCount
public import Transversals.Half

@[expose] public section

/-!
# Two consequences in the catalogue's own terms

Both statements use the Left to Solve definitions `degree` and
`transversalCount` from `Catalogue`.

* `sparse_count`: there is an absolute `δ > 0` such that the sharp count
  `2 d^n` holds whenever, in addition to maximum degree `d`, every label has at
  most `δ d` neighbours in each other part.
* `independent_half_count`: the sharp count holds whenever one can choose `d`
  labels in every part with no conflict between chosen labels of different
  parts.
-/

namespace Transversals
open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

/-- Same count and degree hypothesis as the conjecture, with one additional
bound on the degree of a label into any *other* part. -/
theorem sparse_count :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∀ (G : SimpleGraph (Fin n × Fin (2*d))), (∀ v, degree G v ≤ d) →
      (∀ v (i : Fin n), i ≠ v.1 →
        ((univ.filter fun x : Fin (2*d) => G.Adj v (i,x)).card : ℝ) ≤ δ*d) →
      2*d^n ≤ transversalCount n d G := by
  obtain ⟨δ,hδ,h⟩ := Transversals.Sparse.sharp
  refine ⟨δ,hδ,?_⟩
  intro n d hn hd G hb hl
  let H : SimpleGraph (Fin n × Fin (2*d)) :=
    { Adj := fun x y => G.Adj x y ∧ x.1 ≠ y.1
      symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  have hsub : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ x.1 ≠ y.1 := fun _ _ => Iff.rfl
  clear_value H
  have hb' : Transversals.Bounded H := by
    intro v
    refine le_trans ?_ (hb v)
    unfold degree
    apply card_le_card
    intro x hx
    simp only [mem_filter,hsub] at hx
    exact mem_filter.mpr ⟨mem_univ _,hx.2.1⟩
  have hl' : Transversals.Sparse.Local H (δ*d) := by
    intro v i
    by_cases he : i = v.1
    · subst i
      simp only [Transversals.Sparse.nbrs,hsub,ne_eq,not_true_eq_false,and_false,
        filter_false,card_empty,Nat.cast_zero]
      positivity
    · simpa [Transversals.Sparse.nbrs,hsub,Ne.symm he] using hl v i he
  refine (h n d hn hd H hb' hl').trans ?_
  unfold transversalCount
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,fun i j hij hg =>
    (mem_filter.mp hf).2 i j hij ((hsub _ _).mpr ⟨hg,hij⟩)⟩


/-- The conjectured count holds when each part contains `d` labels forming,
across parts, an independent set. -/
theorem independent_half_count (n d : ℕ) (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hb : ∀ v, degree G v ≤ d)
    (halves : ∃ A : Fin n → Finset (Fin (2*d)), (∀ i, (A i).card = d) ∧
      ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj (i,x) (j,y)) :
    2*d^n ≤ transversalCount n d G := by
  obtain ⟨A, ha, hi⟩ := halves
  exact Transversals.Half.independent_half A G hn hb ha hi

end Transversals
