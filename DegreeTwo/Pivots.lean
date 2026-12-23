module

public import DegreeTwo.Main
public import DegreeTwo.Cover.Links

@[expose] public section

/-!
# A smallest counterexample has sparse links

The reductions of `pivots/README.md`, with their case coverage, in one statement:
`mainBound_of_sparse`. The count `MainBound` itself is **not** proved here.
-/

namespace DegreeTwo
open Cover

variable {R : Type} [Fintype R]

/-- What the one-row test, the two-row tests and the two exceptional three-row deletions leave. -/
structure Sparse (G : Graph R) : Prop where
  /-- at least four rows -/
  rows_ge : 4 ≤ Fintype.card R
  /-- the pairs hit by donors in a row: none, two sharing a label, or a triangle -/
  allowed : ∀ r, AllowedDonors G r
  /-- two rows span at most two conflicts, or form the nine-cycle configuration -/
  links : ∀ r s, r ≠ s → (link G r s).card ≤ 2 ∨ NineCycle G r s
  /-- a label with two neighbours in another row, on a link of exactly two conflicts, lies in
  a row that receives no donor -/
  senders : ∀ r s, r ≠ s → ∀ x y0 y1 : Label, y0 ≠ y1 →
    (∀ a b, G.adj (r, a) (s, b) ↔ a = x ∧ (b = y0 ∨ b = y1)) → donors G r = ∅

/-- A smallest counterexample with at least one row is sparse. -/
theorem Crit.sparse {G : Graph R} (h : Crit G) (r0 : R) : Sparse G where
  rows_ge := h.four r0
  allowed := h.allowed
  links := fun _ _ hrs => link_cases h hrs
  senders := fun _ _ hrs x y0 y1 hy hl => donor_two_link h hrs x y0 y1 hy hl

/-- **Stage 1.** It suffices to prove the bound for sparse graphs, assuming the bound for fewer
rows. -/
theorem mainBound_of_sparse
    (h : ∀ (R : Type) [Fintype R] (G : Graph R),
      (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) → Sparse G → Bound G) : MainBound := by
  intro n hn
  by_contra hc
  obtain ⟨R, inst, G, h4, hnb, hmin, _⟩ := minimal_counterexample ⟨n, hn, hc⟩
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r0⟩ := hR
  have hm : Crit G := ⟨hmin, Or.inl hnb⟩
  exact hnb (h R G hmin (hm.sparse r0))

end DegreeTwo
