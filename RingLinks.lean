module

public import RingLinks.Main

@[expose] public section

/-!
# Rows linked to at most two others

`R` is the finite set of rows, `L r` the finite set of labels of row `r`, and `G` a graph on all
labels. An independent transversal is a choice `x` of one label from each row with no edge between
two chosen labels. Edges inside a row play no role. Every row is linked to at most two others, so
the linked rows form paths and cycles. The rows may have different sizes, and `n ≥ 1` is arbitrary.

* `degree_version`: maximum degree `d`;
* `average_version`: each row `r` sends at most `d * |L r|` edges to other rows;
* `weighted_version`: independent labels with arbitrary probabilities.

The equality case is not treated. The probabilities satisfy recursions along a path or a cycle,
which are compared with products of two by two matrices (`Numeric.lean`).

Sources: `degree_version` is also proved in science-prince
(github.com/science-prince/ai-math-research-2026, PR 275, Section 5), in a different way. The
existence threshold for rows on a cycle is due to Nagy (2011), Csikvári and Nagy (arXiv 1407.7873)
and He et al. (arXiv 1709.05143); the comparison with the independence polynomial of the cycle is in
the second.
-/

open Classical
namespace RingLinks

variable {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]

/-- **Maximum degree.** At least `2 * d ^ n` independent transversals if every row has at least
`2 * d` labels and is linked to at most two others, and every label has at most `d` neighbours in
other rows. -/
theorem degree_version (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, 2 * d ≤ Fintype.card (L r))
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  count_bound_degree G d size links degree

/-- **Average degree.** The same if each row `r` sends at most `d * |L r|` edges to other rows. -/
theorem average_version (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, 2 * d ≤ Fintype.card (L r))
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (edges : ∀ r, {e : L r × (Σ s, L s) | e.2.1 ≠ r ∧ G.Adj ⟨r, e.1⟩ e.2}.ncard ≤
      d * Fintype.card (L r)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  count_bound G d size links edges

/-- **Weights.** Independent labels, `w r a` being the probability of the label `a` in the row `r`.
The hypothesis `half` bounds the sum over the other rows `s` of the probability of an edge between
the labels chosen in `r` and `s`. -/
theorem weighted_version (G : SimpleGraph (Σ r, L r)) (w : ∀ r, L r → ℝ)
    (nonneg : ∀ r a, 0 ≤ w r a) (total : ∀ r, ∑ a, w r a = 1)
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (half : ∀ r, ∑ s ∈ Finset.univ.erase r, ∑ a, ∑ b,
      w r a * w s b * (if G.Adj ⟨r, a⟩ ⟨s, b⟩ then 1 else 0) ≤ 1 / 2) :
    2 / 2 ^ Fintype.card R ≤ ∑ x : ∀ r, L r, (∏ r, w r (x r)) *
      (if ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ then 1 else 0) :=
  weighted_bound nonneg total links half

end RingLinks
