module

public import RegularPieces.Main

@[expose] public section

/-!
# Conflicts inside pieces of `2 * d` labels

`R` is the finite set of rows, `L r` the set of the `2 * d` labels of row `r`, and `G` a graph on
all labels. An independent transversal is a choice `x` of one label from each row with no edge
between two chosen labels. The labels are divided into pieces of `2 * d` labels, `piece v` being the
piece of `v`, and adjacent labels of different rows lie in the same piece. Edges inside a row play
no role.

* `regular_version`: the edges between different rows lie in a graph `H` that is `d`-regular on each
  piece. `H` may have edges inside rows.
* `pieces_version`: each piece separately satisfies this, or has maximum degree at most `d` and
  either has no triangle or meets at most three rows. Only edges between different rows count here.

The equality case is not treated. Every piece picks a pair of rows, and the mean of the product of
the row counts is at least a permanent, which is at least two. The permanent bound is in
`Permanent.lean`, the estimate for a random mapping in `Mapping.lean`, and the conditions on a piece
in `Cut.lean`.
-/

open Classical
namespace RegularPieces

variable {R K : Type} [Fintype R] [Nonempty R] [Fintype K] {L : R → Type} [∀ r, Fintype (L r)]

/-- **Separate pieces.** At least `2 * d ^ n` independent transversals if every piece satisfies one
of the three conditions. -/
theorem pieces_version (G : SimpleGraph (Σ r, L r)) (piece : (Σ r, L r) → K) (d : ℕ)
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (size : ∀ j, {v | piece v = j}.ncard = 2 * d)
    (inside : ∀ u v : Σ r, L r, u.1 ≠ v.1 → G.Adj u v → piece u = piece v)
    (kinds : ∀ j,
      (∃ H : SimpleGraph (Σ r, L r),
        (∀ u v, piece u = j → piece v = j → u.1 ≠ v.1 → G.Adj u v → H.Adj u v) ∧
          ∀ u, piece u = j → {v | piece v = j ∧ H.Adj u v}.ncard = d) ∨
      ((∀ u, piece u = j → {v | v.1 ≠ u.1 ∧ G.Adj u v}.ncard ≤ d) ∧
        ((∀ u v w, piece u = j → u.1 ≠ v.1 → v.1 ≠ w.1 → u.1 ≠ w.1 →
          G.Adj u v → G.Adj v w → ¬G.Adj u w) ∨ {r | ∃ a, piece ⟨r, a⟩ = j}.ncard ≤ 3))) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  pieces_bound rows size inside kinds

/-- **Regular pieces.** At least `2 * d ^ n` independent transversals if the edges between rows lie
in a `d`-regular graph that stays inside the pieces. -/
theorem regular_version (G H : SimpleGraph (Σ r, L r)) (piece : (Σ r, L r) → K) (d : ℕ)
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (size : ∀ j, {v | piece v = j}.ncard = 2 * d)
    (contained : ∀ u v : Σ r, L r, u.1 ≠ v.1 → G.Adj u v → H.Adj u v)
    (inside : ∀ u v, H.Adj u v → piece u = piece v)
    (regular : ∀ u, {v | H.Adj u v}.ncard = d) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine pieces_version G piece d rows size (fun u v h a => inside u v (contained u v h a))
    fun j => Or.inl ⟨H, fun u v _ _ h a => contained u v h a, fun u hu => ?_⟩
  rw [← regular u]
  congr 1
  ext v
  exact ⟨fun h => h.2, fun h => ⟨(inside u v h).symm.trans hu, h⟩⟩

end RegularPieces
