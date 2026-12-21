module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# The Left to Solve statement

The two definitions are copied verbatim from the Left to Solve statement
`independent-transversals-count-at-twice-maximum-degree.lean`, which formalizes
Conjecture 4 of Cames van Batenburg, Haxell, Kang and Wdowinski
(arXiv:2611.21966), the counting form of Conjecture 3.1 of Buys, Kang and Ozeki
(arXiv:2407.04367). Both developments state their results in these terms.
-/

namespace OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- The degree of `v`, counted by filtering the finite vertex set. -/
noncomputable def degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

/-- The number of transversals that span no edges. -/
noncomputable def transversalCount (n d : ℕ)
    (G : SimpleGraph (Fin n × Fin (2 * d))) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n → Fin (2 * d) =>
    ∀ i j : Fin n, i ≠ j → ¬ G.Adj (i, f i) (j, f j))).card

end OMA.S_independent_transversals_count_at_twice_maximum_degree
