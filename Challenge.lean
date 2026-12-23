module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Std

@[expose] public section

/-!
# Independent transversals at twice the maximum degree: statements

A graph of maximum degree at most `d` has its vertices partitioned into `n`
*parts* (rows) of `2d` vertices (labels). An *independent transversal* picks one
label in every row so that no two picked labels are adjacent. Haxell's theorem
says one exists. Cames van Batenburg, Haxell, Kang and Wdowinski (Conjecture 4
of arXiv:2611.21966), following Buys, Kang and Ozeki, conjecture that there are
always at least `2 d^n`; a ring of complete bipartite links attains this.

This file states, with `sorry`, every theorem that `comparator.json` checks
against the proofs in the module tree `IndependentTransversals`. Each
definition below is copied verbatim from the development.

* **Uniform count.** At least `(d/20)^n` independent transversals, and the same
  number inside every component of the graph whose vertices are the independent
  transversals and whose edges change a single row.
* **Sharp count in two special cases.** The conjectured `2 d^n` holds when every
  label has at most `δ d` neighbours in each other row, for an absolute `δ > 0`;
  and when every row contains `d` labels forming an independent set across rows.
* **Sharp count for further graphs.** `2 d^n` also holds when the conflicts lie in
  pieces of `2d` labels, each contained in a `d`-regular graph; when the groups of
  rows joined by dense links form a forest; and when every row is linked to at most
  two others.
* **Coin inequality** behind the binary elimination step.
* **Degree two.** For `d = 2` the conjecture holds for every `n ≥ 1`, and for
  `n ≥ 3` equality holds exactly for the rings; the consequence for list
  colourings with four colours per vertex.
* **A prescribed label need not extend** in `d^(n-1)` ways.
-/

/-! ## The Left to Solve definitions -/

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

/-! ## Arbitrary maximum degree `d` -/

namespace Transversals

open Finset
open scoped Classical
noncomputable section

/-- Labels: a row index and a position in the row. -/
abbrev V (n d : ℕ) := Fin n × Fin (2 * d)
/-- A partial choice: a set of labels (at most one per row in all uses below). -/
abbrev State (n d : ℕ) := Finset (V n d)

variable {n d : ℕ}

/-- Write label `v` into its row, replacing the previous choice there. -/
def put (X : State n d) (v : V n d) : State n d :=
  insert v (X.filter fun w => w.1 ≠ v.1)

/-- `v` has no neighbour among the chosen labels. -/
def Free (G : SimpleGraph (V n d)) (X : State n d) (v : V n d) : Prop :=
  ∀ w ∈ X, ¬G.Adj v w

/-- Choices with all `n` rows filled. -/
def full (F : Finset (State n d)) := F.filter fun X => X.card = n

end

open OMA.S_independent_transversals_count_at_twice_maximum_degree

variable {n d : ℕ}

/-- All independent choices with at most one vertex per row. -/
noncomputable def allStates (G : SimpleGraph (V n d)) : Finset (State n d) :=
  univ.filter fun X => Set.InjOn Prod.fst (X : Set (V n d)) ∧ ∀ v ∈ X, Free G X v

noncomputable section

/-- Reachability through full independent transversals. One step replaces
the label of one row, and may keep the same label. -/
inductive Joined (G : SimpleGraph (V n d)) (X : State n d) : State n d → Prop
  | start : X ∈ full (allStates G) → Joined G X X
  | move {Y : State n d} (v : V n d) :
      Joined G X Y → put Y v ∈ full (allStates G) → Joined G X (put Y v)

/-- The component of `X` among full independent transversals. -/
def component (G : SimpleGraph (V n d)) (X : State n d) : Finset (State n d) :=
  (full (allStates G)).filter (Joined G X)

/-- **Uniform count.** With `n ≥ 1` rows of `2d` labels and maximum degree at
most `d` there are at least `(d/20)^n` independent transversals. -/
theorem uniform_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d) :
    ((d : ℝ) / 20)^n ≤ (transversalCount n d G : ℝ) := by
  sorry

/-- **Componentwise count.** The same lower bound holds for the independent
transversals reachable from any one of them by changing one row at a time. -/
theorem component_count (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hdeg : ∀ v, degree G v ≤ d)
    (X : State n d) (hx : X ∈ full (allStates G)) :
    ((d : ℝ) / 20)^n ≤ ((component G X).card : ℝ) := by
  sorry

end

open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

/-- **Sharp count under a local degree cutoff.** There is an absolute `δ > 0`
such that `2 d^n` independent transversals exist whenever, besides maximum
degree `d`, every label has at most `δ d` neighbours in every other row. -/
theorem sparse_count :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∀ (G : SimpleGraph (Fin n × Fin (2*d))), (∀ v, degree G v ≤ d) →
      (∀ v (i : Fin n), i ≠ v.1 →
        ((univ.filter fun x : Fin (2*d) => G.Adj v (i,x)).card : ℝ) ≤ δ*d) →
      2*d^n ≤ transversalCount n d G := by
  sorry

/-- **Independent halves.** If each row contains `d` labels and no two of
these labels in different rows conflict, there are at least `2 d^n`
independent transversals. -/
theorem independent_half_count (n d : ℕ) (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2*d))) (hb : ∀ v, degree G v ≤ d)
    (halves : ∃ A : Fin n → Finset (Fin (2*d)), (∀ i, (A i).card = d) ∧
      ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj (i,x) (j,y)) :
    2*d^n ≤ transversalCount n d G := by
  sorry

noncomputable section

variable {ι : Type*} [LinearOrder ι]

/-- **Coin inequality.** For `a i, b i ≥ 0` with `a i + b i ≤ 1`, the product
over pairs of `1 - a i b j - b i a j` is at most
`∏ (1 - a i) + ∏ (1 - b i)`. -/
theorem coins (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, a i + b i ≤ 1) :
    (∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (1 - a i * b j - b i * a j)) ≤
      (∏ i ∈ s, (1 - a i)) + ∏ i ∈ s, (1 - b i) := by
  sorry

end

end Transversals

/-! ## Maximum degree two -/

noncomputable section
open Classical
namespace DegreeTwo

/-- Four labels per row. -/
abbrev Label := Fin 4
abbrev Vertex (R : Type) := R × Label
/-- A transversal: one label per row. -/
abbrev Choice (R : Type) := R → Label

/-- A conflict graph on rows `R` of four labels: symmetric, no edges inside a
row, at most two neighbours per label. -/
structure Graph (R : Type) where
  adj : Vertex R → Vertex R → Prop
  symm : ∀ {x y}, adj x y → adj y x
  cross : ∀ {x y}, adj x y → x.1 ≠ y.1
  cap : ∀ x, {y | adj x y}.ncard ≤ 2

variable {R : Type}

/-- The transversal spans no conflict. -/
def Legal (G : Graph R) (x : Choice R) : Prop :=
  ∀ i j, ¬ G.adj (i, x i) (j, x j)

/-- Number of independent transversals. -/
def count [Fintype R] (G : Graph R) : ℕ :=
  Fintype.card {x : Choice R // Legal G x}

/-- `σ` has a single orbit. -/
def Cyclic (σ : Equiv.Perm R) : Prop :=
  ∀ i j, ∃ k : ℕ, (σ^[k]) i = j

/-- A ring: rows in a cyclic order `σ`, each row split by `p` into a forward
pair and a backward pair, with complete links between facing pairs. -/
def Ring (G : Graph R) : Prop :=
  ∃ (σ : Equiv.Perm R) (p : R → (Label ≃ Bool × Fin 2)),
    Cyclic σ ∧ ∀ i j a b, G.adj (i,a) (j,b) ↔
      (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
      (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

/-- The bound `N ≥ 2 ^ (n + 1)`. -/
def Bound [Fintype R] (G : Graph R) : Prop :=
  2 ^ (Fintype.card R + 1) ≤ count G

/-- Equality in the bound. -/
def Sharp [Fintype R] (G : Graph R) : Prop :=
  count G = 2 ^ (Fintype.card R + 1)

/-- **Rings are sharp.** A ring on at least three rows has exactly `2 ^ (n + 1)` independent
transversals. -/
theorem ring_sharp {G : Graph R} [Fintype R] (hn : 3 ≤ Fintype.card R) (h : Ring G) : Sharp G := by
  sorry

variable [Fintype R]

/-- **The bound.** At least `2 ^ (n + 1)` independent transversals. -/
theorem bound [Nonempty R] (G : Graph R) : Bound G := by
  sorry

/-- **Equality.** With at least three rows the minimum is attained exactly by the rings. -/
theorem sharp_iff_ring (G : Graph R) (h3 : 3 ≤ Fintype.card R) : Sharp G ↔ Ring G := by
  sorry

open OMA.S_independent_transversals_count_at_twice_maximum_degree in
/-- The Left to Solve statement at `d = 2`. -/
theorem catalogue (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n × Fin (2 * 2)))
    (hdeg : ∀ v, degree G v ≤ 2) : 2 * 2 ^ n ≤ transversalCount n 2 G := by
  sorry

/-- The proper colourings of `G` with a colour from the list `L v` for every vertex `v`. -/
def ListColouring {C : Type} (G : SimpleGraph R) (L : R → Finset C) : Type :=
  {f : R → C // (∀ v, f v ∈ L v) ∧ ∀ v w, G.Adj v w → f v ≠ f w}

/-- **List colourings.** With lists of four colours, each colour of a vertex in the lists of at most
two neighbours, there are at least `2 ^ (n + 1)` proper colourings. -/
theorem listColouring_lower {C : Type} [Nonempty R] (G : SimpleGraph R) (L : R → Finset C)
    (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) ≤ Nat.card (ListColouring G L) := by
  sorry

/-- For at least three vertices there are more. -/
theorem listColouring_gt {C : Type} (G : SimpleGraph R) (L : R → Finset C)
    (h3 : 3 ≤ Fintype.card R) (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) < Nat.card (ListColouring G L) := by
  sorry

end DegreeTwo

end

/-! ## Conflicts inside pieces -/

namespace RegularPieces
open Classical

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
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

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
  sorry

end RegularPieces

/-! ## Rows linked to at most two others -/

namespace RingLinks
open Classical

variable {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]

/-- **Maximum degree.** At least `2 * d ^ n` independent transversals if every row has at least
`2 * d` labels and is linked to at most two others, and every label has at most `d` neighbours in
other rows. -/
theorem degree_version (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, 2 * d ≤ Fintype.card (L r))
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Average degree.** The same if each row `r` sends at most `d * |L r|` edges to other rows. -/
theorem average_version (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, 2 * d ≤ Fintype.card (L r))
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (edges : ∀ r, {e : L r × (Σ s, L s) | e.2.1 ≠ r ∧ G.Adj ⟨r, e.1⟩ e.2}.ncard ≤
      d * Fintype.card (L r)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Weights.** Independent labels, `w r a` being the probability of the label `a` in the row `r`.
The hypothesis `half` bounds the sum over the other rows `s` of the probability of an edge between
the labels chosen in `r` and `s`. -/
theorem weighted_version (G : SimpleGraph (Σ r, L r)) (w : ∀ r, L r → ℝ)
    (nonneg : ∀ r a, 0 ≤ w r a) (total : ∀ r, ∑ a, w r a = 1)
    (links : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (half : ∀ r, ∑ s ∈ Finset.univ.erase r, ∑ a, ∑ b,
      w r a * w s b * (if G.Adj ⟨r, a⟩ ⟨s, b⟩ then 1 else 0) ≤ 1 / 2) :
    2 / 2 ^ Fintype.card R ≤ ∑ x : ∀ r, L r, (∏ r, w r (x r)) *
      (if ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ then 1 else 0) := by
  sorry

end RingLinks

/-! ## Rows joined by dense links -/

namespace DenseLinks

/-- **Dense links, general form.** `D` is any graph of dense links, and the edges between two
components of `D` run along the edges of a forest `T` on the components. -/
theorem dense_links_of_subgraph {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s → ∃ a b, d ≤ a + b ∧
      (∀ v, a ≤ {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) ∧
      ∀ u, b ≤ {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (T : SimpleGraph D.ConnectedComponent) (forest : T.IsAcyclic)
    (links : ∀ u v, G.Adj u v → D.connectedComponentMk u.1 ≠ D.connectedComponentMk v.1 →
      T.Adj (D.connectedComponentMk u.1) (D.connectedComponentMk v.1)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Dense links.** `D` joins two rows if the least numbers of neighbours of their labels in the
other row add up to at least `d`. If the components of `D`, joined whenever `G` has an edge between
them, form a forest, then there are at least `2 * d ^ n` independent transversals. -/
theorem dense_links {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s ↔ r ≠ s ∧
      d ≤ (⨅ v : L r, {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) +
        ⨅ u : L s, {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (forest : (SimpleGraph.fromRel fun c c' : D.ConnectedComponent ↦
      ∃ u v, D.connectedComponentMk u.1 = c ∧ D.connectedComponentMk v.1 = c' ∧
        G.Adj u v).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- The same bound if `D` has at most two components. -/
theorem dense_links_two_components {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s ↔ r ≠ s ∧
      d ≤ (⨅ v : L r, {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) +
        ⨅ u : L s, {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (components : Nat.card D.ConnectedComponent ≤ 2) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

open scoped Classical in
/-- **Two rows.** If every element of two finite probability spaces is related to mass at least
`1 / 2` on the other side, some density supported on the relation has the right marginals, mean
square at most `2` and information at most `log 2`. -/
theorem two_rows {I J : Type*} [Fintype I] [Fintype J] (μ : I → ℝ) (ν : J → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ j, ν j = 1)
    (S : I → J → Prop) (rows : ∀ i, 1 / 2 ≤ ∑ j, if S i j then ν j else 0)
    (columns : ∀ j, 1 / 2 ≤ ∑ i, if S i j then μ i else 0) :
    ∃ f : I → J → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j ≠ 0 → S i j) ∧
      (∀ i, ∑ j, ν j * f i j = 1) ∧ (∀ j, ∑ i, μ i * f i j = 1) ∧
      ∑ i, ∑ j, μ i * ν j * f i j ^ 2 ≤ 2 ∧
      ∑ i, ∑ j, μ i * ν j * f i j * Real.log (f i j) ≤ Real.log 2 := by
  sorry

end DenseLinks

/-! ## A prescribed label need not extend `d^(n-1)` ways -/

namespace PinExample

/-- Labels of one row. -/
abbrev Label := Fin 4
/-- Vertices: (row, label). -/
abbrev V := Fin 3 × Label
/-- The directed edge list; `adj` symmetrizes it. -/
def edges (u v : V) : Bool :=
  (u == (0,0) && v.1 != 0 && v.2 == 3) ||
  (u.1 == 1 && v.1 == 2 && u.2 != 3 && v.2 != 3 && u.2 != v.2)
/-- The conflict relation. -/
def adj (u v : V) := edges u v || edges v u
/-- All twelve vertices. -/
def vs : List V := (List.finRange 3).flatMap fun i => (List.finRange 4).map fun j => (i,j)
/-- Number of independent transversals using label `a` in row `0`. -/
def count (a : Label) := ((List.finRange 4).flatMap fun b =>
  (List.finRange 4).filter fun c =>
    !(adj (0,a) (1,b) || adj (0,a) (2,c) || adj (1,b) (2,c))).length

/-- Maximum degree at most two, no edge inside a row, and the label `(0,0)`
extends in only three ways, fewer than `2^(3-1)`. -/
theorem counterexample :
    (∀ i : Fin 3, ∀ j : Fin 4, (vs.filter (adj (i,j))).length ≤ 2) ∧
    (∀ i : Fin 3, ∀ j k : Fin 4, adj (i,j) (i,k) = false) ∧
    (List.finRange 4).map count = [3,10,10,10] ∧ count 0 < 2^(3-1) := by
  sorry

end PinExample
