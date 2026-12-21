module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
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
* **Coin inequality** behind the binary elimination step.
* **Degree two.** For `d = 2` only the *components* listed below are proved. The
  full degree-two theorem (`MainBound`) is a computer-assisted result and is
  **not** proved in Lean; `catalogue_of_mainBound` and `mainBound_of_restricted`
  are the formal reductions to it.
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

/-! ## Maximum degree two: verified components -/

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

/-- The conjectured bound `N ≥ 2^(n+1)`. -/
def Bound [Fintype R] (G : Graph R) : Prop :=
  2 ^ (Fintype.card R + 1) ≤ count G

/-- Equality in the conjectured bound. -/
def Sharp [Fintype R] (G : Graph R) : Prop :=
  count G = 2 ^ (Fintype.card R + 1)

end DegreeTwo

end

noncomputable section
open Classical
namespace DegreeTwo

variable {R : Type} [Fintype R]

/-- Labels of row `r` adjacent to `u`. -/
def hits (G : Graph R) (r : R) (u : Vertex R) : Finset Label :=
  Finset.univ.filter fun a => G.adj u (r, a)

/-- Labels with two neighbours in row `r`. -/
def donors (G : Graph R) (r : R) : Finset (Vertex R) :=
  Finset.univ.filter fun u => (hits G r u).card = 2

/-- No donor; or two or three donors hitting distinct pairs that cover exactly
three labels (two pairs sharing a label, or the three pairs of a triangle). -/
def AllowedDonors (G : Graph R) (r : R) : Prop :=
  donors G r = ∅ ∨
  (((donors G r).card = 2 ∨ (donors G r).card = 3) ∧
    Set.InjOn (hits G r) (donors G r) ∧
    ((donors G r).biUnion (hits G r)).card = 3)

/-- The bound for every graph with `n` rows. -/
def BoundAt (n : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), Fintype.card R = n → Bound G

/-- **One, two and three rows.** -/
theorem bound_small (G : Graph R) (h1 : 1 ≤ Fintype.card R) (h3 : Fintype.card R ≤ 3) :
    Bound G := by
  sorry

/-- **One-row donor restriction**, with full case coverage. If the bound holds
for every graph on the other rows and fails for `G`, the donors to every row are
as in `AllowedDonors`. -/
theorem one_row_restriction (G : Graph R) (r : R)
    (hs : ∀ G' : Graph ↥(({r} : Finset R)ᶜ), Bound G') (hG : ¬ Bound G) :
    AllowedDonors G r := by
  sorry

/-- **A smallest counterexample**, as far as formalized: at least four rows,
and the donor restriction in every row. -/
theorem minimal_counterexample (h : ∃ n, 1 ≤ n ∧ ¬ BoundAt n) :
    ∃ (R : Type) (_ : Fintype R) (G : Graph R),
      4 ≤ Fintype.card R ∧ ¬ Bound G ∧
      (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) ∧
      ∀ r, AllowedDonors G r := by
  sorry

end DegreeTwo

end

noncomputable section
open Classical
namespace DegreeTwo

variable {R : Type} {G : Graph R}

/-- **Rings are sharp.** A ring on at least three rows has exactly `2^(n+1)`
independent transversals. -/
theorem ring_sharp [Fintype R] (hn : 3 ≤ Fintype.card R) (h : Ring G) : Sharp G := by
  sorry

end DegreeTwo

end

namespace DegreeTwo
open OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- The degree-two theorem for all `n ≥ 1`. **Not proved in Lean.** -/
def MainBound : Prop := ∀ n, 1 ≤ n → BoundAt n

/-- **Reduction to restricted graphs.** `MainBound` follows once it is proved for
graphs with at least four rows that satisfy the donor restriction in every row,
assuming it for fewer rows. -/
theorem mainBound_of_restricted
    (h : ∀ (R : Type) [Fintype R] (G : Graph R), 4 ≤ Fintype.card R →
      (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) →
      (∀ r, AllowedDonors G r) → Bound G) : MainBound := by
  sorry

/-- **Link to the catalogue.** `MainBound` gives the Left to Solve inequality at
`d = 2`. -/
theorem catalogue_of_mainBound (h : MainBound) (n : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n × Fin (2 * 2))) (hdeg : ∀ v, degree G v ≤ 2) :
    2 * 2 ^ n ≤ transversalCount n 2 G := by
  sorry

end DegreeTwo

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
