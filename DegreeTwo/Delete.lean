module

public import DegreeTwo.Basic

@[expose] public section

/-! Deleting rows and adding conflicts.  All mixtures use a uniform finite
index type: a move with integer multiplicity is repeated that many times. -/

noncomputable section
open Classical
namespace DegreeTwo.Delete

variable {R : Type} [Fintype R]

/-- A vertex of the rows `S` as a vertex of all rows. -/
def includeV {S : Finset R} (x : Vertex ↥S) : Vertex R := (x.1.val, x.2)

/-- The number of neighbours of `x` in the relation `A`. -/
def deg {V : Type} [Fintype V] (A : V → V → Prop) (x : V) : ℕ :=
  ∑ y, if A x y then 1 else 0

lemma ncard_eq_sum {V : Type} [Fintype V] (P : V → Prop) :
    {y | P y}.ncard = ∑ y, if P y then 1 else 0 := by
  rw [← Set.fintypeCard_eq_ncard]
  change Fintype.card {y // P y} = _
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

/-- Edges from a fixed vertex to the labels of S. -/
def contacts (G : Graph R) (S : Finset R) (x : Vertex R) : ℕ :=
  ∑ y : Vertex ↥S, if G.adj x (includeV y) then 1 else 0

lemma split_cap (G : Graph R) (D : Finset R) (x : Vertex R) :
    contacts G D x + contacts G Dᶜ x ≤ 2 := by
  have hx := G.cap x
  rw [ncard_eq_sum, Fintype.sum_prod_type] at hx
  unfold contacts
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  let f := fun r : R => ∑ a : Label, if G.adj x (r, a) then 1 else 0
  change (∑ r : ↥D, f r.val) + (∑ r : ↥(Dᶜ), f r.val) ≤ 2
  rw [Finset.sum_coe_sort D f, Finset.sum_coe_sort Dᶜ f, Finset.sum_add_sum_compl]
  exact hx

/-- An added relation can use at most the incidences lost at each
surviving vertex. Parallel copies and same-row edges are unnecessary. -/
structure Move (G : Graph R) (D : Finset R) where
  add : Vertex ↥(Dᶜ) → Vertex ↥(Dᶜ) → Prop
  symm : ∀ {x y}, add x y → add y x
  cross : ∀ {x y}, add x y → x.1 ≠ y.1
  budget : ∀ x, deg add x ≤ contacts G D (includeV x)

variable {G : Graph R} {D : Finset R}

/-- The graph on the remaining rows after the move `M`. -/
def rewire (M : Move G D) : Graph ↥(Dᶜ) where
  adj x y := G.adj (includeV x) (includeV y) ∨ M.add x y
  symm := fun h => h.imp (fun e => G.symm e) (fun e => M.symm e)
  cross := by
    intro x y e eq
    rcases e with old|new
    · exact G.cross old (congrArg Subtype.val eq)
    · exact M.cross new eq
  cap := by
    intro x
    rw [ncard_eq_sum]
    have h := split_cap G D (includeV x)
    have b := M.budget x
    apply le_trans _ (show contacts G Dᶜ (includeV x) + deg M.add x ≤ 2 by omega)
    unfold contacts deg
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    split_ifs <;> grind

/-- Directed counts, so each ordinary internal edge costs two incidences. -/
def internal (G : Graph R) (D : Finset R) :=
  ∑ x : Vertex ↥D, contacts G D (includeV x)

theorem move_budget (M : Move G D) :
    (∑ x, deg M.add x) + internal G D ≤ 8 * D.card := by
  have rev : (∑ x : Vertex ↥(Dᶜ), contacts G D (includeV x)) =
      ∑ y : Vertex ↥D, contacts G Dᶜ (includeV y) := by
    unfold contacts
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    rw [show G.adj (includeV x) (includeV y) ↔ G.adj (includeV y) (includeV x)
        from ⟨fun e => G.symm e, fun e => G.symm e⟩]
  refine le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun x _ => M.budget x) _) ?_
  unfold internal
  rw [rev, add_comm, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun y _ => split_cap G D (includeV y)) ?_
  simp [Vertex, Label, Fintype.card_prod]
  omega

/-! ## The deletion inequality -/

/-- A full choice from an outside choice and a choice on the deleted rows. -/
def glue (D : Finset R) (x : Choice ↥(Dᶜ)) (y : Choice ↥D) : Choice R :=
  fun r => if h : r ∈ D then y ⟨r, h⟩ else x ⟨r, Finset.mem_compl.mpr h⟩

/-- Number of completions of an outside choice on the deleted rows. -/
def ext (G : Graph R) (D : Finset R) (x : Choice ↥(Dᶜ)) : ℕ :=
  Fintype.card {y : Choice ↥D // Legal G (glue D x y)}

/-- The outside choice spans no edge of `G`. -/
def OutLegal (G : Graph R) (D : Finset R) (x : Choice ↥(Dᶜ)) : Prop :=
  ∀ i j, ¬ G.adj (includeV (i, x i)) (includeV (j, x j))

/-- A choice is its outside part glued to its deleted part. -/
def splitEquiv (D : Finset R) : Choice R ≃ Choice ↥(Dᶜ) × Choice ↥D where
  toFun z := (fun r => z r.1, fun r => z r.1)
  invFun p := glue D p.1 p.2
  left_inv z := by
    funext r
    by_cases h : r ∈ D <;> simp [glue, h]
  right_inv p := by
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · have : r.1 ∉ D := Finset.mem_compl.mp r.2
      simp [glue, this]
    · simp [glue, r.2]

lemma count_eq_sum_ext (G : Graph R) (D : Finset R) :
    count G = ∑ x, ext G D x := by
  unfold count ext
  rw [Fintype.card_subtype, Finset.card_filter, ← (splitEquiv D).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.card_subtype, Finset.card_filter]
  rfl

/-- **Deletion inequality.** Delete the rows `D` and rewire by a weighted family
of moves. If for every outside choice the surviving weight, times `2^|D|`, is at
most the total weight times its number of completions, then
`2^|D| · Σ w_i N(G_i) ≤ (Σ w_i) · N(G)`. -/
theorem deletion {ι : Type} [Fintype ι] (G : Graph R) (D : Finset R)
    (w : ι → ℕ) (M : ι → Move G D)
    (h : ∀ x : Choice ↥(Dᶜ), OutLegal G D x →
      2 ^ D.card * ∑ i, (if Legal (rewire (M i)) x then w i else 0)
        ≤ (∑ i, w i) * ext G D x) :
    2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ (∑ i, w i) * count G := by
  have hx : ∀ x : Choice ↥(Dᶜ), 2 ^ D.card * ∑ i, (if Legal (rewire (M i)) x then w i else 0)
      ≤ (∑ i, w i) * ext G D x := by
    intro x
    by_cases hl : OutLegal G D x
    · exact h x hl
    · have hn : ∀ i, ¬ Legal (rewire (M i)) x := fun i hL =>
        hl fun a b e => hL a b (Or.inl e)
      simp [hn]
  have lhs : ∑ i, w i * count (rewire (M i)) =
      ∑ x, ∑ i, (if Legal (rewire (M i)) x then w i else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold count
    rw [Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [lhs, count_eq_sum_ext G D, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => hx x

end DegreeTwo.Delete
