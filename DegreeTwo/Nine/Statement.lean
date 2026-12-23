module

public import DegreeTwo.Cover.Shared

@[expose] public section

/-!
# The nine-cycle exception: statement

The Proposition of `nine/README.md`. In the notation of the note the two rows of the link are
`A = 0123` and `B = 4567`, the link is `04 05 14` and the cycle is
`0 - 4 - 1 - a - 2 - b - 6 - c - 5 - 0`. Here the rows are `r`, `s`, the cycle is given by
`NineAt G r s a0 a1 a2 b0 b1 b2 u v w` (`u, v, w` are `a, b, c`), and `a3`, `b3` are the labels
`3`, `7` off the cycle. `R_x` is the row `x.1` of a vertex `x`.

The predicates are stated in terms of adjacency, rows and `donors` (a *double hit* received by a
row is a donor of that row).
-/

namespace DegreeTwo

variable {R : Type} [Fintype R]

/-- The row `t` is full: every label of it has two neighbours. -/
def FullRow (G : Graph R) (t : R) : Prop :=
  ∀ a : Label, ∃ x y : Vertex R, x ≠ y ∧ G.adj (t, a) x ∧ G.adj (t, a) y

/-- The rows `r`, `s` have no contact with the row of `p` except at `p` itself. -/
def OnlyAt (G : Graph R) (r s : R) (p : Vertex R) : Prop :=
  ∀ x y : Vertex R, (x.1 = r ∨ x.1 = s) → y.1 = p.1 → G.adj x y → y = p

/-- No conflict joins the rows `t` and `t'`. -/
def NoEdges (G : Graph R) (t t' : R) : Prop :=
  ∀ x y : Vertex R, x.1 = t → y.1 = t' → ¬ G.adj x y

/-- No two labels of the row `t` have a common neighbour. -/
def Scattered (G : Graph R) (t : R) : Prop :=
  ∀ q q' y : Vertex R, q.1 = t → q'.1 = t → q ≠ q' → G.adj q y → ¬ G.adj q' y

/-- The labels `p` and `q` have the same two neighbours, which lie in distinct rows other than
`r`, `s`, `t`, and the label `o` has no neighbour in common with `p` or `q`. -/
def SharedPair (G : Graph R) (r s t : R) (p q o : Vertex R) : Prop :=
  (∃ z1 z2 : Vertex R, z1.1 ≠ z2.1 ∧ z1.1 ≠ r ∧ z1.1 ≠ s ∧ z1.1 ≠ t ∧ z2.1 ≠ r ∧ z2.1 ≠ s ∧
    z2.1 ≠ t ∧ G.adj p z1 ∧ G.adj p z2 ∧ G.adj q z1 ∧ G.adj q z2) ∧
  ∀ y : Vertex R, G.adj o y → ¬ G.adj p y ∧ ¬ G.adj q y

/-- **All together.** `R_a = R_b = R_c = C`. Each of `A`, `B`, `C` receives exactly two double
hits. Their three labels off the cycle (`(r, a3)`, `(s, b3)` and the label `(C, c3)` that is none
of `a, b, c`) are pairwise nonadjacent; two of them have the same two neighbours, in distinct
outside rows; the third has no neighbour in common with them. -/
structure NineTogether (G : Graph R) (r s : R) (a3 b3 : Label) (u v w : Vertex R) : Prop where
  rows : u.1 = v.1 ∧ v.1 = w.1
  hitsA : (donors G r).card = 2
  hitsB : (donors G s).card = 2
  hitsC : (donors G u.1).card = 2
  off : ∀ c3 : Label, (u.1, c3) ≠ u → (u.1, c3) ≠ v → (u.1, c3) ≠ w →
    ¬ G.adj (r, a3) (s, b3) ∧ ¬ G.adj (r, a3) (u.1, c3) ∧ ¬ G.adj (s, b3) (u.1, c3) ∧
    (SharedPair G r s u.1 (r, a3) (s, b3) (u.1, c3) ∨
      SharedPair G r s u.1 (r, a3) (u.1, c3) (s, b3) ∨
      SharedPair G r s u.1 (s, b3) (u.1, c3) (r, a3))

/-- What the separate case says about each of the rows `R_a`, `R_b`, `R_c` (the row of `p`): it is
full, receives no double hit, has no further contact with `A`, `B`, and the neighbours of its
labels are all distinct. -/
structure CycleRow (G : Graph R) (r s : R) (p : Vertex R) : Prop where
  full : FullRow G p.1
  noDonor : donors G p.1 = ∅
  only : OnlyAt G r s p
  scattered : Scattered G p.1

/-- The row `R_b` in the separate case: none of the six neighbours of its three labels other
than `b` meets `A` or `B`. -/
structure MidRow (G : Graph R) (r s : R) (p : Vertex R) : Prop extends CycleRow G r s p where
  apart : ∀ q y x : Vertex R, q.1 = p.1 → q ≠ p → G.adj q y → (x.1 = r ∨ x.1 = s) → ¬ G.adj y x

/-- The row `R_a` in the separate case (`p = a`, `e` the label `7`), and `R_c` (`p = c`, `e` the
label `3`): at most one of the six neighbours of its three labels other than `p` meets `A` or
`B`, and then it meets `e`. -/
structure SideRow (G : Graph R) (r s : R) (p e : Vertex R) : Prop extends CycleRow G r s p where
  meets : ∀ q y x : Vertex R, q.1 = p.1 → q ≠ p → G.adj q y → (x.1 = r ∨ x.1 = s) → G.adj y x →
    x = e
  once : ∀ q y q' y' : Vertex R, q.1 = p.1 → q ≠ p → G.adj q y → G.adj y e →
    q'.1 = p.1 → q' ≠ p → G.adj q' y' → G.adj y' e → y = y'

/-- A common neighbour `z` of the labels `3` and `7` in the separate case: its row is none of
`A, B, R_a, R_b, R_c`, receives no double hit and has no other contact with `A`, `B`. When `z` is
the only common neighbour (`x = 1`), `R_z` is full and has no edges to `R_a, R_b, R_c`. -/
structure ZRow (G : Graph R) (r s : R) (a3 b3 : Label) (u v w z : Vertex R) : Prop where
  outside : z.1 ≠ r ∧ z.1 ≠ s ∧ z.1 ≠ u.1 ∧ z.1 ≠ v.1 ∧ z.1 ≠ w.1
  noDonor : donors G z.1 = ∅
  only : OnlyAt G r s z
  single : (∀ z' : Vertex R, G.adj (r, a3) z' → G.adj (s, b3) z' → z' = z) →
    FullRow G z.1 ∧ NoEdges G z.1 u.1 ∧ NoEdges G z.1 v.1 ∧ NoEdges G z.1 w.1

/-- **All separate.** `R_a, R_b, R_c` are pairwise distinct, full, receive no double hits and
have no further contact with `A`, `B`, with the statements on the neighbours of their other
labels. Every common neighbour `z` of `3` and `7` (there are at most two, as a label has at most
two neighbours) lies in a separate row with the properties of `ZRow`. -/
structure NineSeparate (G : Graph R) (r s : R) (a3 b3 : Label) (u v w : Vertex R) : Prop where
  rows : u.1 ≠ v.1 ∧ v.1 ≠ w.1 ∧ u.1 ≠ w.1
  rowA : SideRow G r s u (s, b3)
  rowB : MidRow G r s v
  rowC : SideRow G r s w (r, a3)
  common : ∀ z : Vertex R, G.adj (r, a3) z → G.adj (s, b3) z → ZRow G r s a3 b3 u v w z
  apart : ∀ z z' : Vertex R, G.adj (r, a3) z → G.adj (s, b3) z → G.adj (r, a3) z' →
    G.adj (s, b3) z' → z ≠ z' → z.1 ≠ z'.1

end DegreeTwo
