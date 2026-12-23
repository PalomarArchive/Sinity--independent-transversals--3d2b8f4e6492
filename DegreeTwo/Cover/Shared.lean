module

public import DegreeTwo.Cover.Links

@[expose] public section

/-!
# Notions shared by the later reductions
-/

namespace DegreeTwo

variable {R : Type} [Fintype R]

/-- The nine-cycle configuration with its labels named: the link between `r` and `s` is the path
`b1 - a0 - b0 - a1` and `a0 - b0 - a1 - u - a2 - v - b2 - w - b1 - a0` is a cycle, with `u, v, w`
outside the two rows. In the notes: `a0, a1, a2 = 0, 1, 2`, `b0, b1, b2 = 4, 5, 6`,
`u, v, w = a, b, c`, and the labels off the cycle are `3` and `7`. -/
def NineAt (G : Graph R) (r s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R) : Prop :=
  a0 ≠ a1 ∧ a2 ≠ a0 ∧ a2 ≠ a1 ∧ b0 ≠ b1 ∧ b2 ≠ b0 ∧ b2 ≠ b1 ∧
  link G r s = {(a0, b0), (a0, b1), (a1, b0)} ∧
  u.1 ≠ r ∧ u.1 ≠ s ∧ v.1 ≠ r ∧ v.1 ≠ s ∧ w.1 ≠ r ∧ w.1 ≠ s ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
  G.adj (r, a1) u ∧ G.adj u (r, a2) ∧ G.adj (r, a2) v ∧ G.adj v (s, b2) ∧
  G.adj (s, b2) w ∧ G.adj w (s, b1)

omit [Fintype R] in
theorem nineCycle_iff {G : Graph R} {r s : R} :
    NineCycle G r s ↔ ∃ a0 a1 a2 b0 b1 b2 u v w, NineAt G r s a0 a1 a2 b0 b1 b2 u v w :=
  Iff.rfl

/-- The type of a row: the number of donors it receives (`q_0`, `q_2`, `q_3` in the notes). -/
noncomputable def qtype (G : Graph R) (r : R) : ℕ := (donors G r).card

/-! ## Hits and donors -/

variable {G : Graph R}

omit [Fintype R] in
theorem mem_hits {r : R} {u : Vertex R} {a : Label} : a ∈ hits G r u ↔ G.adj u (r, a) := by
  simp [hits]

theorem mem_donors {r : R} {u : Vertex R} : u ∈ donors G r ↔ (hits G r u).card = 2 := by
  simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A vertex adjacent to two different labels of `r` hits exactly these two. -/
theorem hits_eq_pair {r : R} {u : Vertex R} {a a' : Label} (hne : a ≠ a')
    (h1 : G.adj u (r, a)) (h2 : G.adj u (r, a')) : hits G r u = {a, a'} := by
  have hsub : ({a, a'} : Finset Label) ⊆ hits G r u := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [mem_hits]
    rcases hb with rfl | rfl
    · exact h1
    · exact h2
  have hle : (hits G r u).card ≤ 2 := Cover.card_label_le G u r
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hne]
  exact hle

/-- A vertex with two neighbours in the row `r` is a donor of `r`. -/
theorem mem_donors_of_two {r : R} {u : Vertex R} {a a' : Label} (hne : a ≠ a')
    (h1 : G.adj u (r, a)) (h2 : G.adj u (r, a')) : u ∈ donors G r := by
  rw [mem_donors, hits_eq_pair hne h1 h2, Finset.card_pair hne]

/-- The two neighbours of a donor in the row it donates to. -/
theorem exists_two_of_mem_donors {r : R} {u : Vertex R} (h : u ∈ donors G r) :
    ∃ a a' : Label, a ≠ a' ∧ G.adj u (r, a) ∧ G.adj u (r, a') := by
  obtain ⟨a, a', hne, he⟩ := Finset.card_eq_two.mp (mem_donors.mp h)
  exact ⟨a, a', hne, mem_hits.mp (by simp [he]), mem_hits.mp (by simp [he])⟩

/-- Three different labels are the images of `0, 1, 2` under a permutation. -/
theorem exists_perm_three {a0 a1 a2 : Label} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∃ σ : Equiv.Perm Label, σ 0 = a0 ∧ σ 1 = a1 ∧ σ 2 = a2 := by
  refine ⟨Equiv.swap 0 a0 * Equiv.swap 1 (Equiv.swap 0 a0 a1) *
    Equiv.swap 2 (Equiv.swap 1 (Equiv.swap 0 a0 a1) (Equiv.swap 0 a0 a2)), ?_⟩
  revert a0 a1 a2
  decide

end DegreeTwo
