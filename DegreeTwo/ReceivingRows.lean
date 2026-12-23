module

public import DegreeTwo.ReceivingRows.Triangle

@[expose] public section

/-!
# Restrictions on rows receiving double hits

The Proposition of `nine/more/README.md` for a smallest counterexample, with its case coverage:
`BigCrit.receiving`. The deletions behind it are the kernel checks `ReceivingRows.ext33`,
`ReceivingRows.ext32`, `ReceivingRows.ext22` (two receiving rows of types `q_3 q_3`, `q_3 q_2`,
`q_2 q_2`: every matching of at most two conflicts and every slot configuration) and
`ReceivingRows.tri_ok` (three rows of type `q_2` with a triangle on their spares).

A row has type `qtype G r`, the number of its donors. Its labels are told apart by
`hitCount G r a`, the number of donors hitting `a`: the spare has `0`, a peripheral of a row of
type `q_2` has `1`, and the centre has `2`.
-/

noncomputable section
open Classical
namespace DegreeTwo
open Cover ReceivingRows

variable {R : Type} [Fintype R]

/-- The restrictions on receiving rows. -/
structure Receiving (G : Graph R) : Prop where
  /-- every row has type `q_0`, `q_2` or `q_3` -/
  types : ∀ r, qtype G r = 0 ∨ qtype G r = 2 ∨ qtype G r = 3
  /-- a receiving row is `σ 0, σ 1, σ 2, σ 3` with the spare `σ 3`; in type `q_2` the centre is
  `σ 0` and the peripherals are `σ 1`, `σ 2`; in type `q_3` the other three labels are hit by two
  donors each -/
  shape : ∀ r, qtype G r ≠ 0 → ∃ σ : Equiv.Perm Label, ∀ a : Label,
    hitCount G r (σ a) = if a = 3 then 0 else if qtype G r = 3 ∨ a = 0 then 2 else 1
  /-- **at most one row has type `q_3`** -/
  q3_unique : ∀ r s, qtype G r = 3 → qtype G s = 3 → r = s
  /-- **the neighbours of a row of type `q_3` are all in rows of type `q_0`** -/
  q3_nbrs : ∀ (r : R) (a : Label) (v : Vertex R), qtype G r = 3 → G.adj (r, a) v →
    qtype G v.1 = 0
  /-- **two rows of type `q_2`, unless joined by the three-conflict link of a nine-cycle, have at
  most one conflict between them; it meets a spare; and if it is present, every common outside
  neighbour completes a triangle on the two spares, and there is at most one** -/
  q2_link : ∀ r s, r ≠ s → qtype G r = 2 → qtype G s = 2 → ¬ NineCycle G r s →
    (link G r s).card ≤ 1 ∧
    (∀ a b, G.adj (r, a) (s, b) → IsSpare G r a ∨ IsSpare G s b) ∧
    (∀ a b, G.adj (r, a) (s, b) → ∀ (u : Vertex R) (a' b' : Label), Common G r s u a' b' →
      a' = a ∧ b' = b ∧ IsSpare G r a ∧ IsSpare G s b) ∧
    (∀ a b, G.adj (r, a) (s, b) → ∀ (u u' : Vertex R) (a' b' a'' b'' : Label),
      Common G r s u a' b' → Common G r s u' a'' b'' → u = u')
  /-- **no triangle has all three labels in receiving rows** -/
  triangle : ∀ x y z : Vertex R, G.adj x y → G.adj y z → G.adj x z →
    qtype G x.1 = 0 ∨ qtype G y.1 = 0 ∨ qtype G z.1 = 0
  /-- **restriction 1: two nonadjacent rows of type `q_2` have at most two common neighbours,
  and the endpoint pairs of two common neighbours do not both join peripherals, are not both the
  pair of spares, and are not two spare-peripheral pairs with a spare in each row** -/
  q2_nonadj : ∀ r s, r ≠ s → qtype G r = 2 → qtype G s = 2 → link G r s = ∅ →
    (∀ (u1 u2 u3 : Vertex R) (a1 b1 a2 b2 a3 b3 : Label), Common G r s u1 a1 b1 →
      Common G r s u2 a2 b2 → Common G r s u3 a3 b3 → u1 = u2 ∨ u1 = u3 ∨ u2 = u3) ∧
    (∀ (u u' : Vertex R) (a b a' b' : Label), u ≠ u' → Common G r s u a b →
      Common G r s u' a' b' →
      ¬ (IsPeripheral G r a ∧ IsPeripheral G s b ∧ IsPeripheral G r a' ∧ IsPeripheral G s b') ∧
      ¬ (IsSpare G r a ∧ IsSpare G s b ∧ IsSpare G r a' ∧ IsSpare G s b') ∧
      ¬ (IsSpare G r a ∧ IsPeripheral G s b ∧ IsPeripheral G r a' ∧ IsSpare G s b'))
  /-- **restriction 2: between a row of type `q_3` and a row of type `q_2` (they are never
  adjacent), the endpoints in the `q_2` row of two common neighbours are a peripheral and the
  spare** -/
  q3_q2 : ∀ r s, qtype G r = 3 → qtype G s = 2 →
    link G r s = ∅ ∧
    ∀ (u u' : Vertex R) (a b a' b' : Label), u ≠ u' → Common G r s u a b →
      Common G r s u' a' b' →
      (IsSpare G s b ∧ IsPeripheral G s b') ∨ (IsPeripheral G s b ∧ IsSpare G s b')
  /-- a common outside neighbour of a receiving row and another row ends at the spare, or at a
  peripheral of a row of type `q_2` -/
  endpoint : ∀ (r s : R) (u : Vertex R) (a b : Label), r ≠ s → qtype G r ≠ 0 →
    Common G r s u a b → IsSpare G r a ∨ (qtype G r = 2 ∧ IsPeripheral G r a)

/-- A smallest counterexample satisfies the restrictions on receiving rows. -/
theorem BigCrit.receiving {G : Graph R} (h : BigCrit G) : Receiving G where
  types := fun r => qtype_cases (h.allowed r)
  shape := fun _ hq => row_shape h hq
  q3_unique := fun _ _ hr hs => pair33 h hr hs
  q3_nbrs := fun _ _ _ hr hv => q3_neighbours h hr hv
  q2_link := by
    intro r s hrs hr hs hn
    obtain ⟨h1, h2, h3, -⟩ := pair22 h hrs hr hs hn
    refine ⟨h1, h2, h3, ?_⟩
    intro a b hab u u' a' b' a'' b'' hu hu'
    obtain ⟨e1, -, -, -⟩ := h3 a b hab u a' b' hu
    obtain ⟨e3, -, -, -⟩ := h3 a b hab u' a'' b'' hu'
    -- `(r, a)` has the neighbours `(s, b)` and `u`; `u'` is a third one unless `u' = u`
    have hu1 : G.adj (r, a) u := by rw [← e1]; exact G.symm hu.2.2.1
    have hu2 : G.adj (r, a) u' := by rw [← e3]; exact G.symm hu'.2.2.1
    have hsu : (s, b) ≠ u := fun e => hu.2.1 (by rw [← e])
    rcases nbr_cases G hab hu1 hsu hu2 with e | e
    · exact absurd (by rw [e]) hu'.2.1
    · exact e.symm
  triangle := fun _ _ _ hxy hyz hxz => no_receiving_triangle h hxy hyz hxz
  q2_nonadj := by
    intro r s hrs hr hs hl
    have hn : ¬ NineCycle G r s := by
      rintro ⟨a0, a1, a2, b0, b1, b2, u, v, w, -, -, -, -, -, -, hlink, -⟩
      have hm : (a0, b0) ∈ link G r s := by rw [hlink]; simp
      rw [hl] at hm
      exact absurd hm (Finset.notMem_empty _)
    obtain ⟨-, -, -, h4⟩ := pair22 h hrs hr hs hn
    obtain ⟨h5, h6⟩ := h4 hl
    refine ⟨h5, ?_⟩
    intro u u' a b a' b' hne hu hu'
    obtain ⟨n1, n2, n3⟩ := h6 u u' a b a' b' hne hu hu'
    have hp : ∀ {t : R} {c : Label}, IsPeripheral G t c → ¬ IsSpare G t c := by
      intro t c hc hs'
      unfold IsPeripheral at hc
      unfold IsSpare at hs'
      omega
    exact ⟨fun ⟨p1, p2, p3, p4⟩ => n1 ⟨hp p1, hp p2, hp p3, hp p4⟩, n2,
      fun ⟨p1, p2, p3, p4⟩ => n3 ⟨p1, hp p2, hp p3, p4⟩⟩
  q3_q2 := fun _ _ hr hs => pair32 h hr hs
  endpoint := fun _ _ _ _ _ hrs hq hu => common_endpoint h hrs hq hu

end DegreeTwo
