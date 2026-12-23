module

public import DegreeTwo.Count.Types
public import DegreeTwo.Count.Assemble

@[expose] public section

/-!
# The restrictions used at eleven rows

`Restricted11`: exactly the structural restrictions that the counting argument of
`qpfull/bivar/README.md` uses. It is `Reduced` without the clause `one_donor`.
`type_counts11`: the two counts of row types of the note, for an arbitrary `Layout`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count11
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The structural restrictions used at eleven rows: sparse links (`pivots`), the nine-cycle
analysis (`nine`), the restrictions on receiving rows (`nine/more`) and the count of rows of
type 0 (`dtc/linked`, `mixed`). -/
structure Restricted11 (G : Graph R) : Prop where
  /-- sparse links -/
  sparse : Sparse G
  /-- the nine-cycle exception, all together or all separate -/
  nine : ∀ {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R},
    NineAt G r s a0 a1 a2 b0 b1 b2 u v w →
    (a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) → (b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) →
    NineTogether G r s a3 b3 u v w ∨ NineSeparate G r s a3 b3 u v w
  /-- the restrictions on receiving rows -/
  receiving : Receiving G
  /-- the count of rows of type 0 -/
  q0_rows :
    2 * (Finset.univ.filter fun r => qtype G r = 2 ∧ ∀ s, ¬ NineCycle G r s).card +
      3 * (Finset.univ.filter fun r => qtype G r = 3).card +
      (Finset.univ.filter fun r => ∃ (s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
        NineAt G r s a0 a1 a2 b0 b1 b2 u v w ∧ qtype G u.1 = 0).card ≤
    (Finset.univ.filter fun r => qtype G r = 0).card

theorem Restricted11.restricted (h : Restricted11 G) : Restricted G := ⟨h.sparse, h.nine⟩

theorem _root_.DegreeTwo.Reduced.restricted11 (h : Reduced G) : Restricted11 G :=
  ⟨h.sparse, h.nine, h.receiving, h.q0_rows⟩

private theorem fourth11 (a0 a1 a2 : Label) : ∃ a3 : Label, a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 := by
  revert a0 a1 a2
  decide

private theorem three_le_card11 {α : Type} [DecidableEq α] {S : Finset α} {x y z : α}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ S.card := by
  have h3 : ({x, y, z} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hsub : ({x, y, z} : Finset α) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  omega

/-- **Counts of row types** (`qpfull/bivar/README.md`): `n_0 - 2 n_2 - n_4 ≥ 0` and `n_3 ≤ 1`,
for an arbitrary layout. -/
theorem type_counts11 (lay : Layout G) (h : Restricted11 G) :
    2 * (Finset.univ.filter fun r => lay.q r = 2).card +
        (Finset.univ.filter fun r => lay.q r = 4).card ≤
      (Finset.univ.filter fun r => lay.q r = 0).card ∧
    (Finset.univ.filter fun r => lay.q r = 3).card ≤ 1 := by
  have qt := fun r => Layout.qtype_eq lay r
  have e3 : ∀ r, qtype G r = 3 ↔ lay.q r = 3 := by
    intro r
    rw [qt r]
    by_cases h0 : lay.q r = 0 <;> by_cases h3 : lay.q r = 3 <;> simp [h0, h3]
  have e0 : ∀ r, qtype G r = 0 ↔ lay.q r = 0 := by
    intro r
    rw [qt r]
    by_cases h0 : lay.q r = 0 <;> by_cases h3 : lay.q r = 3 <;> simp [h0, h3]
  constructor
  · have hA : (Finset.univ.filter fun r => lay.q r = 2) ⊆
        (Finset.univ.filter fun r => qtype G r = 2 ∧ ∀ s, ¬ NineCycle G r s) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨by rw [qt r, ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩
      intro s hn
      by_cases hs : s ∈ lay.blk r
      · have hc := lay.blk_card r
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hc
        have hsr : s = r := Finset.card_le_one.mp (by omega) s hs r (lay.mem_blk r)
        subst hsr
        obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, _, _, _, _, _, _, hl, -⟩ := hn
        have hm : (a0, b0) ∈ DegreeTwo.link G s s := by
          rw [hl]
          simp
        exact G.cross (mem_link.mp hm) rfl
      · exact lay.not_nine hs hn
    have hB : (Finset.univ.filter fun r => lay.q r = 3) ⊆
        (Finset.univ.filter fun r => qtype G r = 3) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (e3 r).mpr hr
    have hC : (Finset.univ.filter fun r => lay.q r = 4) ⊆
        (Finset.univ.filter fun r => ∃ (s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
          NineAt G r s a0 a1 a2 b0 b1 b2 u v w ∧ qtype G u.1 = 0) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hc := lay.blk_card r
      rw [ite_eq_left hr] at hc
      obtain ⟨s, hs, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (lay.blk r).card) r
      have h3 := lay.nine_of_block hs hne
      have hn : NineCycle G r s := by
        rcases h.sparse.links r s (Ne.symm hne) with h2 | hn
        · omega
        · exact hn
      obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hnA⟩ := nineCycle_iff.mp hn
      obtain ⟨a3, ha3⟩ := fourth11 a0 a1 a2
      obtain ⟨b3, hb3⟩ := fourth11 b0 b1 b2
      rcases h.nine hnA ha3 hb3 with ht | hsep
      · exfalso
        obtain ⟨hru, hsu, -⟩ := tog_partner h.restricted hnA ha3 hb3 ht
        obtain ⟨-, -, -, -, -, -, -, hu1, hu2, -⟩ := id hnA
        have hu : u.1 ∈ lay.blk r := by
          by_contra hu
          exact lay.not_nine hu hru
        have := three_le_card11 (x := r) (y := s) (z := u.1) (lay.mem_blk r) hs hu (Ne.symm hne)
          (Ne.symm hu1) (Ne.symm hu2)
        omega
      · exact ⟨s, a0, a1, a2, b0, b1, b2, u, v, w, hnA, qtype_eq_zero.mpr hsep.rowA.noDonor⟩
    have hD : (Finset.univ.filter fun r => qtype G r = 0) ⊆
        (Finset.univ.filter fun r => lay.q r = 0) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (e0 r).mp hr
    have := h.q0_rows
    have cA := Finset.card_le_card hA
    have cB := Finset.card_le_card hB
    have cC := Finset.card_le_card hC
    have cD := Finset.card_le_card hD
    omega
  · rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h.receiving.q3_unique a b ((e3 a).mpr ha) ((e3 b).mpr hb)

end DegreeTwo.Count11
