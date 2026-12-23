module

public import DegreeTwo.GroupedDeletion.MixedTop

@[expose] public section

/-!
# Counting the rows of type 0

The counting clauses of `dtc/linked/README.md` and `dtc/linked/mixed.md`: the donors that lie in
rows of type 0 lie in pairwise different rows, so there are at least as many rows of type 0 as such
donors.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover DegreeTwo.GroupedDeletion

variable {R : Type} [Fintype R] {G : Graph R}

/-- The number of donors of row `r` that lie in rows of type 0. -/
def q0Donors (G : Graph R) (r : R) : ℕ := ((donors G r).filter fun u => qtype G u.1 = 0).card

/-- If a row of type 0 sends donors to at most one row of `T`, and at most one donor to it,
then the donors from rows of type 0 into rows of `T` number at most the rows of type 0. -/
theorem q0_count_of (T : Finset R)
    (h : ∀ r ∈ T, ∀ s ∈ T, ∀ x ∈ donors G r, ∀ y ∈ donors G s, qtype G x.1 = 0 →
      x.1 = y.1 → x = y) :
    ∑ r ∈ T, q0Donors G r ≤ (Finset.univ.filter fun r => qtype G r = 0).card := by
  classical
  let U := T.biUnion fun r => (donors G r).filter fun u => qtype G u.1 = 0
  have hU : U.card = ∑ r ∈ T, q0Donors G r := by
    refine Finset.card_biUnion ?_
    intro r _ s _ hrs
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    exact hrs (donor_unique (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu').1)
  rw [← hU]
  refine Finset.card_le_card_of_injOn (fun u => u.1) ?_ ?_
  · intro u hu
    obtain ⟨r, _, hu⟩ := Finset.mem_biUnion.mp hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (Finset.mem_filter.mp hu).2
  · intro u hu v hv huv
    obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    exact h r hr s hs u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hu).2 huv

/-- **Counting clause of `dtc/linked/README.md`.** The rows of type 2 receive at most as many
donors from rows of type 0 as there are rows of type 0. -/
theorem q0_count_type2 (hmin : BigCrit G) (h9t : NineTogetherHyp G) :
    ∑ r ∈ Finset.univ.filter (fun r => qtype G r = 2), q0Donors G r ≤
      (Finset.univ.filter fun r => qtype G r = 0).card := by
  refine q0_count_of _ ?_
  intro r hr s hs x hx y hy h0 hxy
  rw [Finset.mem_filter] at hr hs
  by_cases hrs : r = s
  · subst hrs
    have hb : donors G x.1 = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors hy
    have hp' : G.adj (x.1, y.2) (r, p) := by rw [hxy]; exact hp
    have := donor_only hmin hx hb y.2 p hp'
    exact Prod.ext hxy this.symm
  · exact (two_type2 hmin h9t h0 hr.2 hs.2 hrs hx hy rfl hxy.symm).elim

/-- **Counting clause of `dtc/linked/mixed.md`**, invariant form: all rows together receive at most
as many donors from rows of type 0 as there are rows of type 0. -/
theorem q0_count (hmin : BigCrit G) (h9t : NineTogetherHyp G) (h9s : NineSeparateHyp G)
    (h31 : OneQ3 G)
    (h3 : Q3Nbrs G) :
    ∑ r, q0Donors G r ≤ (Finset.univ.filter fun r => qtype G r = 0).card := by
  refine q0_count_of _ ?_
  intro r _ s _ x hx y hy h0 hxy
  exact q0_one_donor hmin h9t h9s h31 h3 h0 hx hy rfl hxy.symm

/-- A row of type 2 outside nine-cycles receives both donors from rows of type 0. -/
theorem q0Donors_ordinary (hmin : BigCrit G) {r : R} (hr : qtype G r = 2)
    (hn : ∀ s, ¬ NineCycle G r s) : q0Donors G r = 2 := by
  have he : ((donors G r).filter fun u => qtype G u.1 = 0) = donors G r := by
    refine Finset.filter_true_of_mem ?_
    intro u hu
    rcases sender_cases hmin hu with h | h
    · rw [qtype, h, Finset.card_empty]
    · exact (hn u.1 h.swap).elim
  rw [q0Donors, he]
  exact hr

/-- A row of type 3 receives its three donors from rows of type 0. -/
theorem q0Donors_q3 (h3 : Q3Nbrs G) {r : R} (hr : qtype G r = 3) : q0Donors G r = 3 := by
  have he : ((donors G r).filter fun u => qtype G u.1 = 0) = donors G r := by
    refine Finset.filter_true_of_mem ?_
    intro u hu
    obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors hu
    exact h3 r hr p u (G.symm hp)
  rw [q0Donors, he]
  exact hr

/-- A row of a nine-cycle whose outside donor lies in a row of type 0 (a separate block). -/
theorem q0Donors_nine {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (h : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) (hu : qtype G u.1 = 0) : 1 ≤ q0Donors G r := by
  obtain ⟨_, _, h21, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, _⟩ := h
  have hd := (donor_of_adj (fun e => h21 e.symm) (G.symm e1) e2).1
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hd, hu⟩⟩

/-- **`dtc/linked/mixed.md`, Proposition, second sentence.** With `a` the rows of type 2 in no
nine-cycle, `b` the rows of type 3 and `c2` the rows of nine-cycles whose outside donor lies in a
row of type 0 (two rows for each separate nine-cycle block, so `c2 = 2c`), there are at least
`2a + 3b + c2` rows of type 0. -/
theorem q0_rows (hmin : BigCrit G) (h9t : NineTogetherHyp G) (h9s : NineSeparateHyp G)
    (h31 : OneQ3 G)
    (h3 : Q3Nbrs G) :
    2 * (Finset.univ.filter fun r => qtype G r = 2 ∧ ∀ s, ¬ NineCycle G r s).card +
      3 * (Finset.univ.filter fun r => qtype G r = 3).card +
      (Finset.univ.filter fun r => ∃ (s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
        NineAt G r s a0 a1 a2 b0 b1 b2 u v w ∧ qtype G u.1 = 0).card ≤
    (Finset.univ.filter fun r => qtype G r = 0).card := by
  classical
  set A := Finset.univ.filter fun r => qtype G r = 2 ∧ ∀ s, ¬ NineCycle G r s
  set B := Finset.univ.filter fun r => qtype G r = 3
  set C := Finset.univ.filter fun r => ∃ (s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
        NineAt G r s a0 a1 a2 b0 b1 b2 u v w ∧ qtype G u.1 = 0
  have hA : 2 * A.card = ∑ r ∈ A, q0Donors G r := by
    rw [Finset.sum_congr rfl (fun r hr => q0Donors_ordinary hmin (Finset.mem_filter.mp hr).2.1
      (Finset.mem_filter.mp hr).2.2), Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hB : 3 * B.card = ∑ r ∈ B, q0Donors G r := by
    rw [Finset.sum_congr rfl (fun r hr => q0Donors_q3 h3 (Finset.mem_filter.mp hr).2),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hC : C.card ≤ ∑ r ∈ C, q0Donors G r := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum ?_
    intro r hr
    obtain ⟨s, a0, a1, a2, b0, b1, b2, u, v, w, hn, hu⟩ := (Finset.mem_filter.mp hr).2
    exact q0Donors_nine hn hu
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro r ha hb
    have h1 := (Finset.mem_filter.mp ha).2.1
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro r hab hc
    obtain ⟨s, a0, a1, a2, b0, b1, b2, u, v, w, hn, _⟩ := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp hab with ha | hb
    · exact (Finset.mem_filter.mp ha).2.2 s (nineCycle_iff.mpr ⟨_, _, _, _, _, _, _, _, _, hn⟩)
    · obtain ⟨_, _, _, g01, _, _, hl, _⟩ := hn
      have m0 : (a0, b0) ∈ link G r s := by rw [hl]; simp
      have m1 : (a0, b1) ∈ link G r s := by rw [hl]; simp
      have e0 := mem_link.mp m0
      have hq := h3 r (Finset.mem_filter.mp hb).2 a0 (s, b0) e0
      have hd := (donor_of_adj g01 e0 (mem_link.mp m1)).1
      have : (donors G s).card = 0 := hq
      rw [Finset.card_eq_zero] at this
      rw [this] at hd
      exact Finset.notMem_empty _ hd
  calc 2 * A.card + 3 * B.card + C.card
      ≤ ∑ r ∈ A, q0Donors G r + ∑ r ∈ B, q0Donors G r + ∑ r ∈ C, q0Donors G r := by
        rw [hA, hB]; exact Nat.add_le_add_left hC _
    _ = ∑ r ∈ A ∪ B ∪ C, q0Donors G r := by
        rw [Finset.sum_union hABC, Finset.sum_union hAB]
    _ ≤ ∑ r, q0Donors G r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := q0_count hmin h9t h9s h31 h3

end DegreeTwo
