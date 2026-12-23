module

public import DegreeTwo.Pivots
public import DegreeTwo.Nine
public import DegreeTwo.ReceivingRows
public import DegreeTwo.GroupedDeletion

@[expose] public section

/-!
# The structural reductions together

A smallest counterexample has sparse links (`DegreeTwo.Pivots`), satisfies the nine-cycle
proposition (`DegreeTwo.Nine`) and the restrictions on receiving rows (`DegreeTwo.ReceivingRows`),
and a row of type 0 sends at most one donor (`DegreeTwo.GroupedDeletion`).

* The hypotheses `NineTogetherHyp`, `NineSeparateHyp`, `OneQ3`, `Q3Nbrs` of
  `DegreeTwo.GroupedDeletion` hold for a smallest counterexample (`BigCrit.nineTogetherHyp`,
  `BigCrit.nineSeparateHyp`, `BigCrit.oneQ3`, `BigCrit.q3Nbrs`), so its results hold unconditionally
  (`BigCrit.two_type2`, `BigCrit.q2_q3`, `BigCrit.q0_one_donor`, `BigCrit.q0_count_type2`,
  `BigCrit.q0_count`, `BigCrit.q0Donors_q3`, `BigCrit.q0_rows`).
* `Reduced` collects the reductions; `mainBound_of_reduced` says that only
  reduced graphs have to be counted.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover DegreeTwo.GroupedDeletion

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## The hypotheses of the grouped deletions -/

private theorem s1_fourth (x y z : Label) : ∃ c : Label, c ≠ x ∧ c ≠ y ∧ c ≠ z := by
  revert x y z
  decide

/-- The restrictions on receiving rows give `OneQ3`. -/
theorem BigCrit.oneQ3 (h : BigCrit G) : OneQ3 G := h.receiving.q3_unique

/-- The restrictions on receiving rows give `Q3Nbrs`. -/
theorem BigCrit.q3Nbrs (h : BigCrit G) : Q3Nbrs G :=
  fun r hr a v hv => h.receiving.q3_nbrs r a v hr hv

/-- The nine-cycle proposition gives `NineTogetherHyp`: if `u` and `w` share a row, the nine-cycle
is in the "together" case, where that row receives two donors. -/
theorem BigCrit.nineTogetherHyp (h : BigCrit G) : NineTogetherHyp G := by
  intro r s a0 a1 a2 b0 b1 b2 u v w hn huw
  obtain ⟨a3, ha3⟩ := s1_fourth a0 a1 a2
  obtain ⟨b3, hb3⟩ := s1_fourth b0 b1 b2
  rcases nine_cycle_cases h.toCrit hn ha3 hb3 with ht | hsep
  · intro he
    have hc := ht.hitsC
    rw [he, Finset.card_empty] at hc
    exact absurd hc (by decide)
  · exact absurd huw hsep.rows.2.2

/-- The nine-cycle proposition gives `NineSeparateHyp`: if the row of `u` receives no donor, the
nine-cycle is in the "separate" case, where that row meets `r, s` only at `u`; as `u` already has
its two neighbours `(r, a1)`, `(r, a2)` in `r`, it has no conflict with `s`. -/
theorem BigCrit.nineSeparateHyp (h : BigCrit G) : NineSeparateHyp G := by
  intro r s a0 a1 a2 b0 b1 b2 u v w hn hd l m hadj
  obtain ⟨a3, ha3⟩ := s1_fourth a0 a1 a2
  obtain ⟨b3, hb3⟩ := s1_fourth b0 b1 b2
  rcases nine_cycle_cases h.toCrit hn ha3 hb3 with ht | hsep
  · have hc := ht.hitsC
    rw [hd, Finset.card_empty] at hc
    exact absurd hc (by decide)
  · obtain ⟨_, _, h21, _, _, _, hl, _, _, _, _, _, _, _, _, _, e1, e2, _⟩ := hn
    have hrs : r ≠ s := by
      have m0 : (a0, b0) ∈ link G r s := by rw [hl]; simp
      exact G.cross (mem_link.mp m0)
    have hyu : ((u.1, l) : Vertex R) = u :=
      hsep.rowA.only (s, m) (u.1, l) (Or.inr rfl) rfl (G.symm hadj)
    have hus : G.adj u (s, m) := by rw [← hyu]; exact hadj
    have hne : ((r, a1) : Vertex R) ≠ (r, a2) := fun e => h21 (congrArg Prod.snd e).symm
    rcases nbr_cases G (G.symm e1) e2 hne hus with e | e
    · exact hrs (congrArg Prod.fst e).symm
    · exact hrs (congrArg Prod.fst e).symm

/-! ## The results of the grouped deletions, unconditionally -/

/-- **Proposition of `dtc/linked/README.md`.** In a smallest counterexample, a row of type 0
does not send donors to two different rows of type 2. -/
theorem BigCrit.two_type2 (hmin : BigCrit G) {b r s : R}
    (hb : qtype G b = 0) (hr : qtype G r = 2) (hs : qtype G s = 2) (hrs : r ≠ s)
    {x y : Vertex R} (hx : x ∈ donors G r) (hy : y ∈ donors G s) (hxb : x.1 = b) (hyb : y.1 = b) :
    False :=
  DegreeTwo.two_type2 hmin hmin.nineTogetherHyp hb hr hs hrs hx hy hxb hyb

/-- **`dtc/linked/mixed.md`, the remaining case.** In a smallest counterexample, a row of type 0
does not send donors to a row of type 2 and to a row of type 3. -/
theorem BigCrit.q2_q3 (hmin : BigCrit G) {b r s : R}
    (hb : qtype G b = 0) (hr : qtype G r = 2) (hs : qtype G s = 3)
    {x y : Vertex R} (hx : x ∈ donors G r) (hy : y ∈ donors G s) (hxb : x.1 = b) (hyb : y.1 = b) :
    False :=
  DegreeTwo.q2_q3 hmin hmin.nineSeparateHyp hmin.q3Nbrs hb hr hs hx hy hxb hyb

/-- **Proposition of `dtc/linked/mixed.md`.** In a smallest counterexample, a row of type 0
sends at most one donor in total: two donors lying in such a row are equal. -/
theorem BigCrit.q0_one_donor (hmin : BigCrit G) {b r s : R} (hb : qtype G b = 0) {x y : Vertex R}
    (hx : x ∈ donors G r) (hy : y ∈ donors G s) (hxb : x.1 = b) (hyb : y.1 = b) : x = y :=
  DegreeTwo.q0_one_donor hmin hmin.nineTogetherHyp hmin.nineSeparateHyp hmin.oneQ3 hmin.q3Nbrs
    hb hx hy hxb hyb

/-- **Counting clause of `dtc/linked/README.md`.** The rows of type 2 receive at most as many
donors from rows of type 0 as there are rows of type 0. -/
theorem BigCrit.q0_count_type2 (hmin : BigCrit G) :
    ∑ r ∈ Finset.univ.filter (fun r => qtype G r = 2), q0Donors G r ≤
      (Finset.univ.filter fun r => qtype G r = 0).card :=
  DegreeTwo.q0_count_type2 hmin hmin.nineTogetherHyp

/-- **Counting clause of `dtc/linked/mixed.md`**, invariant form: all rows together receive at most
as many donors from rows of type 0 as there are rows of type 0. -/
theorem BigCrit.q0_count (hmin : BigCrit G) :
    ∑ r, q0Donors G r ≤ (Finset.univ.filter fun r => qtype G r = 0).card :=
  DegreeTwo.q0_count hmin hmin.nineTogetherHyp hmin.nineSeparateHyp hmin.oneQ3 hmin.q3Nbrs

/-- A row of type 3 receives its three donors from rows of type 0. -/
theorem BigCrit.q0Donors_q3 (hmin : BigCrit G) {r : R} (hr : qtype G r = 3) : q0Donors G r = 3 :=
  DegreeTwo.q0Donors_q3 hmin.q3Nbrs hr

/-- **`dtc/linked/mixed.md`, Proposition, second sentence.** With `a` the rows of type 2 in no
nine-cycle, `b` the rows of type 3 and `c2` the rows of nine-cycles whose outside donor lies in a
row of type 0, there are at least `2a + 3b + c2` rows of type 0. -/
theorem BigCrit.q0_rows (hmin : BigCrit G) :
    2 * (Finset.univ.filter fun r => qtype G r = 2 ∧ ∀ s, ¬ NineCycle G r s).card +
      3 * (Finset.univ.filter fun r => qtype G r = 3).card +
      (Finset.univ.filter fun r => ∃ (s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
        NineAt G r s a0 a1 a2 b0 b1 b2 u v w ∧ qtype G u.1 = 0).card ≤
    (Finset.univ.filter fun r => qtype G r = 0).card :=
  DegreeTwo.q0_rows hmin hmin.nineTogetherHyp hmin.nineSeparateHyp hmin.oneQ3 hmin.q3Nbrs

/-! ## Summary -/

/-- The structural reductions: sparse links, the nine-cycle exception, the restrictions on receiving
rows, and the donors from rows of type 0. -/
structure Reduced (G : Graph R) : Prop where
  /-- sparse links -/
  sparse : Sparse G
  /-- the nine-cycle exception, all together or all separate -/
  nine : ∀ {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R},
    NineAt G r s a0 a1 a2 b0 b1 b2 u v w →
    (a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) → (b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) →
    NineTogether G r s a3 b3 u v w ∨ NineSeparate G r s a3 b3 u v w
  /-- the restrictions on receiving rows -/
  receiving : Receiving G
  /-- a row of type 0 sends at most one donor -/
  one_donor : ∀ {b r s : R} {x y : Vertex R}, qtype G b = 0 → x ∈ donors G r →
    y ∈ donors G s → x.1 = b → y.1 = b → x = y
  /-- the count of rows of type 0 -/
  q0_rows :
    2 * (Finset.univ.filter fun r => qtype G r = 2 ∧ ∀ s, ¬ NineCycle G r s).card +
      3 * (Finset.univ.filter fun r => qtype G r = 3).card +
      (Finset.univ.filter fun r => ∃ (s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
        NineAt G r s a0 a1 a2 b0 b1 b2 u v w ∧ qtype G u.1 = 0).card ≤
    (Finset.univ.filter fun r => qtype G r = 0).card

/-- A critical graph with at least one row which is a counterexample or has at least eleven rows
satisfies all the reductions. -/
theorem BigCrit.reduced (h : BigCrit G) (r0 : R) : Reduced G where
  sparse := h.sparse r0
  nine := fun hn ha3 hb3 => nine_cycle_cases h.toCrit hn ha3 hb3
  receiving := h.receiving
  one_donor := fun hb hx hy hxb hyb => h.q0_one_donor hb hx hy hxb hyb
  q0_rows := h.q0_rows

/-- A smallest counterexample with at least one row satisfies all the reductions. -/
theorem MinCex.reduced (h : MinCex G) (r0 : R) : Reduced G := h.bigCrit.reduced r0

/-- **Section 1 of the paper.** It suffices to prove the bound for graphs satisfying all the
structural reductions, assuming the bound for fewer rows. -/
theorem mainBound_of_reduced
    (h : ∀ (R : Type) [Fintype R] (G : Graph R),
      (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) → Reduced G → Bound G) : MainBound := by
  intro n hn
  by_contra hc
  obtain ⟨R, inst, G, h4, hnb, hmin, _⟩ := minimal_counterexample ⟨n, hn, hc⟩
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r0⟩ := hR
  have hm : MinCex G := ⟨hnb, hmin⟩
  exact hnb (h R G hmin (hm.reduced r0))

end DegreeTwo
