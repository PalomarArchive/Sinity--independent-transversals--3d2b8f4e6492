module

public import DegreeTwo.Entropy.Good

@[expose] public section

/-!
# Restoration of the linear terms

A switch `x ↔ y` of a row `j` that opens labels in the row `A` carries the linear term `α` at the
receiving assignment and `-β` at the giving one. Summed over all legal assignments, both are found
at the receiving one, where the newly free labels share them.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Cover DegreeTwo.Nine
variable {R : Type} [Fintype R] {G : Graph R}

namespace Layout
variable {L : Layout G}

/-! ## Switches -/

theorem mem_free {x : Choice R} {r : R} {a : Label} : a ∈ free G x r ↔
    ∀ j, ¬ G.adj (r, a) (j, x j) := by
  simp [free, freeOn]

omit [Fintype R] in
theorem sw_self (x : Choice R) (j : R) (w : Label) : L.sw x j w j = w := Function.update_self ..
omit [Fintype R] in
theorem sw_ne (x : Choice R) {j r : R} (w : Label) (h : r ≠ j) : L.sw x j w r = x r :=
  Function.update_of_ne h ..

theorem sw_free (x : Choice R) (j : R) (w : Label) : free G (L.sw x j w) j = free G x j := by
  ext a
  rw [mem_free, mem_free]
  refine forall_congr' fun i => ?_
  by_cases h : i = j
  · subst h
    exact ⟨fun _ e => G.cross e rfl, fun _ e => G.cross e rfl⟩
  · rw [sw_ne x w h]

theorem sw_legal {x : Choice R} (hx : Legal G x) {j : R} {w : Label} (hw : w ∈ free G x j) :
    Legal G (L.sw x j w) := by
  intro i k e
  by_cases hi : i = j
  · subst hi
    by_cases hk : k = i
    · exact G.cross e hk.symm
    · rw [sw_self, sw_ne x w hk] at e
      exact mem_free.mp hw k e
  · by_cases hk : k = j
    · subst hk
      rw [sw_self, sw_ne x w hi] at e
      exact mem_free.mp hw i (G.symm e)
    · rw [sw_ne x w hi, sw_ne x w hk] at e
      exact hx i k e

omit [Fintype R] in
theorem sw_back (x : Choice R) (j : R) (w : Label) : L.sw (L.sw x j w) j (x j) = x := by
  funext r
  by_cases h : r = j
  · subst h; exact sw_self _ _ _
  · rw [sw_ne _ _ h, sw_ne _ _ h]

theorem mem_alts {x : Choice R} {j : R} {w : Label} : w ∈ L.alts x j ↔ w ≠ x j ∧
    w ∈ free G x j := mem_erase

theorem alts_back {x : Choice R} (hx : Legal G x) {j : R} {w : Label} (hw : w ∈ L.alts x j) :
    x j ∈ L.alts (L.sw x j w) j := by
  rw [mem_alts, sw_self, sw_free]
  exact ⟨(mem_alts.mp hw).1.symm, self_free hx j⟩

theorem alts_card {x : Choice R} (hx : Legal G x) {j : R} {w : Label} (hw : w ∈ L.alts x j) :
    (L.alts (L.sw x j w) j).card = (L.alts x j).card := by
  unfold alts
  rw [sw_self, sw_free, card_erase_of_mem (mem_alts.mp hw).2, card_erase_of_mem (self_free hx j)]

/-- Summed over the legal assignments, a switch can be read from either end. -/
theorem sum_switch (L : Layout G) (j : R) (F : Choice R → Choice R → ℝ) :
    ∑ x ∈ legal G, ∑ w ∈ L.alts x j, F x (L.sw x j w) = ∑ x ∈ legal G, ∑ w ∈ L.alts x j,
      F (L.sw x j w) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨L.sw p.1 j p.2, p.1 j⟩) (fun p => ⟨L.sw p.1 j p.2, p.1 j⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, w⟩ hp
    obtain ⟨hx, hw⟩ := mem_sigma.mp hp
    have hl := (mem_filter.mp hx).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, sw_legal (L := L) hl (mem_alts.mp hw).2⟩,
      alts_back hl hw⟩
  · rintro ⟨x, w⟩ hp
    obtain ⟨hx, hw⟩ := mem_sigma.mp hp
    have hl := (mem_filter.mp hx).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, sw_legal (L := L) hl (mem_alts.mp hw).2⟩,
      alts_back hl hw⟩
  · rintro ⟨x, w⟩ _
    simp only [sw_back, sw_self]
  · rintro ⟨x, w⟩ _
    simp only [sw_back, sw_self]
  · rintro ⟨x, w⟩ _
    simp only [sw_back]

/-! ## The average over the earlier rows -/

omit [Fintype R] in
/-- A row is later than `r` earlier ones out of twelve with weight `(12 - r) / 156`. -/
theorem avg_later {T : Finset R} (hT : T.card = 12) (φ : R → ℕ → ℝ) :
    avg T (fun E => ∑ j ∈ T \ E, φ j E.card) = ∑ j ∈ T, ∑ r ∈ range 12,
      ((12 - r : ℝ) / 156) * φ j r := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm' (s' := fun j => (T.erase j).powerset) (t' := T)]
  · refine sum_congr rfl fun j hj => ?_
    have h11 : (T.erase j).card = 11 := by rw [card_erase_of_mem hj, hT]
    rw [sum_powerset_apply_card (fun r => ow T.card r * φ j r), h11, hT]
    refine sum_congr rfl fun r hr => ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    congr 1
    have := mem_range.mp hr
    unfold ow
    interval_cases r <;> norm_num [Nat.choose]
  · intro E j
    simp only [mem_powerset, mem_sdiff, subset_erase]
    tauto

/-- The price of a restored switch is the average of its two linear terms. -/
theorem move_table : ∀ i < 13, ∀ k < 13, pMove i k =
    ∑ r ∈ range 12, (12 - r : ℤ) * 27720 * (((tr i k r).2.1 : ℤ) - (tr i k r).2.2) := by
  decide +kernel

theorem state_lt (x : Choice R) (r : R) : state G x r < 13 := by
  have h : (free G x r).card ≤ 4 := le_trans (card_le_univ _) (by simp)
  unfold state stateOn stateOf
  change (if qtype G r = 0 then (free G x r).card else _) < 13
  split_ifs <;> first | omega | (change _ + (free G x r).card < 13; omega)

theorem flux_sum (x : Choice R) (A j : R) (κ : ℕ → ℝ) (s : Finset ℕ) (f h : ℕ → ℕ → ℕ → ℝ) :
    ∑ r ∈ s, κ r * L.flux x A j (f r) (h r) =
      L.flux x A j (fun i k => ∑ r ∈ s, κ r * f r i k) (fun i k => ∑ r ∈ s, κ r * h r i k) := by
  unfold flux
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [sum_div]
    exact sum_congr rfl fun r _ => (mul_div_assoc _ _ _).symm
  · rw [sum_div]
    exact sum_congr rfl fun r _ => (mul_div_assoc _ _ _).symm
  · simp

/-- The row `A` has one free label at `x` and another number at `y`. -/
def Opens (G : Graph R) (A : R) (x y : Choice R) : Prop := (free G x A).card = 1 ∧
    (free G y A).card ≠ 1

/-- Both linear terms of a switch, collected at the receiving end. -/
theorem sum_flux (L : Layout G) (A j : R) (f h : ℕ → ℕ → ℝ) :
    ∑ x ∈ legal G, L.flux x A j f h = ∑ x ∈ legal G, ∑ w ∈ L.alts x j,
      if Opens G A x (L.sw x j w) then
        (f (state G x A) (state G (L.sw x j w) A) + h (state G x A) (state G (L.sw x j w) A)) /
          (L.alts x j).card
      else 0 := by
  have e1 : ∀ x ∈ legal G, L.flux x A j f h =
      ∑ w ∈ L.alts x j,
        (if Opens G A x (L.sw x j w) then f (state G x A) (state G (L.sw x j w) A) /
        (L.alts x j).card else 0) +
      ∑ w ∈ L.alts x j, (if Opens G A (L.sw x j w) x then
        h (state G (L.sw x j w) A) (state G x A) / (L.alts (L.sw x j w) j).card else 0) := by
    intro x hx
    rw [← sum_add_distrib]
    unfold flux
    refine sum_congr rfl fun w hw => ?_
    rw [alts_card (mem_filter.mp hx).2 hw]
    unfold Opens
    by_cases h1 : (free G x A).card = 1 <;> by_cases h2 : (free G (L.sw x j w) A).card = 1
      <;> simp [h1, h2]
  rw [sum_congr rfl e1, sum_add_distrib,
    ← sum_switch L j
      (fun x y => if Opens G A x y then h (state G x A) (state G y A) / (L.alts x j).card else 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [add_div]
  · rw [add_zero]

/-- The averaged linear terms of all assignments, in the units of `moveSum`. -/
theorem sum_tax (L : Layout G) (A : R) (hT : (L.T A).card = 12) :
    RR * UNIT * ∑ x ∈ legal G, avg (L.T A) (L.tax x A) = ∑ x ∈ legal G, ∑ j ∈ L.T A,
      ∑ w ∈ L.alts x j,
      if Opens G A x (L.sw x j w) then
        (pMove (state G x A) (state G (L.sw x j w) A) : ℝ) / (L.alts x j).card else 0 := by
  have hU : (UNIT : ℝ) ≠ 0 := by unfold UNIT; norm_num
  have e1 : ∀ x, avg (L.T A) (L.tax x A) = ∑ j ∈ L.T A, L.flux x A j
      (fun i k => ∑ r ∈ range 12, ((12 - r : ℝ) / 156) * ((tr i k r).2.1 / UNIT))
      (fun i k => ∑ r ∈ range 12, ((12 - r : ℝ) / 156) * (-((tr i k r).2.2 / UNIT))) := by
    intro x
    refine (avg_later hT fun j r =>
      L.flux x A j (fun i k => (tr i k r).2.1 / UNIT) (fun i k => -((tr i k r).2.2 / UNIT))).trans
      ?_
    exact sum_congr rfl fun j _ => flux_sum x A j (fun r => (12 - r : ℝ) / 156) (range 12)
      (fun r i k => (tr i k r).2.1 / UNIT) (fun r i k => -((tr i k r).2.2 / UNIT))
  simp only [e1]
  rw [sum_comm, sum_congr rfl fun j _ => sum_flux L A j _ _,
    sum_comm (s := legal G) (t := L.T A), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [move_table _ (state_lt x A) _ (state_lt _ A), ← mul_div_assoc]
    congr 1
    push_cast
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold RR
    push_cast
    field_simp
    ring
  · rw [mul_zero]

/-! ## The shares of the freed labels -/

/-- A switch that changes the free labels of `A` happens in one of the twelve rows. -/
theorem Good.free_eq (h : L.Good) {x : Choice R} {A j : R} (hj : j ∉ L.T A) (w : Label) :
    free G (L.sw x j w) A = free G x A := by
  ext a
  rw [mem_free, mem_free]
  refine forall_congr' fun i => ?_
  by_cases hi : i = j
  · subst hi
    exact ⟨fun _ e => hj (h.adj_T e), fun _ e => hj (h.adj_T e)⟩
  · rw [sw_ne x w hi]

theorem share_le {p : ℤ} {b f : ℕ} (hb : 0 < b) (hf : 0 < f) :
    ((f * (p / ((b * f : ℕ) : ℤ)) : ℤ) : ℝ) ≤ (p : ℝ) / b := by
  have hc : ((b * f : ℕ) : ℤ) ≠ 0 := by positivity
  have h := Int.ediv_mul_le p hc
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  push_cast at h ⊢
  have : ((f : ℤ) * (p / ((b : ℤ) * f)) * b : ℤ) ≤ p := by linarith [h]
  exact_mod_cast this

theorem Good.moveSum_le (h : L.Good) {x : Choice R} (hx : Legal G x) (A : R) :
    ((∑ a, L.moveSum (A, a) x : ℤ) : ℝ) ≤ ∑ j ∈ L.T A, ∑ w ∈ L.alts x j,
      if Opens G A x (L.sw x j w) then
        (pMove (state G x A) (state G (L.sw x j w) A) : ℝ) / (L.alts x j).card else 0 := by
  by_cases hm : (free G x A).card = 1
  · -- the only free label is the selected one
    have hfx : free G x A = {x A} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp hm
      have := self_free hx A
      rw [ha, mem_singleton] at this
      rw [ha, this]
    set q : R → Label → ℤ := fun j w => pMove (state G x A) (state G (L.sw x j w) A) /
      (((L.alts x j).card * (free G (L.sw x j w) A \ free G x A).card : ℕ) : ℤ) with hq
    have e : ∑ a, L.moveSum (A, a) x = ∑ j ∈ univ.erase A, ∑ w ∈ L.alts x j,
        ((free G (L.sw x j w) A \ free G x A).card : ℤ) * q j w := by
      have e1 : ∀ a : Label, L.moveSum (A, a) x = ∑ j ∈ univ.erase A, ∑ w ∈ L.alts x j,
          if a ∈ free G (L.sw x j w) A \ free G x A then q j w else 0 := by
        intro a
        unfold moveSum
        by_cases ha : Sel x (A, a)
        · rw [ite_eq_right (fun c => c.2 ha)]
          symm
          refine sum_eq_zero fun j _ => sum_eq_zero fun w _ => ite_eq_right fun c => ?_
          have hs : x A = a := ha
          rw [mem_sdiff, hfx, mem_singleton] at c
          exact c.2 hs.symm
        · rw [ite_eq_left ⟨hm, ha⟩]
          refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
          have hs : ¬ a = x A := fun c => ha c.symm
          refine if_congr ?_ rfl rfl
          rw [mem_sdiff, hfx, mem_singleton]
          exact (and_iff_left hs).symm
      simp only [e1]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [e, Int.cast_sum]
    have hsub : L.T A ⊆ univ.erase A := fun j hj =>
      mem_erase.mpr ⟨fun c => h.T_not A (c ▸ hj), mem_univ _⟩
    rw [← sum_subset hsub]
    · refine sum_le_sum fun j hj => ?_
      rw [Int.cast_sum]
      refine sum_le_sum fun w hw => ?_
      have hjA : A ≠ j := fun c => h.T_not A (c ▸ hj)
      have hself : x A ∈ free G (L.sw x j w) A := by
        have := self_free (sw_legal (L := L) hx (mem_alts.mp hw).2) A
        rwa [sw_ne x w hjA] at this
      by_cases ho : (free G (L.sw x j w) A).card = 1
      · have hf0 : free G (L.sw x j w) A \ free G x A = ∅ := by
          obtain ⟨a, ha⟩ := card_eq_one.mp ho
          rw [ha, mem_singleton] at hself
          rw [ha, hfx, hself, sdiff_self]
          rfl
        rw [ite_eq_right (fun c => c.2 ho), hf0]
        simp
      · rw [ite_eq_left ⟨hm, ho⟩]
        have hf : 0 < (free G (L.sw x j w) A \ free G x A).card := by
          rw [card_pos]
          by_contra hc
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset, hfx] at hc
          exact ho (by rw [Subset.antisymm hc (singleton_subset_iff.mpr hself), card_singleton])
        exact share_le (card_pos.mpr ⟨w, hw⟩) hf
    · intro j _ hj
      push_cast
      refine sum_eq_zero fun w _ => ?_
      rw [h.free_eq hj w, sdiff_self]
      simp
  · have z : ∀ a, L.moveSum (A, a) x = 0 := fun a => ite_eq_right fun c => hm c.1
    simp only [z, sum_const_zero, Int.cast_zero]
    refine le_of_eq
      (Eq.symm (sum_eq_zero fun j _ => sum_eq_zero fun w _ => ite_eq_right fun c => hm c.1))

/-- **Restoring conflicts.** The gain at the row `A` from the moved conflicts, summed over all
independent transversals, is at most the averaged tax. -/
theorem Good.restore (h : L.Good) (A : R) : ((∑ x ∈ legal G, ∑ a, L.moveSum (A, a) x : ℤ) : ℝ) ≤
    RR * UNIT * ∑ x ∈ legal G, avg (L.T A) (L.tax x A) := by
  rw [sum_tax L A (h.T_card A), Int.cast_sum]
  exact sum_le_sum fun x hx => h.moveSum_le (mem_filter.mp hx).2 A

end Layout
end DegreeTwo.Entropy
