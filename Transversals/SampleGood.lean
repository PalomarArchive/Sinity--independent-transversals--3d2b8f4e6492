module

public import Transversals.Sample

@[expose] public section

/-! Restrictions of a good draw and witnesses for the first violated load. -/
namespace Transversals.Sparse.Sample
open Finset Transversals.Batch
open scoped Classical
noncomputable section

variable {n d D : ℕ} {L : ℝ} {G : SimpleGraph (V n d)}

theorem good_mono (S T : State n D) (hs : S ⊆ T) (u : Draw n d D)
    (hg : Good G L T u) : Good G L S u := by
  intro a ha r
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (hg a (hs ha) r)

theorem good_supp (S : State n D) (u v : Draw n d D)
    (he : ∀ i ∈ S, u i = v i) : Good G L S u ↔ Good G L S v := by
  have eq (a : V n D) (ha : a ∈ S) (r : Option (Fin n)) :
      (S.filter fun i => within r i ∧ G.Adj (point u a) (point u i)) =
      (S.filter fun i => within r i ∧ G.Adj (point v a) (point v i)) := by
    apply filter_congr
    intro i hi
    simp only [point, he a ha, he i hi]
  constructor
  · intro h a ha r
    rw [← eq a ha r]
    exact h a ha r
  · intro h a ha r
    rw [eq a ha r]
    exact h a ha r

/-- A neighbor in an overloaded group witnesses an alarm. The probe omits
the center and this neighbor, but the center is never its own neighbor. -/
private theorem alarm_of_excess (S : State n D) (a b : V n D) (u : Draw n d D)
    (r : Option (Fin n))
    (hb : b ∈ S.filter fun x => within r x ∧ G.Adj (point u a) (point u x))
    (hex : bound D L r <
      ((S.filter fun x => within r x ∧ G.Adj (point u a) (point u x)).card : ℝ)) :
    alarm G L a b u := by
  let N := S.filter fun x => within r x ∧ G.Adj (point u a) (point u x)
  have hr : r ∈ ({none, some b.1} : Finset (Option (Fin n))) := by
    simpa only [mem_insert, mem_singleton, within] using (mem_filter.mp hb).2.1
  refine ⟨(mem_filter.mp hb).2.2, r, hr, ?_⟩
  have low : ((N.erase b).card : ℝ) ≤ load (probe G a b (point u a) r) u := by
    simp only [load, probe, sum_boole]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hxb, h⟩ := mem_erase.mp hx
    obtain ⟨hw, he⟩ := (mem_filter.mp h).2
    have hxa : x ≠ a := by
      rintro rfl
      exact G.irrefl he
    exact mem_filter.mpr ⟨mem_univ _, hxa, hxb, hw, he⟩
  have hcard : ((N.erase b).card : ℝ) + 1 = (N.card : ℝ) := by
    exact_mod_cast card_erase_add_one (show b ∈ N from hb)
  change bound D L r < (N.card : ℝ) at hex
  exact lt_of_lt_of_le (by linarith) low

/-- On inserting a slot, any failed bound has a witness consisting of the
new slot and one old slot. Either endpoint can be the center. -/
theorem good_alarm (sz : Size D L) (S : State n D) (i : V n D) (hi : i ∉ S)
    (u : Draw n d D) (hg : Good G L S u) (hn : ¬Good G L (insert i S) u) :
    ∃ j ∈ S, alarm G L i j u ∨ alarm G L j i u := by
  by_contra no
  apply hn
  intro a ha r
  by_contra! hex
  let N := (insert i S).filter fun x => within r x ∧ G.Adj (point u a) (point u x)
  change bound D L r < (N.card : ℝ) at hex
  rcases mem_insert.mp ha with h | ha
  · have hbound : 0 ≤ bound D L r := by
      cases r with
      | none => unfold bound; positivity
      | some _ => exact sz.pos.le
    have hpos : 0 < N.card := Nat.cast_pos.mp (hbound.trans_lt hex)
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    have hab := alarm_of_excess (insert i S) a b u r hb hex
    have hbi : b ≠ i := by
      intro e
      have hadj := hab.1
      rw [h, e] at hadj
      exact G.irrefl hadj
    exact no ⟨b, (mem_insert.mp (mem_filter.mp hb).1).resolve_left hbi,
      Or.inl (h ▸ hab)⟩
  · have hine : i ∈ N := by
      by_contra h
      have sub : N ⊆ ((insert i S).erase i).filter
          fun x => within r x ∧ G.Adj (point u a) (point u x) := by
        intro x hx
        obtain ⟨hx', hp⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => h (e ▸ hx), hx'⟩, hp⟩
      rw [erase_insert hi] at sub
      exact (not_lt_of_ge ((Nat.cast_le.mpr (card_le_card sub)).trans (hg a ha r))) hex
    exact no ⟨a, ha, Or.inr (alarm_of_excess (insert i S) a i u r hine hex)⟩

/-- At full support, the ungrouped and grouped bounds give the desired
total and rowwise degree bounds on the sampled graph. -/
theorem good_full (u : Draw n d D) (hg : Good G L univ u) :
    (∀ v, 1000*(univ.filter ((induced G u).Adj v)).card ≤ 1001*D) ∧
      Local (induced G u) L := by
  constructor
  · intro v
    have h := hg v (mem_univ _) none
    simp only [within, true_or, true_and, bound] at h
    have h' : ((univ.filter ((induced G u).Adj v)).card : ℝ) ≤ 1001 * (D : ℝ) / 1000 := h
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm] at h'
    exact_mod_cast h'
  · intro v i
    refine le_trans ?_ (hg v (mem_univ _) (some i))
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun x => (i, x))
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, Or.inr rfl, (mem_filter.mp hx).2⟩
    · intro x _ y _ he
      exact congrArg Prod.snd he

end
end Transversals.Sparse.Sample

