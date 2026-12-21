module

public import Transversals.Agreement

@[expose] public section

namespace Transversals

open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {D Y : State n d}

/-- Pair a single obstruction with any label of its row avoiding the new vertex. -/
private def candidates (G : SimpleGraph (V n d)) (D Y : State n d) :=
  (singles G D Y ×ˢ (univ : State n d)).filter fun z =>
    z.2.1 = z.1.2.1 ∧ ¬G.Adj z.1.1 z.2

private theorem many_candidates (hG : Bounded G) :
    d * (singles G D Y).card ≤ (candidates G D Y).card := by
  have hf : Set.MapsTo (@Prod.fst (V n d × V n d) (V n d)) (↑(candidates G D Y)) (↑(singles G D Y)) := by
    intro z hz
    change z ∈ candidates G D Y at hz
    exact (mem_product.mp (mem_filter.mp hz).1).1
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ = ∑ _ ∈ singles G D Y, d := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun t ht => ?_
      have h := uncovered_card hG {t.2.1} {t.1}
      simp only [card_singleton,mul_one] at h
      have hk : d ≤ (uncovered G {t.2.1} {t.1}).card := by omega
      refine hk.trans (card_le_card_of_injOn (fun v => (t,v)) ?_ ?_)
      · intro v hv
        obtain ⟨_,hr,hfree⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht,mem_univ _⟩,
          mem_singleton.mp hr,fun e => hfree _ (mem_singleton_self _) e.symm⟩,rfl⟩
      · exact fun _ _ _ _ he => congrArg Prod.snd he

/-- A blocked label determines the obstructing vertex of Y by its row.
The first vertex must be one of that vertex's at most d neighbours. -/
private theorem few_blocked (hG : Bounded G) (hi : Set.InjOn Prod.fst (Y : Set (V n d))) :
    ((candidates G D Y).filter fun z => ¬Free G Y z.2).card ≤
      d * (blockedOut G D Y).card := by
  let B := (candidates G D Y).filter fun z => ¬Free G Y z.2
  have info (z) (hz : z ∈ B) :
      z.1.2 ∈ Y ∧ z.1.2.1 = z.2.1 ∧ z.1.2.1 ∉ rows D ∧ G.Adj z.1.2 z.1.1 := by
    have hc := mem_filter.mp (mem_filter.mp hz).1
    have hs := (mem_filter.mp (mem_product.mp hc.1).1).2
    exact ⟨hs.2.1,hc.2.1.symm,hs.2.2.1,hs.2.2.2.1.symm⟩
  have hf : Set.MapsTo (@Prod.snd (V n d × V n d) (V n d)) (↑B) (↑(blockedOut G D Y)) := by
    intro z hz
    change z ∈ B at hz
    obtain ⟨_,he,hout,_⟩ := info z hz
    exact mem_filter.mpr ⟨mem_univ _,he ▸ hout,(mem_filter.mp hz).2⟩
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ ≤ ∑ _ ∈ blockedOut G D Y, d := by
      refine sum_le_sum fun v _ => ?_
      let C := B.filter fun z => z.2 = v
      by_cases h : C.Nonempty
      · obtain ⟨a,ha⟩ := h
        have key (z) (hz : z ∈ C) : z.1.2 = a.1.2 := by
          obtain ⟨hz',ez⟩ := mem_filter.mp hz
          obtain ⟨ha',ea⟩ := mem_filter.mp ha
          apply hi (info z hz').1 (info a ha').1
          exact (info z hz').2.1.trans ((congrArg Prod.fst (ez.trans ea.symm)).trans
            (info a ha').2.1.symm)
        refine le_trans (card_le_card_of_injOn (fun z => z.1.1) ?_ ?_) (hG a.1.2)
        · intro z hz
          exact mem_filter.mpr ⟨mem_univ _,key z hz ▸ (info z (mem_filter.mp hz).1).2.2.2⟩
        · intro z hz w hw he
          exact Prod.ext (Prod.ext he ((key z hz).trans (key w hw).symm))
            ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
      · change C.card ≤ d
        rw [not_nonempty_iff_eq_empty.mp h,card_empty]
        exact Nat.zero_le _
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem helpCount (hG : Bounded G) (D Y : State n d)
    (hi : Set.InjOn Prod.fst (Y : Set (V n d))) :
    d * (singles G D Y).card ≤ (helpers G D Y).card + d * (blockedOut G D Y).card := by
  have hs : candidates G D Y ⊆ helpers G D Y ∪
      (candidates G D Y).filter (fun z => ¬Free G Y z.2) := by
    intro z hz
    by_cases hf : Free G Y z.2
    · obtain ⟨hp,he,hn⟩ := mem_filter.mp hz
      exact mem_union_left _ (mem_filter.mpr ⟨hp,he,hf,hn⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hf⟩)
  exact (many_candidates hG).trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (few_blocked hG hi) _)))

end
end Transversals
