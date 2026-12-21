module

public import Transversals.Basic
public import Catalogue

@[expose] public section

/-!
# Counting independent transversals at twice the maximum degree

Source: Conjecture 4 of Cames van Batenburg, Haxell, Kang and Wdowinski,
https://arxiv.org/html/2611.21966v1#Thmconj4, the counting form of Conjecture 3.1
of Buys, Kang and Ozeki, https://arxiv.org/html/2407.04367v1#S3.Thmthm1.
-/


namespace Transversals
open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

variable {n d : ℕ}

/-- All independent choices with at most one vertex per row. -/
noncomputable def allStates (G : SimpleGraph (V n d)) : Finset (State n d) :=
  univ.filter fun X => Set.InjOn Prod.fst (X : Set (V n d)) ∧ ∀ v ∈ X, Free G X v

private lemma mem_allStates {G : SimpleGraph (V n d)} {X : State n d} :
    X ∈ allStates G ↔ Set.InjOn Prod.fst (X : Set (V n d)) ∧ ∀ v ∈ X, Free G X v := by
  simp only [allStates,mem_filter,mem_univ,true_and]

theorem allStates_nonempty (G : SimpleGraph (V n d)) : (allStates G).Nonempty := by
  exact ⟨∅,mem_allStates.mpr (by simp)⟩

theorem allStates_closed (G : SimpleGraph (V n d)) : Closed G (allStates G) := by
  refine ⟨fun X hX => (mem_allStates.mp hX).1,?_⟩
  intro X hX v hv
  obtain ⟨hinj,hfree⟩ := mem_allStates.mp hX
  refine mem_allStates.mpr ⟨?_,?_⟩
  · intro a ha b hb e
    simp only [mem_coe, put, mem_insert, mem_filter] at ha hb
    rcases ha with rfl | ⟨ha,hav⟩ <;> rcases hb with rfl | ⟨hb,hbv⟩
    · rfl
    · exact (hbv e.symm).elim
    · exact (hav e).elim
    · exact hinj ha hb e
  · intro a ha b hb
    simp only [put,mem_insert,mem_filter] at ha hb
    rcases ha with rfl | ⟨ha,_⟩ <;> rcases hb with rfl | ⟨hb,_⟩
    · exact G.irrefl
    · exact hv _ hb
    · exact fun e => hv _ ha e.symm
    · exact hfree _ ha _ hb

private def choices (f : Fin n → Fin (2*d)) : State n d :=
  univ.image fun i => (i,f i)

private lemma card_choices (f : Fin n → Fin (2*d)) : (choices f).card = n := by
  unfold choices
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,Fintype.card_fin]

/-- Full states are precisely the graphs of the functions in the catalogue count. -/
theorem allStates_count (G : SimpleGraph (V n d)) :
    ((allStates G).filter (fun X => X.card = n)).card = transversalCount n d G := by
  unfold transversalCount
  symm
  refine card_bij (fun f _ => choices f) ?_ ?_ ?_
  · intro f hf
    refine mem_filter.mpr ⟨mem_allStates.mpr ⟨?_,?_⟩,card_choices f⟩
    · intro a ha b hb e
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact congrArg (fun u => (u,f u)) (show i=j from e)
    · intro a ha b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      by_cases e : i = j
      · subst j
        exact G.irrefl
      exact (mem_filter.mp hf).2 i j e
  · intro f _ g _ he
    funext i
    have hi : (i,f i) ∈ choices g := he ▸ (show (i,f i) ∈ choices f from
      mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    obtain ⟨j,_,e⟩ := mem_image.mp hi
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact h.symm
  · intro X hX
    obtain ⟨hX,hcard⟩ := mem_filter.mp hX
    obtain ⟨hinj,hfree⟩ := mem_allStates.mp hX
    have full : X.image Prod.fst = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn hinj,card_univ,Fintype.card_fin,hcard]
    have row (i : Fin n) : ∃ j, (i,j) ∈ X := by
      obtain ⟨⟨k,j⟩,hv,e⟩ := mem_image.mp (show i ∈ X.image Prod.fst by rw [full]; exact mem_univ _)
      exact ⟨j,(show k=i from e) ▸ hv⟩
    choose f hf using row
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,fun i j _ => hfree _ (hf i) _ (hf j)⟩,?_⟩
    refine eq_of_subset_of_card_le ?_ (by rw [card_choices,hcard])
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hf i

end Transversals
