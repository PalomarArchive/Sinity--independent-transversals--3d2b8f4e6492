module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# Choosing edges with given numbers at every row and column

`transport` is the max-flow min-cut theorem in the form needed here, from Hall's marriage
theorem. -/

open Classical Finset
namespace RegularPieces

theorem transport {A B E ι : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype ι]
    (ρ : A → ι) (σ : B → ι) (s t : E → ι) (hAB : Fintype.card A = Fintype.card B)
    (cut : ∀ S T : Finset ι, (univ.filter fun a => ρ a ∈ S).card +
      (univ.filter fun b => σ b ∈ T).card ≤
      Fintype.card B + (univ.filter fun e => s e ∈ S ∧ t e ∈ T).card) :
    ∃ F : Finset E, (∀ i, (F.filter fun e => s e = i).card = (univ.filter fun a => ρ a = i).card) ∧
      ∀ k, (F.filter fun e => t e = k).card = (univ.filter fun b => σ b = k).card := by
  let N : A ⊕ E → Finset (B ⊕ E) := Sum.elim
    (fun a => univ.filter fun z => ∃ e, z = Sum.inr e ∧ s e = ρ a)
    (fun e => univ.filter fun z => z = Sum.inr e ∨ ∃ b, z = Sum.inl b ∧ σ b = t e)
  have hall : ∀ Z : Finset (A ⊕ E), Z.card ≤ (Z.biUnion N).card := by
    intro Z
    set A0 := univ.filter fun a => (Sum.inl a : A ⊕ E) ∈ Z with hA0
    set E0 := univ.filter fun e => (Sum.inr e : A ⊕ E) ∈ Z with hE0
    set S := A0.image ρ with hS
    set T := univ.filter fun k => ∀ e ∈ E0, t e ≠ k with hT
    have hZ : Z.card = A0.card + E0.card := by
      rw [← card_disjSum]
      congr 1
      ext z
      cases z <;> simp [hA0, hE0]
    have h1 : A0.card ≤ (univ.filter fun a => ρ a ∈ S).card :=
      card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem ρ ha⟩
    have h2 := cut S T
    have h3 : (univ.filter fun b => σ b ∈ T).card + (univ.filter fun b => ¬σ b ∈ T).card =
        Fintype.card B := by
      rw [card_filter_add_card_filter_not, card_univ]
    have h4 : ((univ.filter fun b => ¬σ b ∈ T).disjSum
        (E0 ∪ univ.filter fun e => s e ∈ S ∧ t e ∈ T)) ⊆ Z.biUnion N := by
      intro z hz
      rw [mem_biUnion]
      cases z with
      | inl b =>
        have hb : ¬σ b ∈ T := by simpa using hz
        simp only [hT, mem_filter, mem_univ, true_and, not_forall, not_not] at hb
        obtain ⟨e, he, hb⟩ := hb
        exact ⟨Sum.inr e, (mem_filter.mp he).2, by simp [N, hb]⟩
      | inr e =>
        have he : e ∈ E0 ∨ s e ∈ S ∧ t e ∈ T := by simpa using hz
        rcases he with he | ⟨he, -⟩
        · exact ⟨Sum.inr e, (mem_filter.mp he).2, by simp [N]⟩
        · obtain ⟨a, ha, hae⟩ := mem_image.mp he
          exact ⟨Sum.inl a, (mem_filter.mp ha).2, by simp [N, hae]⟩
    have h5 := card_le_card h4
    rw [card_disjSum, card_union_of_disjoint] at h5
    · omega
    · rw [disjoint_left]
      intro e he he'
      exact (mem_filter.mp (mem_filter.mp he').2.2).2 e he rfl
  obtain ⟨f, hf, hfN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have ha : ∀ a, ∃ e, f (Sum.inl a) = Sum.inr e ∧ s e = ρ a := fun a => by
    simpa [N] using hfN (Sum.inl a)
  choose g hg hgs using ha
  have gi : Function.Injective g := fun a a' h => by
    have : f (Sum.inl a) = f (Sum.inl a') := by rw [hg, hg, h]
    exact Sum.inl_injective (hf this)
  let F := univ.image g
  have hrow : ∀ i, (F.filter fun e => s e = i).card = (univ.filter fun a => ρ a = i).card := by
    intro i
    rw [filter_image, card_image_of_injective _ gi]
    simp only [hgs]
  have he : ∀ e ∈ F, ∃ b, f (Sum.inr e) = Sum.inl b ∧ σ b = t e := by
    intro e he
    obtain ⟨a, -, rfl⟩ := mem_image.mp he
    have h1 : f (Sum.inr (g a)) = Sum.inr (g a) ∨ ∃ b, f (Sum.inr (g a)) = Sum.inl b ∧
        σ b = t (g a) := by
      simpa [N] using hfN (Sum.inr (g a))
    refine h1.resolve_left fun h => ?_
    have := hf (h.trans (hg a).symm)
    simp at this
  have hle : ∀ k, (F.filter fun e => t e = k).card ≤ (univ.filter fun b => σ b = k).card := by
    intro k
    have h1 : (F.filter fun e => t e = k).image (fun e => f (Sum.inr e)) ⊆
        (univ.filter fun b => σ b = k).image Sum.inl := by
      intro z hz
      obtain ⟨e, h, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2⟩ := mem_filter.mp h
      obtain ⟨b, hb, hb'⟩ := he e h1
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb'.trans h2⟩, hb.symm⟩
    have h2 := card_le_card h1
    rwa [card_image_of_injective _ fun e e' h => Sum.inr_injective (hf h),
      card_image_of_injective _ Sum.inl_injective] at h2
  refine ⟨F, hrow, fun k => ?_⟩
  have hsum : ∑ k, (F.filter fun e => t e = k).card = ∑ k, (univ.filter fun b => σ b = k).card := by
    have h1 : F.card = ∑ k, (F.filter fun e => t e = k).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    have h2 : (univ : Finset B).card = ∑ k, (univ.filter fun b => σ b = k).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    rw [← h1, ← h2, card_image_of_injective _ gi, card_univ, card_univ, hAB]
  exact (sum_eq_sum_iff_of_le fun k _ => hle k).mp hsum k (mem_univ k)

end RegularPieces
