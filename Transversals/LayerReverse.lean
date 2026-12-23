module

public import Transversals.Agreement

@[expose] public section

namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

/-- Read the vertex in the indicated row. The fallback is used only on
codes outside the image of the replacement operation. -/
private def readRow (Z : State n d) (x : V n d) : V n d :=
  if h : ∃ u ∈ Z, u.1 = x.1 then h.choose else x

private theorem readRow_put (Y : State n d) {x u : V n d} (hr : x.1 = u.1) :
    readRow (put Y u) x = u := by
  have h : ∃ v ∈ put Y u, v.1 = x.1 := ⟨u,mem_insert_self _ _,hr.symm⟩
  rw [readRow,dite_eq_left h]
  rcases mem_insert.mp h.choose_spec.1 with he|he
  · exact he
  · exact ((mem_filter.mp he).2 (h.choose_spec.2.trans hr)).elim

private theorem restore_row (hF : Closed G F) {Y : State n d} (hy : Y ∈ F)
    {x u : V n d} (hx : x ∈ Y) (hr : x.1 = u.1) : put (put Y u) x = Y := by
  ext v
  simp only [put,mem_insert,mem_filter]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hv,_⟩,hne⟩)
    · exact hx
    · exact (hne hr.symm).elim
    · exact hv
  · intro hv
    by_cases he : v.1 = x.1
    · exact Or.inl (hF.inj Y hy hv hx he)
    · exact Or.inr ⟨Or.inr ⟨hv,fun e => he (e.trans hr.symm)⟩,he⟩

/-- Replacing an agreed vertex by a free vertex in the same row leaves
the other agreements intact. The old vertex and the new state undo the move. -/
theorem layerReverse (hF : Closed G F) {X : State n d} (hx : X ∈ F)
    (hc : X.card = n) (k : ℕ) :
    (∑ D ∈ X.powersetCard (k+1), ∑ Y ∈ extendsSet F D, (direct G D Y).card) ≤
      (n-k) * agreement F X k := by
  let A : Finset (Σ _ : State n d, Σ _ : State n d, V n d) :=
    (X.powersetCard (k+1)).sigma fun D => (extendsSet F D).sigma fun Y => direct G D Y
  let B : Finset (Σ _ : State n d, Σ _ : State n d, V n d) :=
    (X.powersetCard k).sigma fun E => (extendsSet F E).sigma fun _ => X \ E
  have hB : B.card = (n-k) * agreement F X k := by
    simp only [B,card_sigma,sum_const,nsmul_eq_mul,Nat.cast_id,agreement,mul_sum]
    refine sum_congr rfl fun E he => ?_
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp he
    rw [card_sdiff_of_subset hs,hc,hk,mul_comm]
  have hA : A.card =
      ∑ D ∈ X.powersetCard (k+1), ∑ Y ∈ extendsSet F D, (direct G D Y).card := by
    simp only [A,card_sigma]
  rw [← hA,← hB]
  refine card_le_card_of_surjOn (fun ⟨E,Z,x⟩ => ⟨insert x E,put Z x,readRow Z x⟩) ?_
  rintro ⟨D,Y,u⟩ h
  change (⟨D,Y,u⟩ : Σ _ : State n d, Σ _ : State n d, V n d) ∈ A at h
  simp only [A,mem_sigma,mem_powersetCard,extendsSet,direct,uncovered,mem_filter,mem_univ,
    true_and] at h
  obtain ⟨⟨hd,hk⟩,⟨hy,hdy⟩,hr,hfree⟩ := h
  obtain ⟨x,hxD,he⟩ := mem_image.mp hr
  have hb : D.erase x ⊆ put Y u := by
    intro v hv
    obtain ⟨hvx,hvD⟩ := mem_erase.mp hv
    refine mem_insert_of_mem (mem_filter.mpr ⟨hdy hvD,?_⟩)
    exact fun e => hvx (hF.inj X hx (hd hvD) (hd hxD) (e.trans he.symm))
  refine ⟨⟨D.erase x,put Y u,x⟩,?_,?_⟩
  · exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨Subset.trans (erase_subset _ _) hd,by rw [card_erase_of_mem hxD,hk,Nat.add_sub_cancel]⟩,
      mem_sigma.mpr ⟨mem_filter.mpr ⟨hF.change Y hy u hfree,hb⟩,
        mem_sdiff.mpr ⟨hd hxD,notMem_erase _ _⟩⟩⟩
  · simp only [insert_erase hxD,restore_row hF hy (hdy hxD) he,readRow_put Y he]

end
end Transversals
