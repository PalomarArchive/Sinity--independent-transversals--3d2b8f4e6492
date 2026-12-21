module

public import Transversals.Basic

@[expose] public section

/-! A static obstruction to changing all rows to palette choices.

A family of states pins down enough choices on the rows already reached.
If a free palette vertex remains on these rows, minimize the number of its
blockers in the family and prescribe the resulting set of blockers. Any
future free move on one of their rows would contradict that minimum.
-/
namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}
  {P X Y U T : State n d} {S : Finset (Fin n)} {H : Finset (State n d)}

namespace Obstruction

/-- A move free on the selected labels and on the current state stays in the
family, and can only occur outside the selected rows. -/
structure Stage (G : SimpleGraph (V n d)) (F : Finset (State n d)) (P X : State n d)
    (S : Finset (Fin n)) (U T : State n d) (H : Finset (State n d)) : Prop where
  live : H.Nonempty
  member : ∀ Y ∈ H, Y ∈ F
  reach : ∀ Y ∈ H, Reach P X Y
  init : U ⊆ X
  marked : T ⊆ P
  budget : ∀ Y ∈ H, (U ∪ T).card + (n - (Y ∩ P).card) ≤ 2*S.card
  inside : ∀ Y ∈ H, ∀ b ∈ Y, b.1 ∈ S → b ∈ U ∪ T
  outside : ∀ Y ∈ H, ∀ b ∈ Y, b.1 ∉ S → b ∈ P
  move : ∀ Y ∈ H, ∀ v ∈ P, Free G (U ∪ T) v → Free G Y v →
    v.1 ∉ S ∧ put Y v ∈ H

lemma hit_put {v : V n d} (hv : v ∈ P) :
    rows (put Y v ∩ P) = insert v.1 (rows (Y ∩ P)) := by
  ext i
  simp only [rows, put, mem_image, mem_inter, mem_insert, mem_filter]
  constructor
  · rintro ⟨w,⟨rfl | ⟨hw,_⟩,hp⟩,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w,⟨hw,hp⟩,rfl⟩
  · rintro (rfl | ⟨w,⟨hw,hp⟩,rfl⟩)
    · exact ⟨v,⟨Or.inl rfl,hv⟩,rfl⟩
    · by_cases e : w.1 = v.1
      · exact ⟨v,⟨Or.inl rfl,hv⟩,e.symm⟩
      · exact ⟨w,⟨Or.inr ⟨hw,e⟩,hp⟩,rfl⟩

lemma put_sdiff {v : V n d} (hv : v ∈ P) :
    put Y v \ P ⊆ Y \ P := by
  intro w hw
  obtain ⟨h,g⟩ := mem_sdiff.mp hw
  rcases mem_insert.mp h with rfl|h
  · exact False.elim (g hv)
  exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,g⟩

lemma card_rows (hF : Closed G F) (hy : Y ∈ F) (hu : U ⊆ Y) :
    (rows U).card = U.card :=
  card_image_of_injOn fun _ hb _ hc => hF.inj Y hy (hu hb) (hu hc)

lemma hit_or_miss (hF : Closed G F) (hy : Y ∈ F) {b : V n d} (hb : b ∈ Y) :
    b.1 ∈ rows (Y ∩ P) ↔ b ∈ P := by
  constructor
  · intro h
    obtain ⟨c,hc,e⟩ := mem_image.mp h
    obtain ⟨hc,hp⟩ := mem_inter.mp hc
    exact (hF.inj Y hy hc hb e) ▸ hp
  · intro h
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hb,h⟩)

lemma start (hF : Closed G F) (hx : X ∈ F) (P : State n d) :
    ∃ S U T H, Stage G F P X S U T H := by
  let E := F.filter fun Y => Reach P X Y
  have hE : E.Nonempty := ⟨X,mem_filter.mpr ⟨hx,sdiff_subset⟩⟩
  obtain ⟨Z,hz,hmax⟩ := exists_max_image E (fun Y => (rows (Y ∩ P)).card) hE
  obtain ⟨hzF,hzX⟩ := mem_filter.mp hz
  let C := rows (Z ∩ P)
  let S : Finset (Fin n) := univ \ C
  let U := Z \ P
  let H := F.filter fun Y => Y \ P ⊆ U ∧ rows (Y ∩ P) = C
  have hzH : Z ∈ H := mem_filter.mpr ⟨hzF,Subset.rfl,rfl⟩
  have hu : rows U ⊆ S := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨hb,hp⟩ := mem_sdiff.mp hb
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hp ((hit_or_miss hF hzF hb).mp h)⟩
  have hsize : S.card = n - C.card := by
    rw [show S = univ \ C from rfl, card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin]
  have huc : U.card ≤ S.card := (card_rows hF hzF (show U ⊆ Z from sdiff_subset)).symm.le.trans
    (card_le_card hu)
  have hH (Y) (hy : Y ∈ H) : Y ∈ F ∧ Y \ P ⊆ U ∧ rows (Y ∩ P) = C := mem_filter.mp hy
  refine ⟨S,U,∅,H,⟨⟨Z,hzH⟩,fun Y h => (hH Y h).1,fun Y h => Subset.trans
    (hH Y h).2.1 hzX,hzX,empty_subset _,?_,?_,?_,?_⟩⟩
  · intro Y hy
    obtain ⟨hyF,_,hyC⟩ := hH Y hy
    have he : (Y ∩ P).card = C.card :=
      (card_rows hF hyF inter_subset_left).symm.trans (congrArg card hyC)
    rw [union_empty,he,← hsize]
    omega
  · intro Y hy b hb hs
    obtain ⟨hyF,hyU,hyC⟩ := hH Y hy
    have hnc := (mem_sdiff.mp hs).2
    rw [← hyC,hit_or_miss hF hyF hb] at hnc
    exact mem_union_left _ (hyU (mem_sdiff.mpr ⟨hb,hnc⟩))
  · intro Y hy b hb hs
    obtain ⟨hyF,_,hyC⟩ := hH Y hy
    apply (hit_or_miss hF hyF hb).mp
    rw [hyC]
    exact of_not_not fun hn => hs (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  · intro Y hy v hv _ hf
    obtain ⟨hyF,hyU,hyC⟩ := hH Y hy
    have hnew := hF.change Y hyF v hf
    have hsub : put Y v \ P ⊆ U := Subset.trans (put_sdiff hv) hyU
    have he : put Y v ∈ E := mem_filter.mpr ⟨hnew,Subset.trans hsub hzX⟩
    have hi : v.1 ∈ C := by
      by_contra hn
      have hle : (rows (put Y v ∩ P)).card ≤ C.card := hmax _ he
      rw [hit_put hv,hyC,card_insert_of_notMem hn] at hle
      omega
    refine ⟨fun h => (mem_sdiff.mp h).2 hi,mem_filter.mpr ⟨hnew,hsub,?_⟩⟩
    rw [hit_put hv,hyC,insert_eq_of_mem hi]

def blockers (G : SimpleGraph (V n d)) (a : V n d) (Y : State n d) :=
  Y.filter (G.Adj a)

lemma blocked_after_move {a v b : V n d} (h : ¬ G.Adj v a)
    (hb : b ∈ blockers G a (put Y v)) : b ∈ blockers G a Y ∧ b.1 ≠ v.1 := by
  obtain ⟨hb,hab⟩ := mem_filter.mp hb
  rcases mem_insert.mp hb with rfl|hb
  · exact False.elim (h hab.symm)
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact ⟨mem_filter.mpr ⟨hb,hab⟩,he⟩

/-- Adjoin a center and all its blockers, restricting the family to those
states realizing exactly this minimum-size set of blockers. -/
lemma extend (hF : Closed G F) (st : Stage G F P X S U T H) {a : V n d}
    (ha : a ∈ P) (haS : a.1 ∈ S) (haD : Free G (U ∪ T) a) :
    ∃ S' T' H', S.card < S'.card ∧ Stage G F P X S' U T' H' := by
  obtain ⟨Z,hz,hmin⟩ := exists_min_image H (fun Y => (blockers G a Y).card) st.live
  let B := blockers G a Z
  let H' := H.filter fun Y => blockers G a Y = B
  let S' := S ∪ rows B
  let T' := insert a (T ∪ B)
  have hsub : B ⊆ Z := filter_subset _ _
  have hpos : 0 < B.card := by
    apply card_pos.mpr
    by_contra he
    have hf : Free G Z a := fun b hb he' => he ⟨b,mem_filter.mpr ⟨hb,he'⟩⟩
    exact (st.move Z hz a ha haD hf).1 haS
  have hout {b : V n d} (hb : b ∈ B) : b.1 ∉ S :=
    fun hs => haD b (st.inside Z hz b (hsub hb) hs) (mem_filter.mp hb).2
  have hdis : Disjoint S (rows B) := by
    apply disjoint_left.mpr
    intro i hi hr
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    exact hout hb hi
  have hcard : S'.card = S.card + B.card := by
    unfold S'
    rw [card_union_of_disjoint hdis,card_rows hF (st.member Z hz) hsub]
  have hT : U ∪ T' = insert a ((U ∪ T) ∪ B) := by
    ext b
    simp [T']
  have hold : U ∪ T ⊆ U ∪ T' := by
    rw [hT]
    exact Subset.trans subset_union_left (subset_insert _ _)
  have hH (Y) (hy : Y ∈ H') : Y ∈ H ∧ blockers G a Y = B := mem_filter.mp hy
  have hin (Y) (hy : Y ∈ H') : B ⊆ Y := by
    rw [← (hH Y hy).2]
    exact filter_subset _ _
  refine ⟨S',T',H',by omega,⟨⟨Z,mem_filter.mpr ⟨hz,rfl⟩⟩,
    fun Y hy => st.member Y (hH Y hy).1,fun Y hy => st.reach Y (hH Y hy).1,
    st.init,?_,?_,?_,?_,?_⟩⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ha
    rcases mem_union.mp hb with h | h
    · exact st.marked h
    · exact st.outside Z hz b (hsub h) (hout h)
  · intro Y hy
    have hi := card_insert_le a ((U ∪ T) ∪ B)
    have hu := card_union_le (U ∪ T) B
    have hb := st.budget Y (hH Y hy).1
    rw [hT,hcard]
    omega
  · intro Y hy b hb hs
    rcases mem_union.mp hs with h | h
    · exact hold (st.inside Y (hH Y hy).1 b hb h)
    obtain ⟨c,hc,he⟩ := mem_image.mp h
    have he' : c = b := hF.inj Y (st.member Y (hH Y hy).1) (hin Y hy hc) hb he
    rw [hT,← he']
    exact mem_insert_of_mem (mem_union_right _ hc)
  · intro Y hy b hb hs
    exact st.outside Y (hH Y hy).1 b hb fun h => hs (mem_union_left _ h)
  · intro Y hy v hv hf hg
    obtain ⟨hyH,hyB⟩ := hH Y hy
    have hf' : Free G (U ∪ T) v := fun b hb => hf b (hold hb)
    obtain ⟨hvs,hput⟩ := st.move Y hyH v hv hf' hg
    have hva : ¬ G.Adj v a := hf a (mem_union_right _ (mem_insert_self _ _))
    have hle : blockers G a (put Y v) ⊆ B := by
      rw [← hyB]
      exact fun _ hb => (blocked_after_move hva hb).1
    have he := eq_of_subset_of_card_le hle (hmin _ hput)
    refine ⟨?_,mem_filter.mpr ⟨hput,he⟩⟩
    intro hr
    obtain ⟨b,hb,e⟩ := mem_image.mp ((mem_union.mp hr).resolve_left hvs)
    rw [← he] at hb
    exact (blocked_after_move hva hb).2 e

end Obstruction

open Obstruction in
/-- If some rows cannot be hit by the palette, a small family of selected
vertices covers every palette vertex on a set of rows including all misses. -/
theorem obstruction (hF : Closed G F) (hx : X ∈ F) (P : State n d) :
    ∃ Y ∈ F, Reach P X Y ∧ ∃ (S : Finset (Fin n)) (U T : State n d),
      U ⊆ X ∧ T ⊆ P ∧ (U ∪ T).card + (n - (Y ∩ P).card) ≤ 2 * S.card ∧
      Disjoint P (uncovered G S (U ∪ T)) := by
  let C := univ.filter fun S : Finset (Fin n) => ∃ U T H, Stage G F P X S U T H
  have hc : C.Nonempty := by
    obtain ⟨S,h⟩ := start hF hx P
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image C card hc
  obtain ⟨U,T,H,st⟩ := (mem_filter.mp hS).2
  obtain ⟨Y,hy⟩ := st.live
  refine ⟨Y,st.member Y hy,st.reach Y hy,S,U,T,st.init,st.marked,st.budget Y hy,?_⟩
  apply disjoint_left.mpr
  intro a ha hu
  obtain ⟨_,haS,haD⟩ := mem_filter.mp hu
  obtain ⟨S',T',H',hlt,st'⟩ := extend hF st ha haS haD
  exact hlt.not_ge (hmax S' (mem_filter.mpr ⟨mem_univ _,U,T',H',st'⟩))

end
end Transversals
