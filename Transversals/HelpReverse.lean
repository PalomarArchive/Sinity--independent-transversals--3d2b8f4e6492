module

public import Transversals.Agreement

@[expose] public section

/-! Reverse a helper by restoring the blocked row. -/
namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

private theorem restore (hF : Closed G F) {Y : State n d} (hY : Y ∈ F)
    {h v : V n d} (hh : h ∈ Y) (hv : v.1 = h.1) : put (put Y v) h = Y := by
  ext w
  simp only [put, mem_insert, mem_filter]
  constructor
  · rintro (rfl|⟨rfl|⟨hw,_⟩,hne⟩)
    · exact hh
    · exact (hne hv).elim
    · exact hw
  intro hw
  by_cases e : w.1 = h.1
  · exact Or.inl (hF.inj Y hY hw hh e)
  · exact Or.inr ⟨Or.inr ⟨hw, fun t => e (t.trans hv)⟩,e⟩

private theorem helper_data {D Y : State n d} {u h v : V n d}
    (a : ((u,h),v) ∈ helpers G D Y) :
    (u.1 ∈ rows D ∧ h ∈ Y ∧ h.1 ∉ rows D ∧ G.Adj u h ∧ Free G (Y.erase h) u) ∧
    v.1 = h.1 ∧ Free G Y v ∧ ¬G.Adj u v := by
  obtain ⟨b,c⟩ := mem_filter.mp a
  exact ⟨(mem_filter.mp (mem_product.mp b).1).2,c⟩

/-- Replacing h by the helper v leaves all prescribed rows intact and frees u. -/
private theorem change_helper (hF : Closed G F) {D Y : State n d}
    {u h v : V n d} (hY : Y ∈ extendsSet F D) (a : ((u,h),v) ∈ helpers G D Y) :
    put Y v ∈ extendsSet F D ∧ u ∈ direct G D (put Y v) ∧ G.Adj u h := by
  obtain ⟨hy,hd⟩ := mem_filter.mp hY
  obtain ⟨⟨hu,_,hn,hadj,hfree⟩,he,hv,hnot⟩ := helper_data a
  refine ⟨mem_filter.mpr ⟨hF.change Y hy v hv,?_⟩,
    mem_filter.mpr ⟨mem_univ _,hu,?_⟩,hadj⟩
  · intro w hw
    refine mem_insert_of_mem (mem_filter.mpr ⟨hd hw,?_⟩)
    intro e
    exact hn (mem_image.mpr ⟨w,hw,e.trans he⟩)
  · intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hnot
    obtain ⟨hwy,hnv⟩ := mem_filter.mp hw
    exact hfree w (mem_erase.mpr ⟨fun e => hnv ((congrArg Prod.fst e).trans he.symm),hwy⟩)

/-- Helpers inject into direct choices equipped with one of at most d neighbours. -/
theorem helpReverse (hG : Bounded G) (hF : Closed G F) (D : State n d) :
    (∑ Y ∈ extendsSet F D, (helpers G D Y).card) ≤
    d * ∑ Y ∈ extendsSet F D, (direct G D Y).card := by
  let A := (extendsSet F D).sigma (helpers G D)
  let N (u : V n d) := univ.filter (G.Adj u)
  let B := (extendsSet F D).sigma (fun Z => (direct G D Z).sigma N)
  let f : (Σ _ : State n d, ((V n d × V n d) × V n d)) →
      (Σ _ : State n d, Σ _ : V n d, V n d) :=
    fun a => ⟨put a.1 a.2.2, a.2.1.1, a.2.1.2⟩
  have hAB : A.card ≤ B.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨Y,⟨u,h⟩,v⟩ ha
      obtain ⟨hY,ha⟩ := mem_sigma.mp ha
      obtain ⟨hz,hu,hh⟩ := change_helper hF hY ha
      exact mem_sigma.mpr ⟨hz,mem_sigma.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,hh⟩⟩⟩
    · rintro ⟨Y,⟨u,h⟩,v⟩ ha ⟨W,⟨t,g⟩,z⟩ hb eq
      obtain ⟨hY,ha⟩ := mem_sigma.mp ha
      obtain ⟨hW,hb⟩ := mem_sigma.mp hb
      have he : put Y v = put W z := congrArg Sigma.fst eq
      have hu : u = t := congrArg (fun r => r.2.1) eq
      have hh : h = g := congrArg (fun r => r.2.2) eq
      subst t g
      obtain ⟨⟨_,hy,_,_,_⟩,hv,hvf,_⟩ := helper_data ha
      obtain ⟨⟨_,hw,_,_,_⟩,hz,_,_⟩ := helper_data hb
      have y := (mem_filter.mp hY).1
      have w := (mem_filter.mp hW).1
      have hZ := hF.change Y y v hvf
      have hz' : z ∈ put Y v := he.symm ▸ (show z ∈ put W z from mem_insert_self _ _)
      have ev := hF.inj _ hZ (show v ∈ put Y v from mem_insert_self _ _) hz' (hv.trans hz.symm)
      have eY : Y = W := (restore hF y hy hv).symm.trans
        ((congrArg (fun X => put X h) he).trans (restore hF w hw hz))
      subst W z
      rfl
  calc
    _ = A.card := (card_sigma _ _).symm
    _ ≤ B.card := hAB
    _ ≤ _ := by
      unfold B
      rw [card_sigma, mul_sum]
      apply sum_le_sum
      intro Z _
      rw [card_sigma]
      calc
        _ ≤ ∑ _u ∈ direct G D Z, d := sum_le_sum (fun u _ => hG u)
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end
end Transversals
