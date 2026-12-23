module

public import Transversals.Agreement

@[expose] public section

/-! Count incidences with the chosen vertices to charge singly blocked labels. -/
namespace Transversals
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)} {D Y : State n d}

private def load (G : SimpleGraph (V n d)) (X : State n d) (v : V n d) :=
  (X.filter fun w => G.Adj w v).card

private lemma total_load (hG : Bounded G) (X : State n d) :
    (∑ v, load G X v) ≤ X.card * d := by
  have eq (v : V n d) : load G X v = ∑ w ∈ X, if G.Adj w v then 1 else 0 := by
    simp [load]
  simp_rw [eq]
  rw [sum_comm]
  exact (sum_le_sum (g := fun _ => d) fun w _ => by simpa using hG w).trans_eq
    (by simp)

private lemma load_pos {v : V n d} (hf : ¬ Free G Y v) : 0 < load G Y v := by
  by_contra h
  exact hf fun w hw e => h (card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,e.symm⟩⟩)

private def indicator (X : State n d) (v : V n d) : ℕ := if v ∈ X then 1 else 0

private lemma sum_indicator (X : State n d) : (∑ v, indicator X v) = X.card := by
  simp [indicator]

private def rootLabels (D : State n d) := rows D ×ˢ (univ : Finset (Fin (2*d)))

/-- A unique blocker in a root row belongs to D by row injectivity.
A unique blocker in any other row gives a member of singles. -/
private lemma charge (hF : Closed G F) (hy : Y ∈ F) (hs : D ⊆ Y) (v : V n d) :
    2 * indicator (rootLabels D) v + indicator (blockedOut G D Y) v ≤
      load G Y v + load G D v + 2 * indicator (direct G D Y) v +
      indicator ((singles G D Y).image Prod.fst) v := by
  by_cases hr : v.1 ∈ rows D
  · have hb : v ∉ blockedOut G D Y := by simp [blockedOut,hr]
    have hl : v ∈ rootLabels D := mem_product.mpr ⟨hr,mem_univ _⟩
    simp only [indicator,ite_eq_left hl,ite_eq_right hb]
    by_cases hf : Free G Y v
    · have hd : v ∈ direct G D Y := mem_filter.mpr ⟨mem_univ _,hr,hf⟩
      rw [ite_eq_left hd]
      omega
    have hp := load_pos hf
    by_cases hu : load G Y v ≤ 1
    · obtain ⟨w,hw⟩ := card_pos.mp hp
      obtain ⟨hwy,he⟩ := mem_filter.mp hw
      by_cases hwrow : w.1 ∈ rows D
      · obtain ⟨u,huD,eu⟩ := mem_image.mp hwrow
        have e : u=w := hF.inj Y hy (hs huD) hwy eu
        subst u
        have hD : 0 < load G D v := card_pos.mpr ⟨w,mem_filter.mpr ⟨huD,he⟩⟩
        omega
      · have hfree : Free G (Y.erase w) v := by
          intro u huer hadj
          obtain ⟨hne,huY⟩ := mem_erase.mp huer
          exact hne (card_le_one.mp hu u (mem_filter.mpr ⟨huY,hadj.symm⟩) w hw)
        have hsingle : v ∈ (singles G D Y).image Prod.fst :=
          mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨mem_univ _,hr,hwy,hwrow,he.symm,hfree⟩,rfl⟩
        rw [ite_eq_left hsingle]
        omega
    · omega
  · have hl : v ∉ rootLabels D := by simp [rootLabels,hr]
    simp only [indicator,ite_eq_right hl]
    by_cases hb : v ∈ blockedOut G D Y
    · have hp := load_pos (mem_filter.mp hb).2.2
      rw [ite_eq_left hb]
      omega
    · rw [ite_eq_right hb]
      omega

theorem incidence (hG : Bounded G) (hF : Closed G F) (hy : Y ∈ F) (hs : D ⊆ Y) :
    3*d*D.card + (blockedOut G D Y).card ≤
      n*d + 2*(direct G D Y).card + (singles G D Y).card := by
  have hr : (rows D).card = D.card :=
    card_image_of_injOn (fun _ ha _ hb e => hF.inj Y hy (hs ha) (hs hb) e)
  have hl : (rootLabels D).card = 2 * (d * D.card) := by
    rw [rootLabels,card_product,hr,card_univ,Fintype.card_fin]
    ring
  have h := sum_le_sum (s := univ) fun v _ => charge hF hy hs v
  simp only [sum_add_distrib,← mul_sum,sum_indicator,hl] at h
  have hY := (total_load hG Y).trans (Nat.mul_le_mul_right d (state_card hF hy))
  have hD := total_load hG D
  rw [mul_comm D.card] at hD
  have hi : ((singles G D Y).image Prod.fst).card ≤ (singles G D Y).card := card_image_le
  rw [mul_assoc]
  omega

end
end Transversals
