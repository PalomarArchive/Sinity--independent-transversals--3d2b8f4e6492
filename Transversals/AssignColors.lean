module

public import Transversals.SparseAPI

@[expose] public section

namespace Transversals.Sparse

open Finset Transversals.Batch
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {L : ℝ}

/-- One load per vertex and color, counting its neighbors in rows of this color. -/
private def colorWeight (G : SimpleGraph (V n d)) (j : V n d × Fin K)
    (i : Fin n) (a : Fin K) : ℝ :=
  if a = j.2 then (nbrs G j.1 i).card else 0

private theorem colorMean (hG : ∀ v, 1000 * (univ.filter (G.Adj v)).card ≤ 1001*d) (j : V n d × Fin K) :
    (∑ i, avg (colorWeight G j i)) ≤ 1001 * (d : ℝ) / 1000 / K := by
  have degree : 1000 * (∑ i, (nbrs G j.1 i).card) ≤ 1001*d := by
    simpa only [nbrs, V, card_filter, Fintype.sum_prod_type] using hG j.1
  simp only [avg, colorWeight, sum_ite_eq', mem_univ, ite_true, Fintype.card_fin, div_eq_mul_inv, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hdeg : 1000 * (∑ i, ((nbrs G j.1 i).card : ℝ)) ≤ 1001 * (d : ℝ) := by
    exact_mod_cast degree
  linarith only [hdeg]

/-- Only neighbors of the 2d vertices in a row can have their load
changed by recoloring that row. Each such vertex has K loads. -/
private theorem colorSupport (hG : ∀ v, 1000 * (univ.filter (G.Adj v)).card ≤ 1001*d) (i : Fin n) :
    ∃ S : Finset (V n d × Fin K), S.card ≤ 8192*d^2 ∧
      ∀ j, (∃ a, colorWeight G j i a ≠ 0) → j ∈ S := by
  let N (x : Fin (2*d)) := univ.filter (G.Adj (i,x))
  have hN := card_biUnion_le_card_mul univ N (2*d) (fun x _ => by
    have hdeg : 1000 * (N x).card ≤ 1001*d := hG (i,x)
    omega)
  refine ⟨(univ.biUnion N) ×ˢ (univ : Finset (Fin K)), ?_, ?_⟩
  · rw [card_product,card_univ,Fintype.card_fin]
    refine (Nat.mul_le_mul_right K hN).trans ?_
    rw [card_univ,Fintype.card_fin]
    unfold K
    exact le_of_eq (by ring)
  · rintro j ⟨a,ha⟩
    have hp : (nbrs G j.1 i).Nonempty := by
      by_contra he
      simp [colorWeight, not_nonempty_iff_eq_empty.mp he] at ha
    obtain ⟨x,hx⟩ := hp
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.symm⟩⟩,mem_univ _⟩

private theorem colorCap (d : ℕ) :
    Real.exp h * (1001 * (d : ℝ) / 1000 / K) ≤ d ∧ Real.exp h * (1001 * (d : ℝ) / 1000 / K) + gap*d ≤ cap d := by
  have ht := Real.add_one_le_exp (-h)
  have he : Real.exp h ≤ 1006/1000 := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at ht
    unfold h at *
    linarith
  have hx := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) d)
  norm_num [K,gap,cap]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]

private theorem chooseColors {ι α τ : Type} [Fintype ι] [Fintype α] [Fintype τ] [Nonempty α]
    (sel : Selection d L) (w : τ → ι → α → ℝ)
    (hw : ∀ j i a, 0 ≤ w j i a ∧ w j i a ≤ L)
    (hm : ∀ j, (∑ i, avg (w j i)) ≤ 1001 * (d : ℝ) / 1000 / K)
    (hs : ∀ i, ∃ S : Finset τ, S.card ≤ 8192*d^2 ∧ ∀ j, (∃ a, w j i a ≠ 0) → j ∈ S) :
    ∃ c, ∀ j, load (w j) c ≤ cap d := by
  have hs' (i : ι) : (univ.filter fun j => ∃ a, w j i a ≠ 0).card ≤ 8192*d^2 := by
    obtain ⟨S,hcard,hmem⟩ := hs i
    exact le_trans (card_le_card fun j hj => hmem j (mem_filter.mp hj).2) hcard
  have hcount := sel (fun (_ : Empty) (_ : ι → α) => False) (fun _ => ∅)
    w (1001 * (d : ℝ) / 1000 / K) 0 (by norm_num) (fun e => nomatch e)
    (fun e => nomatch e) (fun e => nomatch e) (fun _ => by norm_num)
    hw (fun j => (avg_load (w j)).trans_le (hm j)) hs' (cap d) (colorCap d).1 (colorCap d).2
  have hpos := lt_of_lt_of_le (by positivity) hcount
  obtain ⟨c,hc⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨c,(mem_filter.mp hc).2.2⟩

theorem assign_colors (hs : Scale d L) (sel : Selection d L) (hG : ∀ v, 1000 * (univ.filter (G.Adj v)).card ≤ 1001*d)
    (loc : Local G L) : ∃ c, Balanced G c := by
  have hw (j : V n d × Fin K) (i : Fin n) (a : Fin K) :
      0 ≤ colorWeight G j i a ∧ colorWeight G j i a ≤ L := by
    unfold colorWeight
    split
    · exact ⟨Nat.cast_nonneg _,loc _ _⟩
    · exact ⟨le_rfl,hs.pos.le⟩
  obtain ⟨c,hc⟩ := chooseColors sel (colorWeight G) hw (colorMean hG) (colorSupport hG)
  refine ⟨c,fun v k => ?_⟩
  have hload := hc (v,k)
  simpa only [hits,block,sum_filter,Nat.cast_sum,apply_ite,Nat.cast_zero,
    load,colorWeight] using hload

end
end Transversals.Sparse
