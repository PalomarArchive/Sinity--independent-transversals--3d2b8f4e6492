module

public import Transversals.Agreement

@[expose] public section

/-! Comparison of the agreement count with the weighted mass of a layer. -/
namespace Transversals

open Finset
open scoped Classical

variable {n d : ℕ} {F : Finset (State n d)}

/-- Each agreement contributes a product over a subset of the reference state.
Removing factors in the unit interval can only increase this product. -/
theorem layerLower {X : State n d} (k : ℕ) {w : V n d → ℝ}
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) :
    (agreement F X k : ℝ) * (∏ v ∈ X, w v) ≤ layerMass F k w := by
  calc
    _ = ∑ D ∈ X.powersetCard k, ∑ Y ∈ F, if D ⊆ Y then (∏ v ∈ X, w v) else 0 := by
      simp only [agreement,Nat.cast_sum,sum_mul,← sum_filter,extendsSet,sum_const,nsmul_eq_mul]
    _ = ∑ Y ∈ F, ∑ D ∈ (X.powersetCard k).filter (· ⊆ Y), ∏ v ∈ X, w v := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ layerMass F k w := by
      apply sum_le_sum
      intro Y _
      calc
        _ ≤ ∑ D ∈ (X.powersetCard k).filter (· ⊆ Y), ∏ v ∈ D, w v := by
          refine sum_le_sum fun D hD => ?_
          exact prod_anti_set_of_le_one₀ (fun v => (hw v).1) (fun v => (hw v).2)
            (mem_powersetCard.mp (mem_filter.mp hD).1).1
        _ ≤ ∑ D ∈ Y.powersetCard k, ∏ v ∈ D, w v := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun v _ => (hw v).1)
          intro D hD
          obtain ⟨hx,hy⟩ := mem_filter.mp hD
          exact mem_powersetCard.mpr ⟨hy,(mem_powersetCard.mp hx).2⟩

/-- At constant weight every state of size n gives the same contribution. -/
theorem layerConst (hfull : ∀ Y ∈ F, Y.card = n) (k : ℕ) (c : ℝ) :
    layerMass F k (fun _ => c) = (F.card : ℝ) * (n.choose k : ℝ) * c^k := by
  calc
    _ = ∑ _Y ∈ F, (n.choose k : ℝ) * c^k := by
      apply sum_congr rfl
      intro Y hY
      calc
        _ = ∑ _D ∈ Y.powersetCard k, c^k := by
          refine sum_congr rfl fun D hD => ?_
          rw [prod_const,(mem_powersetCard.mp hD).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,hfull Y hY]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

end Transversals
