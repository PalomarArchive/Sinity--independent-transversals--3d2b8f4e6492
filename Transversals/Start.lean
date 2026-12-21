module

public import Transversals.MeanFree
public import Transversals.LayerReverse
public import Transversals.Recursion
public import Transversals.LayerMass
public import Transversals.Progress

@[expose] public section

/-! The bottom third of the agreement counts supplies the initial measure. -/
namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

theorem agreement_bound (hd : 1 ≤ d) (hG : Bounded G) (hF : Closed G F)
    {X : State n d} (hx : X ∈ F) (hc : X.card = n) :
    d^(n - n/3) ≤ penalty n * agreement F X (n/3) := by
  apply runDown
  · have ht : 1 ≤ (extendsSet F X).card :=
      card_pos.mpr ⟨X,mem_filter.mpr ⟨hx,Subset.rfl⟩⟩
    exact ht.trans (single_le_sum (f := fun D => (extendsSet F D).card)
      (fun _ _ => Nat.zero_le _) (mem_powersetCard.mpr ⟨Subset.rfl,hc⟩))
  intro k
  have h := sum_le_sum (s := X.powersetCard (k+1)) (f := fun D =>
      3*d*(k+1)*(extendsSet F D).card) (g := fun D =>
      n*d*(extendsSet F D).card + 3 * (∑ Y ∈ extendsSet F D, (direct G D Y).card))
      (fun D hD => by simpa only [(mem_powersetCard.mp hD).2] using meanFree hd hG hF D)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  rw [mul_assoc 3]
  exact Nat.mul_le_mul_left _ (layerReverse hF hx hc k)

def initial (n d : ℕ) : ℝ := (d:ℝ)^(n - n/3) / penalty n

theorem initial_nonneg (n d : ℕ) : 0 ≤ initial n d := by unfold initial; positivity

theorem start (hd : 1 ≤ d) (hG : Bounded G) (hF : Closed G F)
    (w : V n d → ℝ) (hw : Scores w) {X : State n d} (hx : X ∈ F) (hc : X.card = n) :
    initial n d * (∏ v ∈ X, w v) ≤ layerMass F (n/3) w := by
  have hp : 0 < (penalty n : ℝ) := by
    unfold penalty
    split <;> positivity
  apply le_trans _ (layerLower (X := X) _ hw)
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun v _ => (hw v).1)
  rw [initial,div_le_iff₀ hp,mul_comm]
  exact_mod_cast agreement_bound hd hG hF hx hc

end
end Transversals
