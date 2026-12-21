module

public import Transversals.Bernoulli
public import Transversals.Rates
public import Transversals.Agreement

@[expose] public section

namespace Transversals

open Finset
open scoped Classical

variable {n d : ℕ}

/-- Each subset has exactly `k` vertices, so the scale factor splits into
one factor of six per vertex before we compare the two masses. -/
theorem expected_mass {F : Finset (State n d)} (hd : 1 ≤ d)
    (k : ℕ) (j : ℕ) (w : V n d → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (6 : ℝ)^k * (∑ P : State n d, bern (prob d j) P *
      layerMass F k (fun v => mark w P v + offset d j)) ≤
    layerMass F k (fun v => w v + offset d (j+1)) := by
  obtain ⟨hp,hp1,_⟩ := prob_bounds hd j
  have ho := offset_nonneg hd j
  have hm (P : State n d) (v : V n d) :
      mark w P v + offset d j =
        if v ∈ P then 1 + offset d j else w v / 6 + offset d j := by
    unfold mark
    split <;> rfl
  simp only [layerMass, mul_sum, hm]
  rw [sum_comm]
  refine sum_le_sum fun Y _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun X hX => ?_
  have hs : (∏ _v ∈ X, (6 : ℝ)) = 6^k := by rw [prod_const,(mem_powersetCard.mp hX).2]
  rw [← mul_sum, bern_prod (prob d j) X (fun _ => 1 + offset d j)
    (fun v => w v / 6 + offset d j), ← hs, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro v _
    have hv := hw v
    have hq := sub_nonneg.mpr hp1
    positivity
  · intro v _
    rw [offset]
    linarith only [mul_nonneg hp (hw v)]

end Transversals
