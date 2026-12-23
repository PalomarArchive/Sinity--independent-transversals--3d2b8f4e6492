module

public import Transversals.Basic

@[expose] public section

namespace Transversals

open Finset

/-- Increase the weight of each selected vertex by a common factor, then
sum the remaining product weights over the full powerset. -/
theorem small_sets {n d : ℕ} {p k : ℝ} (hp : 0 ≤ p) (hk : 2 ≤ k)
    (hd : 2 * (d : ℝ) * p ≤ k) :
    (∑ T ∈ (univ : Finset (State n d)).filter (fun T => T.card ≤ 2*n), p ^ T.card) ≤
      ((k / 2)^2 * Real.exp 2)^n := by
  let r := k / 2
  have hr : 1 ≤ r := by unfold r; linarith
  have hr' : 0 < r := by linarith
  have hq : 0 ≤ p/r := div_nonneg hp hr'.le
  have hsum : (∑ T : State n d, (p/r)^T.card) = (p/r + 1)^(n*(2*d)) := by
    simpa only [powerset_univ,prod_const,card_univ,V,Fintype.card_prod,Fintype.card_fin,State]
      using (prod_add_one (f := fun _ : V n d => p/r) univ).symm
  have hexp : (p/r + 1)^(n*(2*d)) ≤ (Real.exp 2)^n := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (p/r)) _).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp]
    push_cast
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hr']
    unfold r
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ ∑ T ∈ (univ : Finset (State n d)).filter (fun T => T.card ≤ 2*n),
          r^(2*n) * (p/r)^T.card := by
      refine sum_le_sum fun T hT => ?_
      calc
        p^T.card = r^T.card * (p/r)^T.card := by
          rw [← mul_pow, mul_div_cancel₀ _ hr'.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hr (mem_filter.mp hT).2) (pow_nonneg hq _)
    _ ≤ ∑ T : State n d, r^(2*n) * (p/r)^T.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = r^(2*n) * (p/r+1)^(n*(2*d)) := by rw [← mul_sum, hsum]
    _ ≤ r^(2*n) * (Real.exp 2)^n := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by rw [pow_mul, ← mul_pow]

/-- The probability of avoiding a large set decays exponentially in
the number of rows. -/
theorem avoid_prob {n d j : ℕ} (hd : 1 ≤ d) (U : State n d)
    (hu : delta j * n * d ≤ (U.card : ℝ)) :
    (1-prob d j) ^ U.card ≤ (Real.exp (-(rate j * delta j / 2))) ^ n := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : 0 ≤ rate j := by unfold rate; positivity
  rw [prob, sub_sub_cancel, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp,
    mul_neg, mul_neg, neg_le_neg_iff, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right hu hr]

end Transversals
