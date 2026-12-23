module

public import Transversals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The sampling probability and uniform geometric error budget. -/

namespace Transversals

theorem prob_bounds {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    0 ≤ prob d j ∧ prob d j ≤ 1 ∧ 2 * (d : ℝ) * prob d j ≤ rate j := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hr : 0 ≤ rate j / (2 * d) := by unfold rate; positivity
  unfold prob
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)),
    sub_le_self _ (Real.exp_pos _).le,?_⟩
  rw [mul_comm]
  apply (le_div_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mp
  linarith only [Real.add_one_le_exp (-(rate j / (2 * d)))]

private theorem initial_error : 32400 * Real.exp (-13) ≤ 1/6 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 13
  rw [← Real.exp_natCast_mul] at h
  norm_num at h
  linarith only [h]

private theorem error_ratio : 9 * Real.exp (-6) ≤ 1/2 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 6
  rw [← Real.exp_natCast_mul] at h
  norm_num at h
  linarith only [h]

private theorem exponent_bound (j : ℕ) : 15 + (j : ℝ)*6 ≤ rate j * delta j / 2 := by
  induction j with
  | zero => norm_num [rate,delta]
  | succ j ih =>
    have h : rate (j+1) * delta (j+1) / 2 = (3/2) * (rate j * delta j / 2) := by
      rw [rate,delta,rate,delta,pow_succ (3 : ℝ) j,pow_succ (1/2 : ℝ) (j+1)]
      ring
    rw [h,Nat.cast_succ]
    linarith only [ih,Nat.cast_nonneg (α := ℝ) j]

theorem stage_error (j : ℕ) :
    4 * (rate j / 2) ^ 2 * Real.exp 2 * Real.exp (-(rate j * delta j / 2)) ≤ err j := by
  calc
    _ = 32400 * 9^j * Real.exp (2 + -(rate j * delta j / 2)) := by
      rw [Real.exp_add,show (9 : ℝ)^j = (3^j)^2 by
        rw [← pow_mul,mul_comm j, pow_mul]; norm_num]
      unfold rate
      ring
    _ ≤ 32400 * 9^j * Real.exp (-13 + (j : ℝ) * (-6)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by linarith only [exponent_bound j])
    _ = (32400 * Real.exp (-13)) * (9 * Real.exp (-6))^j := by
      rw [Real.exp_add,Real.exp_natCast_mul,mul_pow]
      ring
    _ ≤ err j := mul_le_mul initial_error
      (pow_le_pow_left₀ (by positivity) error_ratio j) (by positivity) (by norm_num)

theorem offset_bound {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    offset d j ≤ (180 / (d : ℝ)) * (6^j - 3^j) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    have hp : prob d j ≤ 90 * 3^j / d := by
      apply (le_div_iff₀ hd').mpr
      have h := (prob_bounds hd j).2.2
      unfold rate at h
      linarith only [h]
    rw [offset]
    calc
      _ ≤ (6 : ℝ) * (90 * 3^j / (d : ℝ) + (180 / (d : ℝ)) * (6^j - 3^j)) :=
        mul_le_mul_of_nonneg_left (add_le_add hp ih) (by norm_num)
      _ = _ := by rw [pow_succ (6 : ℝ) j,pow_succ (3 : ℝ) j]; ring

theorem offset_nonneg {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : 0 ≤ offset d j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [offset]
    exact mul_nonneg (by norm_num) (add_nonneg (prob_bounds hd j).1 ih)

end Transversals
