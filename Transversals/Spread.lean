module

public import Transversals.SparseAPI
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Transversals.Sparse
open Finset Real
noncomputable section

/-- Quadratic lower bound on the log of the surviving palette fraction.
Bound all terms from degree two on by the corresponding multiple of x². -/
private theorem surviving {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    -(51/100)*x - 23/100*x^2 ≤ log (1 - 51/100*x) := by
  let u : ℝ := 51/100*x
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 51/100 := by unfold u; linarith
  have hu1 : |u| < 1 := by rw [abs_of_nonneg hu]; linarith
  have he := (abs_le.mp (abs_log_sub_add_sum_range_le hu1 6)).1
  rw [abs_of_nonneg hu] at he
  have hp (k : ℕ) : u^(k+2) ≤ (51/100)^k*u^2 := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' k) (sq_nonneg _)
  have ht : u^7 / (1-u) ≤ (51/100)^5*u^2 / (49/100) :=
    div_le_div₀ (by positivity) (hp 5) (by norm_num) (by linarith)
  norm_num [sum_range_succ] at he
  have heq : u^2 = (51/100)^2*x^2 := mul_pow _ _ _
  linarith only [he, ht, hp 1, hp 2, hp 3, hp 4, heq, sq_nonneg x,
    show u = 51/100*x from rfl]

private def marginal (d j : ℕ) : ℝ :=
  log (d : ℝ) + log 2 - h - 51/100 * ((j:ℝ)/K) - 23/100 * ((j:ℝ)/K)^2

private theorem single {d j : ℕ} (hd : 4096 ≤ d) (hj : j < K) :
    exp (marginal d j) ≤ factor d j := by
  let x := (j:ℝ)/K
  have hjr : (j:ℝ) < K := by exact_mod_cast hj
  have hx : 0 ≤ x := by unfold x K; positivity
  have hx' : x ≤ 1 := (div_le_one (by norm_num [K] : (0:ℝ) < K)).mpr hjr.le
  have hxpos : 0 < 1 - 51/100*x := by linarith
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have floor := mul_le_mul_of_nonneg_left
    (Nat.floor_le (show 0 ≤ loss d by unfold loss K; positivity)) (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  have span : (2:ℝ)*d ≤ slots d j + (j:ℝ)*⌊loss d⌋₊ := by
    exact_mod_cast (show 2*d ≤ slots d j + j*⌊loss d⌋₊ by unfold slots; omega)
  have hs : (d:ℝ) * 2 * (1 - 51/100*x) ≤ slots d j := by
    unfold x
    norm_num [loss,K] at floor span ⊢
    linarith only [span, floor]
  calc
    exp (marginal d j) ≤ exp ((log (d:ℝ) + log 2 + log (1 - 51/100*x)) + -h) := by
      apply exp_le_exp.mpr
      change log (d:ℝ) + log 2 - h - 51/100*x - 23/100*x^2 ≤ _
      linarith only [surviving hx hx']
    _ ≤ factor d j := by
      rw [exp_add,exp_add,exp_add,exp_log hdpos,exp_log (by norm_num : (0:ℝ) < 2),exp_log hxpos]
      exact mul_le_mul_of_nonneg_right hs (exp_pos _).le


/-- Multiplying the average by the number of remaining steps telescopes.
The difference is bounded by the left-endpoint value of the quadratic. -/
private theorem local_average (d j : ℕ) :
    ((K:ℝ)-j) * (spread d j - spread d (j+1)) ≤ marginal d j - spread d (j+1) := by
  norm_num [spread,marginal,K]
  linarith only [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

private theorem decreasing (d j : ℕ) : spread d (j+1) ≤ spread d j := by
  norm_num [spread,K]
  linarith only [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem spread_step {d j m b : ℕ} (hd : 4096 ≤ d) (hj : j < K) (hb : b ≤ m)
    (hl : m ≤ (K-j)*b) :
    exp (spread d j * m) ≤ factor d j ^ b * exp (spread d (j+1) * ((m-b:ℕ):ℝ)) := by
  have hr : (m:ℝ) ≤ ((K:ℝ)-j)*b := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast hl
  have ht := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (decreasing d j))
  have hu := mul_le_mul_of_nonneg_right (local_average d j) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (single hd hj) b) (exp_pos _).le)
  rw [← exp_natCast_mul,← exp_add,exp_le_exp,Nat.cast_sub hb]
  linarith only [ht,hu]

theorem spread_start {d n : ℕ} (hd : 4096 ≤ d) (hn : 2 ≤ n) :
    2 * (d:ℝ)^n ≤ exp (spread d 0 * n) := by
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : log 2 / 2 ≤ spread d 0 - log (d:ℝ) := by
    norm_num [spread,h]
    linarith only [log_two_gt_d9]
  have he : log 2 ≤ (spread d 0 - log (d:ℝ))*n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hn'
      (le_trans (by linarith only [log_two_gt_d9] : 0 ≤ log 2/2) hh))
    linarith
  rw [← log_le_iff_le_exp (by positivity : (0:ℝ) < 2 * (d:ℝ)^n),log_mul (by norm_num)
    (pow_pos hdpos n).ne',log_pow]
  linarith only [he]

end
end Transversals.Sparse
