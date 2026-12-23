module

public import RegularPieces.Matching
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# One contraction, as an inequality for real numbers
-/

noncomputable section
namespace RegularPieces
open Real

/-- Choosing `x / y` well for a given product `s = x y`. -/
theorem ratio_opt {a b c d K p s : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : 0 < s)
    (H : ∀ x y : ℝ, 0 < x → 0 < y → K * (x * y) ^ p ≤ c + d * x + a * y + b * (x * y)) :
    K * s ^ p ≤ c + b * s + 2 * √(a * d * s) := by
  have H' : ∀ x : ℝ, 0 < x → K * s ^ p ≤ c + b * s + (d * x + a * (s / x)) := by
    intro x hx
    have := H x (s / x) hx (div_pos hs hx)
    rw [mul_div_cancel₀ _ hx.ne'] at this
    linarith
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_mul, zero_mul, sqrt_zero, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : 0 < d + 1 := by linarith
    have := H' (ε / (d + 1)) (by positivity)
    have h2 : d * (ε / (d + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ h1]
      nlinarith
    linarith
  · rcases hd.eq_or_lt with rfl | hd
    · rw [mul_zero, zero_mul, sqrt_zero, mul_zero, add_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 : 0 < a * s := by positivity
      have := H' (a * s / ε) (by positivity)
      have h2 : a * (s / (a * s / ε)) = ε := by field_simp
      linarith
    · have hq : 0 < √(a * d * s) := sqrt_pos.mpr (by positivity)
      have hq2 : √(a * d * s) * √(a * d * s) = a * d * s := mul_self_sqrt (by positivity)
      have := H' (√(a * d * s) / d) (by positivity)
      have h1 : d * (√(a * d * s) / d) = √(a * d * s) := by field_simp
      have h2 : a * (s / (√(a * d * s) / d)) = √(a * d * s) := by
        generalize √(a * d * s) = q at hq hq2 ⊢
        rw [show a * (s / (q / d)) = a * d * s / q by field_simp, div_eq_iff hq.ne', hq2]
      linarith

/-- **One contraction.** -/
theorem contract {a b c d K p w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hK : 0 < K) (hp : 0 < p) (hp1 : p ≤ 1) (hw : 0 < w) (hR : a * d ≤ b * c)
    (H : ∀ x y : ℝ, 0 < x → 0 < y → K * (x * y) ^ p ≤ c + d * x + a * y + b * (x * y)) :
    K * (w ^ p * (p ^ p * (1 - p) ^ (1 - p))) ≤ c + w * b := by
  have H1 : ∀ s : ℝ, 0 < s → K * s ^ p ≤ c + b * s + 2 * (√(b * c) * √s) := by
    intro s hs
    refine (ratio_opt ha hd hs H).trans ?_
    rw [← sqrt_mul (by positivity)]
    have : √(a * d * s) ≤ √(b * c * s) := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hR hs.le)
    linarith
  rcases hp1.eq_or_lt with rfl | hp1
  · -- `p = 1`
    have hKb : K ≤ b := by
      by_contra hlt
      push Not at hlt
      set q := √(b * c)
      have hq : 0 ≤ q := sqrt_nonneg _
      set t := (c + 2 * q) / (K - b) + 1 with ht
      have hKb : 0 < K - b := by linarith
      have ht1 : 1 ≤ t := by
        have : 0 ≤ (c + 2 * q) / (K - b) := by positivity
        linarith
      have h := H1 (t * t) (by positivity)
      rw [rpow_one, sqrt_mul_self (by linarith)] at h
      have e : (K - b) * t = c + 2 * q + (K - b) := by
        rw [ht]
        field_simp
      have h2 : (K - b) * t * t ≤ c + 2 * (q * t) := by linarith
      rw [e] at h2
      nlinarith
    simp only [rpow_one, sub_self, rpow_zero, mul_one]
    nlinarith
  · have hp1' : 0 < 1 - p := by linarith
    have hb' : 0 < b := by
      rcases hb.eq_or_lt with rfl | h
      · exfalso
        have h := H1 (((c + 1) / K) ^ (1 / p)) (by positivity)
        rw [← rpow_mul (by positivity), one_div_mul_cancel hp.ne', rpow_one, zero_mul, zero_mul,
          sqrt_zero, zero_mul, mul_zero, mul_div_cancel₀ _ hK.ne'] at h
        linarith
      · exact h
    have hc' : 0 < c := by
      rcases hc.eq_or_lt with rfl | h
      · exfalso
        set s := (K / (2 * b)) ^ (1 / (1 - p)) with hs
        have hs0 : 0 < s := by positivity
        have h := H1 s hs0
        rw [mul_zero, sqrt_zero, zero_mul, mul_zero, zero_add, add_zero] at h
        have h1 : s ^ (1 - p) = K / (2 * b) := by
          rw [hs, ← rpow_mul (by positivity), one_div_mul_cancel hp1'.ne', rpow_one]
        have h2 : s = s ^ p * (K / (2 * b)) := by
          rw [← h1, ← rpow_add hs0]
          simp
        have h3 : b * s = s ^ p * (K / 2) := by
          conv_lhs => rw [h2]
          field_simp
        have h4 : 0 < K * s ^ p := by positivity
        linarith
      · exact h
    -- the best `s`
    have h := H1 (c * p ^ 2 / ((1 - p) ^ 2 * b)) (by positivity)
    have e1 : √(b * c) * √(c * p ^ 2 / ((1 - p) ^ 2 * b)) = c * p / (1 - p) := by
      rw [← sqrt_mul (by positivity)]
      rw [show b * c * (c * p ^ 2 / ((1 - p) ^ 2 * b)) = (c * p / (1 - p)) ^ 2 by field_simp]
      exact sqrt_sq (by positivity)
    rw [e1] at h
    have e2 : c + b * (c * p ^ 2 / ((1 - p) ^ 2 * b)) + 2 * (c * p / (1 - p)) =
        c / (1 - p) ^ 2 := by
      field_simp
      ring
    rw [e2] at h
    have hl := log_le_log (by positivity) h
    rw [log_mul hK.ne' (by positivity), log_rpow (by positivity),
      log_div (by positivity) (by positivity),
      log_mul hc'.ne' (by positivity), log_mul (by positivity) hb'.ne',
        log_div hc'.ne' (by positivity),
      log_pow, log_pow] at hl
    push_cast at hl
    have g := geom_mean_le_arith_mean2_weighted hp1'.le hp.le (p₁ := c / (1 - p)) (p₂ := w * b / p)
      (by positivity) (by positivity) (by ring)
    have e3 : (1 - p) * (c / (1 - p)) + p * (w * b / p) = c + w * b := by field_simp
    rw [e3] at g
    refine le_trans ?_ g
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul hK.ne' (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_rpow hw, log_rpow hp, log_rpow hp1',
      log_rpow (by positivity), log_rpow (by positivity), log_div hc'.ne' hp1'.ne',
      log_div (by positivity) hp.ne', log_mul hw.ne' hb'.ne']
    linear_combination hl

end RegularPieces
