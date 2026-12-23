module

public import RegularPieces.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Logarithms

Rational bounds for the logarithms in the scalar inequality, the two vertex functions `f0` (a row
whose partner stays in the row) and `f1` (a row whose partner leaves), and the bound `entry` for one
matrix entry.
-/

noncomputable section
open Finset Real
namespace RegularPieces

theorem log_ratio {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) ≤ log (1 + x) - log (1 - x) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx]; exact hx1)
  exact sum_le_hasSum _ (fun k _ => by positivity) h

theorem log_div_ge {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hx1 : x < 1)
    (h : a * (1 - x) = b * (1 + x)) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7) ≤ log a - log b := by
  have h1 := log_ratio hx hx1 4
  have h2 : log a - log b = log (1 + x) - log (1 - x) := by
    have := congrArg log h
    rw [log_mul ha.ne' (by linarith), log_mul hb.ne' (by linarith)] at this
    linarith
  rw [h2]
  refine le_trans (le_of_eq ?_) h1
  simp only [sum_range_succ, sum_range_zero]
  push_cast
  ring

theorem log2_lo : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
theorem log2_hi : log 2 < (0.6931471808 : ℝ) := log_two_lt_d9

theorem log3_lo : (1.098610 : ℝ) ≤ log 3 := by
  have h := log_div_ge (a := 3) (b := 2) (x := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have := log2_lo
  norm_num at h ⊢
  linarith

theorem log5_lo : (1.609437 : ℝ) ≤ log 5 := by
  have h := log_div_ge (a := 5) (b := 4) (x := 1 / 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have := log2_lo
  rw [h4] at h
  norm_num at h ⊢
  linarith

theorem log7_lo : (1.945905 : ℝ) ≤ log 7 := by
  have h := log_div_ge (a := 7) (b := 6) (x := 1 / 13) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have := log2_lo
  have := log3_lo
  rw [h6] at h
  norm_num at h this ⊢
  linarith

theorem log13_hi : log (13 / 10) ≤ 26237 / 100000 := by
  have h := log_div_ge (a := 40) (b := 39) (x := 1 / 79) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have e : log (13 / 10) = 2 * log 2 - log 3 - (log 40 - log 39) := by
    have h4 : 2 * log 2 = log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    rw [h4, ← log_div (by norm_num) (by norm_num), ← log_div (by norm_num) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  have := log2_hi
  have := log3_lo
  rw [e]
  norm_num at h this ⊢
  linarith

/-- A function with nonnegative derivative that starts at zero. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} {b : ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → x ≤ b → HasDerivAt f (f' x) x) (hf : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ f' x) {x : ℝ}
    (hx : 0 ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun y hy => (hd y hy.1 hy.2).continuousAt.continuousWithinAt)
      (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Icc] at hy
      exact (hd y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hy
      rw [(hd y hy.1.le hy.2.le).deriv]
      exact hf y hy.1.le hy.2.le
  rw [← h0]
  exact hm ⟨le_rfl, hx.trans hxb⟩ ⟨hx, hxb⟩ hx

theorem log_taylor {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6 ≤ log (1 + x) := by
  have := nonneg_of_deriv (b := x)
    (f := fun x => log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6))
    (f' := fun x => 1 / (1 + x) - (1 - x + x ^ 2 - x ^ 3 + x ^ 4 - x ^ 5)) (by simp)
    (fun y hy _ => by
      have h1 := ((hasDerivAt_id y).const_add 1).log (by simp only [id]; linarith)
      have h2 := (((((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 3 y).div_const 3)).sub ((hasDerivAt_pow 4 y).div_const 4)).add
        ((hasDerivAt_pow 5 y).div_const 5)).sub ((hasDerivAt_pow 6 y).div_const 6)
      refine (h1.sub h2).congr_deriv ?_
      simp only [id]
      push_cast
      ring)
    (fun y hy _ => by
      have h1 : 0 < 1 + y := by linarith
      have : 1 / (1 + y) - (1 - y + y ^ 2 - y ^ 3 + y ^ 4 - y ^ 5) = y ^ 6 / (1 + y) := by
        field_simp
        ring
      rw [this]
      positivity) hx le_rfl
  simpa using this

theorem lg_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : lg p ≤ log (1 + 3 / 10 * p) := by
  refine le_trans ?_ (log_taylor (x := 3 / 10 * p) (by linarith))
  unfold lg
  have h : 0 ≤ (3 / 10 * p) ^ 5 * (1 / 5 - 3 / 10 * p / 6) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-! ### The vertex functions -/

/-- A row whose partner stays in the row and that is hit by `k` others. -/
def f0 (k : ℕ) : ℝ := log (1 + (k : ℝ) / 2)

/-- A row whose partner leaves the row and that is hit by `k` others. -/
def f1 (k : ℕ) : ℝ := log (1 + (k : ℝ)) - if k = 0 then 0 else log 2 / 2

theorem f0_mono {n k : ℕ} (h : n ≤ k) : f0 n ≤ f0 k := by
  have : (n : ℝ) ≤ k := by exact_mod_cast h
  exact log_le_log (by positivity) (by linarith)

theorem f1_mono {n k : ℕ} (hn : 0 < n) (h : n ≤ k) : f1 n ≤ f1 k := by
  have : (n : ℝ) ≤ k := by exact_mod_cast h
  have := log_le_log (x := 1 + (n : ℝ)) (by positivity) (by linarith : 1 + (n : ℝ) ≤ 1 + k)
  unfold f1
  rw [ite_eq_right hn.ne', ite_eq_right (by omega)]
  linarith

theorem f0_eq (k : ℕ) : f0 k = log ((k + 2 : ℕ) : ℝ) - log 2 := by
  rw [f0, ← log_div (by positivity) (by norm_num)]
  congr 1
  push_cast
  ring

theorem f1_eq (k : ℕ) : f1 (k + 1) = log ((k + 2 : ℕ) : ℝ) - log 2 / 2 := by
  rw [f1, ite_eq_right (by omega)]
  congr 2
  push_cast
  ring

theorem small_logs : log 4 = 2 * log 2 ∧ log 6 = log 2 + log 3 ∧ log 8 = 3 * log 2 ∧
    log 9 = 2 * log 3 ∧ log 10 = log 2 + log 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  · rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  · rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]

/-- Checking up to eight is enough. -/
theorem minorant {q : Polynomial ℝ} (hq : Conc q) {f : ℕ → ℝ} (h9 : fall q 9 ≤ fall q 8)
    (hf : ∀ k, 8 ≤ k → f 8 ≤ f k) (h : ∀ k, k ≤ 8 → fall q k ≤ f k) (k : ℕ) : fall q k ≤ f k := by
  rcases le_total k 8 with hk | hk
  · exact h k hk
  · exact (hq.le_of_ge h9 k hk).trans ((h 8 le_rfl).trans (hf k hk))

theorem Qz_le (k : ℕ) : fall Qz k ≤ f0 k := by
  refine minorant Qz_conc (by simp only [Qz, quint_fall]; norm_num) (fun k => f0_mono)
    (fun k hk => ?_) k
  obtain ⟨l4, l6, l8, l9, l10⟩ := small_logs
  have := log2_lo; have := log2_hi; have := log3_lo; have := log5_lo; have := log7_lo
  rw [f0_eq]
  simp only [Qz, quint_fall]
  interval_cases k <;> norm_num [l4, l6, l8, l9, l10] <;> linarith

theorem Qo_le (k : ℕ) : fall Qo k ≤ f1 k := by
  refine minorant Qo_conc (by simp only [Qo, quint_fall]; norm_num)
    (fun k h => f1_mono (n := 8) (by norm_num) h)
    (fun k hk => ?_) k
  obtain ⟨l4, l6, l8, l9, l10⟩ := small_logs
  have := log2_lo; have := log2_hi; have := log3_lo; have := log5_lo; have := log7_lo
  cases k with
  | zero => simp [Qo, quint_fall, f1]
  | succ k =>
    rw [f1_eq]
    simp only [Qo, quint_fall]
    have hk : k ≤ 7 := by omega
    interval_cases k <;> norm_num [l4, l6, l8, l9, l10] <;> linarith

theorem Qm_le (k : ℕ) : fall Qm k ≤ 5 / 18 * f0 k + 13 / 18 * f1 k := by
  refine minorant (f := fun k => 5 / 18 * f0 k + 13 / 18 * f1 k) Qm_conc
    (by simp only [Qm, quint_fall]; norm_num)
    (fun k hk => by
      have := f0_mono hk
      have := f1_mono (n := 8) (by norm_num) hk
      linarith) (fun k hk => ?_) k
  obtain ⟨l4, l6, l8, l9, l10⟩ := small_logs
  have := log2_lo; have := log2_hi; have := log3_lo; have := log5_lo; have := log7_lo
  cases k with
  | zero => simp [Qm, quint_fall, f1, f0]
  | succ k =>
    rw [f1_eq, f0_eq]
    simp only [Qm, quint_fall]
    have hk : k ≤ 7 := by omega
    interval_cases k <;> norm_num [l4, l6, l8, l9, l10] <;> linarith

/-! ### One matrix entry -/

theorem U_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ U p := by
  unfold U
  nlinarith

theorem U_mono {p r : ℝ} (hr : r ≤ 1) (hpr : p ≤ r) : U p ≤ U r := by
  unfold U
  nlinarith

/-- Entries at most `1/4`. -/
theorem small_entry {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 4) :
    0 ≤ (1 - a) * log (1 - a) + (a - a ^ 2 / 2 - a ^ 3 / 6) := by
  have := nonneg_of_deriv (b := 1 / 4)
    (f := fun a => (1 - a) * log (1 - a) + (a - a ^ 2 / 2 - a ^ 3 / 6))
    (f' := fun a => -log (1 - a) - a - a ^ 2 / 2) (by simp)
    (fun y hy hy1 => by
      have h0 : (1 : ℝ) - y ≠ 0 := by linarith
      have h1 := (hasDerivAt_id y).const_sub 1
      have h2 := h1.mul (h1.log h0)
      have h3 := ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).sub
        ((hasDerivAt_pow 3 y).div_const 6)
      refine (h2.add h3).congr_deriv ?_
      simp only [id]
      field_simp
      push_cast
      ring)
    (fun y hy hy1 => by
      have h := hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_nonneg hy]; linarith)
      have := sum_le_hasSum (range 2) (fun k _ => by positivity) h
      simp only [sum_range_succ, sum_range_zero] at this
      norm_num at this
      linarith) ha ha1
  exact this

/-- The exponent of one entry. -/
theorem entry_log {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ a * (log 2 + U (max 0 (1 - 2 * a))) + (1 - a) * log (1 - a) := by
  have l1 := log2_lo
  have l2 := log2_hi
  norm_num at l1 l2
  rcases le_total a (1 / 4) with h | h
  · rw [max_eq_right (by linarith)]
    have h1 := small_entry ha h
    have h2 : 0 ≤ a * (log 2 + U (1 - 2 * a) - (1 - a / 2 - a ^ 2 / 6)) := by
      refine mul_nonneg ha ?_
      unfold U
      nlinarith
    linarith
  rcases le_total a (1 / 2) with h' | h'
  · rw [max_eq_right (by linarith)]
    obtain ⟨p, rfl⟩ : ∃ p, a = (1 - p) / 2 := ⟨1 - 2 * a, by ring⟩
    have hp : 0 ≤ p := by linarith
    have hp1 : p ≤ 1 / 2 := by linarith
    have e1 : log (1 - (1 - p) / 2) = log (1 + p) - log 2 := by
      rw [← log_div (by linarith) (by norm_num)]
      congr 1
      ring
    rw [e1, show 1 - 2 * ((1 - p) / 2) = p by ring]
    have h1 := mul_le_mul_of_nonneg_left (log_taylor hp) (by linarith : 0 ≤ 1 + p)
    have h2 : p * log 2 ≤ p * (0.6931471808 : ℝ) := by
      norm_num
      exact mul_le_mul_of_nonneg_left l2.le hp
    have h3 : 0 ≤
        p ^ 2 * (0.0343 - 0.0873 * p + p ^ 2 / 12 - p ^ 3 / 20 + p ^ 4 / 30 - p ^ 5 / 6) := by
      refine mul_nonneg (by positivity) ?_
      have g1 : p ^ 5 ≤ p ^ 3 / 4 := by
        have : 0 ≤ p ^ 3 * (1 / 4 - p ^ 2) := mul_nonneg (by positivity) (by nlinarith)
        linarith
      have g2 : p ^ 3 ≤ p ^ 2 / 2 := by
        have : 0 ≤ p ^ 2 * (1 / 2 - p) := mul_nonneg (by positivity) (by linarith)
        linarith
      nlinarith [sq_nonneg (p - 1 / 2)]
    unfold U
    norm_num at h2 h3 ⊢
    nlinarith
  · rw [max_eq_left (by linarith)]
    have hU : U 0 = 0 := by simp [U]
    rw [hU, add_zero]
    rcases ha1.eq_or_lt with rfl | ha1
    · simp
      positivity
    · have hx : 0 < 1 - a := by linarith
      have h1 := log_le_sub_one_of_pos (x := 1 / (2 * (1 - a))) (by positivity)
      rw [log_div one_ne_zero (by positivity), log_one, log_mul (by norm_num) hx.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hx.le
      have e : (1 - a) * (1 / (2 * (1 - a)) - 1) = 1 / 2 - (1 - a) := by field_simp
      rw [e] at h2
      nlinarith

end RegularPieces
