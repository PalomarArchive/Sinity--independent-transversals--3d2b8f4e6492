module

public import DegreeTwo.Entropy.LogDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Certified lower bounds for logarithms: the proof

* `logLo_le`: `logLo t a b ≤ 10^12 * log (a / b)` for positive integers `a`, `b`.
* `log_simplex`: a function `log (ρ + ∑ t δ) - ∑ t α` on the simplex `t ≥ 0`, `∑ t ≤ l` is at least
  its minimum over the vertices.
-/

noncomputable section
open Finset
namespace DegreeTwo.Entropy

theorem seriesGo_le (a b : ℕ) (hb : 0 < b) : ∀ (k j p : ℕ), 0 < j →
    (p : ℝ) ≤ INNER * ((a : ℝ) / b) ^ j →
    (seriesGo (a * a) (b * b) k j p : ℝ) ≤
      INNER * (2 * ∑ i ∈ range k, ((a : ℝ) / b) ^ (j + 2 * i) / ((j + 2 * i : ℕ) : ℝ))
  | 0, j, p, _, _ => by simp [seriesGo]
  | k + 1, j, p, hj, hp => by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hnext : ((p * (a * a) / (b * b) : ℕ) : ℝ) ≤ INNER * ((a : ℝ) / b) ^ (j + 2) := by
      calc ((p * (a * a) / (b * b) : ℕ) : ℝ) ≤ ((p * (a * a) : ℕ) : ℝ) / ((b * b : ℕ) : ℝ) :=
            Nat.cast_div_le
        _ = p * ((a : ℝ) / b) ^ 2 := by push_cast; field_simp
        _ ≤ INNER * ((a : ℝ) / b) ^ j * ((a : ℝ) / b) ^ 2 :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ = _ := by rw [mul_assoc, ← pow_add]
    have ih := seriesGo_le a b hb k (j + 2) _ (by omega) hnext
    have h1 : ((p / j : ℕ) : ℝ) ≤ INNER * (((a : ℝ) / b) ^ j / j) := by
      refine le_trans Nat.cast_div_le ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hp hj'.le
    rw [seriesGo, sum_range_succ']
    push_cast at ih ⊢
    have e : ∀ i : ℕ, ((a : ℝ) / b) ^ (j + 2 + 2 * i) / ((j : ℝ) + 2 + 2 * i) =
        ((a : ℝ) / b) ^ (j + 2 * (i + 1)) / ((j : ℝ) + 2 * (i + 1)) := by
      intro i
      rw [show j + 2 + 2 * i = j + 2 * (i + 1) by ring, show (j : ℝ) + 2 + 2 * i = j +
        2 * (i + 1) by ring]
    simp only [e] at ih
    simp only [add_zero]
    linarith

theorem series_le (t : ℕ) {a b : ℕ} (hab : a < b) :
    (series t a b : ℝ) ≤ INNER * Real.log ((1 + (a : ℝ) / b) / (1 - (a : ℝ) / b)) := by
  have hb : 0 < b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ (a : ℝ) / b := by positivity
  have hx1 : (a : ℝ) / b < 1 := by rw [div_lt_one hb']; exact_mod_cast hab
  have h1 := seriesGo_le a b hb t 1 (INNER * a / b) one_pos (by
    rw [pow_one, ← mul_div_assoc]
    refine le_trans Nat.cast_div_le ?_
    push_cast
    exact le_refl _)
  have h2 := Real.sum_range_le_log_div hx0 hx1 t
  have e : ∑ i ∈ range t, ((a : ℝ) / b) ^ (1 + 2 * i) / ((1 + 2 * i : ℕ) : ℝ) =
      ∑ i ∈ range t, ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1) := by
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm 1 (2 * i)]
    push_cast
    rfl
  rw [e] at h1
  refine le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem LOG2_eq : LOG2 = series 19 1 3 := by decide +kernel

theorem LOG2_le : (LOG2 : ℝ) ≤ INNER * Real.log 2 := by
  have h := series_le 19 (a := 1) (b := 3) (by norm_num)
  rw [← LOG2_eq] at h
  convert h using 3
  norm_num

theorem le_LOG2 : INNER * Real.log 2 ≤ (LOG2 : ℝ) + 100 := by
  have h := Real.log_div_le_sum_range_add (x := 1 / 3) (by norm_num) (by norm_num) 24
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at h
  have h2 : (INNER : ℝ) * (2 * (∑ i ∈ range 24, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1) +
      (1 / 3) ^ (2 * 24 + 1) / (1 - (1 / 3) ^ 2))) ≤ (LOG2 : ℝ) + 100 := by
    simp only [sum_range_succ, sum_range_zero, INNER, LOG2]
    norm_num
  have h0 : (0 : ℝ) ≤ INNER := Nat.cast_nonneg _
  nlinarith

theorem log2_mul_le (e : ℤ) :
    ((e * (LOG2 + if e < 0 then 100 else 0) : ℤ) : ℝ) ≤ INNER * (e * Real.log 2) := by
  have h1 := LOG2_le
  have h2 := le_LOG2
  split_ifs with h
  · have : (e : ℝ) ≤ 0 := by exact_mod_cast h.le
    push_cast
    nlinarith
  · have : (0 : ℝ) ≤ e := by exact_mod_cast not_lt.mp h
    push_cast
    nlinarith

/-- One scaled step: `b ≤ a`. -/
theorem scaled_le (t : ℕ) {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (e : ℤ) :
    (((series t (a - b) (a + b) + e * (LOG2 + if e < 0 then 100 else 0)) * UNIT / INNER : ℤ) : ℝ) ≤
      UNIT * (Real.log ((a : ℝ) / b) + e * Real.log 2) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le hb hab)
  have hs := series_le t (a := a - b) (b := a + b) (by omega)
  have e1 : (1 + ((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) /
      (1 - ((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) =
      (a : ℝ) / b := by
    rw [Nat.cast_sub hab]
    push_cast
    have h0 : (a : ℝ) + b ≠ 0 := by positivity
    have h1 : 1 + ((a : ℝ) - b) / (a + b) = 2 * a / (a + b) := by field_simp; ring
    have h2 : 1 - ((a : ℝ) - b) / (a + b) = 2 * b / (a + b) := by field_simp; ring
    rw [h1, h2, div_div_div_cancel_right₀ h0, mul_div_mul_left _ _ two_ne_zero]
  rw [e1] at hs
  have hI : (0 : ℝ) < INNER := by unfold INNER; positivity
  have hU : (0 : ℝ) ≤ UNIT := Nat.cast_nonneg _
  have hl := log2_mul_le e
  set z : ℤ := series t (a - b) (a + b) + e * (LOG2 + if e < 0 then 100 else 0) with hz
  have hz' : (z : ℝ) ≤ INNER * (Real.log ((a : ℝ) / b) + e * Real.log 2) := by
    rw [hz, Int.cast_add, Int.cast_natCast]
    linarith
  have h1 : ((z * UNIT / INNER : ℤ) : ℝ) ≤ (z * UNIT : ℤ) / ((INNER : ℤ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hI)]
    exact_mod_cast Int.ediv_mul_le (z * UNIT) (by unfold INNER; norm_num)
  refine le_trans h1 ?_
  push_cast
  rw [div_le_iff₀ hI]
  nlinarith

theorem logLoAt_le (t : ℕ) {a b : ℕ} (hb : 0 < b) (h : b ≤ 2 * a) (e : ℤ) :
    ((logLoAt t a b e : ℤ) : ℝ) ≤ UNIT * (Real.log ((a : ℝ) / b) + e * Real.log 2) := by
  unfold logLoAt
  by_cases hab : a < b
  · rw [ite_eq_left hab]
    have h1 := scaled_le t hb h (e - 1)
    have ha : (0 : ℝ) < a := by
      have : 0 < a := by omega
      exact_mod_cast this
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    refine le_trans h1 (le_of_eq ?_)
    push_cast
    rw [mul_div_assoc, Real.log_mul two_ne_zero (div_pos ha hb').ne']
    ring
  · rw [ite_eq_right hab]
    exact scaled_le t hb (not_lt.mp hab) e

/-- **The certified bound.** -/
theorem logLo_le (t : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((logLo t a b : ℤ) : ℝ) ≤ UNIT * Real.log ((a : ℝ) / b) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have a1 := Nat.log2_self_le ha.ne'
  have a2 : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  have b1 := Nat.log2_self_le hb.ne'
  have b2 : b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
  unfold logLo
  dsimp only
  split_ifs with h
  · have hle : b * 2 ^ (a.log2 - b.log2) ≤ 2 * a := by
      calc b * 2 ^ (a.log2 - b.log2) ≤ 2 ^ (b.log2 + 1) * 2 ^ (a.log2 - b.log2) :=
            Nat.mul_le_mul_right _ b2.le
        _ = 2 * 2 ^ a.log2 := by rw [← pow_add, ← pow_succ']; congr 1; omega
        _ ≤ 2 * a := Nat.mul_le_mul_left _ a1
    refine le_trans (logLoAt_le t (by positivity) hle _) (le_of_eq ?_)
    push_cast
    rw [← div_div, Real.log_div (div_pos ha' hb').ne' (by positivity), Real.log_pow]
    ring
  · have hle : b ≤ 2 * (a * 2 ^ (b.log2 - a.log2)) := by
      calc b ≤ 2 ^ (b.log2 + 1) := b2.le
        _ = 2 * (2 ^ a.log2 * 2 ^ (b.log2 - a.log2)) := by
            rw [← pow_add, ← pow_succ']; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a1)
    refine le_trans (logLoAt_le t hb hle _) (le_of_eq ?_)
    push_cast
    rw [mul_div_right_comm, Real.log_mul (div_pos ha' hb').ne' (by positivity), Real.log_pow]
    ring

/-- A concave function on a simplex is at least its minimum over the vertices. -/
theorem log_simplex {ι : Type} (s : Finset ι) {ρ l m : ℝ} {δ α t : ι → ℝ} (hρ : 0 < ρ)
    (ht : ∀ k ∈ s, 0 ≤ t k) (hl : ∑ k ∈ s, t k ≤ l) (h0 : m ≤ Real.log ρ)
    (hk : ∀ k ∈ s, 0 < ρ + l * δ k ∧ m ≤ Real.log (ρ + l * δ k) - l * α k) :
    m ≤ Real.log (ρ + ∑ k ∈ s, t k * δ k) - ∑ k ∈ s, t k * α k := by
  have hS : 0 ≤ ∑ k ∈ s, t k := sum_nonneg ht
  rcases eq_or_lt_of_le (hS.trans hl) with hl0 | hpos
  · have hz : ∀ k ∈ s, t k = 0 := by
      apply (sum_eq_zero_iff_of_nonneg ht).mp
      linarith
    rw [sum_eq_zero fun k hk' => by rw [hz k hk', zero_mul],
      sum_eq_zero fun k hk' => by rw [hz k hk', zero_mul]]
    simpa using h0
  · set w : ι → ℝ := fun k => t k / l with hw
    set w0 : ℝ := 1 - ∑ k ∈ s, w k with hw0
    have hwn : ∀ k ∈ s, 0 ≤ w k := fun k h => div_nonneg (ht k h) hpos.le
    have hsum : ∑ k ∈ s, w k = (∑ k ∈ s, t k) / l := by rw [hw, sum_div]
    have hw0n : 0 ≤ w0 := by
      rw [hw0, hsum, sub_nonneg, div_le_one hpos]
      exact hl
    have hlw : ∀ k, l * w k = t k := fun k => mul_div_cancel₀ _ hpos.ne'
    have key := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := insertNone s)
      (w := fun o => o.elim w0 w) (p := fun o => o.elim ρ fun k => ρ + l * δ k)
      (by
        intro o ho
        cases o with
        | none => exact hw0n
        | some k => exact hwn k (by simpa using ho))
      (by rw [sum_insertNone]; simp [hw0])
      (by
        intro o ho
        cases o with
        | none => exact hρ
        | some k => exact (hk k (by simpa using ho)).1)
    rw [sum_insertNone, sum_insertNone] at key
    simp only [Option.elim, smul_eq_mul] at key
    have e1 : w0 * ρ + ∑ k ∈ s, w k * (ρ + l * δ k) = ρ + ∑ k ∈ s, t k * δ k := by
      have : ∀ k ∈ s, w k * (ρ + l * δ k) = w k * ρ + t k * δ k := fun k _ => by
        rw [← hlw k]; ring
      rw [sum_congr rfl this, sum_add_distrib, ← sum_mul, hw0]
      ring
    rw [e1] at key
    have h2 : ∑ k ∈ s, w k * m ≤ ∑ k ∈ s, w k * (Real.log (ρ + l * δ k) - l * α k) :=
      sum_le_sum fun k h => mul_le_mul_of_nonneg_left (hk k h).2 (hwn k h)
    have h3 : ∑ k ∈ s, w k * (Real.log (ρ + l * δ k) - l * α k) =
        ∑ k ∈ s, w k * Real.log (ρ + l * δ k) - ∑ k ∈ s, t k * α k := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by rw [← hlw k]; ring
    have h4 := mul_le_mul_of_nonneg_left h0 hw0n
    rw [← sum_mul] at h2
    have h5 : w0 * m + (∑ k ∈ s, w k) * m = m := by rw [hw0]; ring
    linarith

theorem UNIT_pos : (0 : ℝ) < (UNIT : ℝ) := by unfold UNIT; norm_num
theorem UNIT_posZ : (0 : ℤ) < (UNIT : ℤ) := by unfold UNIT; norm_num

end DegreeTwo.Entropy
