module

public import Transversals.Agreement

@[expose] public section

namespace Transversals

open Finset

/-- Retain just one summand in the binomial theorem for (1+2)^n. -/
private theorem binomialTerm (n m : ℕ) (hm : m ≤ n) :
    (n.choose m : ℝ) * 2^(n-m) ≤ 3^n := by
  have h := single_le_sum (f := fun j => (1:ℝ)^j * 2^(n-j) * n.choose j)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hm))
  rw [← add_pow] at h
  simpa only [one_pow,one_mul,show (1:ℝ)+2 = 3 by norm_num,mul_comm] using h

/-- The extra cost in the nonzero residue classes is at most linear in m. -/
private theorem residueCost (m r : ℕ) (hr : r < 3) :
    ((if r = 0 then 1 else 1 + 2 * (2*m+r) : ℕ) : ℝ) * 3^r ≤
      4 * 40^r * (1 + m * (71/729 : ℝ)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl <;>
    norm_num <;> linarith

private theorem absorbCost (m r : ℕ) (hr : r < 3) :
    ((if r = 0 then 1 else 1 + 2 * (2*m+r) : ℕ) : ℝ) * 3^r * 29160^m ≤
      4 * 40^r * 32000^m := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 71/729 by norm_num) m
  calc
    _ ≤ 4 * (40:ℝ)^r * (1 + m * (71/729 : ℝ)) * 29160^m :=
      mul_le_mul_of_nonneg_right (residueCost m r hr) (by positivity)
    _ ≤ 4 * 40^r * (1 + (71/729:ℝ))^m * 29160^m := by gcongr
    _ = _ := by rw [mul_assoc,← mul_pow]; norm_num

theorem factorBound (n : ℕ) (hn : 1 ≤ n) :
    ((if n % 3 = 0 then 1 else 1 + 2 * (n - n / 3) : ℕ) : ℝ) *
      (n.choose (n/3) : ℝ) * (180 : ℝ)^(n/3) * 6^(n/3 - 1) ≤ (2/3 : ℝ) * 20^n := by
  by_cases h : n < 3
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> norm_num
  let m := n / 3
  let r := n % 3
  let a : ℝ := ((if r = 0 then 1 else 1 + 2 * (n - m) : ℕ) : ℝ)
  have he : n = 3*m+r := by omega
  have hd : n-m = 2*m+r := by omega
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hc : a * 3^r * 29160^m ≤ 4 * 40^r * 32000^m := by
    unfold a
    rw [hd]
    exact absorbCost m r (by omega)
  change a * (n.choose m : ℝ) * 180^m * 6^(m-1) ≤ (2/3 : ℝ) * 20^n
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 6 * 2^(n-m) by positivity)
  calc
    _ = (n.choose m : ℝ) * 2^(n-m) * a * 180^m * 6^m := by
      have h6 : (6:ℝ)^(m-1) * 6 = 6^m := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [← h6]; ring
    _ ≤ 3^n * a * 180^m * 6^m := by
      have := binomialTerm n m (by omega)
      gcongr
    _ = a * 3^r * 29160^m := by
      rw [he,pow_add,pow_mul,show (29160:ℝ) = 3^3 * 180 * 6 by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ 4 * 40^r * 32000^m := hc
    _ = _ := by
      rw [hd,he,pow_add 20,pow_mul,pow_add 2,pow_mul,
          show (32000:ℝ) = 20^3 * 2^2 by norm_num,show (40:ℝ) = 20 * 2 by norm_num,
          mul_pow,mul_pow]
      ring

end Transversals
