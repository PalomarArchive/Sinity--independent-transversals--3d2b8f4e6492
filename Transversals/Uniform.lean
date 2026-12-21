module

public import Transversals.Iteration
public import Transversals.Factor

@[expose] public section

/-!
# A uniform bound in each closed family

Taking all initial scores to be one turns the partition sum into a
multiple of the number of transversals. A finite number d of scales
is sufficient, independently of the number of rows.
-/
namespace Transversals
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

private theorem offset_end (hd : 1 ≤ d) :
    1 + offset d d ≤ (180 / (d : ℝ)) * 6^d := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have h1 : (d : ℝ) ≤ 3^d := by
    exact_mod_cast (show d ≤ 3^d from le_of_lt (Nat.lt_pow_self (by norm_num)))
  have h2 : 1 ≤ 180 / (d : ℝ) * 3^d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  linarith only [offset_bound hd d, h2]

private theorem losses_le (m J : ℕ) : losses m J ≤ m - 1 := by
  by_cases hm : 1 ≤ m
  · have := costs_fit m J hm
    omega
  · have : m = 0 := by omega
    simp [this, losses, budget]

theorem many (hn : 1 ≤ n) (hd : 1 ≤ d) (hG : Bounded G) (hF : Closed G F)
    (hfull : ∀ Y ∈ F, Y.card = n) (h : F.Nonempty) :
    ((d : ℝ) / 20) ^ n ≤ F.card := by
  obtain ⟨X,hx⟩ := h
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hp : 0 < (penalty n : ℝ) := by unfold penalty; split <;> positivity
  have ho := offset_nonneg hd d
  let m := n/3
  have h1 := iteration hn hd hG hF hfull d X hx (fun _ => 1) (fun _ => by norm_num)
  rw [prod_const_one, mul_one,layerConst hfull] at h1
  have h2 : (2:ℝ)/3 ≤ survive d := by
    unfold survive
    exact le_add_of_nonneg_right (by positivity)
  have hi : initial n d * (penalty n * (d : ℝ)^m) = (d:ℝ)^n := by
    rw [initial, ← mul_assoc, div_mul_cancel₀ _ hp.ne', ← pow_add,
      Nat.sub_add_cancel (show m ≤ n by unfold m; omega)]
  have hk : (penalty n : ℝ) * n.choose m * 180 ^ m * 6 ^ (m-1) ≤ (2/3:ℝ) * 20^n :=
    factorBound n hn
  have h3 : (2/3:ℝ) * d^n ≤ (2/3:ℝ) * 20^n * F.card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (6:ℝ)^(m*d))
    calc
      _ = ((2/3:ℝ) * 6^(m*d) * initial n d) * (penalty n * (d:ℝ)^m) := by
        rw [← hi]
        ring
      _ ≤ (survive d * 6^(m*d) * initial n d) * (penalty n * (d:ℝ)^m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (by positivity)) (initial_nonneg n d)) (by positivity)
      _ ≤ (6^(losses m d) * (F.card * (n.choose m : ℝ) * (1+offset d d)^m)) *
          (penalty n * (d:ℝ)^m) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (6^(m-1) * (F.card * (n.choose m : ℝ) * ((180 / (d:ℝ)) * 6^d)^m)) *
          (penalty n * (d:ℝ)^m) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_right₀ (by norm_num) (losses_le m d))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (offset_end hd) m)
              (by positivity)) (by positivity) (by positivity)) (by positivity)
      _ = ((penalty n : ℝ) * n.choose m * 180^m * 6^(m-1)) * F.card * 6^(m*d) := by
        rw [mul_pow, div_pow, ← pow_mul, Nat.mul_comm d m]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact h3) (by norm_num : (0:ℝ)<2/3)

theorem many_full (hn : 1 ≤ n) (hd : 1 ≤ d) (hG : Bounded G)
    (hF : Closed G F) (h : F.Nonempty) :
    ((d : ℝ) / 20)^n ≤ (full F).card :=
  many hn hd hG (closed_full hF) (fun _ hy => (mem_filter.mp hy).2)
    (full_exists hd hG hF h)

end
end Transversals
