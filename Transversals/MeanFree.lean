module

public import Transversals.Incidence
public import Transversals.HelpCount
public import Transversals.HelpReverse

@[expose] public section

/-! The average number of free labels among extensions of prescribed choices. -/
namespace Transversals
open Finset
open scoped Classical

variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

/-- Sum the incidence estimate after charging single blockers to helpers.
Reversing helpers costs at most one additional copy of the direct choices. -/
theorem meanFree (hd : 1 ≤ d) (hG : Bounded G) (hF : Closed G F) (D : State n d) :
    3*d*D.card*(extendsSet F D).card ≤ n*d*(extendsSet F D).card +
      3*(∑ Y ∈ extendsSet F D, (direct G D Y).card) := by
  have charge (Y) (hy : Y ∈ extendsSet F D) :
      d*(3*d*D.card) ≤ d*(n*d) + d*(2*(direct G D Y).card) + (helpers G D Y).card := by
    obtain ⟨hY,hs⟩ := mem_filter.mp hy
    have hi := Nat.mul_le_mul_left d (incidence hG hF hY hs)
    have hc := helpCount hG D Y (hF.inj Y hY)
    simp only [mul_add] at hi
    omega
  have h := sum_le_sum charge
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h
  apply Nat.le_of_mul_le_mul_left _ hd
  nlinarith only [h,helpReverse hG hF D]

end Transversals
