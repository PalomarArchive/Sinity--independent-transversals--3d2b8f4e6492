module

public import Transversals.Agreement
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Telescoping the agreement recurrence down to a third of the rows. -/
namespace Transversals

def penalty (n : ℕ) := if n % 3 = 0 then 1 else 1 + 2 * (n - n / 3)

private def correction (n j : ℕ) := if n % 3 = 0 then 1 else 1 + 2 * j

/-- The loss from rounding the starting index is at most linear. -/
private theorem correction_step (n j : ℕ) :
    3*(j+1) * correction n j ≤ (3*(j+1) - n%3) * correction n (j+1) := by
  by_cases h : n % 3 = 0
  · simp [correction,h]
  simp only [correction,ite_eq_right h]
  calc
    _ ≤ (3*j+1) * (1+2*(j+1)) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- After dividing out the binomial factor the recurrence telescopes.
All factors are kept integral, including when the degree vanishes. -/
theorem runDown {n d : ℕ} (A : ℕ → ℕ) (htop : 1 ≤ A n)
    (hstep : ∀ k, 3*d*(k+1)*A (k+1) ≤ n*d*A (k+1) + 3*(n-k)*A k) :
    d^(n - n/3) ≤ penalty n * A (n/3) := by
  let m := n/3
  let L := n-m
  have step (j : ℕ) :
      (3*(j+1) - n%3) * d * A (m+(j+1)) ≤ 3*(L-j)*A (m+j) := by
    have hs := hstep (m+j)
    have he : 3*d*(m+j+1) = n*d + (3*(j+1) - n%3)*d := by
      calc
        _ = (3*(m+j+1))*d := by ring
        _ = (n+(3*(j+1)-n%3))*d := by congr 1; unfold m; omega
        _ = _ := add_mul _ _ _
    rw [he,add_mul,add_assoc m j 1,← Nat.sub_sub] at hs
    exact Nat.le_of_add_le_add_left hs
  have bound (j : ℕ) :
      d^j * A (m+j) ≤ correction n j * L.choose j * A m := by
    induction j with
    | zero => simp [correction]
    | succ j ih =>
      let b := 3*(j+1) - n%3
      have hb : 0 < b := by unfold b; omega
      apply le_of_mul_le_mul_left _ hb
      calc
        _ = d^j * (b*d*A (m+(j+1))) := by rw [pow_succ]; ring
        _ ≤ d^j * (3*(L-j)*A (m+j)) := Nat.mul_le_mul_left _ (step j)
        _ = 3*(L-j)*(d^j*A (m+j)) := by ring
        _ ≤ 3*(L-j)*(correction n j * L.choose j * A m) :=
          Nat.mul_le_mul_left _ ih
        _ = 3 * correction n j * (L.choose j * (L-j)) * A m := by ring
        _ = (3*(j+1)*correction n j) * (L.choose (j+1)*A m) := by
          rw [← Nat.choose_succ_right_eq]
          ring
        _ ≤ (b*correction n (j+1)) * (L.choose (j+1)*A m) :=
          Nat.mul_le_mul_right _ (correction_step n j)
        _ = _ := by ring
  have h := bound L
  rw [Nat.choose_self,mul_one,show m+L = n by unfold L m; omega] at h
  exact (Nat.le_mul_of_pos_right _ htop).trans h

end Transversals
