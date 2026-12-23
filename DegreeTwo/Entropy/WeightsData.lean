module

public import DegreeTwo.Entropy.Data.Prices
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The weights: finite checks on the tables `WEIGHT`, `PAST` and `TRANSFERS`
-/

namespace DegreeTwo.Entropy

/-- The weight of the state `k` at the rank `r`. -/
def wtN (r k : ℕ) : ℕ := (WEIGHT.getD r []).getD (k - 1) 0

/-- The past weight of the state `k` at the rank `r`. -/
def ptN (r k : ℕ) : ℕ := (PAST.getD (min r 12) []).getD (k - 1) 0

/-- The transfer `δ` from the state `j` to the state `i`. -/
def dlt (i j r : ℕ) : ℕ :=
  match TRANSFERS.find? fun e => e.1 == i && e.2.1 == j with
  | some (_, _, d, _, _) => d.getD r 0
  | none => 0

/-- The least total weight of the free labels of a row, over the states. -/
def flo (r : ℕ) : ℕ :=
  ((List.range 12).filter (0 < ·)).foldl
    (fun a k => min a ([0, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 1].getD k 0 * wtN r k)) (10 ^ 15)

theorem past_pos : ∀ r < 13, ∀ k < 12, 0 < k → 0 < ptN r k := by decide +kernel

theorem flo_pos : ∀ r < 13, 0 < flo r := by decide +kernel

theorem flo_le : ∀ r < 13, ∀ m < 5, 0 < m →
    flo r ≤ m * wtN r m ∧ flo r ≤ m * wtN r (4 + m) ∧ (m < 3 → flo r ≤ m * wtN r (8 + m)) ∧
      flo r ≤ m * wtN r 11 := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- What a state gives is less than the weight of its labels, at the caps of the transfers. -/
theorem give_lt : ∀ r < 13, ∀ k < 12, ∀ i < 12,
    dlt i k r = 0 ∨ ((k = 2 ∨ k = 6 ∨ k = 10) ∧ dlt i k r * min 2 (12 - r) < flo r) ∨
      (k = 7 ∧ dlt i k r * min 1 (12 - r) < flo r) := by decide +kernel

end DegreeTwo.Entropy
