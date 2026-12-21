module

public import Transversals.AssignColors
public import Transversals.BatchStep
public import Transversals.Grow
public import Transversals.Schedule
public import Transversals.Select
public import Transversals.Spread

@[expose] public section

/-! Counting distinct permanent choices in a fixed sequence of batches. -/
namespace Transversals.Sparse
open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical
noncomputable section
variable {n d : ℕ} {L : ℝ} {G : SimpleGraph (V n d)}

/-- The finite bound before sampling. The degree can exceed half a row
by a factor of 1.001. No restriction is placed on the number of rows. -/
theorem batch_count (hs : Scale d L)
    (hG : ∀ v, 1000*(univ.filter (G.Adj v)).card ≤ 1001*d) (hl : Local G L) :
    Real.exp (spread d 0 * n) ≤ (transversalCount n d G : ℝ) := by
  have sel : Selection d L := selection hs
  obtain ⟨c,hc⟩ := assign_colors hs sel hG hl
  have loose : ∀ v, (univ.filter (G.Adj v)).card ≤ 2*d := by
    intro v
    specialize hG v
    omega
  have step : ∀ j, j < K → ∀ k, Step G (block c k) (slots d j) := by
    intro j hj k
    exact batch_step hs sel loose hl (slots_lower d hj.le) (Nat.sub_le _ _) (fun v => hc v k)
  have hg : Growth G c := by
    intro j X R k B hx hr hp hk st hb ih
    exact grow hx hr hp hk st hb ih
  have hr : Payoff d := by
    intro j m b hj hb hl
    exact spread_step hs.large hj hb hl
  rw [← allStates_count]
  exact count_of_schedule step hg hr

theorem large_count (hn : 2 ≤ n) (hs : Scale d L)
    (hG : ∀ v, 1000*(univ.filter (G.Adj v)).card ≤ 1001*d) (hl : Local G L) :
    2*d^n ≤ transversalCount n d G := by
  exact_mod_cast (spread_start hs.large hn).trans (batch_count hs hG hl)
end
end Transversals.Sparse
