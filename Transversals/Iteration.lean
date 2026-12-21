module

public import Transversals.Palette
public import Transversals.Union
public import Transversals.Progress
public import Transversals.Mass
public import Transversals.Start

@[expose] public section

/-!
# Iterating the palette estimate

The expected partition sum can be evaluated before choosing a palette.
On successful palettes at least one choice survives with large weight.
Working backwards through the scales keeps the cost per row bounded.
-/

namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

theorem good_probability (hn : 1 ≤ n) (hd : 1 ≤ d) (hG : Bounded G)
    (hF : Closed G F) (hfull : ∀ Y ∈ F, Y.card = n) {X : State n d} (hx : X ∈ F)
    (j : ℕ) :
    1 - err j ≤ ∑ P ∈ univ.filter (Good F X j), bern (prob d j) P := by
  have hbad := bad_bound hn hd j X (state_card hF hx)
    (fun S U T => uncovered G S (U ∪ T)) (fun P => ¬Good F X j P)
    (bad_certificate hG hF hfull hx j)
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (State n d))
    (Good F X j) (bern (α := V n d) (prob d j))
  rw [bern_sum] at hsplit
  linarith only [hsplit,hbad]

private theorem combine (j : ℕ) (p : ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (g : State n d → Prop)
    (B : State n d → ℝ) (hB : ∀ P, 0 ≤ B P)
    (hs : 1 - err j ≤ ∑ P ∈ univ.filter g, bern p P)
    (h : ∀ P, g P → C ≤ B P) :
    (1 - err j) * C ≤ ∑ P, bern p P * B P := by
  refine (mul_le_mul_of_nonneg_right hs hc).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s := univ.filter g)
      (g := fun P => bern p P * B P) ?_).trans ?_
  · intro P hP
    exact mul_le_mul_of_nonneg_left (h P (mem_filter.mp hP).2) (bern_nonneg hp hp1 P)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun P _ _ => mul_nonneg (bern_nonneg hp hp1 P) (hB P))

theorem iteration (hn : 1 ≤ n) (hd : 1 ≤ d) (hG : Bounded G) (hF : Closed G F)
    (hfull : ∀ Y ∈ F, Y.card = n) (J : ℕ) (X : State n d) (hx : X ∈ F)
    (w : V n d → ℝ) (hw : Scores w) :
    survive J * 6 ^ (n/3*J) * (initial n d * (∏ v ∈ X, w v)) ≤
      6 ^ (losses (n/3) J) * layerMass F (n/3) (fun v => w v + offset d J) := by
  induction J generalizing w X with
  | zero =>
    simpa [offset, losses, show survive 0 = 1 by norm_num [survive]] using start hd hG hF w hw hx (hfull X hx)
  | succ j ih =>
    let B := fun P : State n d => layerMass F (n/3) (fun v => mark w P v + offset d j)
    have hB (P : State n d) : 0 ≤ B P :=
      sum_nonneg (fun _ _ => sum_nonneg (fun Y _ => prod_nonneg
        (fun v _ => add_nonneg (scores_mark hw P v).1 (offset_nonneg hd j))))
    have hs : 0 ≤ survive j := by unfold survive; positivity
    have hi := initial_nonneg n d
    have hprod : 0 ≤ initial n d * (∏ v ∈ X, w v) :=
      mul_nonneg hi (prod_nonneg (fun v _ => (hw v).1))
    have step (P : State n d) (h : Good F X j P) :
        survive j * 6^(n/3*j) * (initial n d * (∏ v ∈ X, w v)) ≤ 6^(losses (n/3) (j+1)) * B P := by
      obtain ⟨Y,hy,hr,hb⟩ := h
      calc
        _ ≤ survive j * 6^(n/3*j) * (initial n d * (6^(budget (n/3) j) * ∏ v ∈ Y, mark w P v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (new_score hw hr hb) hi) (by positivity)
        _ = 6^(budget (n/3) j) * (survive j * 6^(n/3*j) * (initial n d * (∏ v ∈ Y, mark w P v))) := by ring
        _ ≤ 6^(budget (n/3) j) * (6^(losses (n/3) j) * B P) :=
          mul_le_mul_of_nonneg_left (ih Y hy (mark w P) (scores_mark hw P)) (by positivity)
        _ = _ := by unfold losses; rw [sum_range_succ, pow_add]; ring
    obtain ⟨hp,hp1,_⟩ := prob_bounds hd j
    have hsum := combine j (prob d j) _ (by positivity) hp hp1 (Good F X j)
      (fun P => 6^(losses (n/3) (j+1)) * B P)
      (fun P => mul_nonneg (by positivity) (hB P))
      (good_probability hn hd hG hF hfull hx j) step
    calc
      _ ≤ ((1-err j)*survive j) * 6^(n/3*(j+1)) * (initial n d * (∏ v ∈ X, w v)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (survive_step j) (by positivity)) hprod
      _ = 6^(n/3) * ((1-err j) * (survive j * 6^(n/3*j) * (initial n d * (∏ v ∈ X, w v)))) := by
        rw [Nat.mul_succ, pow_add]; ring
      _ ≤ 6^(n/3) * ∑ P, bern (prob d j) P * (6^(losses (n/3) (j+1)) * B P) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6^(losses (n/3) (j+1)) * (6^(n/3) * ∑ P, bern (prob d j) P * B P) := by
        simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (expected_mass hd (n/3) j w fun v => (hw v).1) (by positivity)

end
end Transversals
