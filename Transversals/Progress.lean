module

public import Transversals.Basic

@[expose] public section

/-!
# Keeping useful choices across scales

At step j a selected label gets weight one and an unselected one keeps
one sixth of its old weight. Thus the only cost is for the few labels of
the new transversal that do not occur in the current palette.
-/

namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ}

def budget (n j : ℕ) := n / 2 ^ (j+1)
def losses (n J : ℕ) := ∑ j ∈ range J, budget n j
def survive (J : ℕ) : ℝ := 2/3 + (1/3) * (1/2 : ℝ)^J

theorem costs_fit (n J : ℕ) (hn : 1 ≤ n) : losses n J + max 1 (n / 2 ^ J) ≤ n := by
  induction J with
  | zero => simp [losses, hn]
  | succ J ih =>
    have h : budget n J = (n / 2^J) / 2 := by
      rw [budget, pow_succ, Nat.div_div_eq_div_mul]
    have h' : n / 2^(J+1) = budget n J := rfl
    rw [h', losses, sum_range_succ, ← losses, h]
    omega

theorem survive_step (j : ℕ) : survive (j+1) ≤ (1-err j) * survive j := by
  have h : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : (0:ℝ) ≤ (1/2:ℝ)^j := by positivity
  unfold survive err
  rw [pow_succ]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]

def Scores (w : V n d → ℝ) : Prop := ∀ v, 0 ≤ w v ∧ w v ≤ 1

theorem scores_mark {w : V n d → ℝ} (hw : Scores w) (P : State n d) :
    Scores (mark w P) := by
  intro v
  obtain ⟨hl,hu⟩ := hw v
  unfold mark
  split <;> constructor <;> linarith

theorem new_score {X Y P : State n d} {j : ℕ} {w : V n d → ℝ}
    (hw : Scores w) (hr : Reach P X Y)
    (hb : ((Y \ P).card : ℝ) ≤ delta j * n) :
    (∏ v ∈ X, w v) ≤ 6 ^ (budget (n/3) j) * ∏ v ∈ Y, mark w P v := by
  have hnat : (Y \ P).card ≤ budget (n/3) j := by
    rw [budget, Nat.div_div_eq_div_mul]
    refine (Nat.le_div_iff_mul_le (by positivity : (0:ℕ) < 3*2^(j+1))).mpr ?_
    have hr' : ((Y \ P).card : ℝ) * (3*2^(j+1)) ≤ n := by
      apply (le_div_iff₀ (by positivity)).mp
      refine hb.trans_eq ?_
      rw [delta, div_pow, one_pow]
      ring
    exact_mod_cast hr'
  have hmarked : (∏ v ∈ Y ∩ P, mark w P v) = 1 :=
    prod_eq_one (fun v hv => ite_eq_left (mem_inter.mp hv).2)
  have hc : (∏ v ∈ Y \ P, w v) =
      (6 : ℝ) ^ (Y \ P).card * ∏ v ∈ Y, mark w P v := by
    rw [← prod_inter_mul_prod_sdiff Y P, hmarked, one_mul,
        ← prod_const (s := Y \ P), ← prod_mul_distrib]
    refine prod_congr rfl fun v hv => ?_
    simp only [mark, ite_eq_right (mem_sdiff.mp hv).2]
    ring
  calc
    _ ≤ ∏ v ∈ Y \ P, w v :=
      prod_le_prod_of_subset_of_le_one₀ hr (fun v _ => (hw v).1) (fun v _ _ => (hw v).2)
    _ = _ := hc
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hnat)
      (prod_nonneg fun v _ => (scores_mark hw P v).1)

end
end Transversals
