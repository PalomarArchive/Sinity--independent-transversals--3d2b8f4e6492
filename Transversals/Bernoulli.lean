module

public import Transversals.Basic

@[expose] public section

namespace Transversals

open Finset
open scoped Classical

variable {α : Type} [Fintype α] {p : ℝ}

theorem bern_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset α) :
    0 ≤ bern p P :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)

variable [DecidableEq α]

private theorem bern_prod_univ (p : ℝ) (a b : α → ℝ) :
    (∑ P : Finset α, bern p P * ∏ v : α, (if v ∈ P then a v else b v)) =
      ∏ v : α, (p * a v + (1-p) * b v) := by
  rw [Fintype.prod_add (fun v => p * a v) (fun v => (1-p) * b v)]
  refine sum_congr rfl fun P _ => ?_
  rw [← prod_mul_prod_compl P, prod_ite_of_true (p := fun v => v ∈ P) (fun _ hv => hv),
    prod_ite_of_false (p := fun v => v ∈ P) (fun _ hv => mem_compl.mp hv)]
  simp only [bern, prod_mul_distrib, prod_const, card_compl]
  ring

/-- Outside the observation set both possible factors can be taken equal to one. -/
theorem bern_prod (p : ℝ) (T : Finset α) (a b : α → ℝ) :
    (∑ P : Finset α, bern p P * ∏ v ∈ T, (if v ∈ P then a v else b v)) =
      ∏ v ∈ T, (p * a v + (1-p) * b v) := by
  let f (v : α) := if v ∈ T then a v else 1
  let g (v : α) := if v ∈ T then b v else 1
  calc
    _ = ∑ P : Finset α, bern p P * ∏ v : α, (if v ∈ P then f v else g v) := by
      refine sum_congr rfl fun P _ => congrArg (bern p P * ·) ?_
      rw [← prod_ite_mem_eq T]
      refine prod_congr rfl fun v _ => ?_
      by_cases h : v ∈ T <;> simp [f,g,h]
    _ = ∏ v : α, (p * f v + (1-p) * g v) := bern_prod_univ _ _ _
    _ = _ := by
      rw [← prod_ite_mem_eq T]
      refine prod_congr rfl fun v _ => ?_
      by_cases h : v ∈ T <;> simp [f,g,h]

theorem bern_sum (p : ℝ) : ∑ P : Finset α, bern p P = 1 := by
  simpa using bern_prod p (∅ : Finset α) (fun _ => 1) (fun _ => 1)

/-- Prescribing incompatible coordinates makes the event empty. Otherwise the
two sets of prescriptions contribute independent factors. -/
theorem bern_event (hp : 0 ≤ p) (hp1 : p ≤ 1) (T U : Finset α) :
    (∑ P ∈ (univ : Finset (Finset α)).filter (fun P => T ⊆ P ∧ Disjoint P U), bern p P) ≤
      p ^ T.card * (1-p) ^ U.card := by
  by_cases hTU : Disjoint T U
  · let a (v : α) : ℝ := if v ∈ U then 0 else 1
    let b (v : α) : ℝ := if v ∈ T then 0 else 1
    calc
      _ ≤ ∑ P : Finset α, bern p P * ∏ v ∈ T ∪ U, (if v ∈ P then a v else b v) := by
        rw [sum_filter]
        refine sum_le_sum fun P _ => ?_
        split
        next h =>
          have he : (∏ v ∈ T ∪ U, (if v ∈ P then a v else b v)) = 1 := by
            refine prod_eq_one fun v _ => ?_
            by_cases hv : v ∈ P
            · simp [hv,a,disjoint_left.mp h.2 hv]
            · simp [hv,b,mt (@h.left v) hv]
          rw [he,mul_one]
        next =>
          refine mul_nonneg (bern_nonneg hp hp1 _) (prod_nonneg fun v _ => ?_)
          unfold a b
          split_ifs <;> norm_num
      _ = _ := by
        rw [bern_prod,prod_union hTU,← prod_const,← prod_const]
        refine congrArg₂ (· * ·) (prod_congr rfl fun v hv => ?_) (prod_congr rfl fun v hv => ?_)
        · simp [a,b,hv,disjoint_left.mp hTU hv]
        · simp [a,b,hv,disjoint_left.mp hTU.symm hv]
  · have hnone (P : Finset α) : ¬(T ⊆ P ∧ Disjoint P U) :=
      fun h => hTU (h.2.mono_left h.1)
    simp only [sum_filter,hnone,ite_false,sum_const_zero]
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)

end Transversals
