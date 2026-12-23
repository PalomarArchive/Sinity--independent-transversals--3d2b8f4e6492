module

public import Transversals.Coins
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eliminating a binary row

The ordinary rows may have different finite label types and arbitrary
nonnegative masses. In addition to them there are two choices of mass one
in a single extra row. Their conflict profiles are `a` and `b`.
-/
namespace Transversals.Elimination

open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

abbrev Profile (α : ι → Type*) := (i : ι) → α i → ℝ
abbrev Links (α : ι → Type*) := (i : ι) → α i → Profile α

variable {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Weighted degree of a choice in the extra row. -/
def total (m a : Profile α) : ℝ := ∑ j, ∑ y, m j y * a j y

/-- Ordinary degree has no contribution from the label's own row. -/
def degree (m : Profile α) (t : Links α) (i : ι) (x : α i) : ℝ :=
  ∑ j ∈ univ.erase i, ∑ y, m j y * t i x j y

structure Admissible (m : Profile α) (t : Links α) : Prop where
  mass : ∀ i x, 0 ≤ m i x
  range : ∀ i x j y, i ≠ j → 0 ≤ t i x j y ∧ t i x j y ≤ 1
  symm : ∀ i x j y, i ≠ j → t i x j y = t j y i x

structure Valid (m : Profile α) (t : Links α) : Prop extends Admissible m t where
  bound : ∀ i x, degree m t i x ≤ 1

/-- The two individual binary probabilities have upper bound one by
nonnegativity and the ordinary label's degree constraint. -/
structure Binary (m : Profile α) (t : Links α) (a b : Profile α) : Prop
    extends Admissible m t where
  left : ∀ i x, 0 ≤ a i x
  right : ∀ i x, 0 ≤ b i x
  bound : ∀ i x, degree m t i x + (a i x + b i x) ≤ 1
  left_bound : total m a ≤ 1
  right_bound : total m b ≤ 1

def opposite (a b : Profile α) : Links α :=
  fun i x j y => a i x * b j y + b i x * a j y

/-- No same-row conflict is introduced. For distinct rows the new
nonconflict factor is the old one times the coin factor. -/
def remove (t : Links α) (a b : Profile α) : Links α :=
  fun i x j y => if i = j then 0 else
    1 - (1 - t i x j y) * (1 - a i x * b j y - b i x * a j y)

variable {m a b : Profile α} {t : Links α}

namespace Binary

variable (h : Binary m t a b)
include h

theorem sum_le (i) (x : α i) : a i x + b i x ≤ 1 := by
  have hd : 0 ≤ degree m t i x := by
    apply sum_nonneg
    intro j hj
    have hij := (mem_erase.mp hj).1.symm
    exact sum_nonneg fun y _ => mul_nonneg (h.mass j y) (h.range i x j y hij).1
  exact (le_add_of_nonneg_left hd).trans (h.bound i x)

theorem opposite_bounds (i) (x : α i) (j) (y : α j) :
    0 ≤ opposite a b i x j y ∧ opposite a b i x j y ≤ 1 := by
  have ha := (le_add_of_nonneg_right (h.right j y)).trans (h.sum_le j y)
  have hb := (le_add_of_nonneg_left (h.left j y)).trans (h.sum_le j y)
  exact ⟨add_nonneg (mul_nonneg (h.left i x) (h.right j y))
    (mul_nonneg (h.right i x) (h.left j y)),
    (add_le_add (mul_le_of_le_one_right (h.left i x) hb)
      (mul_le_of_le_one_right (h.right i x) ha)).trans (h.sum_le i x)⟩

theorem remove_bounds (i) (x : α i) (j) (y : α j) (hij : i ≠ j) :
    0 ≤ remove t a b i x j y ∧ remove t a b i x j y ≤ 1 ∧
    remove t a b i x j y ≤ t i x j y + opposite a b i x j y := by
  obtain ⟨ht,ht'⟩ := h.range i x j y hij
  obtain ⟨hc,hc'⟩ := h.opposite_bounds i x j y
  unfold opposite at hc hc' ⊢
  rw [remove,ite_eq_right hij,sub_sub]
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr ht')
    (sub_le_self _ hc)).trans (sub_le_self _ ht)),sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hc')),
    by linarith [mul_nonneg ht hc]⟩

/-- Extending the payment to the whole set of rows is an upper bound.
The two separate degree constraints in the deleted row pay for it. -/
theorem degree_le (i) (x : α i) :
    degree m (remove t a b) i x ≤ degree m t i x + (a i x + b i x) := by
  let cost (j : ι) := ∑ y, m j y * opposite a b i x j y
  have hn (j) : 0 ≤ cost j := sum_nonneg fun y _ =>
    mul_nonneg (h.mass j y) (h.opposite_bounds i x j y).1
  have he : ∑ j, cost j = a i x * total m b + b i x * total m a := by
    simp only [cost, opposite, total, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro y _
    ring
  calc
    _ ≤ degree m t i x + ∑ j ∈ univ.erase i, cost j := by
      unfold degree cost
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j hj
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro y _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (h.remove_bounds i x j y (mem_erase.mp hj).1.symm).2.2 (h.mass j y)
    _ ≤ degree m t i x + ∑ j, cost j :=
      add_le_add_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hn j)) _
    _ ≤ _ := by
      rw [he]
      exact add_le_add_right (add_le_add (mul_le_of_le_one_right (h.left i x) h.right_bound)
        (mul_le_of_le_one_right (h.right i x) h.left_bound)) _

theorem valid : Valid m (remove t a b) where
  mass := h.mass
  range i x j y hij := ⟨(h.remove_bounds i x j y hij).1,(h.remove_bounds i x j y hij).2.1⟩
  symm i x j y hij := by
    rw [remove,remove,ite_eq_right hij,ite_eq_right hij.symm,h.symm i x j y hij]
    ring
  bound i x := (h.degree_le i x).trans (h.bound i x)

end Binary

/-- Weight of one assignment on the ordinary rows. -/
def weight (m : Profile α) (t : Links α) (f : ∀ i, α i) : ℝ :=
  (∏ i, m i (f i)) * ∏ i, ∏ j ∈ univ.filter (i < ·), (1 - t i (f i) j (f j))

/-- Weighted transversal count on the ordinary rows. -/
def count (m : Profile α) (t : Links α) : ℝ :=
  ∑ f : ∀ i, α i, weight m t f

/-- Sum of weights of the two unit-mass completions of each assignment. -/
def binaryCount (m : Profile α) (t : Links α) (a b : Profile α) : ℝ :=
  ∑ f : ∀ i, α i, (weight m t f * (∏ i, (1 - a i (f i))) +
    weight m t f * (∏ i, (1 - b i (f i))))

omit [∀ i, Fintype (α i)] in
theorem Admissible.weight_nonneg (h : Admissible m t) (f : ∀ i, α i) :
    0 ≤ weight m t f := by
  apply mul_nonneg (prod_nonneg fun i _ => h.mass i (f i))
  refine prod_nonneg fun i _ => prod_nonneg fun j hj => sub_nonneg.mpr ?_
  exact (h.range i (f i) j (f j) (mem_filter.mp hj).2.ne).2

omit [∀ i, Fintype (α i)] in
theorem weight_remove (f : ∀ i, α i) :
    weight m (remove t a b) f =
      weight m t f * ∏ i, ∏ j ∈ univ.filter (i < ·),
        (1 - a i (f i) * b j (f j) - b i (f i) * a j (f j)) := by
  rw [weight,weight,mul_assoc]
  apply congrArg ((∏ i, m i (f i)) * ·)
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [remove,ite_eq_right (mem_filter.mp hj).2.ne,sub_sub_cancel]

/-- For each fixed assignment the new weight is at most the
sum of the two original completion weights. -/
theorem Binary.weight_le (h : Binary m t a b) (f : ∀ i, α i) :
    weight m (remove t a b) f ≤ weight m t f * (∏ i, (1 - a i (f i))) +
      weight m t f * (∏ i, (1 - b i (f i))) := by
  rw [weight_remove,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (coins univ (fun i => a i (f i)) (fun i => b i (f i))
      (fun i _ => h.left i (f i)) (fun i _ => h.right i (f i)) (fun i _ => h.sum_le i (f i)))
    (h.toAdmissible.weight_nonneg f)

/-- Delete the unit-mass binary row. All ordinary masses stay unchanged,
the symmetric probabilities remain valid, all degrees remain at most one,
and the normalized count does not increase. -/
theorem eliminate (h : Binary m t a b) :
    Valid m (remove t a b) ∧ count m (remove t a b) ≤ binaryCount m t a b :=
  ⟨h.valid, sum_le_sum fun f _ => h.weight_le f⟩

end
end Transversals.Elimination
