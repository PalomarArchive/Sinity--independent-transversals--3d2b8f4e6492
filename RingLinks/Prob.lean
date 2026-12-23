module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Independent choices with weights

`Pr w P` is the total weight of the choices `x` with `P x`, one label from each row, where a choice
has the product of the weights of its labels.
-/

noncomputable section
open Classical
namespace RingLinks

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The weight of a choice. -/
def wt (w : ∀ r, L r → ℝ) (x : ∀ r, L r) : ℝ := ∏ r, w r (x r)

/-- The total weight of the choices satisfying `P`. -/
def Pr (w : ∀ r, L r → ℝ) (P : (∀ r, L r) → Prop) : ℝ := ∑ x, wt w x * if P x then 1 else 0

/-- `P` depends only on the labels in the rows `A`. -/
def On (A : Set R) (P : (∀ r, L r) → Prop) : Prop :=
  ∀ x x', (∀ r ∈ A, x r = x' r) → (P x ↔ P x')

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem On.mono {A B : Set R} {P : (∀ r, L r) → Prop} (h : On A P) (hAB : A ⊆ B) : On B P :=
  fun x x' e => h x x' fun r hr => e r (hAB hr)

variable {w : ∀ r, L r → ℝ}

theorem sum_wt : ∑ x, wt w x = ∏ r, ∑ a, w r a := by
  unfold wt
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem Pr_congr {P Q : (∀ r, L r) → Prop} (h : ∀ x, P x ↔ Q x) : Pr w P = Pr w Q := by
  unfold Pr
  exact Finset.sum_congr rfl fun x _ => by simp only [h x]

theorem Pr_true (h1 : ∀ r, ∑ a, w r a = 1) : Pr w (fun _ => True) = 1 := by
  simp [Pr, sum_wt, h1]

/-- **Independence.** -/
theorem Pr_and (h1 : ∀ r, ∑ a, w r a = 1) {A B : Set R} (hAB : Disjoint A B)
    {P Q : (∀ r, L r) → Prop} (hP : On A P) (hQ : On B Q) :
    Pr w (fun x => P x ∧ Q x) = Pr w P * Pr w Q := by
  let mix : (∀ r, L r) → (∀ r, L r) → ∀ r, L r := fun x x' r => if r ∈ A then x r else x' r
  let e : ((∀ r, L r) × (∀ r, L r)) → ((∀ r, L r) × (∀ r, L r)) :=
    fun z => (mix z.1 z.2, mix z.2 z.1)
  have he : Function.Involutive e := by
    rintro ⟨x, x'⟩
    ext r <;> by_cases hr : r ∈ A <;> simp [e, mix, hr]
  have hw : ∀ x x', wt w (mix x x') * wt w (mix x' x) = wt w x * wt w x' := by
    intro x x'
    unfold wt
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hr : r ∈ A <;> simp [mix, hr, mul_comm]
  have hp : ∀ x x', P (mix x x') ↔ P x := fun x x' => hP _ _ fun r hr => by simp [mix, hr]
  have hq : ∀ x x', Q (mix x x') ↔ Q x' := fun x x' => hQ _ _ fun r hr => by
    have : r ∉ A := fun h => Set.disjoint_left.mp hAB h hr
    simp [mix, this]
  have hs : Pr w (fun x => P x ∧ Q x) = Pr w (fun x => P x ∧ Q x) * ∑ x', wt w x' := by
    rw [sum_wt]; simp [h1]
  rw [hs]
  unfold Pr
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Equiv.sum_comp he.toPerm]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨x, x'⟩ := z
  have e1 : (he.toPerm e (x, x')) = (mix x x', mix x' x) := rfl
  rw [e1]
  dsimp only
  rw [mul_right_comm, hw]
  simp only [hp, hq]
  by_cases a : P x <;> by_cases b : Q x' <;> simp [a, b]

omit [∀ r, Fintype (L r)] in
theorem wt_nonneg (h0 : ∀ r a, 0 ≤ w r a) (x : ∀ r, L r) : 0 ≤ wt w x :=
  Finset.prod_nonneg fun r _ => h0 r _

theorem Pr_mono (h0 : ∀ r a, 0 ≤ w r a) {P Q : (∀ r, L r) → Prop} (h : ∀ x, P x → Q x) :
    Pr w P ≤ Pr w Q := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 x)
  by_cases a : P x
  · simp [a, h x a]
  · by_cases b : Q x <;> simp [a, b]

theorem Pr_le_add (h0 : ∀ r a, 0 ≤ w r a) {P Q T : (∀ r, L r) → Prop}
    (h : ∀ x, P x → Q x ∨ T x) : Pr w P ≤ Pr w Q + Pr w T := by
  unfold Pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 x)
  have := h x
  by_cases a : P x <;> by_cases b : Q x <;> by_cases c : T x <;> simp_all

theorem Pr_nonneg (h0 : ∀ r a, 0 ≤ w r a) (P : (∀ r, L r) → Prop) : 0 ≤ Pr w P :=
  Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg h0 x) (by split_ifs <;> norm_num)

theorem Pr_not (h1 : ∀ r, ∑ a, w r a = 1) (P : (∀ r, L r) → Prop) :
    Pr w (fun x => ¬P x) = 1 - Pr w P := by
  rw [eq_sub_iff_add_eq, ← Pr_true (w := w) h1]
  unfold Pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : P x <;> simp [a]

/-- The label of one row has its own weight. -/
theorem Pr_label (h1 : ∀ r, ∑ a, w r a = 1) (r : R) (a : L r) :
    Pr w (fun x => x r = a) = w r a := by
  have h : ∀ x : ∀ r, L r, wt w x * (if x r = a then 1 else 0) =
      wt (fun i b => if i = r → (⟨i, b⟩ : Σ r, L r) = ⟨r, a⟩ then w i b else 0) x := by
    intro x
    by_cases hx : x r = a
    · rw [ite_eq_left hx, mul_one]
      refine Finset.prod_congr rfl fun i _ => (ite_eq_left ?_).symm
      rintro rfl
      rw [hx]
    · rw [ite_eq_right hx, mul_zero]
      refine (Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right ?_)).symm
      intro h
      exact hx (by simpa using h rfl)
  unfold Pr
  rw [Finset.sum_congr rfl fun x _ => h x, sum_wt, Finset.prod_eq_single r]
  · simp
  · intro i _ hi
    simp [hi, h1]
  · simp

/-- Two different rows. -/
theorem Pr_pair (h1 : ∀ r, ∑ a, w r a = 1) {r s : R} (hrs : r ≠ s) (B : L r → L s → Prop) :
    Pr w (fun x => B (x r) (x s)) = ∑ a, ∑ b, w r a * w s b * if B a b then 1 else 0 := by
  have h : ∀ a b, w r a * w s b = Pr w (fun x => x r = a ∧ x s = b) := by
    intro a b
    rw [Pr_and h1 (A := {r}) (B := {s}) (by simpa using hrs) (P := fun x => x r = a)
      (Q := fun x => x s = b) (fun x x' e => by simp only [e r rfl]) (fun x x' e => by
        simp only [e s rfl]),
      Pr_label h1, Pr_label h1]
  simp only [h]
  unfold Pr
  simp only [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x r), Finset.sum_eq_single (x s)]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · simp

end RingLinks
