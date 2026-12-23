module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Graphs with masses

All rows use the same finite type `V` of labels, and row `r` gives the label `v` the mass
`mass r v`, which may be `0`. The neighbours of each label of positive mass have total mass at
most `1/2`. We count independent transversals with positive weights `exp (u r v)`.
-/

@[expose] public section

namespace DenseLinks

open Finset
open scoped Classical in
/-- Rows of labels with masses, where the neighbours of a label have mass at most `1/2`. -/
structure MeasuredGraph (R V : Type*) [Fintype R] [Fintype V] where
  /-- The mass of a label in a row. -/
  mass : R → V → ℝ
  /-- `adj r v s w`: label `v` of row `r` is adjacent to label `w` of row `s`. -/
  adj : R → V → R → V → Prop
  mass_nonneg : ∀ r v, 0 ≤ mass r v
  sum_mass : ∀ r, ∑ v, mass r v = 1
  symm : ∀ {r v s w}, adj r v s w → adj s w r v
  ne : ∀ {r v s w}, adj r v s w → r ≠ s
  sum_nbr_le : ∀ r v, 0 < mass r v →
    ∑ s, ∑ w, mass s w * (if adj r v s w then 1 else 0) ≤ 1 / 2

namespace MeasuredGraph

variable {R V : Type*} [Fintype R] [Fintype V] (G : MeasuredGraph R V)

open scoped Classical in
/-- The mass of the neighbours in row `s` of the label `v` of row `r`. -/
noncomputable def nbrMass (r : R) (v : V) (s : R) : ℝ :=
  ∑ w, G.mass s w * (if G.adj r v s w then 1 else 0)

theorem nbrMass_nonneg (r : R) (v : V) (s : R) : 0 ≤ G.nbrMass r v s :=
  sum_nonneg fun w _ ↦ mul_nonneg (G.mass_nonneg s w) (by split_ifs <;> norm_num)

/-- The mass of a transversal. -/
def massProd (x : R → V) : ℝ := ∏ r, G.mass r (x r)

theorem massProd_nonneg (x : R → V) : 0 ≤ G.massProd x :=
  prod_nonneg fun r _ ↦ G.mass_nonneg r (x r)

theorem mass_pos_of_massProd_pos {x : R → V} (h : 0 < G.massProd x) (r : R) :
    0 < G.mass r (x r) :=
  (G.mass_nonneg r (x r)).lt_of_ne' fun h0 ↦ h.ne' (prod_eq_zero (mem_univ r) h0)

/-- The transversal `x` contains no two adjacent labels. -/
def Indep (x : R → V) : Prop := ∀ r s, ¬ G.adj r (x r) s (x s)

/-- Some label of row `r` is adjacent to some label of row `s`, both of positive mass. -/
def Linked (r s : R) : Prop := ∃ v w, 0 < G.mass r v ∧ 0 < G.mass s w ∧ G.adj r v s w

/-- The labels of the two rows have neighbours in the other row of mass at least `x` and `y`,
with `x + y ≥ 1/2`. -/
def Dense (r s : R) : Prop :=
  ∃ x y : ℝ, 1 / 2 ≤ x + y ∧ (∀ v, 0 < G.mass r v → x ≤ G.nbrMass r v s) ∧
    ∀ w, 0 < G.mass s w → y ≤ G.nbrMass s w r

variable {G}

theorem Linked.symm {r s : R} : G.Linked r s → G.Linked s r :=
  fun ⟨v, w, hv, hw, h⟩ ↦ ⟨w, v, hw, hv, G.symm h⟩

theorem Linked.ne {r s : R} : G.Linked r s → r ≠ s := fun ⟨_, _, _, _, h⟩ ↦ G.ne h

open scoped Classical in
variable [DecidableEq R] (G) in
/-- The weighted count of independent transversals with weights `exp (u r v)`. -/
noncomputable def weight (u : R → V → ℝ) : ℝ :=
  ∑ x : R → V, G.massProd x * (if G.Indep x then Real.exp (∑ r, u r (x r)) else 0)

variable [DecidableEq R] (G) in
/-- The weighted count is at least `2⁻ᵏ` times the product over the rows of the geometric means
of the weights. -/
def GoodUpTo (k : ℕ) : Prop :=
  ∀ u : R → V → ℝ, Real.exp (∑ r, ∑ v, G.mass r v * u r v) ≤ 2 ^ k * G.weight u

variable [DecidableEq R]

theorem weight_nonneg (u : R → V → ℝ) : 0 ≤ G.weight u :=
  sum_nonneg fun x _ ↦ mul_nonneg (G.massProd_nonneg x) (by split_ifs <;> positivity)

theorem GoodUpTo.mono {k l : ℕ} (h : G.GoodUpTo k) (hkl : k ≤ l) : G.GoodUpTo l :=
  fun u ↦ (h u).trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two hkl) (weight_nonneg u)

/-- A graph without links is good, by the inequality of the means. -/
theorem goodUpTo_zero_of_not_linked (h : ∀ r s, ¬ G.Linked r s) :
    G.GoodUpTo 0 := by
  intro u
  have h1 : G.weight u = ∏ r, ∑ v, G.mass r v * Real.exp (u r v) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [prod_mul_distrib, ← Real.exp_sum]
    change G.massProd x * _ = G.massProd x * _
    rcases (G.massProd_nonneg x).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hx : G.Indep x := fun r s hrs ↦ h r s ⟨_, _, G.mass_pos_of_massProd_pos h0 r,
        G.mass_pos_of_massProd_pos h0 s, hrs⟩
      rw [ite_eq_left hx]
  rw [h1, pow_zero, one_mul, Real.exp_sum]
  gcongr with r _
  simpa using convexOn_exp.map_sum_le (t := univ) (w := G.mass r) (p := u r)
    (fun v _ ↦ G.mass_nonneg r v) (G.sum_mass r) (fun _ _ ↦ Set.mem_univ _)

/-- Averaging over transversals a quantity that depends on one coordinate only. -/
theorem sum_prod_mul_apply {p : R → V → ℝ} (hp : ∀ r, ∑ v, p r v = 1) (Q : R)
    (h : V → ℝ) : ∑ z : R → V, (∏ r, p r (z r)) * h (z Q) = ∑ v, p Q v * h v := by
  calc _ = ∑ z : R → V, ∏ r, p r (z r) * (if r = Q then h (z r) else 1) := by
        refine sum_congr rfl fun z _ ↦ ?_
        rw [prod_mul_distrib, prod_ite_eq' univ Q (fun r ↦ h (z r)), ite_eq_left (mem_univ Q)]
    _ = ∏ r, ∑ v, p r v * (if r = Q then h v else 1) := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ r, if r = Q then ∑ v, p Q v * h v else 1 := by
        refine prod_congr rfl fun r _ ↦ ?_
        split_ifs with hr
        · rw [hr]
        · simp [hp]
    _ = _ := by simp

/-- Averaging over transversals may be done by first choosing the label of row `M`. -/
theorem sum_massProd_mul (G : MeasuredGraph R V) (M : R) (F : (R → V) → ℝ) :
    ∑ x, G.massProd x * F x
      = ∑ m, G.mass M m * ∑ x, G.massProd x * F (Function.update x M m) := by
  have hswap : ∀ (m : V) (x : R → V),
      G.mass M (x M) * G.massProd (Function.update x M m) = G.mass M m * G.massProd x := by
    intro m x
    have h : ∀ y : R → V, G.massProd y = G.mass M (y M) * ∏ r ∈ univ.erase M, G.mass r (y r) :=
      fun y ↦ (mul_prod_erase univ (fun r ↦ G.mass r (y r)) (mem_univ M)).symm
    rw [h, h x, Function.update_self]
    have : ∏ r ∈ univ.erase M, G.mass r (Function.update x M m r)
        = ∏ r ∈ univ.erase M, G.mass r (x r) :=
      prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (ne_of_mem_erase hr)]
    rw [this]
    ring
  calc ∑ x, G.massProd x * F x
      = ∑ q : V × (R → V), G.mass M q.1 * (G.massProd q.2 * F q.2) := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, ← sum_mul, G.sum_mass, one_mul]
    _ = ∑ q : V × (R → V),
          G.mass M q.1 * (G.massProd q.2 * F (Function.update q.2 M q.1)) := by
        refine sum_nbij' (fun q ↦ (q.2 M, Function.update q.2 M q.1))
          (fun q ↦ (q.2 M, Function.update q.2 M q.1)) (fun _ _ ↦ mem_univ _)
          (fun _ _ ↦ mem_univ _) (fun q _ ↦ by simp) (fun q _ ↦ by simp) fun q _ ↦ ?_
        simp only [Function.update_idem, Function.update_eq_self]
        rw [← mul_assoc, ← mul_assoc, hswap]
    _ = _ := by simp only [Fintype.sum_prod_type, mul_sum]

end MeasuredGraph

end DenseLinks
