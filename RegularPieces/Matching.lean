module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Matchings in a bipartite graph

`m w α β S T` is the total weight of the matchings between rows `S` and columns `T`: edges have
weight `w`, unmatched rows `α`, unmatched columns `β`. `opp` is the correlation inequality for a row
and a column, and `same` the reverse one for two columns.
-/

noncomputable section
open Classical Finset
namespace RegularPieces

variable {ι κ : Type*}

/-- Matchings, by expansion along the rows of a list. -/
def mL (w : ι → κ → ℝ) (α : ι → ℝ) (β : κ → ℝ) : List ι → Finset κ → ℝ
  | [], T => ∏ j ∈ T, β j
  | i :: l, T => α i * mL w α β l T + ∑ k ∈ T, w i k * mL w α β l (T.erase k)

variable {w : ι → κ → ℝ} {α : ι → ℝ} {β : κ → ℝ}

theorem mL_perm {l l' : List ι} (h : l.Perm l') : ∀ T, mL w α β l T = mL w α β l' T := by
  induction h with
  | nil => intro T; rfl
  | cons i _ ih => intro T; simp only [mL, ih]
  | trans _ _ h1 h2 => intro T; rw [h1, h2]
  | swap i i' l =>
    intro T
    simp only [mL, mul_add, sum_add_distrib, mul_sum]
    have h : ∑ k ∈ T, ∑ k' ∈ T.erase k, w i' k * (w i k' * mL w α β l ((T.erase k).erase k')) =
        ∑ k ∈ T, ∑ k' ∈ T.erase k, w i k * (w i' k' * mL w α β l ((T.erase k).erase k')) := by
      rw [sum_comm' (s := T) (t := fun k => T.erase k) (t' := T) (s' := fun k => T.erase k)
        (fun x y => by simp only [mem_erase]; tauto)]
      refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
      rw [erase_right_comm]
      ring
    rw [h]
    have h1 : ∀ (a a' : ℝ) (f f' : κ → ℝ), ∑ k ∈ T, a * (f k * f' k) = ∑ k ∈ T, f k * (a * f' k) :=
      fun a _ f f' => sum_congr rfl fun k _ => by ring
    rw [h1 (α i') 0, h1 (α i) 0]
    ring

/-- The total weight of the matchings between `S` and `T`. -/
def m (w : ι → κ → ℝ) (α : ι → ℝ) (β : κ → ℝ) (S : Finset ι) (T : Finset κ) : ℝ :=
  mL w α β S.toList T

theorem m_empty (T : Finset κ) : m w α β ∅ T = ∏ j ∈ T, β j := by simp [m, mL]

theorem m_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (T : Finset κ) :
    m w α β (insert i S) T = α i * m w α β S T + ∑ k ∈ T, w i k * m w α β S (T.erase k) := by
  unfold m
  rw [mL_perm (toList_insert hi)]
  rfl

theorem m_row {S : Finset ι} {i : ι} (hi : i ∈ S) (T : Finset κ) :
    m w α β S T = α i * m w α β (S.erase i) T +
      ∑ k ∈ T, w i k * m w α β (S.erase i) (T.erase k) := by
  conv_lhs => rw [← insert_erase hi]
  exact m_insert (notMem_erase i S) T

theorem m_col (S : Finset ι) : ∀ {T : Finset κ} {j : κ}, j ∈ T →
    m w α β S T = β j * m w α β S (T.erase j) +
      ∑ i ∈ S, w i j * m w α β (S.erase i) (T.erase j) := by
  induction S using Finset.induction_on with
  | empty =>
    intro T j hj
    rw [m_empty, m_empty, sum_empty, add_zero, mul_prod_erase _ _ hj]
  | insert a S ha ih =>
    intro T j hj
    rw [m_insert ha, m_insert ha, sum_insert ha, erase_insert ha, ih hj, ← add_sum_erase T _ hj]
    have h1 : ∑ k ∈ T.erase j, w a k * m w α β S (T.erase k) =
        ∑ k ∈ T.erase j, (β j * (w a k * m w α β S ((T.erase j).erase k)) +
          ∑ i ∈ S, w i j * (w a k * m w α β (S.erase i) ((T.erase j).erase k))) := by
      refine sum_congr rfl fun k hk => ?_
      rw [ih (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, hj⟩), erase_right_comm, mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring
    have h2 : ∑ i ∈ S, w i j * m w α β ((insert a S).erase i) (T.erase j) =
        ∑ i ∈ S, (α a * (w i j * m w α β (S.erase i) (T.erase j)) +
          ∑ k ∈ T.erase j, w i j * (w a k * m w α β (S.erase i) ((T.erase j).erase k))) := by
      refine sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun e => ha (e ▸ hi)
      rw [erase_insert_of_ne hne, m_insert (fun h => ha (mem_of_mem_erase h)), mul_add, mul_sum]
      congr 1
      ring
    rw [h1, h2, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    ring

theorem m_nonneg (hw : ∀ i j, 0 ≤ w i j) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (S : Finset ι) :
    ∀ T : Finset κ, 0 ≤ m w α β S T := by
  induction S using Finset.induction_on with
  | empty => intro T; rw [m_empty]; exact prod_nonneg fun j _ => hβ j
  | insert a S ha ih =>
    intro T
    rw [m_insert ha]
    exact add_nonneg (mul_nonneg (hα a) (ih T)) (sum_nonneg fun k _ => mul_nonneg (hw a k) (ih _))

/-- Only the weights at `S` and `T` matter. -/
theorem m_congr {w' : ι → κ → ℝ} {α' : ι → ℝ} {β' : κ → ℝ} (S : Finset ι) :
    ∀ T : Finset κ, (∀ i ∈ S, ∀ j ∈ T, w i j = w' i j) → (∀ i ∈ S, α i = α' i) →
      (∀ j ∈ T, β j = β' j) → m w α β S T = m w' α' β' S T := by
  induction S using Finset.induction_on with
  | empty => intro T _ _ h; rw [m_empty, m_empty]; exact prod_congr rfl h
  | insert a S ha ih =>
    intro T h1 h2 h3
    have h1' := fun i (hi : i ∈ S) => h1 i (mem_insert_of_mem hi)
    have h2' := fun i (hi : i ∈ S) => h2 i (mem_insert_of_mem hi)
    rw [m_insert ha, m_insert ha, ih T h1' h2' h3, h2 a (mem_insert_self a S)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [h1 a (mem_insert_self a S) k hk, ih (T.erase k)
      (fun i hi j hj => h1' i hi j (mem_of_mem_erase hj)) h2'
      (fun j hj => h3 j (mem_of_mem_erase hj))]

section
variable (hw : ∀ i j, 0 ≤ w i j) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
include hw

/-- A row and a column, from two columns on fewer rows. -/
theorem opp_of_same {S : Finset ι} {i : ι} (hi : i ∈ S)
    (h : ∀ (T : Finset κ) (j k : κ), j ∈ T → k ∈ T → j ≠ k →
      m w α β (S.erase i) T * m w α β (S.erase i) ((T.erase j).erase k) ≤
        m w α β (S.erase i) (T.erase j) * m w α β (S.erase i) (T.erase k))
    (h0 : ∀ T, 0 ≤ m w α β (S.erase i) T) {T : Finset κ} {j : κ} (hj : j ∈ T) :
    m w α β (S.erase i) T * m w α β S (T.erase j) ≤
      m w α β S T * m w α β (S.erase i) (T.erase j) := by
  rw [m_row hi T, m_row hi (T.erase j), ← add_sum_erase T _ hj]
  have h1 : m w α β (S.erase i) T * ∑ k ∈ T.erase j,
      w i k * m w α β (S.erase i) ((T.erase j).erase k)
      ≤ (∑ k ∈ T.erase j, w i k * m w α β (S.erase i) (T.erase k)) *
        m w α β (S.erase i) (T.erase j) := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun k hk => ?_
    have := mul_le_mul_of_nonneg_left
      (h T j k hj (mem_of_mem_erase hk) (mem_erase.mp hk).1.symm) (hw i k)
    linarith
  have h2 := mul_nonneg (mul_nonneg (hw i j) (h0 (T.erase j))) (h0 (T.erase j))
  linarith

include hα hβ

/-- **Two columns.** -/
theorem same (S : Finset ι) : ∀ (T : Finset κ) (j k : κ), j ∈ T → k ∈ T → j ≠ k →
    m w α β S T * m w α β S ((T.erase j).erase k) ≤
      m w α β S (T.erase j) * m w α β S (T.erase k) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro T j k hj hk hjk
    have hj' : j ∈ T.erase k := mem_erase.mpr ⟨hjk, hj⟩
    have hk' : k ∈ T.erase j := mem_erase.mpr ⟨hjk.symm, hk⟩
    rw [m_col S hj, m_col S hj', erase_right_comm (a := k) (b := j)]
    have h1 : (∑ i ∈ S, w i j * m w α β (S.erase i) (T.erase j)) *
        m w α β S ((T.erase j).erase k) ≤ m w α β S (T.erase j) *
          ∑ i ∈ S, w i j * m w α β (S.erase i) ((T.erase j).erase k) := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun i hi => ?_
      have := mul_le_mul_of_nonneg_left (opp_of_same hw hi (ih _ (erase_ssubset hi))
        (m_nonneg hw hα hβ _) hk') (hw i j)
      linarith
    linarith

/-- **A row and a column.** -/
theorem opp {S : Finset ι} {T : Finset κ} {i : ι} {j : κ} (hi : i ∈ S) (hj : j ∈ T) :
    m w α β (S.erase i) T * m w α β S (T.erase j) ≤
      m w α β S T * m w α β (S.erase i) (T.erase j) :=
  opp_of_same hw hi (same hw hα hβ _) (m_nonneg hw hα hβ _) hj

end

/-- Without unmatched rows and with one more column than rows, exactly one column is left over. -/
theorem m_one_left (S : Finset ι) : ∀ T : Finset κ, T.card = S.card + 1 →
    m w (fun _ => 0) β S T = ∑ j ∈ T, β j * m w (fun _ => 0) (fun _ => 0) S (T.erase j) := by
  induction S using Finset.induction_on with
  | empty =>
    intro T hT
    obtain ⟨j, rfl⟩ := card_eq_one.mp hT
    simp [m_empty]
  | insert a S ha ih =>
    intro T hT
    rw [card_insert_of_notMem ha] at hT
    simp only [m_insert ha, zero_mul, zero_add, mul_sum]
    rw [sum_comm' (s := T) (t := fun j => T.erase j) (t' := T) (s' := fun k => T.erase k)
      (fun x y => by simp only [mem_erase]; tauto)]
    refine sum_congr rfl fun k hk => ?_
    rw [ih (T.erase k) (by rw [card_erase_of_mem hk]; omega), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [erase_right_comm]
    ring

end RegularPieces
