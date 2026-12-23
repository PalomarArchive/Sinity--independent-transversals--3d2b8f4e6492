module

public import DegreeTwo.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The weighted chain bound

The entropy inequality (2) of `fluxend/README.md` as a weighted count, without probability spaces.

* `chain_subsets`: for any function `f` of a set of rows, the differences `f S - f (S + A)`, with
  the weights `ow (n - 1) |S|` of a uniformly random order, add up to `f ∅ - f univ`.
* `ow_restrict`: the same weights on subsets of a smaller set `T` of rows.
* `Scheme.bound`: weights `ρ` and factors `c`, `g` that satisfy a counting inequality on every cell
  of assignments agreeing on some rows give a lower bound for `N log N`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy

/-- The probability that a given set of `k` of `m` other rows is what precedes a row in a uniformly
random order. -/
def ow (m k : ℕ) : ℝ := 1 / ((m + 1) * m.choose k)

theorem ow_pos {m k : ℕ} (h : k ≤ m) : 0 < ow m k := by
  have : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos h
  unfold ow
  positivity

theorem ow_split {m k : ℕ} (h : k ≤ m) : ow m k = ow (m + 1) k + ow (m + 1) (k + 1) := by
  have h0 : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos h
  have h1 : ((m : ℝ) + 1) * m.choose k = (m + 1).choose k * (m + 1 - k) := by
    have := Nat.choose_mul_succ_eq m k
    have e : ((m + 1 - k : ℕ) : ℝ) = m + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← e, mul_comm]
    exact_mod_cast this
  have h2 : ((m : ℝ) + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have p1 : (0 : ℝ) < (m + 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (m + 1).choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
  have e1 : 1 / ((m + 1).choose k : ℝ) = (m + 1 - k) / ((m + 1) * m.choose k) := by
    rw [div_eq_div_iff p1.ne' (by positivity), h1]; ring
  have e2 : 1 / ((m + 1).choose (k + 1) : ℝ) = (k + 1) / ((m + 1) * m.choose k) := by
    rw [div_eq_div_iff p2.ne' (by positivity), h2]; ring
  unfold ow
  push_cast
  rw [← one_div_mul_one_div, ← one_div_mul_one_div ((m : ℝ) + 1 + 1) ((m + 1).choose k : ℝ),
    ← one_div_mul_one_div ((m : ℝ) + 1 + 1) ((m + 1).choose (k + 1) : ℝ), e1, e2]
  field_simp
  ring

variable {R : Type} [Fintype R]

omit [Fintype R] in
/-- The order weights on the subsets of `U`, for a function that depends on the trace on `T`. -/
theorem ow_restrict {T U : Finset R} (h : T ⊆ U) (f : Finset R → ℝ) :
    ∑ S ∈ U.powerset, ow U.card S.card * f (S ∩ T) = ∑ E ∈ T.powerset, ow T.card E.card * f E := by
  have key : ∀ W : Finset R, Disjoint W T →
      ∑ S ∈ (W ∪ T).powerset, ow (W ∪ T).card S.card * f (S ∩ T) =
        ∑ E ∈ T.powerset, ow T.card E.card * f E := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      rw [empty_union]
      exact sum_congr rfl fun S hS => by rw [inter_eq_left.mpr (mem_powerset.mp hS)]
    | insert a W ha ih =>
      intro hd
      have haT : a ∉ T := disjoint_left.mp hd (mem_insert_self a W)
      have hd' : Disjoint W T := disjoint_of_subset_left (subset_insert a W) hd
      have haU : a ∉ W ∪ T := by simp [ha, haT]
      rw [insert_union, sum_powerset_insert haU, ← ih hd', ← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have hS' := mem_powerset.mp hS
      have haS : a ∉ S := fun h => haU (hS' h)
      rw [card_insert_of_notMem haU, card_insert_of_notMem haS, insert_inter_of_notMem haT,
        ow_split (card_le_card hS')]
      ring
  have := key (U \ T) sdiff_disjoint
  rwa [sdiff_union_of_subset h] at this

/-- **The chain identity.** -/
theorem chain_subsets (f : Finset R → ℝ) :
    ∑ A : R, ∑ S ∈ (univ.erase A).powerset,
      ow (Fintype.card R - 1) S.card * (f S - f (insert A S)) = f ∅ - f univ := by
  set n := Fintype.card R with hn
  -- collect the coefficient of each set
  have e1 : ∑ A : R, ∑ S ∈ (univ.erase A).powerset, ow (n - 1) S.card * f S =
      ∑ S : Finset R, ((n : ℝ) - S.card) * ow (n - 1) S.card * f S := by
    have : ∀ A : R, ∑ S ∈ (univ.erase A).powerset, ow (n - 1) S.card * f S =
        ∑ S : Finset R, if A ∉ S then ow (n - 1) S.card * f S else 0 := by
      intro A
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp [subset_erase]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
    congr 1
    have h1 : (univ.filter fun A => A ∉ S) = Sᶜ := by ext; simp
    rw [h1, card_compl, Nat.cast_sub (card_le_univ S)]
  have e2 : ∑ A : R, ∑ S ∈ (univ.erase A).powerset, ow (n - 1) S.card * f (insert A S) =
      ∑ S : Finset R, (S.card : ℝ) * ow (n - 1) (S.card - 1) * f S := by
    have : ∀ A : R, ∑ S ∈ (univ.erase A).powerset, ow (n - 1) S.card * f (insert A S) =
        ∑ S : Finset R, if A ∈ S then ow (n - 1) (S.card - 1) * f S else 0 := by
      intro A
      rw [← sum_filter]
      refine sum_nbij' (fun S => insert A S) (fun S => S.erase A) ?_ ?_ ?_ ?_ ?_
      · intro S _; simp
      · intro S _; simp [subset_erase]
      · intro S hS
        simp only [mem_powerset, subset_erase] at hS
        exact erase_insert hS.2
      · intro S hS
        simp only [mem_filter] at hS
        exact insert_erase hS.2
      · intro S hS
        simp only [mem_powerset, subset_erase] at hS
        rw [card_insert_of_notMem hS.2, Nat.add_sub_cancel]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
    congr 2
    exact congrArg card (by ext; simp)
  simp only [mul_sub, sum_sub_distrib]
  rw [e1, e2, ← sum_sub_distrib]
  -- the coefficients cancel except at the empty and the full set
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hE : IsEmpty R := Fintype.card_eq_zero_iff.mp (by rw [← hn]; exact h0)
    have hu : (univ : Finset R) = ∅ := univ_eq_empty
    have hall : ∀ S : Finset R, S = ∅ := fun S => by
      rw [← subset_empty, ← hu]; exact subset_univ S
    rw [hu, sub_self]
    refine sum_eq_zero fun S _ => ?_
    rw [hall S, card_empty, h0]
    simp
  · have hne : (∅ : Finset R) ≠ univ := by
      intro h
      have := congrArg card h
      rw [card_empty, card_univ] at this
      omega
    have hcoef : ∀ S : Finset R, S ≠ ∅ → S ≠ univ →
        ((n : ℝ) - S.card) * ow (n - 1) S.card = S.card * ow (n - 1) (S.card - 1) := by
      intro S h1 h2
      have k0 : 0 < S.card := card_pos.mpr (ne_empty_iff_nonempty.mp h1)
      have kn : S.card < n := by
        rw [hn, ← card_univ]
        exact card_lt_card (ssubset_univ_iff.mpr h2)
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
      rw [hm, hk, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have c1 : (0 : ℝ) < m.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
      have c2 : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (by omega)
      have key : (m.choose (k + 1) : ℝ) * (k + 1) = m.choose k * (m - k) := by
        have := Nat.choose_succ_right_eq m k
        have e : ((m - k : ℕ) : ℝ) = m - k := Nat.cast_sub (by omega)
        rw [← e]
        exact_mod_cast this
      unfold ow
      push_cast
      rw [mul_one_div, mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (-(m : ℝ) - 1) * key
    have hsum : ∑ S : Finset R, (((n : ℝ) - S.card) * ow (n - 1) S.card * f S -
        S.card * ow (n - 1) (S.card - 1) * f S) =
        ∑ S ∈ ({∅, univ} : Finset (Finset R)), (((n : ℝ) - S.card) * ow (n - 1) S.card * f S -
        S.card * ow (n - 1) (S.card - 1) * f S) := by
      symm
      refine sum_subset (subset_univ _) fun S _ hS => ?_
      simp only [mem_insert, mem_singleton, not_or] at hS
      rw [hcoef S hS.1 hS.2, sub_self]
    have hn' : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hpos
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hsum, sum_pair hne, card_empty, card_univ, ← hn]
    unfold ow
    rw [hn', Nat.choose_zero_right, Nat.choose_self]
    push_cast
    field_simp
    ring

/-! ## Cells -/

/-- The legal assignments that agree with `x` on the rows in `S`. -/
def cell (G : Graph R) (S : Finset R) (x : Choice R) : Finset (Choice R) :=
  univ.filter fun y => Legal G y ∧ ∀ r ∈ S, y r = x r

/-- The set of independent transversals. -/
def legal (G : Graph R) : Finset (Choice R) := univ.filter (Legal G)

variable {G : Graph R}

theorem card_legal (G : Graph R) : (legal G).card = count G := by
  unfold count legal
  symm
  convert Fintype.card_of_subtype (p := Legal G) (univ.filter (Legal G)) (fun x => by simp)

theorem mem_cell {S : Finset R} {x y : Choice R} :
    y ∈ cell G S x ↔ Legal G y ∧ ∀ r ∈ S, y r = x r := by simp [cell]

theorem mem_cell_self {S : Finset R} {x : Choice R} (h : Legal G x) : x ∈ cell G S x :=
  mem_cell.mpr ⟨h, fun _ _ => rfl⟩

theorem cell_empty (x : Choice R) : cell G ∅ x = legal G := by
  ext y; simp [cell, legal]

theorem cell_univ {x : Choice R} (h : Legal G x) : cell G univ x = {x} := by
  ext y
  rw [mem_cell, mem_singleton]
  constructor
  · exact fun hy => funext fun r => hy.2 r (mem_univ r)
  · rintro rfl
    exact ⟨h, fun _ _ => rfl⟩

theorem cell_eq {S : Finset R} {x y : Choice R} (h : ∀ r ∈ S, y r = x r) :
    cell G S y = cell G S x := by
  ext z
  rw [mem_cell, mem_cell]
  exact and_congr_right fun _ => forall₂_congr fun r hr => by rw [h r hr]

theorem cell_insert {S : Finset R} {x y : Choice R} {A : R} (h : y ∈ cell G S x) :
    cell G (insert A S) y = (cell G S x).filter fun z => z A = y A := by
  ext z
  rw [mem_filter, mem_cell, mem_cell]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun r hr => (h2 r (mem_insert_of_mem hr)).trans ((mem_cell.mp h).2 r hr)⟩,
      h2 A (mem_insert_self _ _)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun r hr => ?_⟩
    rcases mem_insert.mp hr with rfl | hr
    · exact h3
    · exact (h2 r hr).trans ((mem_cell.mp h).2 r hr).symm

/-- An inequality between sums over every cell of `S` gives one for the sums over all legal
assignments. -/
theorem sum_le_of_cells (S : Finset R) (a b : Choice R → ℝ)
    (h : ∀ x, Legal G x → ∑ y ∈ cell G S x, a y ≤ ∑ y ∈ cell G S x, b y) :
    ∑ x ∈ legal G, a x ≤ ∑ x ∈ legal G, b x := by
  let k : Choice R → Choice R := fun x r => if r ∈ S then x r else 0
  rw [← sum_fiberwise (legal G) k a, ← sum_fiberwise (legal G) k b]
  refine sum_le_sum fun κ _ => ?_
  by_cases hne : ((legal G).filter fun x => k x = κ).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rw [mem_filter] at hx
    have hl : Legal G x := by simpa [legal] using hx.1
    have e : ((legal G).filter fun y => k y = κ) = cell G S x := by
      ext y
      rw [mem_filter, mem_cell, ← hx.2]
      simp only [legal, mem_filter, mem_univ, true_and]
      refine and_congr_right fun _ => ⟨fun hy r hr => ?_, fun hy => funext fun r => ?_⟩
      · have := congrFun hy r
        simpa [k, hr] using this
      · by_cases hr : r ∈ S
        · simp [k, hr, hy r hr]
        · simp [k, hr]
    rw [e]
    exact h x hl
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ## The bound -/

/-- `-log p ≥ log q + 1 - p q`. -/
theorem neg_log_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log q + 1 - p * q ≤ -Real.log p := by
  have := Real.log_le_sub_one_of_pos (mul_pos hp hq)
  rw [Real.log_mul hp.ne' hq.ne'] at this
  linarith

/-- Local weights: `T A` is a set of rows other than `A`; the functions depend on the row, the set
of earlier rows of `T A` and the assignment. -/
structure Scheme (G : Graph R) where
  T : R → Finset R
  g : R → Finset R → Choice R → ℝ
  c : R → Finset R → Choice R → ℝ
  ρ : R → Finset R → Choice R → ℝ
  notMem : ∀ A, A ∉ T A
  c_pos : ∀ A E x, Legal G x → 0 < c A E x
  ρ_pos : ∀ A E x, Legal G x → 0 < ρ A E x
  /-- the factor `c` is known from the earlier choices -/
  past : ∀ A E x y, (∀ r ∈ E, x r = y r) → c A E x = c A E y
  /-- on a cell, the weights `ρ` of the assignments with a given label in `A` add up to at most the
  sum of `g` -/
  weight : ∀ A S x₀ v, A ∉ S → Legal G x₀ →
    ∑ x ∈ (cell G S x₀).filter (fun x => x A = v), ρ A (S ∩ T A) x ≤
      ∑ x ∈ cell G S x₀, g A (S ∩ T A) x

/-- The conditional step at a row `A` with the rows `S` revealed. -/
theorem Scheme.step (σ : Scheme G) {A : R} {S : Finset R} (hA : A ∉ S) :
    ∑ x ∈ legal G, (Real.log (σ.ρ A (S ∩ σ.T A) x) + Real.log (σ.c A (S ∩ σ.T A) x) + 1 -
        σ.c A (S ∩ σ.T A) x * σ.g A (S ∩ σ.T A) x) ≤
      ∑ x ∈ legal G, (Real.log (cell G S x).card - Real.log (cell G (insert A S) x).card) := by
  apply sum_le_of_cells S
  intro x hx
  set E := S ∩ σ.T A with hE
  set C := cell G S x with hC
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast card_pos.mpr ⟨x, mem_cell_self hx⟩
  have hc : ∀ y ∈ C, σ.c A E y = σ.c A E x := fun y hy =>
    σ.past A E y x fun r hr => (mem_cell.mp hy).2 r (mem_inter.mp hr).1
  let N : Label → ℝ := fun v => ((C.filter fun z => z A = v).card : ℝ)
  have hstep : ∀ y ∈ C, Real.log (σ.ρ A E y) + Real.log (σ.c A E y) + 1 -
      N (y A) / C.card * (σ.c A E x * σ.ρ A E y) ≤
      Real.log (cell G S y).card - Real.log (cell G (insert A S) y).card := by
    intro y hy
    have hy' := (mem_cell.mp hy).1
    rw [cell_eq (mem_cell.mp hy).2, cell_insert hy, ← hC]
    have hNpos : 0 < N (y A) := by
      have : (C.filter fun z => z A = y A).Nonempty := ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
      exact Nat.cast_pos.mpr (card_pos.mpr this)
    have key := neg_log_ge (div_pos hNpos hCpos)
      (mul_pos (σ.c_pos A E y hy') (σ.ρ_pos A E y hy'))
    rw [Real.log_mul (σ.c_pos A E y hy').ne' (σ.ρ_pos A E y hy').ne',
      Real.log_div hNpos.ne' hCpos.ne', hc y hy] at key
    rw [hc y hy]
    change _ ≤ Real.log (C.card : ℝ) - Real.log (N (y A))
    linarith
  -- the expected subtracted term
  have hsub :
      ∑ y ∈ C, N (y A) / C.card * (σ.c A E x * σ.ρ A E y) ≤ ∑ y ∈ C, σ.c A E y * σ.g A E y := by
    have e1 : ∑ y ∈ C, σ.c A E y * σ.g A E y = σ.c A E x * ∑ y ∈ C, σ.g A E y := by
      rw [mul_sum]
      exact sum_congr rfl fun y hy => by rw [hc y hy]
    have e2 : ∑ y ∈ C, N (y A) / C.card * (σ.c A E x * σ.ρ A E y) =
        ∑ v : Label, N v / C.card * (σ.c A E x * ∑ y ∈ C.filter (fun y => y A = v), σ.ρ A E y) := by
      rw [← sum_fiberwise C (fun y => y A)]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    have e3 : ∑ v : Label, N v = C.card := by
      have := card_eq_sum_card_fiberwise (f := fun y : Choice R => y A) (s := C) (t := univ)
        (fun _ _ => mem_univ _)
      rw [this, Nat.cast_sum]
    rw [e1, e2]
    calc ∑ v : Label, N v / C.card * (σ.c A E x * ∑ y ∈ C.filter (fun y => y A = v), σ.ρ A E y)
        ≤ ∑ v : Label, N v / C.card * (σ.c A E x * ∑ y ∈ C, σ.g A E y) := by
          refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (σ.weight A S x v hA hx) (σ.c_pos A E x hx).le) ?_
          exact div_nonneg (Nat.cast_nonneg _) hCpos.le
      _ = σ.c A E x * ∑ y ∈ C, σ.g A E y := by
          rw [← sum_mul, ← sum_div, e3, div_self hCpos.ne', one_mul]
  have h1 := sum_le_sum hstep
  simp only [sum_sub_distrib, sum_add_distrib] at h1 hsub ⊢
  linarith

/-- **The weighted chain bound**, inequality (2) of the note summed over the rows. -/
theorem Scheme.bound (σ : Scheme G) :
    ∑ x ∈ legal G, ∑ A, ∑ E ∈ (σ.T A).powerset, ow (σ.T A).card E.card *
      (Real.log (σ.ρ A E x) + Real.log (σ.c A E x) + 1 - σ.c A E x * σ.g A E x) ≤
      count G * Real.log (count G) := by
  have hr : count G * Real.log (count G) = ∑ x ∈ legal G, ∑ A : R,
      ∑ S ∈ (univ.erase A).powerset, ow (Fintype.card R - 1) S.card *
        (Real.log (cell G S x).card - Real.log (cell G (insert A S) x).card) := by
    rw [← card_legal, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have hl : Legal G x := by simpa [legal] using hx
    rw [chain_subsets fun S => Real.log (cell G S x).card, cell_empty, cell_univ hl]
    simp
  rw [hr, sum_comm, sum_comm (s := legal G)]
  refine sum_le_sum fun A _ => ?_
  have hsub : σ.T A ⊆ univ.erase A := fun r hr =>
    mem_erase.mpr ⟨fun e => σ.notMem A (e ▸ hr), mem_univ r⟩
  have hcard : (univ.erase A).card = Fintype.card R - 1 := by
    rw [card_erase_of_mem (mem_univ A), card_univ]
  rw [sum_comm, sum_comm (s := legal G)]
  simp only [← mul_sum]
  rw [← ow_restrict hsub (fun E => ∑ x ∈ legal G, (Real.log (σ.ρ A E x) + Real.log (σ.c A E x) + 1 -
    σ.c A E x * σ.g A E x)), hcard]
  refine sum_le_sum fun S hS => ?_
  have hA : A ∉ S := fun h => (mem_erase.mp (mem_powerset.mp hS h)).1 rfl
  refine mul_le_mul_of_nonneg_left (σ.step hA) (ow_pos ?_).le
  rw [← hcard]
  exact card_le_card (mem_powerset.mp hS)

end DegreeTwo.Entropy
