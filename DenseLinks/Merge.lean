module

public import DenseLinks.Measured
import DenseLinks.TwoRows
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Merging two rows

Let `M` and `Q` be rows of a measured graph, and let `f` be the density of a law on `M × Q`
with the masses of the two rows as marginals. Merging `M` into `Q` makes each pair `(m, q)` a
label of row `Q`, with the conflicts of both. To keep one type of labels, the labels of the
other rows are split into copies `(m, v)` as well, and row `M` stays without conflicts.

If the law lives on nonadjacent pairs whose neighbours in the other rows have mass at most
`1/2`, then the result is a measured graph. If moreover the mutual information is at most
`log 2`, the bound for the merged graph implies the bound for the original one, with one more
factor `2`.
-/

@[expose] public section

namespace DenseLinks

open Finset

namespace MeasuredGraph

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R]

open scoped Classical in
/-- The labels `m` and `q` of the rows `M` and `Q` are not adjacent, and their neighbours in the
other rows have mass at most `1/2`. -/
def Safe (G : MeasuredGraph R V) (M Q : R) (m q : V) : Prop :=
  ¬ G.adj M m Q q ∧ ∑ s, (if s = M ∨ s = Q then 0 else
    ∑ w, G.mass s w * (if G.adj Q q s w ∨ G.adj M m s w then 1 else 0)) ≤ 1 / 2

/-- The density `f` of a law on the pairs of labels of `M` and `Q` with the right marginals. -/
structure IsCoupling (G : MeasuredGraph R V) (M Q : R) (f : V → V → ℝ) : Prop where
  nonneg : ∀ m q, 0 ≤ f m q
  row : ∀ m, ∑ q, G.mass Q q * f m q = 1
  col : ∀ q, ∑ m, G.mass M m * f m q = 1
  safe : ∀ m q, f m q ≠ 0 → 0 < G.mass M m → 0 < G.mass Q q → G.Safe M Q m q

variable {G : MeasuredGraph R V} {M Q : R} {f : V → V → ℝ}

/-- The masses after merging: `(m, q)` in row `Q` has mass `mass M m * mass Q q * f m q`. -/
def mergeMass (G : MeasuredGraph R V) (M Q : R) (f : V → V → ℝ) (r : R) (a : V × V) : ℝ :=
  G.mass M a.1 * G.mass r a.2 * (if r = Q then f a.1 a.2 else 1)

/-- The conflicts after merging: `(m, q)` in row `Q` has the conflicts of `m` and of `q`. -/
def mergeAdj (G : MeasuredGraph R V) (M Q : R) (r : R) (a : V × V) (s : R) (b : V × V) : Prop :=
  r ≠ s ∧ r ≠ M ∧ s ≠ M ∧
    (G.adj r a.2 s b.2 ∨ (r = Q ∧ G.adj M a.1 s b.2) ∨ (s = Q ∧ G.adj M b.1 r a.2))

theorem mergeMass_nonneg (hf : G.IsCoupling M Q f) (r : R) (a : V × V) :
    0 ≤ G.mergeMass M Q f r a :=
  mul_nonneg (mul_nonneg (G.mass_nonneg _ _) (G.mass_nonneg _ _))
    (by split_ifs <;> simp [hf.nonneg])

theorem mass_pos_of_mergeMass_pos {r : R} {a : V × V}
    (h : 0 < G.mergeMass M Q f r a) :
    0 < G.mass M a.1 ∧ 0 < G.mass r a.2 ∧ (r = Q → f a.1 a.2 ≠ 0) := by
  refine ⟨(G.mass_nonneg _ _).lt_of_ne' fun h0 ↦ ?_, (G.mass_nonneg _ _).lt_of_ne' fun h0 ↦ ?_,
    fun hr h0 ↦ ?_⟩
  all_goals simp [mergeMass, *] at h

/-- The second coordinate of a label of any row has the old masses. -/
theorem sum_mergeMass_snd (hf : G.IsCoupling M Q f) (r : R) (g : V → ℝ) :
    ∑ a, G.mergeMass M Q f r a * g a.2 = ∑ v, G.mass r v * g v := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  have : ∑ m, G.mass M m * (if r = Q then f m v else 1) = 1 := by
    split_ifs
    · exact hf.col v
    · simpa using G.sum_mass M
  calc _ = G.mass r v * g v * ∑ m, G.mass M m * (if r = Q then f m v else 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ ↦ by simp only [mergeMass]; ring
    _ = _ := by rw [this, mul_one]

/-- The first coordinate of a label of row `Q` has the masses of row `M`. -/
theorem sum_mergeMass_fst (hf : G.IsCoupling M Q f) (g : V → ℝ) :
    ∑ a, G.mergeMass M Q f Q a * g a.1 = ∑ m, G.mass M m * g m := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ ↦ ?_
  calc _ = G.mass M m * g m * ∑ q, G.mass Q q * f m q := by
        rw [mul_sum]
        exact sum_congr rfl fun q _ ↦ by simp only [mergeMass, ite_true]; ring
    _ = _ := by rw [hf.row, mul_one]

open scoped Classical in
/-- Merging the row `M` into the row `Q`. -/
noncomputable def merge (G : MeasuredGraph R V) (M Q : R) (f : V → V → ℝ)
    (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) : MeasuredGraph R (V × V) where
  mass := G.mergeMass M Q f
  adj := G.mergeAdj M Q
  mass_nonneg := mergeMass_nonneg hf
  sum_mass r := by simpa [G.sum_mass] using sum_mergeMass_snd hf r fun _ ↦ 1
  symm := fun ⟨h1, h2, h3, h⟩ ↦ ⟨h1.symm, h3, h2, by
    rcases h with h | h | h
    exacts [.inl (G.symm h), .inr (.inr h), .inr (.inl h)]⟩
  ne := fun h ↦ h.1
  sum_nbr_le := by
    intro r a ha
    obtain ⟨hm, hq, hfa⟩ := mass_pos_of_mergeMass_pos ha
    by_cases hrM : r = M
    · simp [mergeAdj, hrM]
    by_cases hrQ : r = Q
    · subst hrQ
      refine le_trans (sum_le_sum fun s _ ↦ ?_) (hf.safe _ _ (hfa rfl) hm hq).2
      split_ifs with hs
      · rcases hs with rfl | rfl <;> simp [mergeAdj]
      · push Not at hs
        rw [← sum_mergeMass_snd hf s fun w ↦
          if G.adj r a.2 s w ∨ G.adj M a.1 s w then (1 : ℝ) else 0]
        refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (mergeMass_nonneg hf s b)
        refine ite_le_one_ite fun h ↦ ?_
        rcases h.2.2.2 with h | h | h
        exacts [.inl h, .inr h.2, absurd h.1 hs.2]
    · have hs : ∀ s, ∑ b, G.mergeMass M Q f s b * (if G.mergeAdj M Q r a s b then 1 else 0)
          ≤ G.nbrMass r a.2 s - (if s = M then G.nbrMass r a.2 M else 0)
            + (if s = Q then G.nbrMass r a.2 M else 0) := by
        intro s
        by_cases hsM : s = M
        · subst hsM
          simp [mergeAdj, hMQ]
        rw [ite_eq_right hsM, sub_zero]
        have h0 : ∀ b, 0 ≤ G.mergeMass M Q f s b := mergeMass_nonneg hf s
        have h1 := sum_mergeMass_snd hf s fun w ↦ if G.adj r a.2 s w then (1 : ℝ) else 0
        by_cases hsQ : s = Q
        · subst hsQ
          have h2 := sum_mergeMass_fst hf fun w ↦ if G.adj r a.2 M w then (1 : ℝ) else 0
          rw [ite_eq_left rfl, nbrMass, nbrMass, ← h1, ← h2, ← sum_add_distrib]
          refine sum_le_sum fun b _ ↦ ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (h0 b)
          by_cases h : G.mergeAdj M s r a s b
          · rw [ite_eq_left h]
            rcases h.2.2.2 with h | h | h
            · rw [ite_eq_left h]; split_ifs <;> norm_num
            · exact absurd h.1 hrQ
            · rw [ite_eq_left (G.symm h.2)]; split_ifs <;> norm_num
          · rw [ite_eq_right h]; split_ifs <;> norm_num
        · rw [ite_eq_right hsQ, add_zero, nbrMass, ← h1]
          refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (h0 b)
          refine ite_le_one_ite fun h ↦ ?_
          rcases h.2.2.2 with h | h | h
          exacts [h, absurd h.1 hrQ, absurd h.1 hsQ]
      refine (sum_le_sum fun s _ ↦ hs s).trans ?_
      rw [sum_add_distrib, sum_sub_distrib]
      simpa [nbrMass] using G.sum_nbr_le r a.2 hq
where
  /-- An indicator is at most a larger indicator. -/
  ite_le_one_ite {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
      (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
    split_ifs with h1 h2 <;> first | exact absurd (h h1) h2 | norm_num

open scoped Classical in
/-- The weighted count of the independent choices in the rows other than `M` that contain no
neighbour of the label `m` of `M`. -/
noncomputable def restWeight (G : MeasuredGraph R V) (M : R) (u : R → V → ℝ) (m : V) : ℝ :=
  ∑ x : R → V, G.massProd x * (if (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧
    ∀ s, ¬ G.adj M m s (x s) then Real.exp (∑ r, if r = M then 0 else u r (x r)) else 0)

theorem restWeight_nonneg (u : R → V → ℝ) (m : V) : 0 ≤ G.restWeight M u m :=
  sum_nonneg fun x _ ↦ mul_nonneg (G.massProd_nonneg x) (by split_ifs <;> positivity)

/-- The weighted count, sorted by the label of row `M`. -/
theorem weight_eq_sum_restWeight (u : R → V → ℝ) :
    G.weight u = ∑ m, G.mass M m * (Real.exp (u M m) * G.restWeight M u m) := by
  rw [weight, sum_massProd_mul G M]
  refine sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [restWeight, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hiff : G.Indep (Function.update x M m) ↔
      (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧ ∀ s, ¬ G.adj M m s (x s) := by
    constructor
    · refine fun h ↦ ⟨fun r s hr hs ↦ ?_, fun s hs ↦ ?_⟩
      · simpa [hr, hs] using h r s
      · have := h M s
        rw [Function.update_self, Function.update_of_ne (G.ne hs).symm] at this
        exact this hs
    · intro h r s hrs
      by_cases hr : r = M
      · subst hr
        rw [Function.update_self, Function.update_of_ne (G.ne hrs).symm] at hrs
        exact h.2 s hrs
      by_cases hs : s = M
      · subst hs
        rw [Function.update_self, Function.update_of_ne hr] at hrs
        exact h.2 r (G.symm hrs)
      · rw [Function.update_of_ne hr, Function.update_of_ne hs] at hrs
        exact h.1 r s hr hs hrs
  have hsum : ∑ r, u r (Function.update x M m r)
      = u M m + ∑ r, if r = M then 0 else u r (x r) := by
    have h : ∀ r, u r (Function.update x M m r)
        = (if r = M then u M m else 0) + if r = M then 0 else u r (x r) := by
      intro r
      split_ifs with hr
      · subst hr; simp
      · simp [hr]
    simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  by_cases h : G.Indep (Function.update x M m)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hsum, Real.exp_add]
    ring
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    ring

/-- Weights on the merged graph for which its weighted count is at most `1`. -/
noncomputable def mergeLogWeight (M Q : R) (f : V → V → ℝ) (u : R → V → ℝ) (y : V → ℝ) (r : R)
    (a : V × V) : ℝ :=
  if r = M then 0 else if r = Q then u Q a.2 - Real.log (f a.1 a.2) - Real.log (y a.1)
    else u r a.2

theorem weight_merge_le_one (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) (u : R → V → ℝ) {y : V → ℝ}
    (hy : ∀ m, 0 < y m) (hy' : ∀ m, G.restWeight M u m ≤ y m) :
    (G.merge M Q f hf hMQ).weight (mergeLogWeight M Q f u y) ≤ 1 := by
  classical
  set H : V → (R → V) → ℝ := fun m x ↦
    (if (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧ ∀ s, ¬ G.adj M m s (x s)
      then Real.exp (∑ r, if r = M then 0 else u r (x r)) else 0) / y m with hH
  have hH0 : ∀ m x, 0 ≤ H m x := fun m x ↦
    div_nonneg (by split_ifs <;> positivity) (hy m).le
  have hterm : ∀ z x : R → V,
      (G.merge M Q f hf hMQ).massProd (fun r ↦ (z r, x r)) *
        (if (G.merge M Q f hf hMQ).Indep (fun r ↦ (z r, x r))
          then Real.exp (∑ r, mergeLogWeight M Q f u y r (z r, x r)) else 0)
      ≤ (∏ r, G.mass M (z r)) * (G.massProd x * H (z Q) x) := by
    intro z x
    have hprod : (G.merge M Q f hf hMQ).massProd (fun r ↦ (z r, x r))
        = (∏ r, G.mass M (z r)) * G.massProd x * f (z Q) (x Q) := by
      simp only [massProd, merge, mergeMass, prod_mul_distrib]
      rw [prod_ite_eq' univ Q (fun r ↦ f (z r) (x r)), ite_eq_left (mem_univ Q)]
    have hzM : 0 ≤ ∏ r, G.mass M (z r) := prod_nonneg fun r _ ↦ G.mass_nonneg M (z r)
    have hrhs := mul_nonneg hzM (mul_nonneg (G.massProd_nonneg x) (hH0 (z Q) x))
    split_ifs with hind
    swap
    · simpa using hrhs
    rcases ((G.merge M Q f hf hMQ).massProd_nonneg fun r ↦ (z r, x r)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hrhs
    obtain ⟨hm, hq, hfne⟩ :=
      mass_pos_of_mergeMass_pos ((G.merge M Q f hf hMQ).mass_pos_of_massProd_pos h0 Q)
    have hfpos : 0 < f (z Q) (x Q) := (hf.nonneg _ _).lt_of_ne' (hfne rfl)
    have hgood : (∀ r s, r ≠ M → s ≠ M → ¬ G.adj r (x r) s (x s)) ∧
        ∀ s, ¬ G.adj M (z Q) s (x s) := by
      refine ⟨fun r s hr hs h ↦ hind r s ⟨G.ne h, hr, hs, .inl h⟩, fun s h ↦ ?_⟩
      by_cases hs : s = Q
      · subst hs
        exact (hf.safe _ _ (hfne rfl) hm hq).1 h
      · exact hind Q s ⟨Ne.symm hs, hMQ.symm, (G.ne h).symm, .inr (.inl ⟨rfl, h⟩)⟩
    have hexp : ∑ r, mergeLogWeight M Q f u y r (z r, x r)
        = (∑ r, if r = M then 0 else u r (x r)) - Real.log (f (z Q) (x Q))
          - Real.log (y (z Q)) := by
      have h : ∀ r, mergeLogWeight M Q f u y r (z r, x r)
          = (if r = M then 0 else u r (x r)) - (if r = Q then Real.log (f (z Q) (x Q)) else 0)
            - (if r = Q then Real.log (y (z Q)) else 0) := by
        intro r
        by_cases hr : r = M
        · subst hr; simp [mergeLogWeight, hMQ]
        by_cases hr' : r = Q
        · subst hr'; simp [mergeLogWeight, hr]
        · simp [mergeLogWeight, hr, hr']
      simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [hprod, hexp, Real.exp_sub, Real.exp_sub, Real.exp_log hfpos, Real.exp_log (hy _)]
    simp only [hH, ite_eq_left hgood]
    refine le_of_eq ?_
    have := (hy (z Q)).ne'
    field_simp
  have hequiv : ∀ F : (R → V × V) → ℝ,
      ∑ a, F a = ∑ x : R → V, ∑ z : R → V, F fun r ↦ (z r, x r) := by
    intro F
    rw [sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow R (fun _ ↦ V) (fun _ ↦ V)) _ _
      fun _ ↦ rfl
  calc (G.merge M Q f hf hMQ).weight (mergeLogWeight M Q f u y)
      ≤ ∑ x : R → V, ∑ z : R → V, (∏ r, G.mass M (z r)) * (G.massProd x * H (z Q) x) := by
        rw [weight, hequiv]
        exact sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ hterm z x
    _ = ∑ x : R → V, ∑ m, G.mass M m * (G.massProd x * H m x) :=
        sum_congr rfl fun x _ ↦
          sum_prod_mul_apply (p := fun _ ↦ G.mass M) (fun _ ↦ G.sum_mass M) Q
            fun m ↦ G.massProd x * H m x
    _ = ∑ m, G.mass M m * (G.restWeight M u m / y m) := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [restWeight, sum_div, mul_sum]
        exact sum_congr rfl fun x _ ↦ by simp only [hH]; ring
    _ ≤ ∑ m, G.mass M m := sum_le_sum fun m _ ↦
        mul_le_of_le_one_right (G.mass_nonneg M m) ((div_le_one (hy m)).mpr (hy' m))
    _ = 1 := G.sum_mass M

/-- The average of the logarithms of the new weights. -/
theorem sum_mergeLogWeight (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) (u : R → V → ℝ)
    (y : V → ℝ) :
    ∑ r, ∑ a, G.mergeMass M Q f r a * mergeLogWeight M Q f u y r a
      = ∑ r, ∑ v, G.mass r v * u r v - ∑ m, G.mass M m * u M m
        - ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q)
        - ∑ m, G.mass M m * Real.log (y m) := by
  have hr : ∀ r, ∑ a, G.mergeMass M Q f r a * mergeLogWeight M Q f u y r a
      = ∑ v, G.mass r v * u r v - (if r = M then ∑ m, G.mass M m * u M m else 0)
        - (if r = Q then ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) else 0)
        - (if r = Q then ∑ m, G.mass M m * Real.log (y m) else 0) := by
    intro r
    by_cases hrM : r = M
    · subst hrM; simp [mergeLogWeight, hMQ]
    by_cases hrQ : r = Q
    · subst hrQ
      rw [ite_eq_right hrM, ite_eq_left rfl, ite_eq_left rfl, sub_zero, ← sum_mergeMass_snd hf r,
        ← sum_mergeMass_fst hf, ← Fintype.sum_prod_type', ← sum_sub_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [mergeLogWeight, ite_eq_right hrM, ite_true, mergeMass]
      ring
    · simp only [ite_eq_right hrM, ite_eq_right hrQ, sub_zero, mergeLogWeight]
      exact sum_mergeMass_snd hf r (u r)
  simp only [hr, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

/-- **Merging two rows.** If the law with density `f` has mutual information at most `log 2`,
the bound for the merged graph gives the bound for the original graph. -/
theorem GoodUpTo.of_merge {k : ℕ} (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q)
    (hinfo : ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) ≤ Real.log 2)
    (h : (G.merge M Q f hf hMQ).GoodUpTo k) : G.GoodUpTo (k + 1) := by
  intro u
  set A := ∑ m, G.mass M m * Real.exp (u M m) with hA
  have hA0 : 0 ≤ A := sum_nonneg fun m _ ↦ mul_nonneg (G.mass_nonneg M m) (Real.exp_pos _).le
  have hε : ∀ ε : ℝ, 0 < ε → Real.exp (∑ r, ∑ v, G.mass r v * u r v)
      ≤ 2 ^ (k + 1) * G.weight u + 2 ^ (k + 1) * A * ε := by
    intro ε hε
    set y : V → ℝ := fun m ↦ G.restWeight M u m + ε with hy
    have hypos : ∀ m, 0 < y m := fun m ↦ add_pos_of_nonneg_of_pos (restWeight_nonneg u m) hε
    have h1 := (h (mergeLogWeight M Q f u y)).trans (mul_le_mul_of_nonneg_left
      (weight_merge_le_one hf hMQ u hypos fun m ↦ (le_add_of_nonneg_right hε.le))
      (by positivity))
    change Real.exp (∑ r, ∑ a, G.mergeMass M Q f r a * _) ≤ _ at h1
    rw [sum_mergeLogWeight hf hMQ, mul_one] at h1
    set S := ∑ r, ∑ v, G.mass r v * u r v
    set I := ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q)
    have hsplit : ∑ m, G.mass M m * (u M m + Real.log (y m))
        = ∑ m, G.mass M m * u M m + ∑ m, G.mass M m * Real.log (y m) := by
      simp only [mul_add, sum_add_distrib]
    have hjensen : Real.exp (∑ m, G.mass M m * (u M m + Real.log (y m)))
        ≤ ∑ m, G.mass M m * (Real.exp (u M m) * y m) := by
      have := convexOn_exp.map_sum_le (t := univ) (w := G.mass M)
        (p := fun m ↦ u M m + Real.log (y m)) (fun m _ ↦ G.mass_nonneg M m) (G.sum_mass M)
        (fun _ _ ↦ Set.mem_univ _)
      simpa [Real.exp_add, Real.exp_log (hypos _)] using this
    have hsum : ∑ m, G.mass M m * (Real.exp (u M m) * y m) = G.weight u + A * ε := by
      rw [weight_eq_sum_restWeight (M := M), hA, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun m _ ↦ by simp only [hy]; ring
    calc Real.exp S
        = Real.exp (S - ∑ m, G.mass M m * u M m - I - ∑ m, G.mass M m * Real.log (y m))
          * Real.exp I * Real.exp (∑ m, G.mass M m * (u M m + Real.log (y m))) := by
          rw [hsplit, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ 2 ^ k * 2 * (G.weight u + A * ε) := by
          rw [← hsum]
          have h2 : Real.exp I ≤ 2 := by
            rw [← Real.exp_log two_pos]
            exact Real.exp_le_exp.mpr hinfo
          gcongr
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hB : 0 < 2 ^ (k + 1) * A + 1 := by positivity
  refine (hε (δ / (2 ^ (k + 1) * A + 1)) (by positivity)).trans ?_
  gcongr
  rw [mul_div_assoc', div_le_iff₀ hB]
  nlinarith

/-- Two rows can be merged if every nonadjacent pair of their labels is safe. -/
theorem exists_coupling
    (h : ∀ m q, 0 < G.mass M m → 0 < G.mass Q q → ¬ G.adj M m Q q → G.Safe M Q m q) :
    ∃ f, G.IsCoupling M Q f ∧
      ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) ≤ Real.log 2 := by
  classical
  have half : ∀ r s v, 0 < G.mass r v →
      1 / 2 ≤ ∑ w, G.mass s w * (1 - if G.adj r v s w then 1 else 0) := by
    intro r s v hv
    have h1 : G.nbrMass r v s ≤ 1 / 2 :=
      (single_le_sum (fun s _ ↦ G.nbrMass_nonneg r v s) (mem_univ s)).trans
        (G.sum_nbr_le r v hv)
    simp only [mul_sub, mul_one, sum_sub_distrib, G.sum_mass]
    change 1 / 2 ≤ 1 - G.nbrMass r v s
    linarith
  obtain ⟨f, hf0, hfS, hrow, hcol, h2⟩ := exists_density (G.mass M) (G.mass Q)
    (G.mass_nonneg M) (G.mass_nonneg Q) (G.sum_mass M) (G.sum_mass Q)
    (fun m q ↦ G.mass M m = 0 ∨ G.mass Q q = 0 ∨ ¬ G.adj M m Q q)
    (fun m ↦ by
      rcases (G.mass_nonneg M m).eq_or_lt with hm | hm
      · simp only [← hm, true_or, ite_true, G.sum_mass]; norm_num
      · refine (half M Q m hm).trans (sum_le_sum fun q _ ↦ ?_)
        have := G.mass_nonneg Q q
        by_cases hq : G.adj M m Q q <;> split_ifs <;> simp_all)
    (fun q ↦ by
      rcases (G.mass_nonneg Q q).eq_or_lt with hq | hq
      · simp only [← hq, true_or, or_true, ite_true, G.sum_mass]; norm_num
      · refine (half Q M q hq).trans (sum_le_sum fun m _ ↦ ?_)
        have := G.mass_nonneg M m
        have hs : G.adj Q q M m ↔ G.adj M m Q q := ⟨G.symm, G.symm⟩
        by_cases hm : G.adj M m Q q <;> split_ifs <;> simp_all)
  refine ⟨f, ⟨hf0, hrow, hcol, fun m q hne hm hq ↦ ?_⟩,
    sum_mul_log_le_log_two (G.mass_nonneg M) (G.mass_nonneg Q) (G.sum_mass M) hf0 hrow h2⟩
  rcases hfS m q hne with h0 | h0 | h0
  exacts [absurd h0 hm.ne', absurd h0 hq.ne', h m q hm hq h0]

end MeasuredGraph

end DenseLinks
