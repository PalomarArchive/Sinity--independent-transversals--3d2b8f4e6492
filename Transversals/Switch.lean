module

public import Transversals.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints

@[expose] public section

/-! Product bound for simultaneous switches. Expanding the unnormalized
weights directly keeps the argument valid at zero fixed-point coordinates. -/

namespace Transversals.Switch
open Finset
open scoped Classical
noncomputable section

variable {ι η : Type} [Fintype ι] [DecidableEq ι]
variable (D : ι → Finset η) (T : ι → η → Finset ι) (w : ι → η → ℝ)

/-- Row polynomial. A term indexed by h needs all the switches in T i h. -/
def F (i : ι) (y : ι → ℝ) : ℝ :=
  ∑ h ∈ D i, w i h * ∏ j ∈ T i h, y j

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Total switch weight, including the option of changing no rows. -/
def Z : ℝ :=
  ∑ y : ι → Bool, ∏ i ∈ univ.filter (fun i => y i), F D T w i (fun j => bit (y j))

/-- Inputs of the polynomial in a row, counted without multiplicity. -/
def inputs (i : ι) : Finset ι := (D i).biUnion (T i)

variable (x : ι → ℝ)

private def coeff (i : ι) (s : Finset ι) : ℝ :=
  ∑ h ∈ D i, if s ⊆ T i h then w i h * ∏ j ∈ T i h \ s, x j else 0

omit [Fintype ι] in
private lemma coeff_empty (i : ι) : coeff D T w x i ∅ = F D T w i x := by
  simp [coeff, F]

omit [Fintype ι] in
private lemma coeff_nonneg (hx : ∀ j, 0 ≤ x j) (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h)
    (i : ι) (s : Finset ι) : 0 ≤ coeff D T w x i s := by
  apply sum_nonneg
  intro h hh
  split
  · exact mul_nonneg (hw i h hh) (prod_nonneg fun j _ => hx j)
  · exact le_rfl

omit [Fintype ι] in
private lemma expansion (i : ι) (y : ι → ℝ) :
    F D T w i y =
      ∑ s ∈ (inputs D T i).powerset, coeff D T w x i s * ∏ j ∈ s, (y j - x j) := by
  simp only [coeff, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  have ht : T i h ⊆ inputs D T i := subset_biUnion_of_mem (T i) hh
  have he := prod_add (fun j => y j - x j) x (T i h)
  simp only [sub_add_cancel] at he
  rw [he, mul_sum]
  refine (sum_congr rfl ?_).trans (sum_subset (powerset_mono.mpr ht) ?_)
  · intro s hs
    rw [ite_eq_left (mem_powerset.mp hs)]
    ring
  · intro s _ hs
    rw [ite_eq_right (mt mem_powerset.mpr hs), zero_mul]

/-- A switched row contributes its coefficient. A retained row contributes
only to the empty subset. -/
private def lead (i : ι) (s : Finset ι) (b : Bool) : ℝ :=
  if b then coeff D T w x i s else if s = ∅ then 1 else 0

omit [Fintype ι] in
private lemma row (i : ι) (y : ι → Bool) :
    (if y i then F D T w i (fun j => bit (y j)) else 1) =
      ∑ s ∈ (inputs D T i).powerset,
        lead D T w x i s (y i) * ∏ j ∈ s, (bit (y j) - x j) := by
  by_cases hy : y i = true
  · simpa only [lead, hy, ite_true] using expansion D T w x i (fun j => bit (y j))
  · simp [lead, hy, ite_mul]

private lemma moment {p f : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hfix : f * (1-p) = p) (k : ℕ) (small : p ≤ 1/2 ∨ k ≤ 2) :
    0 ≤ f * (1-p)^k + (-p)^k := by
  cases k with
  | zero => simp; positivity
  | succ k =>
    have he : f * (1-p)^(k+1) + (-p)^(k+1) = p * ((1-p)^k - (-p)^k) := by
      rw [pow_succ', ← mul_assoc, hfix, pow_succ]
      ring
    rw [he]
    apply mul_nonneg hp
    apply sub_nonneg.mpr
    rcases small with h | h
    · refine (le_abs_self _).trans ?_
      rw [abs_pow, abs_neg, abs_of_nonneg hp]
      exact pow_le_pow_left₀ hp (by linarith) k
    · have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl <;> simp

/-- The number of chosen monomials containing this variable. -/
private def exponent (s : ι → Finset ι) (j : ι) : ℕ :=
  (univ.filter fun i => j ∈ s i).card

private lemma regroup (s : ι → Finset ι) (y : ι → Bool) :
    (∏ i, lead D T w x i (s i) (y i) * ∏ j ∈ s i, (bit (y j) - x j)) =
      ∏ j, lead D T w x j (s j) (y j) * (bit (y j) - x j)^exponent s j := by
  rw [prod_mul_distrib, prod_mul_distrib]
  congr 1
  calc
    _ = ∏ i, ∏ j, if j ∈ s i then bit (y j) - x j else 1 := by
      apply prod_congr rfl
      intro i _
      exact (prod_ite_mem_eq (s i) (fun j => bit (y j) - x j)).symm
    _ = _ := by
      rw [prod_comm]
      apply prod_congr rfl
      intro j _
      rw [← prod_filter, prod_const]
      rfl

private def factor (s : ι → Finset ι) (j : ι) : ℝ :=
  ∑ b : Bool, lead D T w x j (s j) b * (bit b - x j)^exponent s j

private lemma regroup_sum :
    Z D T w = ∑ s ∈ Fintype.piFinset (fun i => (inputs D T i).powerset),
      ∏ j, factor D T w x s j := by
  unfold Z
  simp only [prod_filter, row D T w x]
  simp_rw [prod_univ_sum (fun i => (inputs D T i).powerset)]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp_rw [regroup D T w x s]
  exact (Fintype.prod_sum (fun j b => lead D T w x j (s j) b *
    (bit b - x j)^exponent s j)).symm

private lemma factor_empty (j : ι) :
    factor D T w x (fun _ => ∅) j = 1 + F D T w j x := by
  simp [factor, lead, exponent, coeff_empty, add_comm]

private lemma factor_nonneg (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h) (hx : ∀ i, 0 ≤ x i)
    (hfix : ∀ i, x i = F D T w i x / (1 + F D T w i x))
    (small : ∀ j, x j ≤ 1/2 ∨ (univ.filter fun i => i ≠ j ∧ j ∈ inputs D T i).card ≤ 2)
    (s : ι → Finset ι) (hs : s ∈ Fintype.piFinset (fun i => (inputs D T i).powerset))
    (j : ι) : 0 ≤ factor D T w x s j := by
  have hf : 0 ≤ F D T w j x := by
    rw [← coeff_empty]
    exact coeff_nonneg D T w x hx hw j ∅
  have he := (eq_div_iff (show 1 + F D T w j x ≠ 0 by positivity)).mp (hfix j)
  have hfix' : F D T w j x * (1 - x j) = x j := by linarith only [he]
  have hx1 : 0 ≤ 1 - x j := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hf h.le
    linarith only [hfix', this, h]
  by_cases hj : s j = ∅
  · have hk : x j ≤ 1/2 ∨ exponent s j ≤ 2 := by
      refine (small j).imp_right (fun h => le_trans (card_le_card ?_) h)
      intro i hi
      have hm := (mem_filter.mp hi).2
      have hne : i ≠ j := by
        rintro rfl
        simp [hj] at hm
      exact mem_filter.mpr ⟨mem_univ _, hne,
        mem_powerset.mp (Fintype.mem_piFinset.mp hs i) hm⟩
    simpa [factor, Fintype.sum_bool, lead, hj, coeff_empty, bit] using
      moment (hx j) hf hfix' (exponent s j) hk
  · simpa [factor, Fintype.sum_bool, lead, hj, bit] using
      mul_nonneg (coeff_nonneg D T w x hx hw j (s j)) (pow_nonneg hx1 (exponent s j))

/-- Product lower bound for simultaneous changes. An input with fixed-point
coordinate above one half may feed at most two other rows. The expansion
automatically handles zeros, including identically zero polynomials. -/
theorem product_bound (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h) (hx : ∀ i, 0 ≤ x i)
    (hfix : ∀ i, x i = F D T w i x / (1 + F D T w i x))
    (small : ∀ j, x j ≤ 1/2 ∨ (univ.filter fun i => i ≠ j ∧ j ∈ inputs D T i).card ≤ 2) :
    (∏ i, (1 + F D T w i x)) ≤ Z D T w := by
  rw [regroup_sum D T w x]
  simp_rw [← factor_empty D T w x]
  apply single_le_sum (f := fun s => ∏ j, factor D T w x s j)
  · intro s hs
    exact prod_nonneg fun j _ => factor_nonneg D T w x hw hx hfix small s hs j
  · exact Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (empty_subset _)

/-- The bounded-coordinate case requires no restriction on dependencies. -/
theorem product_bound_half (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1/2)
    (hfix : ∀ i, x i = F D T w i x / (1 + F D T w i x)) :
    (∏ i, (1 + F D T w i x)) ≤ Z D T w :=
  product_bound D T w x hw (fun i => (hx i).1) hfix (fun i => .inl (hx i).2)

/-- Count only inputs occurring with positive coefficient. -/
theorem product_bound_active (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h) (hx : ∀ i, 0 ≤ x i)
    (hfix : ∀ i, x i = F D T w i x / (1 + F D T w i x))
    (small : ∀ j, x j ≤ 1/2 ∨
      (univ.filter fun i => i ≠ j ∧ ∃ h ∈ D i, 0 < w i h ∧ j ∈ T i h).card ≤ 2) :
    (∏ i, (1 + F D T w i x)) ≤ Z D T w := by
  let A := fun i => (D i).filter fun h => 0 < w i h
  have he (i : ι) (y : ι → ℝ) : F A T w i y = F D T w i y := by
    apply sum_subset (filter_subset _ _)
    intro h hh hn
    have hz : w i h = 0 := le_antisymm
      (le_of_not_gt fun hp => hn (mem_filter.mpr ⟨hh, hp⟩)) (hw i h hh)
    rw [hz, zero_mul]
  have hs (j : ι) : x j ≤ 1/2 ∨
      (univ.filter fun i => i ≠ j ∧ j ∈ inputs A T i).card ≤ 2 := by
    refine (small j).imp_right (fun h => le_trans (card_le_card ?_) h)
    intro i hi
    obtain ⟨hu, hne, hm⟩ := mem_filter.mp hi
    obtain ⟨r, hr, ht⟩ := mem_biUnion.mp hm
    obtain ⟨hd, hp⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hu, hne, r, hd, hp, ht⟩
  simpa only [Z, he] using product_bound A T w x
    (fun i h hh => hw i h (mem_filter.mp hh).1) hx (by simpa only [he] using hfix) hs

omit [Fintype ι] [DecidableEq ι] in
private lemma F_nonneg (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h)
    (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ F D T w i x :=
  sum_nonneg fun h hh => mul_nonneg (hw i h hh) (prod_nonneg fun j _ => hx j)

omit [Fintype ι] [DecidableEq ι] in
private lemma F_mono (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h)
    {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) (i : ι) :
    F D T w i u ≤ F D T w i v :=
  sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => hu j) (fun j _ => huv j)) (hw i h hh)

omit [Fintype ι] [DecidableEq ι] in
/-- The switching map preserves the unit cube and is monotone. Take its
greatest fixed point, so each factor in the product is as large as possible. -/
theorem exists_fixed (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i < 1) ∧
      (∀ i, u i = F D T w i u / (1 + F D T w i u)) ∧
      ∀ v : ι → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
        (∀ i, v i ≤ F D T w i v / (1 + F D T w i v)) → ∀ i, v i ≤ u i := by
  let : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let φ := fun (u : ι → Set.Icc (0 : ℝ) 1) i => F D T w i (fun j => (u j).val)
  have hn (u i) : 0 ≤ φ u i := F_nonneg D T w _ hw (fun j => (u j).property.1) i
  have hl (u i) : φ u i / (1 + φ u i) < 1 :=
    (div_lt_one (by linarith only [hn u i])).mpr (by linarith)
  let g : (ι → Set.Icc (0 : ℝ) 1) →o (ι → Set.Icc (0 : ℝ) 1) :=
    { toFun := fun u i => ⟨φ u i / (1 + φ u i),
        div_nonneg (hn u i) (add_nonneg zero_le_one (hn u i)), (hl u i).le⟩
      monotone' := by
        intro u v huv i
        apply Subtype.mk_le_mk.mpr
        apply (div_le_div_iff₀ (by linarith only [hn u i]) (by linarith only [hn v i])).mpr
        have hm : φ u i ≤ φ v i := F_mono D T w hw (fun j => (u j).property.1)
          (fun j => (huv j : (u j).val ≤ (v j).val)) i
        linarith only [hm] }
  have he (i : ι) : (g.gfp i).val = φ g.gfp i / (1 + φ g.gfp i) :=
    congrArg Subtype.val (congrFun g.map_gfp.symm i)
  refine ⟨fun i => (g.gfp i).val, fun i => ⟨(g.gfp i).property.1,
    (he i).trans_lt (hl _ i)⟩, he, ?_⟩
  intro v hv hsub i
  let z : ι → Set.Icc (0 : ℝ) 1 := fun j => ⟨v j, hv j⟩
  have hz : z ≤ g z := fun j => hsub j
  exact g.le_gfp hz i

omit [Fintype ι] [DecidableEq ι] in
private lemma fixed_half (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hfix : ∀ i, x i = F D T w i x / (1 + F D T w i x))
    (i : ι) (hi : ∑ h ∈ D i, w i h ≤ 1) : x i ≤ 1/2 := by
  have hm := F_mono D T w hw (fun j => (hx j).1) (fun j => (hx j).2.le) i
  have hf : F D T w i x ≤ 1 :=
    hm.trans (by simpa [F] using hi)
  have hn := F_nonneg D T w x hw (fun j => (hx j).1) i
  rw [hfix i, div_le_iff₀ (by positivity)]
  linarith

/-- A product bound with no prescribed fixed point. In each row require
either total weight at most one or at most two other positive-weight users. -/
theorem exists_product_bound (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h)
    (small : ∀ j, (∑ h ∈ D j, w j h) ≤ 1 ∨
      (univ.filter fun i => i ≠ j ∧ ∃ h ∈ D i, 0 < w i h ∧ j ∈ T i h).card ≤ 2) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i < 1) ∧
      (∀ i, u i = F D T w i u / (1 + F D T w i u)) ∧
      (∏ i, (1 + F D T w i u)) ≤ Z D T w := by
  obtain ⟨u, hu, he, _⟩ := exists_fixed D T w hw
  exact ⟨u, hu, he, product_bound_active D T w u hw (fun i => (hu i).1) he
    (fun j => (small j).imp_left (fixed_half D T w u hw hu he j))⟩

/-- The unit total weight case gives a fixed point in the half cube. -/
theorem exists_product_bound_half (hw : ∀ i, ∀ h ∈ D i, 0 ≤ w i h)
    (small : ∀ i, ∑ h ∈ D i, w i h ≤ 1) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1/2) ∧
      (∀ i, u i = F D T w i u / (1 + F D T w i u)) ∧
      (∏ i, (1 + F D T w i u)) ≤ Z D T w := by
  obtain ⟨u, hu, he, hb⟩ := exists_product_bound D T w hw (fun i => .inl (small i))
  exact ⟨u, fun i => ⟨(hu i).1, fixed_half D T w u hw hu he i (small i)⟩, he, hb⟩

end
end Transversals.Switch
