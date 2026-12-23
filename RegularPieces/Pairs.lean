module

public import RegularPieces.Permanent
public import RegularPieces.Mapping
public import RegularPieces.Assign

@[expose] public section

/-!
# One pair of rows from each piece

`a i j` is the share of piece `j` in row `i`. Every piece `j` picks an ordered pair of rows with
probabilities `W j`, symmetric, with marginals `a · j` and `W j k l ≤ 2 * a k j * a l j`. Then the
mean of the product over the rows of the number of ends in the row is at least two
(`pairs`). -/

noncomputable section
open Classical Finset
namespace RegularPieces

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Summing over the fibres of a map applied in every coordinate. -/
theorem push {α β : Type*} [Fintype α] [Fintype β] (φ : κ → β → α) (c : κ → β → ℝ)
    (F : (κ → α) → ℝ) : ∑ y : κ → β, (∏ j, c j (y j)) * F (fun j => φ j (y j)) =
      ∑ M : κ → α, (∏ j, ∑ b ∈ univ.filter (fun b => φ j b = M j), c j b) * F M := by
  rw [← sum_fiberwise univ (fun y : κ → β => fun j => φ j (y j))]
  refine sum_congr rfl fun M _ => ?_
  rw [prod_univ_sum, sum_mul]
  refine sum_congr ?_ fun y hy => ?_
  · ext y
    simp [Fintype.mem_piFinset, funext_iff]
  · rw [Fintype.mem_piFinset] at hy
    congr 2
    funext j
    exact (mem_filter.mp (hy j)).2

/-- The weight of one entry. -/
def ent (a : ℝ) : ℝ := 2 * a * Real.exp (U (max 0 (1 - 2 * a)))

theorem ent_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ ent a := by unfold ent; positivity

theorem ent_div {a : ℝ} (ha : 0 ≤ a) :
    (ent a / a) ^ a = Real.exp (a * (Real.log 2 + U (max 0 (1 - 2 * a)))) := by
  rcases ha.eq_or_lt with rfl | h
  · simp
  · have : ent a / a = Real.exp (Real.log 2 + U (max 0 (1 - 2 * a))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), ent]
      field_simp
    rw [this, ← Real.exp_mul, mul_comm]

theorem self_rpow {x : ℝ} (hx : 0 ≤ x) : x ^ x = Real.exp (x * Real.log x) := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · rw [Real.rpow_def_of_pos h, mul_comm]

theorem one_le_prods {σ : Type*} {s : Finset σ} {f : σ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  have := prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) h
  simpa using this

/-- The permanent of the entry weights is at least two. -/
theorem two_le_permanent {a : ι → κ → ℝ} (hcard : Fintype.card ι = Fintype.card κ)
    (h0 : ∀ i j, 0 ≤ a i j) (hr : ∀ i, ∑ j, a i j = 1) (hc : ∀ j, ∑ i, a i j = 1) (R : ι) :
    2 ≤ m (fun i j => ent (a i j)) (fun _ => 0) (fun _ => 0) univ univ := by
  have h1 : ∀ i j, a i j ≤ 1 := fun i j =>
    (single_le_sum (fun j _ => h0 i j) (mem_univ j)).trans_eq (hr i)
  refine le_trans ?_ (row_intact hcard h0 hr hc (fun i j => ent_nonneg (h0 i j))
    (fun i j h => by unfold ent; positivity) R)
  simp only [ent_div (h0 _ _)]
  rw [← mul_prod_erase univ _ (mem_univ R), mul_assoc, ← prod_mul_distrib]
  have e1 : 1 ≤ ∏ i ∈ univ.erase R, ((∏ j, Real.exp (a i j * (Real.log 2 +
      U (max 0 (1 - 2 * a i j))))) * ∏ j, (1 - a i j) ^ (1 - a i j)) := by
    refine one_le_prods fun i _ => ?_
    rw [← prod_mul_distrib]
    refine one_le_prods fun j _ => ?_
    rw [self_rpow (sub_nonneg.mpr (h1 i j)), ← Real.exp_add]
    exact Real.one_le_exp (entry_log (h0 i j) (h1 i j))
  have e2 : 2 ≤ ∏ j, Real.exp (a R j * (Real.log 2 + U (max 0 (1 - 2 * a R j)))) := by
    rw [← Real.exp_sum]
    have : Real.log 2 ≤ ∑ j, a R j * (Real.log 2 + U (max 0 (1 - 2 * a R j))) := by
      calc Real.log 2 = ∑ j, a R j * Real.log 2 := by rw [← sum_mul, hr, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (U_nonneg (le_max_left _ _)
              (max_le zero_le_one (by linarith [h0 R j])))) (h0 R j)
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr this
  nlinarith

/-- The product of the numbers of ends, over the factors of `assign_le`. -/
def ratio (M : κ → ι × ι) : ℝ := ∏ i, (deg M univ i : ℝ) / cf M univ i

omit [Fintype ι] [Fintype κ] in
theorem cf_pos (M : κ → ι × ι) (T : Finset κ) (i : ι) : 0 < cf M T i :=
  zero_lt_one.trans_le (one_le_cf T i)

theorem ratio_nonneg (M : κ → ι × ι) : 0 ≤ ratio M :=
  prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (cf_pos M _ i).le

/-- When row `i` holds one end of piece `f i` and the other end lies in row `x i`. -/
theorem ratio_eq (f : ι ≃ κ) (x : ι → ι) (M : κ → ι × ι)
    (hM : ∀ i, M (f i) = (i, x i) ∨ M (f i) = (x i, i)) :
    Real.exp (∑ k, vert k x) = ratio M := by
  rw [Real.exp_sum]
  refine prod_congr rfl fun k _ => ?_
  have hd : deg M univ k = 1 + (if x k = k then 1 else 0) + hits (univ.erase k) k x := by
    have h1 : ∀ i, mult M k (f i) = (if i = k then 1 else 0) + if x i = k then 1 else 0 := by
      intro i
      rcases hM i with h | h <;> simp only [mult, h]
      exact add_comm _ _
    unfold deg hits
    rw [← Equiv.sum_comp f, sum_congr rfl fun i _ => h1 i, sum_add_distrib, card_filter,
      ← add_sum_erase univ (fun i => if x i = k then 1 else 0) (mem_univ k)]
    simp only [sum_ite_eq', mem_univ, ite_true]
    ring
  have hl : (∃ j ∈ univ, M j = (k, k)) ↔ x k = k := by
    constructor
    · rintro ⟨j, -, h⟩
      obtain ⟨i, rfl⟩ := f.surjective j
      rcases hM i with h' | h' <;> rw [h', Prod.mk.injEq] at h
      · obtain ⟨rfl, h⟩ := h; exact h
      · obtain ⟨h, rfl⟩ := h; exact h
    · intro h
      refine ⟨f k, mem_univ _, ?_⟩
      rcases hM k with h' | h' <;> rw [h', h]
  unfold vert cf
  simp only [hl, hd]
  by_cases h : x k = k
  · simp only [ite_eq_left h]
    rw [f0, Real.exp_log (by positivity)]
    push_cast
    ring
  · simp only [ite_eq_right h, f1]
    set n := hits (univ.erase k) k x
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · rw [ite_eq_right h0.ne', ite_eq_left (by omega), Real.exp_half, Real.exp_log (by norm_num)]
      push_cast
      ring

variable {a : ι → κ → ℝ} {W : κ → ι → ι → ℝ}

/-- One way to give every row its own piece. -/
theorem planted (h0 : ∀ i j, 0 ≤ a i j) (hr : ∀ i, ∑ j, a i j = 1)
    (W0 : ∀ j k l, 0 ≤ W j k l) (Ws : ∀ j k l, W j k l = W j l k) (Wm : ∀ j k, ∑ l, W j k l = a k j)
    (Wle : ∀ j k l, W j k l ≤ 2 * a k j * a l j) (f : ι ≃ κ) :
    ∏ i, ent (a i (f i)) ≤ ∑ M : κ → ι × ι, (∏ j, W j (M j).1 (M j).2) *
      ((∏ i, (mult M i (f i) : ℝ)) * ratio M) := by
  by_cases hz : ∃ i, a i (f i) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [prod_eq_zero (mem_univ i) (by rw [hi]; simp [ent])]
    exact sum_nonneg fun M _ => mul_nonneg (prod_nonneg fun j _ => W0 _ _ _)
      (mul_nonneg (prod_nonneg fun i _ => Nat.cast_nonneg _) (ratio_nonneg M))
  push Not at hz
  have hpos : ∀ i, 0 < a i (f i) := fun i => lt_of_le_of_ne (h0 i (f i)) (hz i).symm
  let φ : κ → Bool × ι → ι × ι := fun j y => if y.1 then (f.symm j, y.2) else (y.2, f.symm j)
  -- the planted end first
  have s1 : ∑ M : κ → ι × ι, (∏ j, W j (M j).1 (M j).2) * ((∏ i, (mult M i (f i) : ℝ)) * ratio M) =
      ∑ y : κ → Bool × ι, (∏ j, W j (f.symm j) (y j).2) * ratio fun j => φ j (y j) := by
    rw [push φ (fun j b => W j (f.symm j) b.2)]
    refine sum_congr rfl fun M _ => ?_
    rw [← mul_assoc]
    congr 1
    have : ∏ i, (mult M i (f i) : ℝ) = ∏ j, (mult M (f.symm j) j : ℝ) := by
      rw [← Equiv.prod_comp f]
      simp
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, φ, ite_true, Bool.false_eq_true, ite_false]
    unfold mult
    generalize M j = p
    obtain ⟨k, l⟩ := p
    simp only [Prod.mk.injEq]
    have e1 : ∑ l', (if f.symm j = k ∧ l' = l then W j (f.symm j) l' else 0) =
        if k = f.symm j then W j k l else 0 := by
      by_cases h : k = f.symm j
      · simp [h]
      · simp [h, Ne.symm h]
    have e2 : ∑ l', (if l' = k ∧ f.symm j = l then W j (f.symm j) l' else 0) =
        if l = f.symm j then W j k l else 0 := by
      by_cases h : l = f.symm j
      · simp [h, Ws j k]
      · simp [h, Ne.symm h]
    rw [e1, e2]
    push_cast
    split_ifs <;> ring
  -- both orders give the same
  have s2 : ∑ y : κ → Bool × ι, (∏ j, W j (f.symm j) (y j).2) * ratio (fun j => φ j (y j)) =
      ∑ x : ι → ι, (∏ i, 2 * W (f i) i (x i)) * Real.exp (∑ k, vert k x) := by
    have h1 : ∀ y : κ → Bool × ι, ratio (fun j => φ j (y j)) =
        (fun z : κ → ι => Real.exp (∑ k, vert k fun i => z (f i))) fun j => (y j).2 := by
      intro y
      refine (ratio_eq f (fun i => (y (f i)).2) _ fun i => ?_).symm
      simp only [φ, Equiv.symm_apply_apply]
      by_cases h : (y (f i)).1 = true <;> simp [h]
    simp only [h1]
    refine (push (fun (_ : κ) (b : Bool × ι) => b.2) (fun j b => W j (f.symm j) b.2)
      (fun z : κ → ι => Real.exp (∑ k, vert k fun i => z (f i)))).trans ?_
    rw [← Equiv.sum_comp (f.arrowCongr (Equiv.refl ι))]
    refine sum_congr rfl fun x _ => ?_
    have h2 : (fun i => (f.arrowCongr (Equiv.refl ι)) x (f i)) = x := by
      funext i
      simp [Equiv.arrowCongr]
    rw [h2]
    congr 1
    rw [← Equiv.prod_comp f]
    refine prod_congr rfl fun i _ => ?_
    have h3 : (f.arrowCongr (Equiv.refl ι)) x (f i) = x i := congrFun h2 i
    rw [h3, sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_ite_eq', mem_univ, ite_true, Equiv.symm_apply_apply]
    ring
  rw [s1, s2]
  -- the random mapping
  set q : ι → ι → ℝ := fun i l => W (f i) i l / a i (f i) with hq
  have q0 : ∀ i l, 0 ≤ q i l := fun i l => div_nonneg (W0 _ _ _) (h0 _ _)
  have qle : ∀ i l, q i l ≤ 2 * a l (f i) := fun i l => by
    rw [hq, div_le_iff₀ (hpos i)]
    linarith [Wle (f i) i l]
  have q1 : ∀ i, ∑ l, q i l = 1 := fun i => by
    simp only [hq]
    rw [← sum_div, Wm, div_self (hpos i).ne']
  have q2 : ∀ l, ∑ i, q i l ≤ 2 := fun l => by
    refine (sum_le_sum fun i _ => qle i l).trans_eq ?_
    rw [← mul_sum, Equiv.sum_comp f (fun j => a l j), hr, mul_one]
  have hmap := mapping q0 q1 q2
  have e3 : ∑ x : ι → ι, (∏ i, 2 * W (f i) i (x i)) * Real.exp (∑ k, vert k x) =
      (∏ i, 2 * a i (f i)) * E q (fun x => Real.exp (∑ k, vert k x)) := by
    unfold E
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have := (hpos i).ne'
    simp only [hq]
    field_simp
  rw [e3]
  have e4 : ∏ i, ent (a i (f i)) =
      (∏ i, 2 * a i (f i)) * Real.exp (∑ i, U (max 0 (1 - 2 * a i (f i)))) := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    rfl
  rw [e4]
  refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (sum_le_sum fun i _ => ?_)) hmap)
    (prod_nonneg fun i _ => mul_nonneg zero_le_two (h0 _ _))
  have hi1 : q i i ≤ 1 := (single_le_sum (fun l _ => q0 i l) (mem_univ i)).trans_eq (q1 i)
  exact U_mono (by linarith [q0 i i]) (max_le (by linarith) (by linarith [qle i i]))

/-- **Pairs of rows.** -/
theorem pairs [Nonempty ι] (hcard : Fintype.card ι = Fintype.card κ)
    (h0 : ∀ i j, 0 ≤ a i j) (hr : ∀ i, ∑ j, a i j = 1) (hc : ∀ j, ∑ i, a i j = 1)
    (W0 : ∀ j k l, 0 ≤ W j k l) (Ws : ∀ j k l, W j k l = W j l k) (Wm : ∀ j k, ∑ l, W j k l = a k j)
    (Wle : ∀ j k l, W j k l ≤ 2 * a k j * a l j) :
    2 ≤ ∑ M : κ → ι × ι, (∏ j, W j (M j).1 (M j).2) * ∏ i, (deg M univ i : ℝ) := by
  refine (two_le_permanent hcard h0 hr hc (Classical.arbitrary ι)).trans ?_
  rw [m_univ hcard]
  refine le_trans (sum_le_sum fun f hf => ?_) (b := ∑ f ∈ univ.filter (fun f : ι → κ =>
    Function.Injective f), ∑ M : κ → ι × ι, (∏ j, W j (M j).1 (M j).2) *
      ((∏ i, (mult M i (f i) : ℝ)) * ratio M)) ?_
  · have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨(mem_filter.mp hf).2, hcard⟩
    exact planted h0 hr W0 Ws Wm Wle (Equiv.ofBijective f hb)
  · rw [sum_comm]
    refine sum_le_sum fun M _ => ?_
    rw [← mul_sum, ← sum_mul, ← m_univ hcard (fun i j => (mult M i j : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => W0 _ _ _)
    refine (mul_le_mul_of_nonneg_right (assign_le (Fintype.card ι) univ univ card_univ
      (card_univ.trans hcard.symm)) (ratio_nonneg M)).trans_eq ?_
    unfold ratio
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => mul_div_cancel₀ _ (cf_pos M _ i).ne'

end RegularPieces
