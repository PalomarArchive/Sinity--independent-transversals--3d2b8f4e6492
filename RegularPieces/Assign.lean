module

public import RegularPieces.Matching
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Assigning pieces to rows

Each piece `j` has two ends, in the rows `(M j).1` and `(M j).2`. `assign_le` bounds the number of
ways to give every row its own piece with an end in that row: a row with both ends of one piece
counts two, a row with at least two ends of different pieces counts `√2`, every other row
one. -/

noncomputable section
open Classical Finset
namespace RegularPieces

variable {ι κ : Type*}

/-- The number of ends of piece `j` in row `i`. -/
def mult (M : κ → ι × ι) (i : ι) (j : κ) : ℕ :=
  (if (M j).1 = i then 1 else 0) + if (M j).2 = i then 1 else 0

/-- The number of ends in row `i` of the pieces in `T`. -/
def deg (M : κ → ι × ι) (T : Finset κ) (i : ι) : ℕ := ∑ j ∈ T, mult M i j

/-- The factor of row `i`. -/
def cf (M : κ → ι × ι) (T : Finset κ) (i : ι) : ℝ :=
  if ∃ j ∈ T, M j = (i, i) then 2 else if 2 ≤ deg M T i then √2 else 1

variable {M : κ → ι × ι}

theorem sqrt_two_bounds : 1 ≤ √2 ∧ √2 ≤ 2 ∧ √2 * √2 = 2 := by
  refine ⟨Real.one_le_sqrt.mpr (by norm_num), ?_, Real.mul_self_sqrt (by norm_num)⟩
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem one_le_cf (T : Finset κ) (i : ι) : 1 ≤ cf M T i := by
  have := sqrt_two_bounds
  unfold cf
  split_ifs <;> linarith

theorem deg_mono {T T' : Finset κ} (h : T' ⊆ T) (i : ι) : deg M T' i ≤ deg M T i :=
  sum_le_sum_of_subset h

theorem cf_mono {T T' : Finset κ} (h : T' ⊆ T) (i : ι) : cf M T' i ≤ cf M T i := by
  have h2 := sqrt_two_bounds
  have hd := deg_mono (M := M) h i
  by_cases h1 : ∃ j ∈ T, M j = (i, i)
  · have : cf M T i = 2 := ite_eq_left h1
    rw [this]
    unfold cf
    split_ifs <;> linarith
  · have h3 : ¬∃ j ∈ T', M j = (i, i) := fun ⟨j, hj, e⟩ => h1 ⟨j, h hj, e⟩
    unfold cf
    rw [ite_eq_right h1, ite_eq_right h3]
    split_ifs with a b
    · exact le_rfl
    · exact absurd (a.trans hd) b
    · exact h2.1
    · exact le_rfl

theorem mult_loop {i : ι} {j : κ} (h : M j = (i, i)) : mult M i j = 2 := by simp [mult, h]

theorem sum_mult_le (S : Finset ι) (j : κ) : ∑ i ∈ S, mult M i j ≤ 2 := by
  unfold mult
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  split_ifs <;> norm_num

/-- **The number of assignments.** -/
theorem assign_le (n : ℕ) : ∀ (S : Finset ι) (T : Finset κ), S.card = n → T.card = n →
    m (fun i j => (mult M i j : ℝ)) (fun _ => 0) (fun _ => 0) S T ≤ ∏ i ∈ S, cf M T i := by
  induction n with
  | zero =>
    intro S T hS hT
    rw [card_eq_zero.mp hS, card_eq_zero.mp hT, m_empty]
    simp
  | succ n ih =>
    intro S T hS hT
    obtain ⟨r2, r3, r4⟩ := sqrt_two_bounds
    have cf0 : ∀ T' i, 0 ≤ cf M T' i := fun T' i => zero_le_one.trans (one_le_cf T' i)
    have IH : ∀ i ∈ S, ∀ j ∈ T,
        m (fun i j => (mult M i j : ℝ)) (fun _ => 0) (fun _ => 0) (S.erase i) (T.erase j) ≤
          ∏ k ∈ S.erase i, cf M (T.erase j) k := fun i hi j hj =>
      ih _ _ (by rw [card_erase_of_mem hi]; omega) (by rw [card_erase_of_mem hj]; omega)
    have IH' : ∀ i ∈ S, ∀ j ∈ T,
        m (fun i j => (mult M i j : ℝ)) (fun _ => 0) (fun _ => 0) (S.erase i) (T.erase j) ≤
          ∏ k ∈ S.erase i, cf M T k := fun i hi j hj => (IH i hi j hj).trans
      (prod_le_prod₀ (fun k _ => cf0 _ k) fun k _ => cf_mono (erase_subset _ _) k)
    by_cases hl : ∃ i ∈ S, ∃ j ∈ T, M j = (i, i)
    · -- a piece with both ends in one row
      obtain ⟨i, hi, j, hj, e⟩ := hl
      rw [m_col S hj, zero_mul, zero_add, sum_eq_single i (fun k _ hk => by
        have : mult M k j = 0 := by simp [mult, e, hk.symm]
        rw [this, Nat.cast_zero, zero_mul]) (fun h => absurd hi h), mult_loop e,
        ← mul_prod_erase S _ hi]
      have : cf M T i = 2 := ite_eq_left ⟨j, hj, e⟩
      rw [this]
      push_cast
      exact mul_le_mul_of_nonneg_left (IH' i hi j hj) (by norm_num)
    by_cases hd : ∃ i ∈ S, deg M T i < 2
    · -- a row with at most one end
      obtain ⟨i, hi, h⟩ := hd
      have h1 : (deg M T i : ℝ) ≤ 1 := by exact_mod_cast (by omega : deg M T i ≤ 1)
      have hp : 0 ≤ ∏ k ∈ S.erase i, cf M T k := prod_nonneg fun k _ => cf0 _ k
      rw [m_row hi, zero_mul, zero_add]
      calc ∑ j ∈ T, (mult M i j : ℝ) * _ ≤ ∑ j ∈ T, (mult M i j : ℝ) * ∏ k ∈ S.erase i, cf M T k :=
            sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (IH' i hi j hj) (Nat.cast_nonneg _)
        _ = deg M T i * ∏ k ∈ S.erase i, cf M T k := by rw [← sum_mul, deg]; push_cast; rfl
        _ ≤ cf M T i * ∏ k ∈ S.erase i, cf M T k :=
            mul_le_mul_of_nonneg_right (h1.trans (one_le_cf T i)) hp
        _ = _ := mul_prod_erase S _ hi
    · -- every row has exactly two ends of different pieces
      push Not at hl hd
      have hsum : ∑ i ∈ S, deg M T i = ∑ j ∈ T, ∑ i ∈ S, mult M i j := sum_comm
      have hle : ∑ j ∈ T, ∑ i ∈ S, mult M i j ≤ ∑ _j ∈ T, 2 := sum_le_sum fun j _ => sum_mult_le S j
      have hge : ∑ _i ∈ S, 2 ≤ ∑ i ∈ S, deg M T i := sum_le_sum hd
      have hc : ∑ _j ∈ T, 2 = ∑ _i ∈ S, 2 := by rw [sum_const, sum_const, hS, hT]
      have hdeg : ∀ i ∈ S, deg M T i = 2 := fun i hi =>
        ((sum_eq_sum_iff_of_le hd).mp (by omega) i hi).symm
      have hm : ∀ j ∈ T, ∑ i ∈ S, mult M i j = 2 :=
        (sum_eq_sum_iff_of_le fun j _ => sum_mult_le S j).mp (by omega)
      have hcf : ∀ i ∈ S, cf M T i = √2 := fun i hi => by
        unfold cf
        rw [ite_eq_right (fun ⟨j, hj, e⟩ => hl i hi j hj e), ite_eq_left (hdeg i hi).ge]
      obtain ⟨i, hi⟩ : S.Nonempty := card_pos.mp (by omega)
      rw [prod_congr rfl hcf, prod_const, hS, m_row hi, zero_mul, zero_add]
      have key : ∀ j ∈ T, (mult M i j : ℝ) *
          m (fun i j => (mult M i j : ℝ)) (fun _ => 0) (fun _ => 0) (S.erase i) (T.erase j) ≤
            mult M i j * √2 ^ (n - 1) := by
        intro j hj
        rcases Nat.eq_zero_or_pos (mult M i j) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ((IH i hi j hj).trans ?_) (Nat.cast_nonneg _)
        -- the other end
        obtain ⟨k, hk, hk0⟩ : ∃ k ∈ S.erase i, 0 < mult M k j := by
          by_contra hno
          push Not at hno
          have h1 := hm j hj
          rw [← add_sum_erase S _ hi, sum_eq_zero fun k hk => Nat.le_zero.mp (hno k hk)] at h1
          have h2 : (M j).1 = i ∧ (M j).2 = i := by
            unfold mult at h1
            by_cases a : (M j).1 = i <;> by_cases b : (M j).2 = i <;> simp [a, b] at h1 ⊢
          exact hl i hi j hj (Prod.ext h2.1 h2.2)
        have hkS := mem_of_mem_erase hk
        have hk1 : cf M (T.erase j) k = 1 := by
          have h1 := hdeg k hkS
          unfold deg at h1
          rw [← add_sum_erase T _ hj] at h1
          unfold cf deg
          rw [ite_eq_right (fun ⟨j', hj', e⟩ => hl k hkS j' (mem_of_mem_erase hj') e),
            ite_eq_right (by omega)]
        rw [← mul_prod_erase _ _ hk, hk1, one_mul]
        refine (prod_le_prod₀ (fun k _ => cf0 _ k) fun k' hk' =>
          (cf_mono (erase_subset j T) k').trans_eq
            (hcf k' (mem_of_mem_erase (mem_of_mem_erase hk')))).trans_eq ?_
        rw [prod_const, card_erase_of_mem hk, card_erase_of_mem hi, hS]
        rfl
      refine (sum_le_sum key).trans_eq ?_
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · exfalso
          obtain ⟨j, rfl⟩ := card_eq_one.mp hT
          obtain ⟨i', rfl⟩ := card_eq_one.mp hS
          have h1 := hm j (mem_singleton_self j)
          rw [sum_singleton] at h1
          have h2 : (M j).1 = i' ∧ (M j).2 = i' := by
            unfold mult at h1
            by_cases a : (M j).1 = i' <;> by_cases b : (M j).2 = i' <;> simp [a, b] at h1 ⊢
          exact hl i' (mem_singleton_self _) j (mem_singleton_self _) (Prod.ext h2.1 h2.2)
        · exact h
      have hdi : ∑ j ∈ T, (mult M i j : ℝ) = 2 := by exact_mod_cast hdeg i hi
      rw [← sum_mul, hdi]
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, pow_succ, mul_assoc, r4, mul_comm]

/-- `m` without unmatched rows and columns, as a sum over injective maps. -/
theorem m_eq_sum [Fintype ι] [Fintype κ] (w : ι → κ → ℝ) (g : ι → κ) (S : Finset ι) :
    ∀ T : Finset κ, T.card = S.card → m w (fun _ => 0) (fun _ => 0) S T =
      ∑ f ∈ univ.filter (fun f : ι → κ => (∀ i ∉ S, f i = g i) ∧ (∀ i ∈ S, f i ∈ T) ∧
        Set.InjOn f S), ∏ i ∈ S, w i (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    intro T hT
    have : univ.filter (fun f : ι → κ => (∀ i ∉ (∅ : Finset ι), f i = g i) ∧
        (∀ i ∈ (∅ : Finset ι), f i ∈ T) ∧ Set.InjOn f (∅ : Finset ι)) = {g} := by
      ext f
      simp [funext_iff]
    rw [this, card_eq_zero.mp (hT.trans card_empty), m_empty]
    simp
  | insert a S ha ih =>
    intro T hT
    rw [card_insert_of_notMem ha] at hT
    rw [m_insert ha, zero_mul, zero_add]
    have hne : ∀ i ∈ S, i ≠ a := fun i hi e => ha (e ▸ hi)
    rw [sum_congr rfl fun k hk => by
      rw [ih (T.erase k) (by rw [card_erase_of_mem hk]; omega), mul_sum], sum_sigma']
    refine sum_bij' (fun z _ => Function.update z.2 a z.1)
      (fun f _ => ⟨f a, Function.update f a (g a)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, f⟩ h
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
      obtain ⟨hk, h1, h2, h3⟩ := h
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · rw [mem_insert, not_or] at hi
        rw [Function.update_of_ne hi.1, h1 i hi.2]
      · rcases mem_insert.mp hi with rfl | hi
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (hne i hi)]
          exact mem_of_mem_erase (h2 i hi)
      · rw [coe_insert]
        refine (Set.injOn_insert (by exact_mod_cast ha)).mpr ⟨fun x hx y hy e => ?_, ?_⟩
        · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne y hy)] at e
          exact h3 hx hy e
        · rintro ⟨x, hx, e⟩
          rw [Function.update_self, Function.update_of_ne (hne x hx)] at e
          exact (mem_erase.mp (h2 x hx)).1 e
    · intro f h
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h2 a (mem_insert_self a S), fun i hi => ?_, fun i hi => ?_, fun x hx y hy e => ?_⟩
      · by_cases h : i = a
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]
          exact h1 i (by simp [h, hi])
      · rw [Function.update_of_ne (hne i hi)]
        refine mem_erase.mpr ⟨fun e => hne i hi ?_, h2 i (mem_insert_of_mem hi)⟩
        exact h3 (by simp [hi]) (by simp) e
      · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne y hy)] at e
        exact h3 (mem_insert_of_mem hx) (mem_insert_of_mem hy) e
    · rintro ⟨k, f⟩ h
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
      have := h.2.1 a ha
      simp [← this]
    · intro f _
      simp
    · rintro ⟨k, f⟩ _
      simp only
      rw [prod_insert ha, Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (hne i hi)]

/-- `m` on all rows and columns. -/
theorem m_univ [Fintype ι] [Fintype κ] (h : Fintype.card ι = Fintype.card κ) (w : ι → κ → ℝ) :
    m w (fun _ => 0) (fun _ => 0) univ univ =
      ∑ f ∈ univ.filter (fun f : ι → κ => Function.Injective f), ∏ i, w i (f i) := by
  have g : ι → κ := (Fintype.equivOfCardEq h)
  rw [m_eq_sum w g univ univ (by rw [card_univ, card_univ, h])]
  refine sum_congr ?_ fun _ _ => rfl
  ext f
  simp [Set.injOn_univ]

end RegularPieces
