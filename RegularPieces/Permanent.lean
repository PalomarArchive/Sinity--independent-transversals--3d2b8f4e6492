module

public import RegularPieces.Contract

@[expose] public section

/-!
# A lower bound for the permanent that keeps one row intact

`row_intact`: let `p` be doubly stochastic and `w` nonnegative, positive where `p` is. For any row
`R`, the permanent of `w` (written as `m w 0 0 univ univ`) is at least the product of `(w / p) ^ p`
over all entries and of `(1 - p) ^ (1 - p)` over the entries outside `R`.

The method is that of Gurvits and of Anari and Oveis Gharan (arXiv 1702.02937, Theorem 4.2), stopped
before the last row. Here the entries are contracted one at a time, and stability is replaced by
`opp`.
-/

noncomputable section
open Classical Finset
namespace RegularPieces

variable {ι κ : Type*}

/-- `m` is affine in one row weight and one column weight. -/
theorem m_affine {w : ι → κ → ℝ} {α : ι → ℝ} {β : κ → ℝ} {S : Finset ι} {T : Finset κ}
    {i : ι} {j : κ}
    (hi : i ∈ S) (hj : j ∈ T) (X Y : ℝ) :
    m w (fun i' => α i' + if i' = i then X else 0) (fun j' => β j' + if j' = j then Y else 0) S T =
      m w α β S T + m w α β (S.erase i) T * X + m w α β S (T.erase j) * Y +
        m w α β (S.erase i) (T.erase j) * (X * Y) := by
  have h1 : ∀ (β : κ → ℝ) (T : Finset κ), m w (fun i' => α i' + if i' = i then X else 0) β S T =
      m w α β S T + X * m w α β (S.erase i) T := by
    intro β T
    have hc : ∀ T, m w (fun i' => α i' + if i' = i then X else 0) β (S.erase i) T =
        m w α β (S.erase i) T := fun T => m_congr _ T (fun _ _ _ _ => rfl)
          (fun i' hi' => by simp [(mem_erase.mp hi').1]) fun _ _ => rfl
    rw [m_row hi, m_row (α := α) hi]
    simp only [hc, ite_true]
    ring
  have h2 : ∀ (S : Finset ι), m w α (fun j' => β j' + if j' = j then Y else 0) S T =
      m w α β S T + Y * m w α β S (T.erase j) := by
    intro S
    have hc : ∀ S, m w α (fun j' => β j' + if j' = j then Y else 0) S (T.erase j) =
        m w α β S (T.erase j) := fun S => m_congr S _ (fun _ _ _ _ => rfl) (fun _ _ => rfl)
          fun j' hj' => by simp [(mem_erase.mp hj').1]
    rw [m_col S hj, m_col (β := β) S hj]
    simp only [hc, ite_true]
    ring
  rw [h1, h2, h2]
  ring

/-- Adding weight to one edge. -/
theorem m_add_edge {w : ι → κ → ℝ} {α : ι → ℝ} {β : κ → ℝ} {S : Finset ι} {T : Finset κ}
    {i : ι} {j : κ}
    (hi : i ∈ S) (hj : j ∈ T) (X : ℝ) :
    m (fun i' j' => w i' j' + if i' = i ∧ j' = j then X else 0) α β S T =
      m w α β S T + X * m w α β (S.erase i) (T.erase j) := by
  have hc : ∀ T, m (fun i' j' => w i' j' + if i' = i ∧ j' = j then X else 0) α β (S.erase i) T =
      m w α β (S.erase i) T := fun T => m_congr _ T
        (fun i' hi' j' _ => by simp [(mem_erase.mp hi').1]) (fun _ _ => rfl) fun _ _ => rfl
  rw [m_row hi, m_row (w := w) hi]
  simp only [hc, true_and, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', hj, ite_true]
  ring

theorem m_zero_edges (α : ι → ℝ) (β : κ → ℝ) (S : Finset ι) (T : Finset κ) :
    m (fun _ _ => 0) α β S T = (∏ i ∈ S, α i) * ∏ j ∈ T, β j := by
  induction S using Finset.induction_on with
  | empty => simp [m_empty]
  | insert a S ha ih => simp [m_insert ha, ih, prod_insert ha, mul_assoc]

variable [Fintype ι] [Fintype κ]

/-- The polynomial after contracting the edges `F`. -/
def Z (w : ι → κ → ℝ) (F : Finset (ι × κ)) (x y : ι → κ → ℝ) : ℝ :=
  m (fun i j => if (i, j) ∈ F then w i j else 0) (fun i => ∑ j, if (i, j) ∈ F then 0 else x i j)
    (fun j => ∑ i, if (i, j) ∈ F then 0 else y i j) univ univ

/-- The factor gained by contracting an edge. -/
def fac (w p : ℝ) : ℝ := w ^ p * (p ^ p * (1 - p) ^ (1 - p))

/-- The start: weighted arithmetic and geometric means. -/
theorem amgm {σ : Type*} (s : Finset σ) (p x : σ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h1 : ∑ i ∈ s, p i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) : ∏ i ∈ s, (x i / p i) ^ p i ≤ ∑ i ∈ s, x i := by
  refine (Real.geom_mean_le_arith_mean_weighted s p (fun i => x i / p i) hp h1
    fun i hi => div_nonneg (hx i hi) (hp i hi)).trans (sum_le_sum fun i hi => ?_)
  rcases (hp i hi).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hx i hi
  · rw [mul_div_cancel₀ _ h.ne']

theorem div_rpow_self {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) : (x / p) ^ p = x ^ p * (p ^ p)⁻¹ := by
  rw [Real.div_rpow hx hp, div_eq_mul_inv]

theorem rpow_self_pos {p : ℝ} (hp : 0 ≤ p) : 0 < p ^ p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, Real.rpow_zero]
    exact one_pos
  · exact Real.rpow_pos_of_pos h _

variable {w p : ι → κ → ℝ}

/-- **All contractions of a set of edges.** -/
theorem capacity (hp : ∀ i j, 0 ≤ p i j) (hr : ∀ i, ∑ j, p i j = 1) (hc : ∀ j, ∑ i, p i j = 1)
    (hw : ∀ i j, 0 ≤ w i j) (hwp : ∀ i j, 0 < p i j → 0 < w i j) (F : Finset (ι × κ)) :
    ∀ x y : ι → κ → ℝ, (∀ i j, 0 ≤ x i j) → (∀ i j, 0 ≤ y i j) →
      (∀ i j, 0 < p i j → 0 < x i j) → (∀ i j, 0 < p i j → 0 < y i j) →
      (∏ e : ι × κ, ((p e.1 e.2 ^ p e.1 e.2)⁻¹ * (p e.1 e.2 ^ p e.1 e.2)⁻¹)) *
        (∏ e ∈ F, fac (w e.1 e.2) (p e.1 e.2)) *
        ∏ e ∈ univ \ F, (x e.1 e.2 * y e.1 e.2) ^ p e.1 e.2 ≤ Z w F x y := by
  have hp1 : ∀ i j, p i j ≤ 1 := fun i j =>
    (single_le_sum (f := fun j => p i j) (fun j _ => hp i j) (mem_univ j)).trans_eq (hr i)
  induction F using Finset.induction_on with
  | empty =>
    intro x y hx hy _ _
    have h1 := prod_le_prod₀ (s := (univ : Finset ι)) (fun i _ => prod_nonneg fun j _ =>
      Real.rpow_nonneg (div_nonneg (hx i j) (hp i j)) _) fun i _ =>
        amgm univ (p i) (x i) (fun j _ => hp i j) (hr i) fun j _ => hx i j
    have h2 := prod_le_prod₀ (s := (univ : Finset κ)) (fun j _ => prod_nonneg fun i _ =>
      Real.rpow_nonneg (div_nonneg (hy i j) (hp i j)) _) fun j _ =>
        amgm univ (fun i => p i j) (fun i => y i j) (fun i _ => hp i j) (hc j) fun i _ => hy i j
    have h3 := mul_le_mul h1 h2 (prod_nonneg fun j _ => prod_nonneg fun i _ =>
      Real.rpow_nonneg (div_nonneg (hy i j) (hp i j)) _)
        (prod_nonneg fun i _ => sum_nonneg fun j _ => hx i j)
    simp only [Z, notMem_empty, ite_false, m_zero_edges, prod_empty, mul_one, sdiff_empty]
    refine le_trans (le_of_eq ?_) h3
    rw [prod_comm (s := (univ : Finset κ)), ← Fintype.prod_prod_type', ← Fintype.prod_prod_type',
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    rw [div_rpow_self (hx _ _) (hp _ _), div_rpow_self (hy _ _) (hp _ _),
      Real.mul_rpow (hx _ _) (hy _ _)]
    ring
  | insert e F he ih =>
    intro x y hx hy hx' hy'
    obtain ⟨i, j⟩ := e
    set α : ι → ℝ := fun i' => ∑ j', if (i', j') ∈ insert (i, j) F then 0 else x i' j' with hα
    set β : κ → ℝ := fun j' => ∑ i', if (i', j') ∈ insert (i, j) F then 0 else y i' j' with hβ
    set v : ι → κ → ℝ := fun i' j' => if (i', j') ∈ F then w i' j' else 0 with hv
    have hα0 : ∀ i', 0 ≤ α i' := fun i' => sum_nonneg fun j' _ => by split_ifs <;> simp [hx]
    have hβ0 : ∀ j', 0 ≤ β j' := fun j' => sum_nonneg fun i' _ => by split_ifs <;> simp [hy]
    have hv0 : ∀ i' j', 0 ≤ v i' j' := fun i' j' => by simp only [hv]; split_ifs <;> simp [hw]
    have hZ : Z w (insert (i, j) F) x y =
        m v α β univ univ + w i j * m v α β (univ.erase i) (univ.erase j) := by
      rw [← m_add_edge (mem_univ i) (mem_univ j)]
      unfold Z
      refine m_congr _ _ (fun i' _ j' _ => ?_) (fun _ _ => rfl) fun _ _ => rfl
      by_cases h : i' = i ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := h
        simp [hv, he]
      · have : (i', j') ≠ (i, j) := fun e => h (by simpa using e)
        simp [hv, mem_insert, h, this]
    -- the polynomial before the contraction
    have hF : ∀ X Y : ℝ, Z w F (fun i' j' => if (i', j') = (i, j) then X else x i' j')
        (fun i' j' => if (i', j') = (i, j) then Y else y i' j') =
        m v α β univ univ + m v α β (univ.erase i) univ * X + m v α β univ (univ.erase j) * Y +
          m v α β (univ.erase i) (univ.erase j) * (X * Y) := by
      intro X Y
      rw [← m_affine (mem_univ i) (mem_univ j)]
      unfold Z
      refine m_congr _ _ (fun _ _ _ _ => rfl) (fun i' _ => ?_) fun j' _ => ?_
      · have : (if i' = i then X else 0) = ∑ j', if (i', j') = (i, j) then X else 0 := by
          by_cases h : i' = i <;> simp [h]
        rw [this, hα, ← sum_add_distrib]
        refine sum_congr rfl fun j' _ => ?_
        by_cases h : (i', j') = (i, j)
        · simp [h, he]
        · simp [mem_insert, h]
      · have : (if j' = j then Y else 0) = ∑ i', if (i', j') = (i, j) then Y else 0 := by
          by_cases h : j' = j <;> simp [h]
        rw [this, hβ, ← sum_add_distrib]
        refine sum_congr rfl fun i' _ => ?_
        by_cases h : (i', j') = (i, j)
        · simp [h, he]
        · simp [mem_insert, h]
    have hsd : univ \ F = insert (i, j) (univ \ insert (i, j) F) := by
      ext e
      by_cases h : e = (i, j) <;> simp [h, he]
    have hne : (i, j) ∉ univ \ insert (i, j) F := by simp
    have cap : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (0 < p i j → 0 < X) → (0 < p i j → 0 < Y) →
        ((∏ e : ι × κ, ((p e.1 e.2 ^ p e.1 e.2)⁻¹ * (p e.1 e.2 ^ p e.1 e.2)⁻¹)) *
        (∏ e ∈ F, fac (w e.1 e.2) (p e.1 e.2)) *
        ∏ e ∈ univ \ insert (i, j) F, (x e.1 e.2 * y e.1 e.2) ^ p e.1 e.2) * (X * Y) ^ p i j ≤
        m v α β univ univ + m v α β (univ.erase i) univ * X + m v α β univ (univ.erase j) * Y +
          m v α β (univ.erase i) (univ.erase j) * (X * Y) := by
      intro X Y hX hY hX' hY'
      rw [← hF]
      have hcase : ∀ (V : ℝ) (z : ι → κ → ℝ) (P : ℝ → ι → κ → Prop), P V i j →
          (∀ i' j', P (z i' j') i' j') →
            ∀ i' j', P (if (i', j') = (i, j) then V else z i' j') i' j' := by
        intro V z P h1 h2 i' j'
        by_cases h : (i', j') = (i, j)
        · obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := by simpa using h
          simpa using h1
        · simpa [h] using h2 i' j'
      refine le_trans (le_of_eq ?_) (ih _ _
        (hcase X x (fun V _ _ => 0 ≤ V) hX hx) (hcase Y y (fun V _ _ => 0 ≤ V) hY hy)
        (hcase X x (fun V i j => 0 < p i j → 0 < V) hX' hx')
        (hcase Y y (fun V i j => 0 < p i j → 0 < V) hY' hy'))
      rw [hsd, prod_insert hne, mul_assoc, mul_comm (∏ e ∈ univ \ insert (i, j) F, _)]
      congr 2
      · simp
      · refine prod_congr rfl fun e he' => ?_
        have : (e.1, e.2) ≠ (i, j) := fun h => hne (h ▸ he')
        simp only [this, ite_false]
    have hK : 0 < ((∏ e : ι × κ, ((p e.1 e.2 ^ p e.1 e.2)⁻¹ * (p e.1 e.2 ^ p e.1 e.2)⁻¹)) *
        (∏ e ∈ F, fac (w e.1 e.2) (p e.1 e.2)) *
        ∏ e ∈ univ \ insert (i, j) F, (x e.1 e.2 * y e.1 e.2) ^ p e.1 e.2) := by
      have pw : ∀ (z : ℝ) (i : ι) (j : κ), (0 < p i j → 0 < z) → 0 < z ^ p i j := by
        intro z i j h
        rcases (hp i j).eq_or_lt with h' | h'
        · rw [← h', Real.rpow_zero]
          exact one_pos
        · exact Real.rpow_pos_of_pos (h h') _
      refine mul_pos (mul_pos (prod_pos fun e _ => ?_) (prod_pos fun e _ => ?_))
        (prod_pos fun e _ => pw _ _ _ fun h => mul_pos (hx' _ _ h) (hy' _ _ h))
      · have := inv_pos.mpr (rpow_self_pos (hp e.1 e.2))
        positivity
      · exact mul_pos (pw _ _ _ (hwp _ _)) (mul_pos (rpow_self_pos (hp _ _))
          (rpow_self_pos (sub_nonneg.mpr (hp1 _ _))))
    rw [prod_insert he, hZ]
    set K := ((∏ e : ι × κ, ((p e.1 e.2 ^ p e.1 e.2)⁻¹ * (p e.1 e.2 ^ p e.1 e.2)⁻¹)) *
        (∏ e ∈ F, fac (w e.1 e.2) (p e.1 e.2)) *
        ∏ e ∈ univ \ insert (i, j) F, (x e.1 e.2 * y e.1 e.2) ^ p e.1 e.2) with hKdef
    refine le_trans (le_of_eq (b := K * fac (w i j) (p i j)) (by rw [hKdef]; ring)) ?_
    have n0 := m_nonneg hv0 hα0 hβ0
    rcases (hp i j).eq_or_lt with h | h
    · have := cap 0 0 le_rfl le_rfl (fun h' => absurd h' (by rw [← h]; exact lt_irrefl _))
        (fun h' => absurd h' (by rw [← h]; exact lt_irrefl _))
      rw [← h] at this
      simp only [Real.rpow_zero, mul_zero, add_zero, mul_one] at this
      have h2 := mul_nonneg (hw i j) (n0 (univ.erase i) (univ.erase j))
      simp only [fac, ← h, Real.rpow_zero, sub_zero, Real.rpow_one, mul_one]
      linarith
    · exact contract (n0 _ _) (n0 _ _) (n0 _ _) (n0 _ _) hK h (hp1 i j) (hwp i j h)
        (by
          have := opp hv0 hα0 hβ0 (mem_univ i) (mem_univ j)
          linarith)
        fun X Y hX hY => cap X Y hX.le hY.le (fun _ => hX) fun _ => hY

/-- **The permanent bound with row `R` intact.** -/
theorem row_intact (hcard : Fintype.card ι = Fintype.card κ)
    (hp : ∀ i j, 0 ≤ p i j) (hr : ∀ i, ∑ j, p i j = 1) (hc : ∀ j, ∑ i, p i j = 1)
    (hw : ∀ i j, 0 ≤ w i j) (hwp : ∀ i j, 0 < p i j → 0 < w i j) (R : ι) :
    (∏ i, ∏ j, (w i j / p i j) ^ p i j) * ∏ i ∈ univ.erase R, ∏ j, (1 - p i j) ^ (1 - p i j) ≤
      m w (fun _ => 0) (fun _ => 0) univ univ := by
  let F : Finset (ι × κ) := (univ.erase R) ×ˢ univ
  have hFm : ∀ i j, (i, j) ∈ F ↔ i ≠ R := fun i j => by simp [F]
  let B : κ → ℝ := fun j => m w (fun _ => 0) (fun _ => 0) (univ.erase R) (univ.erase j)
  have hB : ∀ j, 0 ≤ B j := fun j => m_nonneg hw (fun _ => le_rfl) (fun _ => le_rfl) _ _
  set A : ℝ := (∏ e : ι × κ, ((p e.1 e.2 ^ p e.1 e.2)⁻¹ * (p e.1 e.2 ^ p e.1 e.2)⁻¹)) *
    (∏ e ∈ F, fac (w e.1 e.2) (p e.1 e.2)) with hA
  -- everything outside the row is contracted
  have hZ : ∀ x y : ι → κ → ℝ, Z w F x y = (∑ j, x R j) * ∑ j, y R j * B j := by
    intro x y
    unfold Z
    rw [m_row (mem_univ R)]
    have h0 : ∑ k,
        (if (R, k) ∈ F then w R k else 0) * m (fun i j => if (i, j) ∈ F then w i j else 0)
        (fun i => ∑ j, if (i, j) ∈ F then 0 else x i j)
        (fun j => ∑ i, if (i, j) ∈ F then 0 else y i j) (univ.erase R) (univ.erase k) = 0 :=
      sum_eq_zero fun k _ => by rw [ite_eq_right (by simp [hFm]), zero_mul]
    rw [h0, add_zero]
    congr 1
    · exact sum_congr rfl fun j _ => ite_eq_right (by simp [hFm])
    · rw [m_congr (w' := w) (α' := fun _ => 0) (β' := fun j => y R j) (univ.erase R) univ
        (fun i hi j _ => ite_eq_left ((hFm i j).mpr (mem_erase.mp hi).1))
        (fun i hi => sum_eq_zero fun j _ => ite_eq_left ((hFm i j).mpr (mem_erase.mp hi).1))
        (fun j _ => by
          rw [sum_eq_single R (fun i _ hi => ite_eq_left ((hFm i j).mpr hi)) (by simp)]
          exact ite_eq_right (by simp [hFm])),
        m_one_left _ _ (by
          rw [card_erase_of_mem (mem_univ R), card_univ, card_univ, ← hcard]
          have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨R⟩
          omega)]
  have hFc : ∀ f : ι × κ → ℝ, ∏ e ∈ univ \ F, f e = ∏ j, f (R, j) := by
    intro f
    have : univ \ F = ({R} : Finset ι) ×ˢ (univ : Finset κ) := by
      ext ⟨i, j⟩
      simp [hFm, eq_comm]
    rw [this, prod_product, prod_singleton]
  have cap := capacity hp hr hc hw hwp F
  have hA0 : 0 ≤ A := by
    refine mul_nonneg (prod_nonneg fun e _ => ?_) (prod_nonneg fun e _ => ?_)
    · have := inv_pos.mpr (rpow_self_pos (hp e.1 e.2))
      positivity
    · exact mul_nonneg (Real.rpow_nonneg (hw _ _) _) (mul_nonneg (Real.rpow_nonneg (hp _ _) _)
        (Real.rpow_nonneg (sub_nonneg.mpr ((single_le_sum (f := fun j => p e.1 j)
          (fun j _ => hp e.1 j) (mem_univ e.2)).trans_eq (hr e.1))) _))
  -- the last row
  have key : ∀ ε : ℝ, 0 < ε → A * ∏ j, (w R j * p R j) ^ p R j ≤ ∑ j, w R j * (B j + ε) := by
    intro ε hε
    have h1 := cap p (fun i j => p i j / (B j + ε)) hp
      (fun i j => div_nonneg (hp i j) (by linarith [hB j])) (fun _ _ h => h)
      (fun i j h => div_pos h (by linarith [hB j]))
    rw [hZ, hr, one_mul, hFc] at h1
    have h2 : ∑ j, p R j / (B j + ε) * B j ≤ 1 := by
      rw [← hr R]
      refine sum_le_sum fun j _ => ?_
      have hj : 0 < B j + ε := by linarith [hB j]
      rw [div_mul_eq_mul_div, div_le_iff₀ hj]
      exact mul_le_mul_of_nonneg_left (by linarith) (hp R j)
    have h3 := amgm univ (p R) (fun j => w R j * (B j + ε)) (fun j _ => hp R j) (hr R)
      fun j _ => mul_nonneg (hw R j) (by linarith [hB j])
    refine le_trans ?_ h3
    have h4 : ∏ j, (w R j * p R j) ^ p R j = (∏ j, (p R j * (p R j / (B j + ε))) ^ p R j) *
        ∏ j, (w R j * (B j + ε) / p R j) ^ p R j := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      have hj : 0 < B j + ε := by linarith [hB j]
      rw [← Real.mul_rpow (mul_nonneg (hp R j) (div_nonneg (hp R j) hj.le))
        (div_nonneg (mul_nonneg (hw R j) hj.le) (hp R j))]
      rcases (hp R j).eq_or_lt with h | h
      · rw [← h, Real.rpow_zero, Real.rpow_zero]
      · congr 1
        field_simp
    rw [h4, ← mul_assoc]
    refine mul_le_of_le_one_left (prod_nonneg fun j _ => Real.rpow_nonneg
      (div_nonneg (mul_nonneg (hw R j) (by linarith [hB j])) (hp R j)) _) (h1.trans h2)
  have key' : A * ∏ j, (w R j * p R j) ^ p R j ≤ ∑ j, w R j * B j := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hs : 0 ≤ ∑ j, w R j := sum_nonneg fun j _ => hw R j
    refine (key (ε / (∑ j, w R j + 1)) (by positivity)).trans ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    have : (∑ j, w R j) * (ε / (∑ j, w R j + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  rw [m_row (mem_univ R), zero_mul, zero_add]
  refine le_trans (le_of_eq ?_) key'
  -- collecting the factors
  have hF2 : ∀ f : ι → κ → ℝ, ∏ e ∈ F, f e.1 e.2 = ∏ i ∈ univ.erase R, ∏ j, f i j := fun f => by
    rw [prod_product]
  rw [hA, hF2 fun i j => fac (w i j) (p i j), Fintype.prod_prod_type,
    ← mul_prod_erase univ _ (mem_univ R),
    ← mul_prod_erase univ (fun i => ∏ j, ((p i j ^ p i j)⁻¹ * (p i j ^ p i j)⁻¹)) (mem_univ R)]
  have e1 : ∏ j, (w R j / p R j) ^ p R j =
      (∏ j, ((p R j ^ p R j)⁻¹ * (p R j ^ p R j)⁻¹)) * ∏ j, (w R j * p R j) ^ p R j := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := (rpow_self_pos (hp R j)).ne'
    rw [div_rpow_self (hw _ _) (hp _ _), Real.mul_rpow (hw _ _) (hp _ _)]
    field_simp
  have e2 : (∏ i ∈ univ.erase R, ∏ j, (w i j / p i j) ^ p i j) *
      ∏ i ∈ univ.erase R, ∏ j, (1 - p i j) ^ (1 - p i j) =
      (∏ i ∈ univ.erase R, ∏ j, ((p i j ^ p i j)⁻¹ * (p i j ^ p i j)⁻¹)) *
        ∏ i ∈ univ.erase R, ∏ j, fac (w i j) (p i j) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := (rpow_self_pos (hp i j)).ne'
    rw [div_rpow_self (hw _ _) (hp _ _), fac]
    field_simp
  rw [e1, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  congr 1
  linear_combination (∏ j, (w R j * p R j) ^ p R j) * e2

end RegularPieces
