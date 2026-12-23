module

public import RegularPieces.Logs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
# The random mapping estimate

Each row `i` independently picks a target `x i` with probabilities `q i ·`; every row is hit with
total probability at most two. `mapping` bounds the mean of the product of the vertex functions from
below by the product of `exp (U (p i))`, where `p i` is the probability that row `i` picks another
row.
-/

noncomputable section
open Classical Finset
namespace RegularPieces

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean of `F` for independent `x i` with weights `μ i`. -/
def E (μ : ι → κ → ℝ) (F : (ι → κ) → ℝ) : ℝ := ∑ x : ι → κ, (∏ i, μ i (x i)) * F x

variable {μ : ι → κ → ℝ}

theorem E_one (h1 : ∀ i, ∑ b, μ i b = 1) : E μ (fun _ => 1) = 1 := by
  simp only [E, mul_one]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [h1]

theorem E_add (F G : (ι → κ) → ℝ) : E μ (fun x => F x + G x) = E μ F + E μ G := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sum {σ : Type*} (s : Finset σ) (F : σ → (ι → κ) → ℝ) :
    E μ (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, E μ (F a) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem E_mul (c : ℝ) (F : (ι → κ) → ℝ) : E μ (fun x => c * F x) = c * E μ F := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem E_mono (h0 : ∀ i b, 0 ≤ μ i b) {F G : (ι → κ) → ℝ} (h : ∀ x, F x ≤ G x) : E μ F ≤ E μ G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun i _ => h0 i _)

/-- Choosing one coordinate again. -/
theorem E_resample (h1 : ∀ i, ∑ b, μ i b = 1) (a : ι) (F : (ι → κ) → ℝ) :
    E μ F = E μ (fun x => ∑ b, μ a b * F (Function.update x a b)) := by
  let e : ((ι → κ) × κ) → ((ι → κ) × κ) := fun z => (Function.update z.1 a z.2, z.1 a)
  have he : Function.Involutive e := by
    rintro ⟨x, b⟩
    simp [e]
  have hw : ∀ (x : ι → κ) (b : κ), (∏ i, μ i (Function.update x a b i)) * μ a (x a) =
      (∏ i, μ i (x i)) * μ a b := by
    intro x b
    rw [← mul_prod_erase univ _ (mem_univ a),
      ← mul_prod_erase univ (fun i => μ i (x i)) (mem_univ a)]
    have : ∏ i ∈ univ.erase a, μ i (Function.update x a b i) = ∏ i ∈ univ.erase a, μ i (x i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [this, Function.update_self]
    ring
  have h2 : E μ F = ∑ z : (ι → κ) × κ, (∏ i, μ i (z.1 i)) * μ a z.2 * F z.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only
    rw [← sum_mul, ← mul_sum, h1, mul_one]
  rw [h2, ← Equiv.sum_comp he.toPerm, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  change (∏ i, μ i (Function.update x a b i)) * μ a (x a) * F (Function.update x a b) = _
  rw [hw]
  ring

/-- One coordinate is independent of the others. -/
theorem E_indep (h1 : ∀ i, ∑ b, μ i b = 1) (a : ι) (h : κ → ℝ) (G : (ι → κ) → ℝ)
    (hG : ∀ x b, G (Function.update x a b) = G x) :
    E μ (fun x => h (x a) * G x) = (∑ b, μ a b * h b) * E μ G := by
  rw [E_resample h1 a, ← E_mul]
  congr 1
  funext x
  simp only [Function.update_self, hG, sum_mul]
  exact sum_congr rfl fun b _ => by ring

/-- The number of coordinates in `A` that hit `k`. -/
def hits (A : Finset ι) (k : κ) (x : ι → κ) : ℕ := (A.filter fun i => x i = k).card

omit [Fintype ι] [Fintype κ] in
theorem hits_update {A : Finset ι} {a : ι} (ha : a ∉ A) (k b : κ) (x : ι → κ) :
    hits A k (Function.update x a b) = hits A k x := by
  unfold hits
  congr 1
  refine filter_congr fun i hi => ?_
  have hne : i ≠ a := fun e => ha (e ▸ hi)
  rw [Function.update_of_ne hne]

/-- **A concave polynomial of the number of hits.** -/
theorem E_fall (h0 : ∀ i b, 0 ≤ μ i b) (h1 : ∀ i, ∑ b, μ i b = 1) (k : κ) (A : Finset ι) :
    ∀ q : Polynomial ℝ, Conc q → q.eval (∑ i ∈ A, μ i k) ≤ E μ (fun x => fall q (hits A k x)) := by
  induction A using Finset.induction_on with
  | empty =>
    intro q _
    have h := E_mul (μ := μ) (q.eval 0) (fun _ => 1)
    rw [E_one h1, mul_one] at h
    simp only [sum_empty, hits, filter_empty, card_empty, fall_zero]
    exact h.ge
  | insert a A ha ih =>
    intro q hq
    have hr1 : μ a k ≤ 1 := (single_le_sum (fun b _ => h0 a b) (mem_univ k)).trans_eq (h1 a)
    rw [sum_insert ha, add_comm]
    refine (hq.step (sum_nonneg fun i _ => h0 i k) (h0 a k)).trans
      ((ih _ (hq.shift (h0 a k) hr1)).trans (le_of_eq ?_))
    rw [E_resample h1 a (fun x => fall q (hits (insert a A) k x))]
    congr 1
    funext x
    rw [fall_shift]
    have hh : ∀ b, hits (insert a A) k (Function.update x a b) =
        if b = k then hits A k x + 1 else hits A k x := by
      intro b
      have := hits_update ha k b x
      unfold hits at this ⊢
      rw [filter_insert, Function.update_self]
      split_ifs with hb
      · rw [card_insert_of_notMem (fun h => ha (mem_filter.mp h).1), this]
      · exact this
    have h2 := h1 a
    rw [← add_sum_erase univ _ (mem_univ k)] at h2 ⊢
    have h3 : ∑ b ∈ univ.erase k, μ a b * fall q (hits (insert a A) k (Function.update x a b)) =
        (∑ b ∈ univ.erase k, μ a b) * fall q (hits A k x) := by
      rw [sum_mul]
      exact sum_congr rfl fun b hb => by rw [hh, ite_eq_right (mem_erase.mp hb).1]
    rw [h3, hh, ite_eq_left rfl]
    have h4 : ∑ b ∈ univ.erase k, μ a b = 1 - μ a k := by linarith
    rw [h4]
    ring

/-- Jensen's inequality for the exponential function. -/
theorem exp_E_le (h0 : ∀ i b, 0 ≤ μ i b) (h1 : ∀ i, ∑ b, μ i b = 1) (F : (ι → κ) → ℝ) :
    Real.exp (E μ F) ≤ E μ (fun x => Real.exp (F x)) := by
  have h := convexOn_exp.map_sum_le (t := univ) (w := fun x : ι → κ => ∏ i, μ i (x i)) (p := F)
    (fun x _ => prod_nonneg fun i _ => h0 i _) (by have := E_one h1; simpa [E] using this)
    fun _ _ => Set.mem_univ _
  simpa [E, smul_eq_mul] using h

/-- The logarithm of the factor of row `k`. -/
def vert (k : ι) (x : ι → ι) : ℝ :=
  if x k = k then f0 (hits (univ.erase k) k x) else f1 (hits (univ.erase k) k x)

variable {q : ι → ι → ℝ}

theorem mapping (h0 : ∀ i k, 0 ≤ q i k) (h1 : ∀ i, ∑ k, q i k = 1) (h2 : ∀ k, ∑ i, q i k ≤ 2) :
    Real.exp (∑ i, U (1 - q i i)) ≤ E q (fun x => Real.exp (∑ k, vert k x)) := by
  set p : ι → ℝ := fun i => 1 - q i i with hp
  have hq1 : ∀ i, q i i ≤ 1 := fun i =>
    (single_le_sum (fun b _ => h0 i b) (mem_univ i)).trans_eq (h1 i)
  have p0 : ∀ i, 0 ≤ p i := fun i => sub_nonneg.mpr (hq1 i)
  have p1 : ∀ i, p i ≤ 1 := fun i => by have := h0 i i; simp only [hp]; linarith
  have hpo : ∀ i, ∑ k ∈ univ.erase i, q i k = p i := fun i => by
    have := h1 i
    rw [← add_sum_erase univ _ (mem_univ i)] at this
    simp only [hp]
    linarith
  set z : ι → ℝ := fun i => 1 + 3 / 10 * p i with hz
  have z0 : ∀ i, 0 < z i := fun i => by have := p0 i; simp only [hz]; linarith
  -- the tilted weights
  set τ : ι → ι → ℝ := fun i k => if k = i then 1 else 13 / 10 with hτ
  have τ0 : ∀ i k, 0 < τ i k := fun i k => by simp only [hτ]; split_ifs <;> norm_num
  set ν : ι → ι → ℝ := fun i k => q i k * τ i k / z i with hν
  have ν0 : ∀ i k, 0 ≤ ν i k := fun i k => div_nonneg (mul_nonneg (h0 i k) (τ0 i k).le) (z0 i).le
  have νo : ∀ i k, k ≠ i → ν i k = 13 / 10 * q i k / z i := fun i k h => by
    simp only [hν, hτ, ite_eq_right h]; ring
  have νs : ∀ i, ν i i = (1 - p i) / z i := fun i => by simp [hν, hτ, hp]
  have νp : ∀ i, ∑ k ∈ univ.erase i, ν i k = 13 / 10 * p i / z i := fun i => by
    rw [sum_congr rfl fun k hk => νo i k (mem_erase.mp hk).1, ← sum_div, ← mul_sum, hpo]
  have ν1 : ∀ i, ∑ k, ν i k = 1 := fun i => by
    rw [← add_sum_erase univ _ (mem_univ i), νp, νs, ← add_div, div_eq_one_iff_eq (z0 i).ne']
    simp only [hz]
    ring
  -- the mean of a function that only sees whether a row keeps its partner
  have two : ∀ (i : ι) (a b : ℝ), ∑ k, ν i k * (if k = i then a else b) =
      ((1 - p i) * a + 13 / 10 * p i * b) / z i := fun i a b => by
    rw [← add_sum_erase univ _ (mem_univ i), ite_eq_left rfl,
      sum_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.mp hk).1], ← sum_mul, νp, νs]
    ring
  -- change of weights
  have change : E q (fun x => Real.exp (∑ k, vert k x)) = E ν (fun x =>
      Real.exp (∑ i, (Real.log (z i) - Real.log (τ i (x i)) + vert i x))) := by
    refine sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [sum_add_distrib, Real.exp_add, ← mul_assoc,
      Real.exp_sum univ (fun i => Real.log (z i) - Real.log (τ i (x i))), ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [Real.exp_sub, Real.exp_log (z0 i), Real.exp_log (τ0 _ _)]
    have := (z0 i).ne'
    have := (τ0 i (x i)).ne'
    simp only [hν]
    field_simp
  rw [change]
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_E_le ν0 ν1 _)
  rw [E_sum]
  -- one row
  set v : ι → ℝ := fun k => ∑ i ∈ univ.erase k, q i k with hv
  set w : ι → ℝ := fun k => ∑ i ∈ univ.erase k, ν i k with hw
  have row : ∀ k,
      U (p k) + (1403 / 5000 * (w k - 13 / 10 * p k / z k) + 631 / 10000 * (v k - p k)) ≤
      E ν (fun x => Real.log (z k) - Real.log (τ k (x k)) + vert k x) := by
    intro k
    have e1 : E ν (fun x => Real.log (z k) - Real.log (τ k (x k))) =
        Real.log (z k) - 13 / 10 * p k / z k * Real.log (13 / 10) := by
      have := E_indep ν1 k (fun b => Real.log (z k) - Real.log (τ k b)) (fun _ => 1) fun _ _ => rfl
      simp only [mul_one] at this
      rw [this, E_one ν1, mul_one]
      have e : ∀ b, Real.log (z k) - Real.log (τ k b) =
          if b = k then Real.log (z k) else Real.log (z k) - Real.log (13 / 10) := fun b => by
        by_cases h : b = k <;> simp [hτ, h]
      simp only [e]
      rw [two]
      have := (z0 k).ne'
      field_simp
      simp only [hz]
      ring
    have e2 : E ν (vert k) = ((1 - p k) * E ν (fun x => f0 (hits (univ.erase k) k x)) +
        13 / 10 * p k * E ν (fun x => f1 (hits (univ.erase k) k x))) / z k := by
      have hu : ∀ (x : ι → ι) b, hits (univ.erase k) k (Function.update x k b) =
          hits (univ.erase k) k x := fun x b => hits_update (notMem_erase k univ) k b x
      have s : E ν (vert k) =
          E ν (fun x => (if x k = k then 1 else 0) * f0 (hits (univ.erase k) k x) +
          (if x k = k then 0 else 1) * f1 (hits (univ.erase k) k x)) := by
        congr 1
        funext x
        unfold vert
        split_ifs <;> simp
      rw [s, E_add, E_indep ν1 k (fun b => if b = k then 1 else 0)
          (fun x => f0 (hits (univ.erase k) k x)) fun x b => by simp only [hu],
        E_indep ν1 k (fun b => if b = k then 0 else 1)
          (fun x => f1 (hits (univ.erase k) k x)) fun x b => by simp only [hu], two, two]
      ring
    have g0 := (E_fall ν0 ν1 k (univ.erase k) Qz Qz_conc).trans (E_mono ν0 fun x => Qz_le _)
    have g1 := (E_fall ν0 ν1 k (univ.erase k) Qo Qo_conc).trans (E_mono ν0 fun x => Qo_le _)
    have gm := (E_fall ν0 ν1 k (univ.erase k) Qm Qm_conc).trans (E_mono ν0 fun x => Qm_le _)
    rw [E_add, E_mul, E_mul] at gm
    have hv0 : 0 ≤ v k := sum_nonneg fun i _ => h0 i k
    have hv1 : v k ≤ 1 + p k := by
      have := h2 k
      rw [← add_sum_erase univ _ (mem_univ k)] at this
      simp only [hv, hp]
      linarith
    have hvw : v k ≤ w k := sum_le_sum fun i hi => by
      rw [νo i k (mem_erase.mp hi).1.symm, le_div_iff₀ (z0 i)]
      have := mul_nonneg (h0 i k) (sub_nonneg.mpr (p1 i))
      simp only [hz]
      linarith
    have hwv : w k ≤ 13 / 10 * v k := by
      simp only [hw, hv]
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [νo i k (mem_erase.mp hi).1.symm]
      refine div_le_self (mul_nonneg (by norm_num) (h0 i k)) ?_
      have := p0 i
      simp only [hz]
      linarith
    have key := scalar (p0 k) (p1 k) hv0 hv1 hvw hwv g0 gm g1
    rw [E_add, e1]
    change _ ≤ _ + E ν (vert k)
    rw [e2]
    have l1 := lg_le (p0 k) (p1 k)
    have key' : need (p k) (v k) (w k) / z k ≤ _ := div_le_div_of_nonneg_right key (z0 k).le
    have e3 : need (p k) (v k) (w k) / z k = 1403 / 5000 * (w k - 13 / 10 * p k / z k) +
        631 / 10000 * (v k - p k) + (U (p k) - lg (p k)) +
          13 / 10 * p k / z k * (26237 / 100000) := by
      have := (z0 k).ne'
      unfold need
      change _ / z k = _
      rw [show 1 + 3 / 10 * p k = z k from rfl]
      field_simp
    rw [e3] at key'
    have l2 : 13 / 10 * p k / z k * Real.log (13 / 10) ≤ 13 / 10 * p k / z k * (26237 / 100000) :=
      mul_le_mul_of_nonneg_left log13_hi
        (div_nonneg (mul_nonneg (by norm_num) (p0 k)) (z0 k).le)
    have l3 : lg (p k) ≤ Real.log (z k) := l1
    linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum fun k _ => row k)
  have swap : ∀ f : ι → ι → ℝ, ∑ k, ∑ i ∈ univ.erase k, f i k = ∑ i, ∑ k ∈ univ.erase i, f i k :=
    fun f => sum_comm' fun x y => by simp [ne_comm]
  have s1 : ∑ k, w k = ∑ k, 13 / 10 * p k / z k := by
    simp only [hw]
    rw [swap]
    exact sum_congr rfl fun i _ => νp i
  have s2 : ∑ k, v k = ∑ k, p k := by
    simp only [hv]
    rw [swap]
    exact sum_congr rfl fun i _ => hpo i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    sum_sub_distrib, s1, s2]
  ring

end RegularPieces
