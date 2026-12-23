module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

@[expose] public section

/-!
# The numerical part

`t k` stands for `1 - 4 p k`, where `p k` is the weight of link `k`. Hypotheses: `t k ≤ 1` and
`0 ≤ t k + t (k + 1)`. The products of the matrices `[[1, t], [1, 1]]` give the extremal values for
paths (`y`) and for the cycle (the trace); both are at least 2. `cycle_ge` compares any numbers
satisfying the recursions of a path and a cycle with them.
-/

namespace RingLinks
open Matrix

/-- One step. -/
def S (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; 1, 1]

/-- The product over the `m` links starting at `a`. -/
def M (t : ℕ → ℝ) (a : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | m + 1 => S (t (a + m)) * M t a m

/-- The value for a path. -/
def y (t : ℕ → ℝ) (a m : ℕ) : ℝ := M t a m 0 0 + M t a m 0 1 + M t a m 1 0 + M t a m 1 1

variable {t : ℕ → ℝ}

theorem M_left (a m : ℕ) : M t a (m + 1) = M t (a + 1) m * S (t a) := by
  induction m with
  | zero => simp [M]
  | succ m ih =>
    rw [M, ih, M, Matrix.mul_assoc]
    congr 3
    omega

theorem S_mul (s : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (S s * A) 0 0 = A 0 0 + s * A 1 0 ∧ (S s * A) 0 1 = A 0 1 + s * A 1 1 ∧
    (S s * A) 1 0 = A 0 0 + A 1 0 ∧ (S s * A) 1 1 = A 0 1 + A 1 1 := by
  simp [S, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_S (s : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * S s) 0 0 = A 0 0 + A 0 1 ∧ (A * S s) 0 1 = A 0 0 * s + A 0 1 ∧
    (A * S s) 1 0 = A 1 0 + A 1 1 ∧ (A * S s) 1 1 = A 1 0 * s + A 1 1 := by
  simp [S, Matrix.mul_apply, Fin.sum_univ_two]

/-- A lower bound for the entries of a product. -/
def Low (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ v ∧ v ≤ u ∧ 2 ≤ u + v ∧ u ≤ A 0 0 ∧ 0 ≤ A 0 1 ∧ 0 ≤ A 1 0 ∧ v ≤ A 1 1

theorem low_one : Low 1 := ⟨1, 1, by simp, le_rfl, by norm_num, by simp, by simp, by simp, by simp⟩

theorem low_single {s : ℝ} (hs : 0 ≤ s) {A : Matrix (Fin 2) (Fin 2) ℝ} (h : Low A) :
    Low (S s * A) := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := S_mul s A
  have := mul_nonneg hs h6
  have := mul_nonneg hs (h1.trans h7)
  exact ⟨u, v, h1, h2, h3, by linarith, by linarith, by linarith, by linarith⟩

theorem low_pair {s b : ℝ} (hs : s ≤ 0) (hs1 : -1 ≤ s) (hb : 0 ≤ s + b)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (h : Low A) : Low (S b * (S s * A)) := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := S_mul s A
  obtain ⟨f1, f2, f3, f4⟩ := S_mul b (S s * A)
  rw [e1, e3] at f1
  rw [e2, e4] at f2
  rw [e1, e3] at f3
  rw [e2, e4] at f4
  have a1 : 0 ≤ (s + b) * A 0 0 := mul_nonneg hb (by linarith)
  have a2 : 0 ≤ (s + b) * A 1 0 := mul_nonneg hb h6
  have a3 : 0 ≤ (s + b) * A 1 1 := mul_nonneg hb (by linarith)
  have a4 : 0 ≤ b * A 0 1 := mul_nonneg (by linarith) h5
  have a5 : 0 ≤ (1 - s) * (A 0 0 - u) := mul_nonneg (by linarith) (by linarith)
  have a6 : 0 ≤ (1 + s) * (A 1 1 - v) := mul_nonneg (by linarith) (by linarith)
  have a7 : 0 ≤ (1 + s) * A 1 0 := mul_nonneg (by linarith) h6
  have a8 : 0 ≤ (1 + s) * v := mul_nonneg (by linarith) h1
  have a9 : 0 ≤ -s * (u - v) := mul_nonneg (by linarith) (by linarith)
  have a10 : 0 ≤ -s * u := mul_nonneg (by linarith) (by linarith)
  have a11 : 0 ≤ -s * v := mul_nonneg (by linarith) h1
  exact ⟨(1 - s) * u, (1 + s) * v, a8, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

variable (h0 : ∀ k, 0 ≤ t k + t (k + 1)) (h1 : ∀ k, t k ≤ 1)
include h0 h1

theorem neg_one_le (k : ℕ) : -1 ≤ t k := by
  have := h0 k
  have := h1 (k + 1)
  linarith

theorem low_M (a : ℕ) : ∀ m, (∀ k, m = k + 1 → 0 ≤ t (a + k)) → Low (M t a m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m, ih, hm with
    | 0, _, _ => exact low_one
    | 1, _, hm => exact low_single (hm 0 rfl) low_one
    | m + 2, ih, hm =>
      have hb := hm (m + 1) rfl
      rcases le_or_gt 0 (t (a + m)) with hs | hs
      · exact low_single hb (ih (m + 1) (by omega) fun k hk => by
          obtain rfl : m = k := by omega
          exact hs)
      · refine low_pair hs.le (neg_one_le h0 h1 _) (h0 (a + m)) (ih m (by omega) fun k hk => ?_)
        subst hk
        have := h0 (a + k)
        have e : a + (k + 1) = a + k + 1 := rfl
        rw [e] at hs
        linarith

/-- **Paths.** -/
theorem two_le_y (a m : ℕ) : 2 ≤ y t a m := by
  by_cases h : ∀ k, m = k + 1 → 0 ≤ t (a + k)
  · obtain ⟨u, v, -, -, h3, h4, h5, h6, h7⟩ := low_M h0 h1 a m h
    unfold y
    linarith
  · push Not at h
    obtain ⟨k, rfl, hk⟩ := h
    have hl : Low (M t a k) := low_M h0 h1 a k fun j hj => by
      subst hj
      have := h0 (a + j)
      have e : a + (j + 1) = a + j + 1 := rfl
      rw [e] at hk
      linarith
    obtain ⟨u, v, g1, g2, h3, h4, h5, h6, h7⟩ := hl
    obtain ⟨e1, e2, e3, e4⟩ := S_mul (t (a + k)) (M t a k)
    have hs := neg_one_le h0 h1 (a + k)
    have b1 : 0 ≤ (1 + t (a + k)) * M t a k 1 0 := mul_nonneg (by linarith) h6
    have b2 : 0 ≤ (1 + t (a + k)) * M t a k 1 1 := mul_nonneg (by linarith) (by linarith)
    unfold y
    rw [M, e1, e2, e3, e4]
    linarith

/-- **Cycles.** -/
theorem two_le_trace {n : ℕ} (hper : ∀ k, t (k + n) = t k) (hn : 0 < n) :
    2 ≤ M t 0 n 0 0 + M t 0 n 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ A, Low A → 2 ≤ A 0 0 + A 1 1 := by
    rintro A ⟨u, v, -, -, h3, h4, -, -, h7⟩
    linarith
  rcases le_or_gt 0 (t m) with h | h
  · refine key _ (low_M h0 h1 0 (m + 1) fun k hk => ?_)
    obtain rfl : m = k := by omega
    rwa [Nat.zero_add]
  · have h2 := key _ (low_M h0 h1 1 (m + 1) fun k hk => by
      obtain rfl : m = k := by omega
      rw [Nat.add_comm]
      have := h0 m
      linarith)
    have e1 : M t 0 (m + 1) = M t 1 m * S (t 0) := M_left 0 m
    have e2 : M t 1 (m + 1) = S (t 0) * M t 1 m := by
      rw [M, Nat.add_comm 1 m]
      congr 2
      simpa using hper 0
    rw [e2] at h2
    rw [e1]
    obtain ⟨a1, -, -, a4⟩ := S_mul (t 0) (M t 1 m)
    obtain ⟨b1, -, -, b4⟩ := mul_S (t 0) (M t 1 m)
    rw [a1, a4] at h2
    rw [b1, b4]
    linarith

omit h0 h1

theorem y_zero (a : ℕ) : y t a 0 = 2 := by norm_num [y, M]

theorem y_right (a m : ℕ) :
    y t a (m + 2) = 2 * y t a (m + 1) - (1 - t (a + m + 1)) * y t a m := by
  have e : a + (m + 1) = a + m + 1 := rfl
  unfold y
  rw [M, M, e]
  obtain ⟨e1, e2, e3, e4⟩ := S_mul (t (a + m)) (M t a m)
  obtain ⟨f1, f2, f3, f4⟩ := S_mul (t (a + m + 1)) (S (t (a + m)) * M t a m)
  rw [f1, f2, f3, f4, e1, e2, e3, e4]
  ring

theorem y_left (a m : ℕ) :
    y t a (m + 2) = 2 * y t (a + 1) (m + 1) - (1 - t a) * y t (a + 2) m := by
  unfold y
  rw [M_left a, M_left (a + 1)]
  obtain ⟨e1, e2, e3, e4⟩ := mul_S (t (a + 1)) (M t (a + 1 + 1) m)
  obtain ⟨f1, f2, f3, f4⟩ := mul_S (t a) (M t (a + 1 + 1) m * S (t (a + 1)))
  rw [f1, f2, f3, f4, e1, e2, e3, e4]
  ring

theorem trace_eq (a m : ℕ) : M t a (m + 3) 0 0 + M t a (m + 3) 1 1 =
    y t a (m + 2) - (1 - t (a + m + 2)) * y t (a + 1) m := by
  have e : a + (m + 2) = a + m + 2 := rfl
  have h : M t a (m + 2) = S (t (a + (m + 1))) * (M t (a + 1) m * S (t a)) := by
    rw [M, M_left]
  unfold y
  rw [M, e, h]
  obtain ⟨e1, e2, e3, e4⟩ := mul_S (t a) (M t (a + 1) m)
  obtain ⟨f1, f2, f3, f4⟩ := S_mul (t (a + (m + 1))) (M t (a + 1) m * S (t a))
  obtain ⟨g1, g2, g3, g4⟩ :=
    S_mul (t (a + m + 2)) (S (t (a + (m + 1))) * (M t (a + 1) m * S (t a)))
  rw [g1, g4, f1, f2, f3, f4, e1, e2, e3, e4]
  ring

include h0 h1

/-- Numbers with the recursions of a path (from both ends) and the last step of a cycle are at least
the extremal ones, so the cycle value is at least 2. -/
theorem cycle_ge (m : ℕ) (hper : ∀ k, t (k + (m + 3)) = t k) (X : ℕ → ℕ → ℝ)
    (hX0 : ∀ a, X a 0 = 2) (hX1 : ∀ a, X a 1 = 3 + t a)
    (hR : ∀ a k, k + 2 ≤ m + 2 →
      2 * X a (k + 1) - (1 - t (a + k + 1)) * X a k ≤ X a (k + 2))
    (hL : ∀ a k, k + 2 ≤ m + 2 →
      2 * X (a + 1) (k + 1) - (1 - t a) * X (a + 2) k ≤ X a (k + 2)) :
    2 ≤ X 0 (m + 2) - (1 - t (m + 2)) * X 1 m := by
  have hy : ∀ a k, 0 < y t a k := fun a k => by linarith [two_le_y h0 h1 a k]
  have hy1 : ∀ a, y t a 1 = 3 + t a := fun a => by
    norm_num [y, M, S]
    ring
  have R : ∀ k, k + 1 ≤ m + 2 → ∀ a, X a k * y t a (k + 1) ≤ X a (k + 1) * y t a k := by
    intro k
    induction k with
    | zero => intro _ a; rw [hX0, hX1, hy1, y_zero, mul_comm]
    | succ k ih =>
      intro hk a
      have h2 := mul_le_mul_of_nonneg_right (hR a k hk) (hy a (k + 1)).le
      have h3 := mul_le_mul_of_nonneg_left (ih (by omega) a)
        (show 0 ≤ 1 - t (a + k + 1) by linarith [h1 (a + k + 1)])
      rw [y_right]
      linarith
  have Le : ∀ k, k + 1 ≤ m + 2 → ∀ a,
      X (a + 1) k * y t a (k + 1) ≤ X a (k + 1) * y t (a + 1) k := by
    intro k
    induction k with
    | zero => intro _ a; rw [hX0, hX1, hy1, y_zero, mul_comm]
    | succ k ih =>
      intro hk a
      have h2 := mul_le_mul_of_nonneg_right (hL a k hk) (hy (a + 1) (k + 1)).le
      have h3 := mul_le_mul_of_nonneg_left (ih (by omega) (a + 1))
        (show 0 ≤ 1 - t a by linarith [h1 a])
      rw [y_left]
      have e : a + 1 + 1 = a + 2 := rfl
      rw [e] at h3
      linarith
  have ge : ∀ k, k ≤ m + 2 → ∀ a, y t a k ≤ X a k := by
    intro k
    induction k with
    | zero => intro _ a; rw [hX0, y_zero]
    | succ k ih =>
      intro hk a
      have h2 := R k hk a
      have h3 := mul_le_mul_of_nonneg_right (ih (by omega) a) (hy a (k + 1)).le
      refine le_of_mul_le_mul_right ?_ (hy a k)
      linarith
  have r := R m (by omega) 1
  have l := Le (m + 1) (by omega) 0
  rw [Nat.zero_add] at l
  have hXY : X 1 m * y t 0 (m + 2) ≤ X 0 (m + 2) * y t 1 m := by
    refine le_of_mul_le_mul_right ?_ (hy 1 (m + 1))
    have a1 := mul_le_mul_of_nonneg_right r (hy 0 (m + 2)).le
    have a2 := mul_le_mul_of_nonneg_right l (hy 1 m).le
    linarith
  have htr := two_le_trace h0 h1 hper (by omega)
  rw [trace_eq, Nat.zero_add, Nat.zero_add] at htr
  refine le_of_mul_le_mul_right ?_ (hy 1 m)
  have b0 := ge m (by omega) 1
  have b1 := mul_le_mul_of_nonneg_left htr ((hy 1 m).le.trans b0)
  linarith

end RingLinks
