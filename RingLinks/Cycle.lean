module

public import RingLinks.Numeric
public import RingLinks.Prob
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-!
# The bound for rows in a given cyclic order

`cycle_bound`: if the rows `f 0, …, f (n - 1)` are distinct (`n ≥ 3`, indices modulo `n`) and the
weights of the two links at each row add up to at most `1/2`, then the choices avoiding all the
links `f k – f (k + 1)` have weight at least `2 / 2 ^ n`.
-/

noncomputable section
open Classical
namespace RingLinks

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The labels chosen in `r` and `s` are adjacent. -/
def Hit (G : SimpleGraph (Σ r, L r)) (r s : R) (x : ∀ r, L r) : Prop := G.Adj ⟨r, x r⟩ ⟨s, x s⟩

variable {G : SimpleGraph (Σ r, L r)} {w : ∀ r, L r → ℝ}

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem hit_comm (r s : R) (x : ∀ r, L r) : Hit G r s x ↔ Hit G s r x := G.adj_comm _ _

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem on_hit (r s : R) : On {r, s} (Hit G r s) := fun x x' h => by
  unfold Hit
  rw [h r (by simp), h s (by simp)]

/-- Adding one link to a set of links avoiding both its rows. -/
theorem step (h0 : ∀ r a, 0 ≤ w r a) (h1 : ∀ r, ∑ a, w r a = 1) {A : Set R}
    {P Q T : (∀ r, L r) → Prop} (hT : On A T) {r s : R} (hr : r ∉ A) (hs : s ∉ A)
    (h : ∀ x, P x → Q x ∨ (T x ∧ Hit G r s x)) :
    Pr w P - Pr w (Hit G r s) * Pr w T ≤ Pr w Q := by
  have hd : Disjoint A {r, s} := by
    rw [Set.disjoint_left]
    rintro z hz (rfl | rfl)
    exacts [hr hz, hs hz]
  have := Pr_le_add h0 h
  rw [Pr_and h1 hd hT (on_hit r s)] at this
  linarith

/-- No link from the `a`-th to the `a + k`-th row of the sequence is hit. -/
def Free (G : SimpleGraph (Σ r, L r)) (f : ℕ → R) (a k : ℕ) (x : ∀ r, L r) : Prop :=
  ∀ i < k, ¬Hit G (f (a + i)) (f (a + i + 1)) x

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem on_free (f : ℕ → R) (a k : ℕ) : On {r | ∃ i ≤ k, r = f (a + i)} (Free G f a k) := by
  intro x x' h
  unfold Free
  refine forall₂_congr fun i hi => not_congr ?_
  refine on_hit _ _ x x' ?_
  rintro r (rfl | rfl)
  exacts [h _ ⟨i, hi.le, rfl⟩, h _ ⟨i + 1, hi, rfl⟩]

theorem cycle_bound (h0 : ∀ r a, 0 ≤ w r a) (h1 : ∀ r, ∑ a, w r a = 1) (m : ℕ) (f : ℕ → R)
    (hper : ∀ i, f (i + (m + 3)) = f i) (hne : ∀ i j, i < j → j < i + (m + 3) → f i ≠ f j)
    (hp : ∀ k, Pr w (Hit G (f k) (f (k + 1))) + Pr w (Hit G (f (k + 1)) (f (k + 2))) ≤ 1 / 2) :
    2 ≤ 2 ^ (m + 3) * Pr w (Free G f 0 (m + 3)) := by
  let t : ℕ → ℝ := fun k => 1 - 4 * Pr w (Hit G (f k) (f (k + 1)))
  let X : ℕ → ℕ → ℝ := fun a k => 2 ^ (k + 1) * Pr w (Free G f a k)
  have key := cycle_ge (t := t) (fun k => by dsimp only [t]; linarith [hp k])
    (fun k => by dsimp only [t]; linarith [Pr_nonneg h0 (Hit G (f k) (f (k + 1)))]) m
    (fun k => by
      dsimp only [t]
      rw [hper, show k + (m + 3) + 1 = k + 1 + (m + 3) by omega, hper]) X ?_ ?_ ?_ ?_
  · refine key.trans ?_
    have h := step (G := G) h0 h1 (P := Free G f 0 (m + 2)) (Q := Free G f 0 (m + 3))
      (on_free (G := G) f 1 m) (r := f (m + 2)) (s := f (m + 3)) ?_ ?_ ?_
    · have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ (m + 3))
      dsimp only [X, t]
      refine le_trans (le_of_eq ?_) h2
      ring
    · rintro ⟨i, hi, e⟩
      exact hne (1 + i) (m + 2) (by omega) (by omega) e.symm
    · rintro ⟨i, hi, e⟩
      exact hne (1 + i) (m + 3) (by omega) (by omega) e.symm
    · intro x hx
      by_cases hh : Hit G (f (m + 2)) (f (m + 3)) x
      · refine Or.inr ⟨fun i hi => ?_, hh⟩
        have := hx (1 + i) (by omega)
        simpa using this
      · refine Or.inl fun i hi => ?_
        rcases Nat.lt_or_ge i (m + 2) with h | h
        · exact hx i h
        · obtain rfl : i = m + 2 := by omega
          simpa using hh
  · intro a
    have : Pr w (Free G f a 0) = 1 := by
      rw [← Pr_true (w := w) h1]
      exact Pr_congr fun x => by simp [Free]
    simp [X, this]
  · intro a
    have : Pr w (Free G f a 1) = 1 - Pr w (Hit G (f a) (f (a + 1))) := by
      rw [← Pr_not h1]
      exact Pr_congr fun x => by simp [Free]
    dsimp only [X, t]
    rw [this]
    ring
  · intro a k hk
    have h := step (G := G) h0 h1 (P := Free G f a (k + 1)) (Q := Free G f a (k + 2))
      (on_free (G := G) f a k) (r := f (a + k + 1)) (s := f (a + k + 1 + 1)) ?_ ?_ ?_
    · have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ (k + 3))
      dsimp only [X, t]
      refine le_trans (le_of_eq ?_) h2
      ring
    · rintro ⟨i, hi, e⟩
      exact hne (a + i) (a + k + 1) (by omega) (by omega) e.symm
    · rintro ⟨i, hi, e⟩
      exact hne (a + i) (a + k + 1 + 1) (by omega) (by omega) e.symm
    · intro x hx
      by_cases hh : Hit G (f (a + k + 1)) (f (a + k + 1 + 1)) x
      · exact Or.inr ⟨fun i hi => hx i (by omega), hh⟩
      · refine Or.inl fun i hi => ?_
        rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact hx i h
        · obtain rfl : i = k + 1 := by omega
          exact hh
  · intro a k hk
    have h := step (G := G) h0 h1 (P := Free G f (a + 1) (k + 1)) (Q := Free G f a (k + 2))
      (on_free (G := G) f (a + 2) k) (r := f a) (s := f (a + 1)) ?_ ?_ ?_
    · have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ (k + 3))
      dsimp only [X, t]
      refine le_trans (le_of_eq ?_) h2
      ring
    · rintro ⟨i, hi, e⟩
      exact hne a (a + 2 + i) (by omega) (by omega) e
    · rintro ⟨i, hi, e⟩
      exact hne (a + 1) (a + 2 + i) (by omega) (by omega) e
    · intro x hx
      by_cases hh : Hit G (f a) (f (a + 1)) x
      · refine Or.inr ⟨fun i hi => ?_, hh⟩
        have := hx (i + 1) (by omega)
        rwa [show a + 1 + (i + 1) = a + 2 + i by omega] at this
      · refine Or.inl fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact hh
        · have := hx (i - 1) (by omega)
          rwa [show a + 1 + (i - 1) = a + i by omega] at this

end RingLinks
