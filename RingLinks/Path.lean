module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

/-!
# A component is a path or a cycle

A longest path in a graph with at most two neighbours at every vertex: no edge leaves it, and its
only edges join consecutive vertices or the two ends.
-/

open Classical
namespace RingLinks

variable {R : Type*} [Fintype R] {link : R → R → Prop}

theorem exists_closed (hs : ∀ r s, link r s → link s r) (hi : ∀ r, ¬link r r)
    (hd : ∀ r, (Finset.univ.filter (link r)).card ≤ 2) {A : Finset R} (hA : A.Nonempty) :
    ∃ (m : ℕ) (f : ℕ → R), 0 < m ∧ (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ (∀ i < m, f i ∈ A) ∧
      ∀ i < m, ∀ s ∈ A, link (f i) s → ∃ j < m, s = f j ∧
        (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = m) ∨ (j = 0 ∧ i + 1 = m)) := by
  let P : ℕ → Prop := fun m => ∃ f : ℕ → R, 0 < m ∧ (∀ i < m, ∀ j < m, f i = f j → i = j) ∧
    (∀ i < m, f i ∈ A) ∧ ∀ i, i + 1 < m → link (f i) (f (i + 1))
  have hP1 : P 1 := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨fun _ => a, one_pos, fun i hi j hj _ => by omega, fun _ _ => ha, fun i hi => by omega⟩
  have hPc : ∀ m, P m → m ≤ A.card := by
    rintro m ⟨f, -, h1, h2, -⟩
    have := Finset.card_le_card_of_injOn (s := Finset.range m) f
      (fun i hi => h2 i (Finset.mem_range.mp hi))
      (fun i hi j hj e => h1 i (by simpa using hi) j (by simpa using hj) e)
    simpa using this
  obtain ⟨m, hm, hmax⟩ : ∃ m, P m ∧ ¬P (m + 1) := by
    refine ⟨Nat.findGreatest P A.card, Nat.findGreatest_spec (hPc 1 hP1) hP1, fun h => ?_⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hPc _ h) h
  obtain ⟨f, h0, h1, h2, h3⟩ := hm
  -- both ends are linked only to vertices of the path
  have hlast : ∀ s ∈ A, link (f (m - 1)) s → ∃ j < m, s = f j := by
    intro s hsA hl
    by_contra hc
    push Not at hc
    refine hmax ⟨fun i => if i < m then f i else s, by omega, ?_, ?_, ?_⟩
    · intro i hi' j hj e
      dsimp only at e
      split_ifs at e with a b b
      · exact h1 i a j b e
      · exact absurd e.symm (hc i a)
      · exact absurd e (hc j b)
      · omega
    · intro i _
      dsimp only
      split_ifs with a
      exacts [h2 i a, hsA]
    · intro i hi'
      dsimp only
      rw [ite_eq_left (by omega : i < m)]
      split_ifs with a
      · exact h3 i a
      · obtain rfl : i = m - 1 := by omega
        exact hl
  have hfirst : ∀ s ∈ A, link (f 0) s → ∃ j < m, s = f j := by
    intro s hsA hl
    by_contra hc
    push Not at hc
    refine hmax ⟨fun i => if i = 0 then s else f (i - 1), by omega, ?_, ?_, ?_⟩
    · intro i hi' j hj e
      dsimp only at e
      split_ifs at e with a b b
      · omega
      · exact absurd e (hc _ (by omega))
      · exact absurd e.symm (hc _ (by omega))
      · have := h1 _ (by omega) _ (by omega) e
        omega
    · intro i _
      dsimp only
      split_ifs with a
      exacts [hsA, h2 _ (by omega)]
    · intro i hi'
      dsimp only
      rw [ite_eq_right (by omega : ¬i + 1 = 0)]
      split_ifs with a
      · subst a
        exact hs _ _ hl
      · have := h3 (i - 1) (by omega)
        rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
  have hmid : ∀ i, 0 < i → i + 1 < m → ∀ s, link (f i) s → s = f (i - 1) ∨ s = f (i + 1) := by
    intro i hi0 him s hl
    by_contra hc
    push Not at hc
    have a1 : link (f i) (f (i - 1)) := by
      have := h3 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact hs _ _ this
    have hne : f (i - 1) ≠ f (i + 1) := fun e => by
      have := h1 _ (by omega) _ (by omega) e
      omega
    have hsub : ({s, f (i - 1), f (i + 1)} : Finset R) ⊆ Finset.univ.filter (link (f i)) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl
      exacts [hl, a1, h3 i him]
    have h3c := Finset.card_le_card hsub
    rw [Finset.card_eq_three.mpr ⟨_, _, _, hc.1, hc.2, hne, rfl⟩] at h3c
    have := hd (f i)
    omega
  -- a vertex of the path linked to an end is next to it or the other end
  have hback : ∀ i < m, ∀ j < m, link (f i) (f j) → 0 < j → j + 1 < m → i + 1 = j ∨ i = j + 1 := by
    intro i hi' j hj hl hj0 hjm
    rcases hmid j hj0 hjm _ (hs _ _ hl) with e | e
    · have := h1 _ hi' _ (by omega) e
      omega
    · exact Or.inr (h1 _ hi' _ (by omega) e)
  refine ⟨m, f, h0, h1, h2, fun i him s hsA hl => ?_⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j < m, s = f j := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hfirst s hsA hl
    · rcases Nat.lt_or_ge (i + 1) m with h | h
      · rcases hmid i hi0 h s hl with e | e
        exacts [⟨_, by omega, e⟩, ⟨_, h, e⟩]
      · obtain rfl : i = m - 1 := by omega
        exact hlast s hsA hl
  refine ⟨j, hj, rfl, ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hi _ hl
  by_cases a : 0 < j ∧ j + 1 < m
  · have := hback i him j hj hl a.1 a.2
    omega
  · by_cases b : 0 < i ∧ i + 1 < m
    · have := hback j hj i him (hs _ _ hl) b.1 b.2
      omega
    · omega

end RingLinks
