module

public import RingExamples.Ring
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-!
# A ring with one edge removed

Removing any edge from the ring adds exactly `(n - 1) * d ^ (n - 2)` independent
transversals. A new one contains both ends of the edge, in rows `i` and `i + 1`. Read the
rows from `i + 1` round to `i`: they point backwards up to some place and forwards after
it, which leaves `n - 1` places, and the numbers in the other `n - 2` rows are free.
-/

@[expose] public section

namespace RingExamples
open Finset

variable {n d : ℕ}

/-- The ring without the edge from `(true, a)` in row `i` to `(false, b)` in row `i + 1`. -/
def cutRing (n d : ℕ) (i : ZMod n) (a b : Fin d) : SimpleGraph (Σ _ : ZMod n, Label d) :=
  (ring n d).deleteEdges {s(⟨i, true, a⟩, ⟨i + 1, false, b⟩)}

theorem cutRing_independent (hn : 2 ≤ n) (i : ZMod n) (a b : Fin d) (x : ZMod n → Label d) :
    Independent (cutRing n d i a b) x ↔ ∀ j, (x j).1 = true → (x (j + 1)).1 = false →
      j = i ∧ x i = (true, a) ∧ x (i + 1) = (false, b) := by
  have edge (j : ZMod n) (h1 : (x j).1 = true) (h2 : (x (j + 1)).1 = false) :
      (s(⟨j, x j⟩, ⟨j + 1, x (j + 1)⟩) : Sym2 (Σ _ : ZMod n, Label d)) =
        s(⟨i, true, a⟩, ⟨i + 1, false, b⟩) ↔
      j = i ∧ x i = (true, a) ∧ x (i + 1) = (false, b) := by
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h3, h4⟩ | ⟨h3, -⟩)
      · obtain ⟨rfl, h5⟩ := Sigma.mk.inj h3
        exact ⟨rfl, eq_of_heq h5, eq_of_heq (Sigma.mk.inj h4).2⟩
      · have h5 := eq_of_heq (Sigma.mk.inj h3).2
        rw [h5] at h1
        exact absurd h1 (by simp)
    · rintro ⟨rfl, h3, h4⟩
      rw [h3, h4]
      exact Or.inl ⟨rfl, rfl⟩
  constructor
  · intro h j h1 h2
    have hj := succ_ne hn j
    rw [← edge j h1 h2]
    by_contra h3
    refine h j (j + 1) hj.symm ?_
    rw [cutRing, SimpleGraph.deleteEdges_adj]
    exact ⟨⟨by simp [hj.symm], Or.inl ⟨rfl, h1, h2⟩⟩, h3⟩
  · rintro h r s - hadj
    rw [cutRing, SimpleGraph.deleteEdges_adj] at hadj
    obtain ⟨⟨-, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩, h3⟩ := hadj
    · exact h3 ((edge r h1 h2).mpr (h r h1 h2))
    · exact h3 (Sym2.eq_swap.trans ((edge s h1 h2).mpr (h s h1 h2)))

/-- The place of row `j` in the order `i + 1, i + 2, …, i`. -/
def place (i j : ZMod n) : ℕ := (j - (i + 1)).val

theorem place_lt [NeZero n] (i j : ZMod n) : place i j < n := ZMod.val_lt _

theorem place_self (hn : 2 ≤ n) (i : ZMod n) : place i i = n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [place, show i - (i + 1) = -1 by ring, ZMod.val_neg_one, Nat.add_sub_cancel]

theorem place_first (i : ZMod n) : place i (i + 1) = 0 := by simp [place]

theorem eq_of_place [NeZero n] {i j j' : ZMod n} (h : place i j = place i j') : j = j' :=
  sub_left_injective (ZMod.val_injective n h)

theorem place_succ (hn : 2 ≤ n) {i j : ZMod n} (hj : j ≠ i) : place i (j + 1) = place i j + 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  have h1 : place i j ≠ n - 1 := fun h => hj (eq_of_place (h.trans (place_self hn i).symm))
  have h2 := place_lt i j
  rw [place, show j + 1 - (i + 1) = j - (i + 1) + 1 by ring, ZMod.val_add_of_lt, ZMod.val_one]
  · rfl
  · rw [ZMod.val_one]
    change place i j + 1 < n
    omega

theorem exists_place [NeZero n] (i : ZMod n) {m : ℕ} (hm : m < n) : ∃ j, place i j = m :=
  ⟨m + (i + 1), by rw [place, add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt hm]⟩

/-- **Removing one edge from the ring adds `(n - 1) * d ^ (n - 2)` independent transversals.** -/
theorem cutRing_count (hn : 2 ≤ n) (i : ZMod n) (a b : Fin d) :
    count (cutRing n d i a b) = 2 * d ^ n + (n - 1) * d ^ (n - 2) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hi := succ_ne hn i
  -- the new transversals
  let N : Set (ZMod n → Label d) := {x | x i = (true, a) ∧ x (i + 1) = (false, b) ∧
    ∀ j, j ≠ i → (x j).1 = true → (x (j + 1)).1 = true}
  have hsplit : {x | Independent (cutRing n d i a b) x} = {x | Independent (ring n d) x} ∪ N := by
    ext x
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, cutRing_independent hn,
      ring_independent hn]
    constructor
    · intro h
      by_cases h1 : ∀ j, ¬ ((x j).1 = true ∧ (x (j + 1)).1 = false)
      · exact Or.inl h1
      · push Not at h1
        obtain ⟨j, h2, h3⟩ := h1
        obtain ⟨-, h4, h5⟩ := h j h2 h3
        refine Or.inr ⟨h4, h5, fun j hj h6 => ?_⟩
        by_contra h7
        exact hj (h j h6 (by simpa using h7)).1
    · rintro (h | ⟨h1, h2, h3⟩) j h4 h5
      · exact absurd ⟨h4, h5⟩ (h j)
      · by_cases hj : j = i
        · exact ⟨hj, h1, h2⟩
        · rw [h3 j hj h4] at h5
          exact absurd h5 (by simp)
  have hdis : Disjoint {x | Independent (ring n d) x} N := by
    rw [Set.disjoint_left]
    rintro x h ⟨h1, h2, -⟩
    exact (ring_independent hn x).mp h i ⟨by rw [h1], by rw [h2]⟩
  let Free := {j : ZMod n // j ≠ i ∧ j ≠ i + 1}
  let num (f : Free → Fin d) (j : ZMod n) : Fin d :=
    if h1 : j = i then a else if h2 : j = i + 1 then b else f ⟨j, h1, h2⟩
  let g (p : Fin (n - 1) × (Free → Fin d)) : ZMod n → Label d :=
    fun j => (decide (p.1.val < place i j), num p.2 j)
  have hg : Function.Injective g := by
    rintro ⟨k, f⟩ ⟨k', f'⟩ h
    have h1 (j) : k.val < place i j ↔ k'.val < place i j := by
      simpa [g] using (Prod.ext_iff.mp (congrFun h j)).1
    have h2 : k = k' := by
      apply Fin.ext
      obtain ⟨j, hj⟩ := exists_place i (show k.val < n by omega)
      obtain ⟨j', hj'⟩ := exists_place i (show k'.val < n by omega)
      have h3 := h1 j
      have h4 := h1 j'
      omega
    refine Prod.ext h2 (funext fun ⟨j, hj⟩ => ?_)
    simpa [g, num, hj.1, hj.2] using (Prod.ext_iff.mp (congrFun h j)).2
  have hN : N = Set.range g := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      have up {j j' : ZMod n} (h : (x j).1 = true) (hle : place i j ≤ place i j') :
          (x j').1 = true := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
        induction t generalizing j' with
        | zero => rwa [← eq_of_place (ht.symm : place i j = place i j')]
        | succ t ih =>
          have h4 := place_lt i j'
          obtain ⟨j₁, h5⟩ := exists_place i (show place i j + t < n by omega)
          have h6 : j₁ ≠ i := by
            rintro rfl
            rw [place_self hn] at h5
            omega
          have h7 : j' = j₁ + 1 := eq_of_place (by rw [place_succ hn h6]; omega)
          rw [h7]
          exact h3 j₁ h6 (ih (by omega) h5)
      have hex : ∃ m, ∃ j, place i j = m ∧ (x j).1 = true := ⟨_, i, rfl, by rw [h1]⟩
      obtain ⟨j₀, h4, h5⟩ := Nat.find_spec hex
      have h6 : Nat.find hex ≤ n - 1 := Nat.find_min' hex ⟨i, place_self hn i, by rw [h1]⟩
      have h7 : Nat.find hex ≠ 0 := by
        intro h
        have h8 : j₀ = i + 1 := eq_of_place (by rw [h4, h, place_first])
        rw [h8, h2] at h5
        exact absurd h5 (by simp)
      refine ⟨(⟨Nat.find hex - 1, by omega⟩, fun j => (x j).2), funext fun j => Prod.ext ?_ ?_⟩
      · change decide (Nat.find hex - 1 < place i j) = (x j).1
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        constructor
        · intro h
          exact up h5 (by omega)
        · intro h
          have := Nat.find_min' hex ⟨j, rfl, h⟩
          omega
      · change num _ j = (x j).2
        by_cases hj : j = i
        · simp [num, hj, h1]
        · by_cases hj' : j = i + 1
          · simp [num, hj', hi, h2]
          · simp [num, hj, hj']
    · rintro ⟨⟨k, f⟩, rfl⟩
      have hk := k.isLt
      refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, fun j hj h => ?_⟩
      · simp only [g, place_self hn, decide_eq_true_iff]
        exact hk
      · simp [g, num]
      · simp [g, place_first]
      · simp [g, num, hi]
      · simp only [g, decide_eq_true_iff, place_succ hn hj] at h ⊢
        omega
  have hfree : Fintype.card Free = n - 2 := by
    have : (univ.filter fun j : ZMod n => j ≠ i ∧ j ≠ i + 1) = (univ.erase i).erase (i + 1) := by
      ext j
      simp [and_comm]
    rw [Fintype.card_subtype, this, card_erase_of_mem (by simp [hi]),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  rw [count, hsplit, Set.ncard_union_eq hdis, hN, ← Set.image_univ,
    Set.ncard_image_of_injective _ hg, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hfree]
  congr 1
  exact ring_count hn

end RingExamples
