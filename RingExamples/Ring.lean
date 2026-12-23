module

public import RingExamples.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# The ring

The rows are numbered modulo `n`. Row `i` has the labels `(true, a)`, which face row
`i + 1`, and `(false, a)`, which face row `i - 1`, for `a < d`. Facing halves are joined
completely. For `n ≥ 3` the ring has maximum degree `d` and exactly `2 * d ^ n`
independent transversals: all labels point forwards, or all point backwards. So the
conjectured bound `2 * d ^ n` cannot be improved, for any `d`.

The ring is Example 17 of Cames van Batenburg, Haxell, Kang and Wdowinski (arXiv:2611.21966).
-/

@[expose] public section

namespace RingExamples
open Finset

/-- A label of the ring: a direction and a number below `d`. -/
abbrev Label (d : ℕ) := Bool × Fin d

/-- The ring on `n` rows of `2 * d` labels. -/
def ring (n d : ℕ) : SimpleGraph (Σ _ : ZMod n, Label d) where
  Adj u v := u ≠ v ∧ ((v.1 = u.1 + 1 ∧ u.2.1 = true ∧ v.2.1 = false) ∨
    (u.1 = v.1 + 1 ∧ v.2.1 = true ∧ u.2.1 = false))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {n d : ℕ}

theorem succ_ne (hn : 2 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  have : Fact (1 < n) := ⟨hn⟩
  simp

/-- Every label of the ring has exactly `d` neighbours. -/
theorem ring_degree (hn : 2 ≤ n) (v : Σ _ : ZMod n, Label d) :
    crossDegree (ring n d) v = d := by
  obtain ⟨i, b, a⟩ := v
  have key : {u | u.1 ≠ i ∧ (ring n d).Adj ⟨i, b, a⟩ u} =
      Set.range fun c : Fin d => (⟨if b then i + 1 else i - 1, !b, c⟩ : Σ _ : ZMod n, Label d) := by
    ext ⟨j, b', c⟩
    have h1 := succ_ne hn i
    have h2 := succ_ne hn (i - 1)
    rw [sub_add_cancel] at h2
    simp only [Set.mem_ofPred_eq, ring, Set.mem_range]
    constructor
    · rintro ⟨-, -, ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩⟩
      · exact ⟨c, by simp [h3, h4]⟩
      · exact ⟨c, by simp [h3, h4]⟩
    · rintro ⟨c', h⟩
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true,
        Bool.not_false, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨h2.symm, by simp [h2], Or.inr ⟨by simp, rfl, rfl⟩⟩
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨h1, by simp [h1.symm], Or.inl ⟨rfl, rfl, rfl⟩⟩
  rw [crossDegree, key, Set.ncard_eq_toFinset_card', Set.toFinset_range, card_image_of_injective,
    card_univ, Fintype.card_fin]
  intro c c' h
  simpa using h

/-- A transversal of the ring is independent iff no row points forwards into a row that
points backwards. -/
theorem ring_independent (hn : 2 ≤ n) (x : ZMod n → Label d) :
    Independent (ring n d) x ↔ ∀ i, ¬ ((x i).1 = true ∧ (x (i + 1)).1 = false) := by
  constructor
  · rintro h i ⟨h1, h2⟩
    have hi := succ_ne hn i
    exact h i (i + 1) hi.symm ⟨by simp [hi.symm], Or.inl ⟨rfl, h1, h2⟩⟩
  · rintro h i j - ⟨-, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩
    · exact h i ⟨h1, h2⟩
    · exact h j ⟨h1, h2⟩

/-- In an independent transversal all rows point the same way. -/
theorem ring_same (hn : 2 ≤ n) (x : ZMod n → Label d) :
    Independent (ring n d) x ↔ ∀ i, (x i).1 = (x 0).1 := by
  have : NeZero n := ⟨by omega⟩
  rw [ring_independent hn]
  constructor
  · intro h
    have step (i : ZMod n) (k : ℕ) (hi : (x i).1 = true) : (x (i + k)).1 = true := by
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        have h1 := h (i + k)
        rw [add_assoc] at h1
        push_cast
        by_contra h2
        exact h1 ⟨ih, by simpa using h2⟩
    have all (i j : ZMod n) (hi : (x i).1 = true) : (x j).1 = true := by
      have h1 := step i (j - i).val hi
      rwa [ZMod.natCast_val, ZMod.cast_id', id, add_sub_cancel] at h1
    intro i
    rw [Bool.eq_iff_iff]
    exact ⟨all i 0, all 0 i⟩
  · rintro h i ⟨h1, h2⟩
    rw [h, ← h (i + 1), h2] at h1
    exact absurd h1 (by simp)

/-- The independent transversals that point in the direction `b`. -/
def pointing (n d : ℕ) (b : Bool) : Set (ZMod n → Label d) := {x | ∀ i, (x i).1 = b}

theorem ring_set (hn : 2 ≤ n) :
    {x | Independent (ring n d) x} = pointing n d true ∪ pointing n d false := by
  ext x
  rw [Set.mem_ofPred_eq, ring_same hn]
  constructor
  · intro h
    cases h0 : (x 0).1
    · exact Or.inr fun i => (h i).trans h0
    · exact Or.inl fun i => (h i).trans h0
  · rintro (h | h) i <;> rw [h i, h 0]

theorem pointing_eq_range (b : Bool) :
    pointing n d b = Set.range fun (f : ZMod n → Fin d) i => (b, f i) := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => (x i).2, funext fun i => Prod.ext (h i).symm rfl⟩
  · rintro ⟨f, rfl⟩ i
    rfl

theorem pointing_card [NeZero n] (b : Bool) : (pointing n d b).ncard = d ^ n := by
  have hinj : Function.Injective fun (f : ZMod n → Fin d) i => (b, f i) :=
    fun f g h => funext fun i => (Prod.ext_iff.mp (congrFun h i)).2
  rw [pointing_eq_range, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- **The ring has exactly `2 * d ^ n` independent transversals.** -/
theorem ring_count (hn : 2 ≤ n) : count (ring n d) = 2 * d ^ n := by
  have : NeZero n := ⟨by omega⟩
  rw [count, ring_set hn, Set.ncard_union_eq, pointing_card, pointing_card, two_mul]
  rw [Set.disjoint_left]
  intro x h h'
  exact absurd ((h 0).symm.trans (h' 0)) (by simp)

/-- Every label of the ring lies in exactly `d ^ (n - 1)` independent transversals. -/
theorem ring_count_through (hn : 2 ≤ n) (i : ZMod n) (l : Label d) :
    {x | Independent (ring n d) x ∧ x i = l}.ncard = d ^ (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  let g (f : {j // j ≠ i} → Fin d) : ZMod n → Label d :=
    fun j => (l.1, if h : j = i then l.2 else f ⟨j, h⟩)
  have hg : Function.Injective g := by
    intro f f' h
    funext ⟨j, hj⟩
    have := (Prod.ext_iff.mp (congrFun h j)).2
    simpa [g, hj] using this
  have key : {x | Independent (ring n d) x ∧ x i = l} = Set.range g := by
    ext x
    rw [Set.mem_ofPred_eq, ring_same hn]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨fun j => (x j).2, funext fun j => ?_⟩
      refine Prod.ext ((h i).trans (h j).symm) ?_
      by_cases hj : j = i
      · subst hj
        simp [g]
      · simp [g, hj]
    · rintro ⟨f, rfl⟩
      exact ⟨fun j => rfl, by simp [g]⟩
  rw [key, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ZMod.card]

/-! ### The reconfiguration graph -/

/-- Two independent transversals are neighbours if they differ in one row. -/
def reconfiguration {R : Type*} {L : R → Type*} (G : SimpleGraph (Σ r, L r)) :
    SimpleGraph {x : ∀ r, L r // Independent G x} where
  Adj x y := ∃! r, x.1 r ≠ y.1 r
  symm := ⟨fun _ _ ⟨r, h, hu⟩ => ⟨r, h.symm, fun s hs => hu s (Ne.symm hs)⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h rfl⟩

/-- Two independent transversals of the ring are connected by single changes iff they point
the same way. So the reconfiguration graph has two components, of `d ^ n` members each. -/
theorem ring_reachable (hn : 2 ≤ n) (x y : {x // Independent (ring n d) x}) :
    (reconfiguration (ring n d)).Reachable x y ↔ (x.1 0).1 = (y.1 0).1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u v w h _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨r, -, hr⟩ := h
      have hu := (ring_same hn u.1).mp u.2
      have hv := (ring_same hn v.1).mp v.2
      have h1 := succ_ne hn r
      have h2 : u.1 (r + 1) = v.1 (r + 1) := by
        by_contra h
        exact h1 (hr _ h)
      rw [← hu (r + 1), h2, hv]
  · intro hxy
    have hx := (ring_same hn x.1).mp x.2
    have hy := (ring_same hn y.1).mp y.2
    -- change the rows of a finite set one after another
    have key (S : Finset (ZMod n)) : ∃ h : Independent (ring n d)
        fun i => if i ∈ S then y.1 i else x.1 i,
        (reconfiguration (ring n d)).Reachable x ⟨_, h⟩ := by
      have ind (S : Finset (ZMod n)) :
          Independent (ring n d) fun i => if i ∈ S then y.1 i else x.1 i := by
        have dir (i) : (if i ∈ S then y.1 i else x.1 i).1 = (x.1 0).1 := by
          split
          · rw [hy, hxy]
          · rw [hx]
        rw [ring_same hn]
        intro i
        rw [dir, dir]
      refine ⟨ind S, ?_⟩
      induction S using Finset.induction_on with
      | empty =>
        have : (⟨_, ind ∅⟩ : {x // Independent (ring n d) x}) = x := Subtype.ext (by simp)
        exact this.symm ▸ SimpleGraph.Reachable.refl x
      | insert r S hr ih =>
        refine ih.trans ?_
        by_cases h : x.1 r = y.1 r
        · refine (congrArg _ (Subtype.ext (funext fun i => ?_))).mpr (SimpleGraph.Reachable.refl _)
          by_cases hi : i = r
          · subst hi
            simp [hr, h]
          · simp [hi]
        · refine SimpleGraph.Adj.reachable ⟨r, by simpa [hr] using h, fun i hi => ?_⟩
          by_contra hne
          simp [hne] at hi
    obtain ⟨h, h'⟩ := key univ
    have e : (⟨_, h⟩ : {x // Independent (ring n d) x}) = y := Subtype.ext (by simp)
    rwa [e] at h'

end RingExamples
