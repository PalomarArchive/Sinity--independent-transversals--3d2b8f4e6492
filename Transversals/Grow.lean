module

public import Transversals.SparseAPI

@[expose] public section

/-! Grow a partial transversal by one block of rows. -/
namespace Transversals.Sparse
open Finset
open scoped Classical
noncomputable section

variable {n d j t : ℕ} {G : SimpleGraph (V n d)} {X : State n d}
  {S : Finset (Fin n)} {p : Scheme S d t} {A : Fin n → Finset (Fin (2*d))}
  {u : ↥S → Fin t}

private theorem pick_in_batch (p : Scheme S d t) (u : ↥S → Fin t) (i : ↥S) :
    pick p i (u i) ∈ batchState p u :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

/-- The selected vertices occupy precisely the rows of the block. -/
private theorem batch_rows (p : Scheme S d t) (u : ↥S → Fin t) (X : State n d)
    (r : Fin n) : r ∈ rows (X ∪ batchState p u) ↔ r ∈ rows X ∨ r ∈ S := by
  constructor
  · intro hr
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
    rcases mem_union.mp hv with hx | hy
    · exact Or.inl (mem_image.mpr ⟨v, hx, rfl⟩)
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact Or.inr i.property
  · rintro (hx | hs)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨v, mem_union_left _ hv, rfl⟩
    · exact mem_image.mpr ⟨_, mem_union_right X (pick_in_batch p u ⟨r, hs⟩), rfl⟩

/-- Palettes exclude conflicts with previous rows. Safety excludes conflicts
within this block, and the row sets are disjoint. -/
private theorem batch_legal (hx : X ∈ allStates G)
    (hs : ∀ i : ↥S, i.val ∉ rows X)
    (hf : ∀ i : ↥S, Free G X (pick p i (u i)))
    (hu : safeBatch G p A u) : X ∪ batchState p u ∈ allStates G := by
  obtain ⟨hinj, hfree⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro a ha b hb he
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hinj ha hb he
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact (hs i (mem_image.mpr ⟨a, ha, he⟩)).elim
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact (hs i (mem_image.mpr ⟨b, hb, he.symm⟩)).elim
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨k, _, rfl⟩ := mem_image.mp hb
      have h : i = k := Subtype.ext he
      rw [h]
  · intro a ha b hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hfree a ha b hb
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact fun e => hf i a ha e.symm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact hf i b hb
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨k, _, rfl⟩ := mem_image.mp hb
      by_cases he : i = k
      · subst k
        exact G.irrefl
      exact hu.1 i k he

/-- The load bound controls the union of newly forbidden choices on each
target row, even when a choice has several neighbors in the block. -/
private theorem batch_palette (hu : safeBatch G p A u) (r : Fin n)
    (ha : A r ⊆ palettes G X r) (ht : (A r).card = slots d j) :
    slots d (j+1) ≤ (palettes G (X ∪ batchState p u) r).card := by
  let N (i : ↥S) := (A r).filter fun x => G.Adj (pick p i (u i)) (r,x)
  have bound : (univ.biUnion N).card ≤ ⌊loss d⌋₊ := by
    apply card_biUnion_le.trans
    apply Nat.le_floor
    rw [Nat.cast_sum]
    exact hu.2 r
  have sub : A r \ univ.biUnion N ⊆ palettes G (X ∪ batchState p u) r := by
    intro x hx
    obtain ⟨hax, hn⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact (mem_filter.mp (ha hax)).2 v h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact fun e => hn (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hax, e.symm⟩⟩)
  calc
    slots d (j+1) = (A r).card - ⌊loss d⌋₊ := by
      rw [ht, slots, slots, Nat.add_mul, one_mul, Nat.sub_sub]
    _ ≤ (A r).card - (univ.biUnion N).card := Nat.sub_le_sub_left bound _
    _ ≤ _ := (le_card_sdiff _ _).trans (card_le_card sub)

/-- A completion determines the entire selection on the new block. -/
private theorem batch_unique {v : ↥S → Fin t} {Z : State n d}
    (hu : Z ∈ completions G (X ∪ batchState p u))
    (hv : Z ∈ completions G (X ∪ batchState p v)) : u = v := by
  have hz := (mem_filter.mp (mem_filter.mp hu).1).1
  funext i
  have he : pick p i (u i) = pick p i (v i) :=
    (allStates_closed G).inj Z hz
      ((mem_filter.mp hu).2 (mem_union_right X (pick_in_batch p u i)))
      ((mem_filter.mp hv).2 (mem_union_right X (pick_in_batch p v i))) rfl
  exact (p i).injective (congrArg Prod.snd he)

/-- Applying a safe block multiplies a uniform lower bound for its children
by the number of available safe assignments. -/
theorem grow {n d j : ℕ} {G : SimpleGraph (V n d)} {X : State n d}
    {c : Fin n → Fin K} {R : Finset (Fin K)} {k : Fin K} {B : ℝ}
    (hx : X ∈ allStates G) (hr : ∀ i, i ∈ rows X ↔ c i ∉ R)
    (hp : ∀ i, c i ∈ R → slots d j ≤ (palettes G X i).card)
    (hk : k ∈ R) (step : Step G (block c k) (slots d j)) (hB : 0 ≤ B)
    (ih : ∀ Y : State n d, Y ∈ allStates G →
      (∀ i, i ∈ rows Y ↔ c i ∉ R.erase k) →
      (∀ i, c i ∈ R.erase k → slots d (j+1) ≤ (palettes G Y i).card) →
      B ≤ (completions G Y).card) :
    factor d j ^ (block c k).card * B ≤ (completions G X).card := by
  have targets (r : Fin n) : ∃ D ⊆ palettes G X r,
      D.card = if c r ∈ R then slots d j else 0 := by
    by_cases h : c r ∈ R
    · rw [ite_eq_left h]
      exact exists_subset_card_eq (hp r h)
    · exact ⟨∅, empty_subset _, by simp [h]⟩
  choose A ha ht using targets
  have current (i : ↥(block c k)) : c i ∈ R := by
    rw [(mem_filter.mp i.property).2]
    exact hk
  let e (i : ↥(block c k)) : ↥(A i) ≃ Fin (slots d j) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht, ite_eq_left (current i)])
  let p : Scheme (block c k) d (slots d j) :=
    fun i => (e i).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let U := univ.filter fun u => safeBatch G p A u
  let F (u : ↥(block c k) → Fin (slots d j)) := completions G (X ∪ batchState p u)
  have many : factor d j ^ (block c k).card ≤ (U.card : ℝ) := by
    apply step p A
    intro r
    rw [ht]
    split <;> simp
  have lower (u) (hu : u ∈ U) : B ≤ ((F u).card : ℝ) := by
    have safe : safeBatch G p A u := (mem_filter.mp hu).2
    have fresh (i : ↥(block c k)) : i.val ∉ rows X :=
      fun h => (hr i).mp h (current i)
    have free (i : ↥(block c k)) : Free G X (pick p i (u i)) :=
      (mem_filter.mp (ha i ((e i).symm (u i)).property)).2
    apply ih _ (batch_legal hx fresh free safe)
    · intro r
      rw [batch_rows, hr, block, mem_filter, mem_erase]
      simp only [mem_univ, true_and, not_and]
      by_cases h : c r = k <;> simp [h]
    · intro r h
      exact batch_palette safe r (ha r) ((ht r).trans (ite_eq_left (mem_erase.mp h).2))
  have disj : (U : Set (↥(block c k) → Fin (slots d j))).PairwiseDisjoint F := by
    intro u _ v _ h
    exact disjoint_left.mpr fun _ hu hv => h (batch_unique hu hv)
  have sub : U.biUnion F ⊆ completions G X := by
    intro Z hZ
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hZ
    obtain ⟨hfull, hchild⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hfull, fun _ h => hchild (mem_union_left _ h)⟩
  calc
    _ ≤ (U.card : ℝ) * B := mul_le_mul_of_nonneg_right many hB
    _ = ∑ _u ∈ U, B := by simp
    _ ≤ ∑ u ∈ U, ((F u).card : ℝ) := sum_le_sum lower
    _ = ((U.biUnion F).card : ℝ) := by rw [card_biUnion disj, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card sub)

end
end Transversals.Sparse
