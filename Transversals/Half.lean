module

public import Transversals.Catalogue
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! The sharp counting bound when each part contains a designated independent
half. Only edges between distinct parts matter. -/

namespace Transversals.Half
open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical
noncomputable section

variable {n d : ℕ}

private def patterns (n : ℕ) : Finset (Finset (Fin n)) :=
  insert ∅ (insert univ (univ.image fun i : Fin n => ({i} : Finset (Fin n))))

private lemma patterns_card (hn : 2 ≤ n) : (patterns n).card = n + 2 := by
  have hu : (univ : Finset (Fin n)) ∉ univ.image (fun i => ({i} : Finset (Fin n))) := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have h1 := congrArg Finset.card hi
    simp at h1
    omega
  have he : (∅ : Finset (Fin n)) ≠ univ := by
    intro h
    have h0 := congrArg Finset.card h
    simp at h0
    omega
  unfold patterns
  rw [card_insert_of_notMem (by simp [he]), card_insert_of_notMem hu,
    card_image_of_injective _ (fun _ _ h => singleton_inj.mp h), card_univ, Fintype.card_fin]

variable (A : Fin n → Finset (Fin (2*d)))

private def box (s : Finset (Fin n)) : Finset (Fin n → Fin (2*d)) :=
  Fintype.piFinset fun i => if i ∈ s then (A i)ᶜ else A i

private lemma box_iff {s : Finset (Fin n)} {f : Fin n → Fin (2*d)} :
    f ∈ box A s ↔ ∀ i, (f i ∉ A i ↔ i ∈ s) := by
  rw [box, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

private lemma other_card (ha : ∀ i, (A i).card = d) (i : Fin n) :
    (A i)ᶜ.card = d := by
  rw [card_compl, Fintype.card_fin, ha]
  omega

private lemma candidates_card (hn : 2 ≤ n) (ha : ∀ i, (A i).card = d) :
    ((patterns n).biUnion (box A)).card = (n+2)*d^n := by
  have hd : (patterns n : Set (Finset (Fin n))).PairwiseDisjoint (box A) := by
    intro s _ t _ hst
    apply disjoint_left.mpr
    intro f hs ht
    exact hst (Finset.ext fun i => ((box_iff A).mp hs i).symm.trans ((box_iff A).mp ht i))
  have hc (s : Finset (Fin n)) : (box A s).card = d^n := by
    rw [box, Fintype.card_piFinset]
    simp [apply_ite Finset.card, other_card A ha, ha]
  rw [card_biUnion hd]
  simp only [hc, sum_const, smul_eq_mul, patterns_card hn]

/-- Fix the two ends of a conflict. In the remaining rows use the same half as
the second endpoint, since the first endpoint lies outside the designated half. -/
private def fibre (v w : V n d) : Finset (Fin n → Fin (2*d)) :=
  Fintype.piFinset fun i =>
    if i = v.1 then {v.2} else if i = w.1 then {w.2} else
    if w.2 ∈ A w.1 then A i else (A i)ᶜ

private lemma fibre_card (ha : ∀ i, (A i).card = d) (v w : V n d) (hne : v.1 ≠ w.1) :
    (fibre A v w).card = d^(n-2) := by
  rw [fibre, Fintype.card_piFinset]
  let S := ({v.1, w.1} : Finset (Fin n))ᶜ
  have hs : S.card = n-2 := by simp [S, card_compl, hne]; omega
  calc
    _ = ∏ i : Fin n, if i ∈ S then d else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i = v.1 <;> by_cases hj : i = w.1 <;>
        simp [S, hi, hj, apply_ite Finset.card, other_card A ha, ha]
    _ = _ := by rw [prod_ite_mem_eq S (fun _ => d), prod_const, hs]

variable (G : SimpleGraph (V n d))

private def targets (v : V n d) : Finset (V n d) :=
  univ.filter fun w => G.Adj v w ∧ v.1 ≠ w.1 ∧ (w.2 ∈ A w.1 ∨ v.1 < w.1)

/-- Edges outside the designated halves, counted once, from higher to lower row. -/
def outsideEdges : ℕ :=
  ∑ i, ∑ x ∈ (A i)ᶜ,
    (univ.filter fun w : V n d =>
      G.Adj (i,x) w ∧ w.1 < i ∧ w.2 ∉ A w.1).card

private def losses : Finset (Fin n → Fin (2*d)) :=
  univ.biUnion fun i => (A i)ᶜ.biUnion fun x =>
    (targets A G (i,x)).biUnion (fibre A (i,x))

private lemma total_targets (hb : ∀ v, degree G v ≤ d) (ha : ∀ i, (A i).card = d) :
    (∑ i, ∑ x ∈ (A i)ᶜ, (targets A G (i,x)).card) + outsideEdges A G ≤ n*d*d := by
  unfold outsideEdges
  rw [← sum_add_distrib]
  refine le_trans (b := ∑ _i : Fin n, d*d) (sum_le_sum fun i _ => ?_) (by simp [mul_assoc])
  rw [← sum_add_distrib]
  refine le_trans (b := ∑ _x ∈ (A i)ᶜ, d) (sum_le_sum fun x _ => ?_)
    (by simp [other_card A ha])
  let R := univ.filter fun w : V n d => G.Adj (i,x) w ∧ w.1 < i ∧ w.2 ∉ A w.1
  have hdis : Disjoint (targets A G (i,x)) R := by
    apply disjoint_left.mpr
    intro w hw hw'
    rcases (mem_filter.mp hw).2.2.2 with h | h
    · exact (mem_filter.mp hw').2.2.2 h
    · exact (not_lt.mpr (mem_filter.mp hw').2.2.1.le) h
  rw [← card_union_of_disjoint hdis]
  refine le_trans ?_ (hb (i,x))
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hw with hw | hw <;> exact (mem_filter.mp hw).2.1

private lemma losses_le (hb : ∀ v, degree G v ≤ d) (ha : ∀ i, (A i).card = d) :
    (losses A G).card + outsideEdges A G * d^(n-2) ≤ n*d*d*d^(n-2) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (d^(n-2)) (total_targets A G hb ha))
  rw [add_mul]
  apply Nat.add_le_add_right
  rw [sum_mul]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro x _
  apply card_biUnion_le.trans
  refine le_trans (b := ∑ _w ∈ targets A G (i,x), d^(n-2)) ?_ (by simp)
  apply sum_le_sum
  intro w hw
  exact (fibre_card A ha (i,x) w (mem_filter.mp hw).2.2.1).le

private lemma charge {f : Fin n → Fin (2*d)} {s : Finset (Fin n)}
    (hs : s ∈ patterns n) (hf : f ∈ box A s)
    (i j : Fin n) (hne : i ≠ j) (he : G.Adj (i, f i) (j, f j))
    (hi : f i ∉ A i) (hdir : f j ∈ A j ∨ i < j) : f ∈ losses A G := by
  refine mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨f i, mem_compl.mpr hi,
    mem_biUnion.mpr ⟨(j,f j), mem_filter.mpr ⟨mem_univ _, he, hne, hdir⟩, ?_⟩⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro k
  dsimp only
  by_cases hki : k = i
  · simp [hki]
  by_cases hkj : k = j
  · simp [hkj, hne.symm]
  rw [ite_eq_right hki, ite_eq_right hkj]
  have hp := (box_iff A).mp hf
  have his := (hp i).mp hi
  have hk : k ∈ s ↔ j ∈ s := by
    simp only [patterns, mem_insert, mem_image] at hs
    rcases hs with rfl | rfl | ⟨l, _, rfl⟩
    · simp
    · simp
    · rw [mem_singleton] at his
      simp [← his, hki, hne.symm]
  split
  · rename_i h
    exact Classical.byContradiction fun hk' => (hp j).mpr (hk.mp ((hp k).mp hk')) h
  · rename_i h
    exact mem_compl.mpr ((hp k).mpr (hk.mpr ((hp j).mp h)))

private lemma cover (hind : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj (i,x) (j,y)) :
    (patterns n).biUnion (box A) ⊆
      (univ.filter fun f : Fin n → Fin (2*d) =>
        ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)) ∪ losses A G := by
  intro f hf
  obtain ⟨s, hs, hf⟩ := mem_biUnion.mp hf
  apply mem_union.mpr
  by_cases hl : f ∈ losses A G
  · exact Or.inr hl
  refine Or.inl (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  intro i j hij he
  by_cases hi : f i ∈ A i
  · have hj : f j ∉ A j := fun hj => hind i j hij _ hi _ hj he
    exact hl (charge A G hs hf j i hij.symm he.symm hj (.inl hi))
  by_cases hj : f j ∈ A j
  · exact hl (charge A G hs hf i j hij he hi (.inl hj))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hl (charge A G hs hf i j hij he hi (.inr h))
  · exact hl (charge A G hs hf j i hij.symm he.symm hj (.inr h))

/-- Internal edges of the complementary halves give a positive correction. -/
theorem with_correction (hn : 1 ≤ n) (hb : ∀ v, degree G v ≤ d)
    (ha : ∀ i, (A i).card = d)
    (hind : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj (i,x) (j,y)) :
    2*d^n + outsideEdges A G * d^(n-2) ≤ transversalCount n d G := by
  by_cases h : 2 ≤ n
  · have hc := (card_le_card (cover A G hind)).trans (card_union_le _ _)
    rw [candidates_card A h ha, add_mul] at hc
    have hl := losses_le A G hb ha
    have he : n*d*d*d^(n-2) = n*d^n := by
      rw [mul_assoc n d d, ← sq, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    rw [he] at hl
    unfold transversalCount
    omega
  have hn1 : n = 1 := by omega
  subst n
  have hh : ∀ i j : Fin 1, i = j := fun _ _ => Subsingleton.elim _ _
  have hlt : ∀ i j : Fin 1, ¬ i < j := fun i j => (hh i j).not_lt
  simp [outsideEdges, hlt, transversalCount]

/-- The catalogue bound for graphs admitting an independent half in each part. -/
theorem independent_half (hn : 1 ≤ n) (hb : ∀ v, degree G v ≤ d)
    (ha : ∀ i, (A i).card = d)
    (hind : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj (i,x) (j,y)) :
    2*d^n ≤ transversalCount n d G :=
  (Nat.le_add_right _ _).trans (with_correction A G hn hb ha hind)

end
end Transversals.Half
