module

public import DegreeTwo.Count.Block
public import DegreeTwo.Count.DefsX

@[expose] public section

/-!
# Hits on a row

`hitsOn G X r` counts the conflicts between labels of `r` and chosen labels of `X`. The chosen
labels send at most `2 · psize X` hits in all; every blocked label receives one or two.
(Used by the hit-counting terms of orders 11 and 12.)
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The chosen neighbours of the label `a` of row `r`. -/
def hitters (G : Graph R) (X : PT R) (r : R) (a : Label) : Finset (Vertex R) :=
  Finset.univ.filter fun y => X y.1 = some y.2 ∧ G.adj (r, a) y

/-- The number of hits on row `r`. -/
def hitsOn (G : Graph R) (X : PT R) (r : R) : ℕ := ∑ a : Label, (hitters G X r a).card

/-- The labels of `r` with exactly one chosen neighbour. -/
def singly (G : Graph R) (X : PT R) (r : R) : Finset Label :=
  Finset.univ.filter fun a => (hitters G X r a).card = 1

theorem hitters_card_le (G : Graph R) (X : PT R) (r : R) (a : Label) :
    (hitters G X r a).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) (OneRow.card_adj_le G (r, a))
  intro y hy
  rw [hitters, Finset.mem_filter] at hy
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hy.2.2⟩

theorem mem_freeAt_iff_hitters (G : Graph R) (X : PT R) (r : R) (a : Label) :
    a ∈ freeAt G X r ↔ hitters G X r a = ∅ := by
  rw [mem_freeAt, hitters, Finset.filter_eq_empty_iff]
  constructor
  · rintro h y - ⟨hx, hadj⟩
    exact h y.1 y.2 hx hadj
  · intro h j b hj hadj
    exact h (Finset.mem_univ (j, b)) ⟨hj, hadj⟩

theorem hitters_ext_self (G : Graph R) (X : PT R) (r : R) (b a : Label) :
    hitters G (ext X r b) r a = hitters G X r a := by
  unfold hitters
  apply Finset.filter_congr
  intro y _
  constructor
  · rintro ⟨hx, hadj⟩
    rw [ext_ne X b (fun e => G.cross hadj e.symm)] at hx
    exact ⟨hx, hadj⟩
  · rintro ⟨hx, hadj⟩
    rw [ext_ne X b (fun e => G.cross hadj e.symm)]
    exact ⟨hx, hadj⟩

theorem freeAt_eq_card' (G : Graph R) (X : PT R) (r : R) :
    freeAt G X r = Finset.univ.filter fun a => (hitters G X r a).card = 0 := by
  ext a
  rw [mem_freeAt_iff_hitters, Finset.mem_filter, Finset.card_eq_zero]
  simp

theorem freeAt_eq_card (G : Graph R) (X : PT R) (r : R) :
    (freeAt G X r).card = ∑ a : Label, if (hitters G X r a).card = 0 then 1 else 0 := by
  rw [freeAt_eq_card', Finset.card_filter]

/-- Hits counted by a list of slot masks. -/
theorem hitsAux_eq (ls : List ℕ) (m : ℕ) :
    hitsAux ls m = ∑ s ∈ Finset.range ls.length,
      if m.testBit s = true then popc 4 (ls.getD s 0) else 0 := by
  induction ls generalizing m with
  | nil => simp [hitsAux]
  | cons l ls ih =>
    rw [hitsAux, ih, List.length_cons, Finset.sum_range_succ', Nat.add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro s _
      rw [Nat.testBit_div_two]
      simp
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

/-- In a frame, the hits are the sizes of the active slots. -/
theorem RowFrame.hits_eq {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (_hq : typeOK q = true) (X : PT R) :
    hitsOn G X r = hitsM q (bmask occ q X) := by
  -- the hits of a local label are its active slots
  have hloc : ∀ l, l < 4 → (hitters G X r (loc l)).card =
      ((Finset.range (nslots q)).filter fun s =>
        (∃ y, occ s = some y ∧ X y.1 = some y.2) ∧ slotHas q s l = true).card := by
    intro l hl
    have himg : ((Finset.range (nslots q)).filter fun s =>
        (∃ y, occ s = some y ∧ X y.1 = some y.2) ∧ slotHas q s l = true).image occ =
        (hitters G X r (loc l)).image some := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, hitters,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, ⟨hs, ⟨y, hy, hx⟩, hsl⟩, rfl⟩
        exact ⟨y, ⟨hx, (F.adj_iff l y hl).mpr ⟨s, hs, hsl, hy⟩⟩, hy.symm⟩
      · rintro ⟨y, ⟨hx, hadj⟩, rfl⟩
        obtain ⟨s, hs, hsl, hy⟩ := (F.adj_iff l y hl).mp hadj
        exact ⟨s, ⟨hs, ⟨y, hy, hx⟩, hsl⟩, hy⟩
    rw [← Finset.card_image_of_injective _ (Option.some_injective (Vertex R)), ← himg,
      Finset.card_image_of_injOn]
    intro s hs s' _ he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs
    obtain ⟨-, ⟨y, hy, -⟩, -⟩ := hs
    exact F.occ_inj s s' y hy (he ▸ hy)
  -- the sum over labels is the sum over local labels
  have himg : (Finset.range 4).image loc = Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    exact F.loc_surj a
  have hsum : hitsOn G X r = ∑ l ∈ Finset.range 4, (hitters G X r (loc l)).card := by
    rw [hitsOn, ← himg, Finset.sum_image]
    intro l hl l' hl' h
    exact F.loc_inj l l' (Finset.mem_range.mp hl) (Finset.mem_range.mp hl') h
  rw [hsum, Finset.sum_congr rfl fun l hl => hloc l (Finset.mem_range.mp hl)]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, hitsM, hitsAux_eq, lmasks_length]
  apply Finset.sum_congr rfl
  intro s hs
  rw [testBit_bmask]
  by_cases hp : ∃ y, occ s = some y ∧ X y.1 = some y.2
  · have hd : decide (s < nslots q ∧ ∃ y, occ s = some y ∧ X y.1 = some y.2) = true :=
      decide_eq_true ⟨Finset.mem_range.mp hs, hp⟩
    rw [ite_eq_left hd, popc_eq_card, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro l _
    simp only [hp, true_and, slotHas, lmask]
  · have hd : decide (s < nslots q ∧ ∃ y, occ s = some y ∧ X y.1 = some y.2) = false :=
      decide_eq_false fun h => hp h.2
    rw [hd]
    simp [hp]

theorem Layout.hits_eq (lay : Layout G) (X : PT R) (r : R) :
    hitsOn G X r = hitsM (lay.q r) (rmask lay X r) := by
  exact (lay.frame r).hits_eq (lay.q_ok r) X

/-- The chosen labels send at most two hits each. -/
theorem hits_total (G : Graph R) (X : PT R) : ∑ r, hitsOn G X r ≤ 2 * psize X := by
  have hy : ∀ y : Vertex R, (∑ v : Vertex R,
      if X y.1 = some y.2 ∧ G.adj v y then 1 else 0) ≤ if X y.1 = some y.2 then 2 else 0 := by
    intro y
    by_cases hx : X y.1 = some y.2
    · simp only [hx, true_and, ite_true]
      rw [← Finset.card_filter]
      refine le_trans (Finset.card_le_card ?_) (OneRow.card_adj_le G y)
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, G.symm hv.2⟩
    · simp [hx]
  have hrow :
      ∀ i : R, (∑ b : Label, if X i = some b then 2 else 0) = if X i ≠ none then 2 else 0 := by
    intro i
    cases hX : X i with
    | none => simp
    | some c => simp
  calc ∑ r, hitsOn G X r
      = ∑ v : Vertex R, ∑ y : Vertex R, if X y.1 = some y.2 ∧ G.adj v y then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro a _
        rw [hitters, Finset.card_filter]
    _ = ∑ y : Vertex R, ∑ v : Vertex R, if X y.1 = some y.2 ∧ G.adj v y then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ y : Vertex R, if X y.1 = some y.2 then 2 else 0 := Finset.sum_le_sum fun y _ => hy y
    _ = ∑ i : R, if X i ≠ none then 2 else 0 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => hrow i
    _ = 2 * psize X := by
        rw [psize, Finset.card_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split <;> rfl

/-- Every blocked label receives a hit. -/
theorem blocked_le_hits (G : Graph R) (X : PT R) (r : R) :
    4 - (freeAt G X r).card ≤ hitsOn G X r := by
  have h4 : 4 ≤ (freeAt G X r).card + hitsOn G X r := by
    rw [freeAt_eq_card, hitsOn, ← Finset.sum_add_distrib]
    calc 4 = ∑ _a : Label, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => by split <;> omega
  omega

/-- A blocked label receives one or two hits: the singly blocked labels number
`2 (4 - b) - h`. -/
theorem singly_card (G : Graph R) (X : PT R) (r : R) :
    (singly G X r).card + hitsOn G X r = 2 * (4 - (freeAt G X r).card) := by
  have hc :
      (freeAt G X r).card + (Finset.univ.filter fun a => (hitters G X r a).card ≠ 0).card = 4 := by
    rw [freeAt_eq_card', Finset.card_filter_add_card_filter_not]
    rfl
  have h : (singly G X r).card + hitsOn G X r =
      2 * (Finset.univ.filter fun a => (hitters G X r a).card ≠ 0).card := by
    rw [singly, hitsOn, Finset.card_filter, Finset.card_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have := hitters_card_le G X r a
    interval_cases (hitters G X r a).card <;> simp
  omega

/-- Hits and free labels of a row do not depend on its own choice. -/
theorem hitsOn_ext_self (G : Graph R) (X : PT R) (r : R) (b : Label) :
    hitsOn G (ext X r b) r = hitsOn G X r := by
  simp only [hitsOn, hitters_ext_self]

theorem freeAt_ext_self (G : Graph R) (X : PT R) (r : R) (b : Label) :
    freeAt G (ext X r b) r = freeAt G X r := by
  ext a
  rw [mem_freeAt_iff_hitters, mem_freeAt_iff_hitters, hitters_ext_self]

/-- The hits on the rows in a set `T` not containing `r` number at most
`2 · psize X - (hits on r)`. -/
theorem hits_sum_le (G : Graph R) (X : PT R) (r : R) (T : Finset R) (hT : r ∉ T) :
    ∑ r' ∈ T, hitsOn G X r' + hitsOn G X r ≤ 2 * psize X := by
  calc ∑ r' ∈ T, hitsOn G X r' + hitsOn G X r = ∑ r' ∈ insert r T, hitsOn G X r' := by
        rw [Finset.sum_insert hT, Nat.add_comm]
    _ ≤ ∑ r', hitsOn G X r' := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ 2 * psize X := hits_total G X

/-- The blocked labels of the rows in a set `T` not containing `r` number at most
`2 · psize X - (hits on r)`. -/
theorem blocked_sum_le (G : Graph R) (X : PT R) (r : R) (T : Finset R) (hT : r ∉ T) :
    ∑ r' ∈ T, (4 - (freeAt G X r').card) + hitsOn G X r ≤ 2 * psize X := by
  refine le_trans ?_ (hits_sum_le G X r T hT)
  have := Finset.sum_le_sum fun r' (_ : r' ∈ T) => blocked_le_hits G X r'
  omega

end DegreeTwo.Count
