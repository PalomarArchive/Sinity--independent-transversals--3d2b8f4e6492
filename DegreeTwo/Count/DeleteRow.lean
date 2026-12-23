module

public import DegreeTwo.Count.Mask
public import DegreeTwo.Count.DefsX

@[expose] public section

/-!
# Deleting one row with a pairing of its incidences

`qpfull/bivar/README.md`, "Deleting a row": pair the eight incidences of a row into four pairs of
different slots, delete the row and join the outside labels of each pair (dropping dummy edges,
edges within a row and duplicate edges). The maximum degree stays at most two, and an outside
transversal is independent in the new graph exactly when it is independent in `G` and no pair has
both slots active. With the bound for one row less, there are at least `2 ^ n` of them.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

omit [Fintype R] in
private theorem includeV_inj {S : Finset R} {a b : Vertex ↥S}
    (h : Delete.includeV a = Delete.includeV b) : a = b := by
  unfold Delete.includeV at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Subtype.ext h1) h2

omit [Fintype R] in
/-- One slot holds at most one vertex. -/
private theorem sum_occ_le {S : Finset R} (occ : ℕ → Option (Vertex R)) (c : Prop)
    [Decidable c] (t : ℕ) :
    (∑ y : Vertex ↥S, if c ∧ occ t = some (Delete.includeV y) then 1 else 0) ≤
      if c then 1 else 0 := by
  by_cases hc : c
  · simp only [hc, true_and, ite_true]
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact includeV_inj (Option.some.inj (ha.2.symm.trans hb.2))
  · simp only [hc, false_and, ite_false, Finset.sum_const_zero, le_refl]

omit [Fintype R] in
/-- The partners of slot `s` in a list of pairs. -/
private theorem partner_sum {S : Finset R} (occ : ℕ → Option (Vertex R)) (s : ℕ) :
    ∀ l : List (ℕ × ℕ),
    (∑ y : Vertex ↥S, if (∃ p ∈ l, (p.1 = s ∧ occ p.2 = some (Delete.includeV y)) ∨
        (p.2 = s ∧ occ p.1 = some (Delete.includeV y))) then 1 else 0) ≤
      l.countP (fun p => p.1 == s) + l.countP (fun p => p.2 == s)
  | [] => by simp
  | p :: l => by
    have ih := partner_sum (S := S) occ s l
    have h1 : ∀ y : Vertex ↥S,
        (if (∃ p' ∈ p :: l, (p'.1 = s ∧ occ p'.2 = some (Delete.includeV y)) ∨
          (p'.2 = s ∧ occ p'.1 = some (Delete.includeV y))) then 1 else 0) ≤
        (if p.1 = s ∧ occ p.2 = some (Delete.includeV y) then 1 else 0) +
        (if p.2 = s ∧ occ p.1 = some (Delete.includeV y) then 1 else 0) +
        (if (∃ p' ∈ l, (p'.1 = s ∧ occ p'.2 = some (Delete.includeV y)) ∨
          (p'.2 = s ∧ occ p'.1 = some (Delete.includeV y))) then 1 else 0) := by
      intro y
      simp only [List.mem_cons, exists_eq_or_imp]
      split_ifs <;> grind
    refine le_trans (Finset.sum_le_sum fun y _ => h1 y) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have a1 := sum_occ_le (S := S) occ (p.1 = s) p.2
    have a2 := sum_occ_le (S := S) occ (p.2 = s) p.1
    simp only [List.countP_cons, beq_iff_eq]
    split_ifs at a1 a2 ⊢ <;> omega

omit [Fintype R] in
/-- A slot meets `slotSize q s` labels of the row. -/
private theorem slotSize_le_contacts {r : R} {q : ℕ} {loc : ℕ → Label}
    {occ : ℕ → Option (Vertex R)} (F : RowFrame G r q loc occ) {s : ℕ} {y : Vertex R}
    (hs : occ s = some y) : slotSize q s ≤ Delete.contacts G {r} y := by
  unfold slotSize Delete.contacts
  rw [popc_eq_card, ← Finset.card_filter]
  have hr : r ∈ ({r} : Finset R) := Finset.mem_singleton_self r
  apply Finset.card_le_card_of_injOn (fun l => ((⟨r, hr⟩ : ↥({r} : Finset R)), loc l))
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, G.symm ((F.adj_iff l y hl.1).mpr ⟨s, F.occ_lt s y hs, hl.2, hs⟩)⟩
  · intro l hl l' hl' h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl hl'
    exact F.loc_inj l l' hl.1 hl'.1 (congrArg Prod.snd h)

/-- The new edges: the occupants of the two slots of a pair, in different rows. -/
private def addRel (r : R) (occ : ℕ → Option (Vertex R)) (π : List (ℕ × ℕ))
    (x y : Vertex ↥(({r} : Finset R)ᶜ)) : Prop :=
  x.1 ≠ y.1 ∧ ∃ p ∈ π, (occ p.1 = some (Delete.includeV x) ∧ occ p.2 = some (Delete.includeV y)) ∨
    (occ p.1 = some (Delete.includeV y) ∧ occ p.2 = some (Delete.includeV x))

private theorem addRel_budget {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) {π : List (ℕ × ℕ)}
    (hcnt : ∀ s, s < nslots q →
      π.countP (fun p => p.1 == s) + π.countP (fun p => p.2 == s) = slotSize q s)
    (x : Vertex ↥(({r} : Finset R)ᶜ)) :
    Delete.deg (addRel r occ π) x ≤ Delete.contacts G {r} (Delete.includeV x) := by
  unfold Delete.deg
  by_cases hx : ∃ s, occ s = some (Delete.includeV x)
  · obtain ⟨s, hs⟩ := hx
    have hslt := F.occ_lt s _ hs
    calc (∑ y, if addRel r occ π x y then 1 else 0)
        ≤ ∑ y : Vertex ↥(({r} : Finset R)ᶜ), (if (∃ p ∈ π, (p.1 = s ∧
            occ p.2 = some (Delete.includeV y)) ∨
            (p.2 = s ∧ occ p.1 = some (Delete.includeV y))) then 1 else 0) := by
          apply Finset.sum_le_sum
          intro y _
          by_cases h : addRel r occ π x y
          · obtain ⟨_, p, hp, hor⟩ := h
            have h' : ∃ p ∈ π, (p.1 = s ∧ occ p.2 = some (Delete.includeV y)) ∨
                (p.2 = s ∧ occ p.1 = some (Delete.includeV y)) := by
              refine ⟨p, hp, ?_⟩
              rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · exact Or.inl ⟨F.occ_inj _ _ _ e1 hs, e2⟩
              · exact Or.inr ⟨F.occ_inj _ _ _ e2 hs, e1⟩
            rw [ite_eq_left ⟨‹_›, p, hp, hor⟩, ite_eq_left h']
          · rw [ite_eq_right h]
            exact Nat.zero_le _
      _ ≤ π.countP (fun p => p.1 == s) + π.countP (fun p => p.2 == s) := partner_sum occ s π
      _ = slotSize q s := hcnt s hslt
      _ ≤ _ := slotSize_le_contacts F hs
  · have hn : ∀ y, ¬ addRel r occ π x y := by
      rintro y ⟨_, p, _, hor⟩
      rcases hor with ⟨e1, _⟩ | ⟨_, e2⟩
      · exact hx ⟨_, e1⟩
      · exact hx ⟨_, e2⟩
    simp only [hn, ite_false, Finset.sum_const_zero]
    exact Nat.zero_le _

/-- The deletion move of row `r` along the pairing. -/
private def pairMove {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (π : List (ℕ × ℕ))
    (hcnt : ∀ s, s < nslots q →
      π.countP (fun p => p.1 == s) + π.countP (fun p => p.2 == s) = slotSize q s) :
    Delete.Move G ({r} : Finset R) where
  add := addRel r occ π
  symm := by
    rintro x y ⟨hne, p, hp, hor⟩
    exact ⟨fun e => hne e.symm, p, hp, hor.symm⟩
  cross := fun h => h.1
  budget := addRel_budget F hcnt

/-- **The one-row deletion bound.** -/
theorem deletion_count {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (_hq : typeOK q = true) (π : List (ℕ × ℕ))
    (hπ : pairingOK q π = true) (hb : BoundAt (Fintype.card R - 1)) (h2 : 2 ≤ Fintype.card R) :
    2 ^ Fintype.card R ≤ ((legalPT G).filter fun X =>
      X r = none ∧ (∀ i, i ≠ r → X i ≠ none) ∧ survM π (bmask occ q X) = true).card := by
  have hP := hπ
  simp only [pairingOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.mem_range] at hP
  obtain ⟨⟨_, hne⟩, hcnt⟩ := hP
  let M := pairMove F π hcnt
  let G' := Delete.rewire M
  have hcard : Fintype.card ↥(({r} : Finset R)ᶜ) = Fintype.card R - 1 := by
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton]
  have hB : Bound G' := hb _ G' hcard
  unfold Bound at hB
  rw [hcard, show Fintype.card R - 1 + 1 = Fintype.card R by omega] at hB
  refine le_trans hB ?_
  have hmem : ∀ i : R, i ≠ r → i ∈ (({r} : Finset R)ᶜ) := fun i h =>
    Finset.mem_compl.mpr (fun hm => h (Finset.mem_singleton.mp hm))
  let Φ : Choice ↥(({r} : Finset R)ᶜ) → PT R := fun x i =>
    if h : i = r then none else some (x ⟨i, hmem i h⟩)
  have hΦr : ∀ x, Φ x r = none := fun x => dite_eq_left rfl
  have hΦu : ∀ x (u : ↥(({r} : Finset R)ᶜ)), Φ x u.1 = some (x u) := by
    intro x u
    have hu : u.1 ≠ r := fun e => (Finset.mem_compl.mp u.2) (Finset.mem_singleton.mpr e)
    simp only [Φ, dite_eq_right hu]
  have hΦs : ∀ x (i : R) (a : Label), Φ x i = some a →
      ∃ h : i ≠ r, a = x ⟨i, hmem i h⟩ := by
    intro x i a h
    by_cases hi : i = r
    · rw [hi, hΦr] at h
      exact absurd h (by simp)
    · exact ⟨hi, Option.some.inj (h.symm.trans (hΦu x ⟨i, hmem i hi⟩))⟩
  set S := ((legalPT G).filter fun X =>
      X r = none ∧ (∀ i, i ≠ r → X i ≠ none) ∧ survM π (bmask occ q X) = true) with hS
  have hin : ∀ x, Legal G' x → Φ x ∈ S := by
    intro x hx
    rw [hS, Finset.mem_filter]
    refine ⟨?_, hΦr x, ?_, ?_⟩
    · -- legal in `G`
      rw [legalPT, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i j a b hi hj hadj
      obtain ⟨hi', ha⟩ := hΦs x i a hi
      obtain ⟨hj', hb'⟩ := hΦs x j b hj
      subst ha
      subst hb'
      exact hx ⟨i, hmem i hi'⟩ ⟨j, hmem j hj'⟩ (Or.inl hadj)
    · intro i hi
      have := hΦu x ⟨i, hmem i hi⟩
      simp only at this
      rw [this]
      simp
    · -- survival
      rw [survM, List.all_eq_true]
      intro p hp
      obtain ⟨⟨hne', _⟩, _⟩ := hne p hp
      rw [testBit_bmask, testBit_bmask]
      have key : ¬ ((p.1 < nslots q ∧ ∃ y, occ p.1 = some y ∧ Φ x y.1 = some y.2) ∧
          (p.2 < nslots q ∧ ∃ y, occ p.2 = some y ∧ Φ x y.1 = some y.2)) := by
        rintro ⟨⟨_, y, hy, hXy⟩, ⟨_, y', hy', hXy'⟩⟩
        obtain ⟨hyr, e1⟩ := hΦs x y.1 y.2 hXy
        obtain ⟨hyr', e2⟩ := hΦs x y'.1 y'.2 hXy'
        have huu : (⟨y.1, hmem y.1 hyr⟩ : ↥(({r} : Finset R)ᶜ)) ≠ ⟨y'.1, hmem y'.1 hyr'⟩ := by
          intro e
          have h1 : y.1 = y'.1 := congrArg Subtype.val e
          have hyy : y = y' := Prod.ext h1 (by rw [e1, e2, e])
          rw [hyy] at hy
          exact hne' (F.occ_inj _ _ _ hy hy')
        apply hx ⟨y.1, hmem y.1 hyr⟩ ⟨y'.1, hmem y'.1 hyr'⟩
        refine Or.inr ⟨huu, p, hp, Or.inl ⟨?_, ?_⟩⟩
        · show occ p.1 = some (y.1, x ⟨y.1, hmem y.1 hyr⟩)
          rw [hy, ← e1]
        · show occ p.2 = some (y'.1, x ⟨y'.1, hmem y'.1 hyr'⟩)
          rw [hy', ← e2]
      by_cases hA : p.1 < nslots q ∧ ∃ y, occ p.1 = some y ∧ Φ x y.1 = some y.2
      · have hB' : ¬ (p.2 < nslots q ∧ ∃ y, occ p.2 = some y ∧ Φ x y.1 = some y.2) :=
          fun h => key ⟨hA, h⟩
        rw [decide_eq_true hA, decide_eq_false hB']
        rfl
      · rw [decide_eq_false hA]
        rfl
  have key : ∀ (inst : Fintype {x : Choice ↥(({r} : Finset R)ᶜ) // Legal G' x}),
      Fintype.card {x : Choice ↥(({r} : Finset R)ᶜ) // Legal G' x} ≤ S.card := by
    intro inst
    refine le_trans (Fintype.card_le_of_injective
      (fun x : {x : Choice ↥(({r} : Finset R)ᶜ) // Legal G' x} =>
        (⟨Φ x.1, hin x.1 x.2⟩ : ↥S)) ?_) (Fintype.card_coe S).le
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    apply Subtype.ext
    funext u
    have := congrFun (congrArg Subtype.val h) u.1
    simp only [hΦu] at this
    exact Option.some.inj this
  unfold count
  exact key _

end DegreeTwo.Count
