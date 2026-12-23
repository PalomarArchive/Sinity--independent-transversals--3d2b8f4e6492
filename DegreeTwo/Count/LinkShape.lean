module

public import DegreeTwo.Count.Mask

@[expose] public section

/-!
# The shape of a link between two rows with frames

Two rows spanning at most two conflicts: no conflict; one conflict (one slot meeting one label on
each side); two independent conflicts (two slots meeting different single labels on each side);
or two conflicts sharing a label (the row of the shared label has two slots meeting that label,
and is of type `0` by `hsend`; the other row has one slot meeting two labels).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Finite facts about slot masks -/

private theorem typeOK_cases {q : ℕ} (hq : typeOK q = true) :
    q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
  simpa [typeOK, or_assoc] using hq

/-- A slot meeting exactly the label `l` has mask `1 <<< l`. -/
private theorem lmask_one {q s l : ℕ} (hq : typeOK q = true) (hs : s < nslots q) (hl : l < 4)
    (h : ∀ l', l' < 4 → slotHas q s l' = decide (l' = l)) : lmask q s = 1 <<< l := by
  have key : ∀ q', (q' = 0 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5) → ∀ s, s < nslots q' →
      ∀ l, l < 4 → (∀ l', l' < 4 → slotHas q' s l' = decide (l' = l)) → lmask q' s = 1 <<< l := by
    rintro q' (rfl | rfl | rfl | rfl | rfl) <;> decide
  exact key q (typeOK_cases hq) s hs l hl h

/-- A slot meeting exactly the labels `l1`, `l2` has mask `(1 <<< l1) ||| (1 <<< l2)`. -/
private theorem lmask_two {q s l1 l2 : ℕ} (hq : typeOK q = true) (hs : s < nslots q)
    (hl1 : l1 < 4) (hl2 : l2 < 4)
    (h : ∀ l', l' < 4 → slotHas q s l' = (decide (l' = l1) || decide (l' = l2))) :
    lmask q s = (1 <<< l1) ||| (1 <<< l2) := by
  have key : ∀ q', (q' = 0 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5) → ∀ s, s < nslots q' →
      ∀ l1, l1 < 4 → ∀ l2, l2 < 4 →
      (∀ l', l' < 4 → slotHas q' s l' = (decide (l' = l1) || decide (l' = l2))) →
      lmask q' s = (1 <<< l1) ||| (1 <<< l2) := by
    rintro q' (rfl | rfl | rfl | rfl | rfl) <;> decide
  exact key q (typeOK_cases hq) s hs l1 hl1 l2 hl2 h

private theorem single_shift {l : ℕ} (hl : l < 4) : isSingle (1 <<< l) = true := by
  have key : ∀ l, l < 4 → isSingle (1 <<< l) = true := by decide
  exact key l hl

private theorem shift_ne {l1 l2 : ℕ} (hl1 : l1 < 4) (hl2 : l2 < 4) (h : l1 ≠ l2) :
    (1 <<< l1) ≠ (1 <<< l2) := by
  have key : ∀ a, a < 4 → ∀ b, b < 4 → a ≠ b → (1 <<< a) ≠ (1 <<< b) := by decide
  exact key l1 hl1 l2 hl2 h

/-! ## `linkOK` for the four shapes -/

private theorem linkOK_one {q s l : ℕ} (hs : s ∈ extSlots q) (hl : l < 4)
    (hm : lmask q s = 1 <<< l) : linkOK q [s] [l] = true := by
  simp [linkOK, hs, hl, hm]

private theorem linkOK_onetwo {q s l1 l2 : ℕ} (hs : s ∈ extSlots q) (hl1 : l1 < 4) (hl2 : l2 < 4)
    (hne : l1 ≠ l2) (hm : lmask q s = (1 <<< l1) ||| (1 <<< l2)) :
    linkOK q [s] [l1, l2] = true := by
  simp [linkOK, hs, hl1, hl2, hne, hm]

private theorem linkOK_twotwo {q s t l1 l2 : ℕ} (hs : s ∈ extSlots q) (ht : t ∈ extSlots q)
    (hst : s ≠ t) (hq4 : q < 4) (hl1 : l1 < 4) (hl2 : l2 < 4) (hne : l1 ≠ l2)
    (hm1 : lmask q s = 1 <<< l1) (hm2 : lmask q t = 1 <<< l2) :
    linkOK q [s, t] [l1, l2] = true := by
  simp [linkOK, hs, ht, hst, hq4, hl1, hl2, hne, hm1, hm2]

private theorem linkOK_twoone {q s t l : ℕ} (hs : s ∈ extSlots q) (ht : t ∈ extSlots q)
    (hst : s ≠ t) (hq0 : q = 0) (hl : l < 4)
    (hm1 : lmask q s = 1 <<< l) (hm2 : lmask q t = 1 <<< l) :
    linkOK q [s, t] [l] = true := by
  subst hq0
  simp [linkOK, hs, ht, hst, hl, hm1, hm2]

/-! ## The dictionary between slots and adjacencies -/

omit [Fintype R] in
/-- The labels a slot meets are the labels adjacent to its occupant. -/
private theorem meets_iff {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) {s : ℕ} {y : Vertex R} (hs : occ s = some y) {l : ℕ}
    (hl : l < 4) : slotHas q s l = true ↔ G.adj (r, loc l) y := by
  constructor
  · intro h
    exact (F.adj_iff l y hl).mpr ⟨s, F.occ_lt s y hs, h, hs⟩
  · intro h
    obtain ⟨s', -, hsl, hs'⟩ := (F.adj_iff l y hl).mp h
    rw [F.occ_inj s' s y hs' hs] at hsl
    exact hsl

omit [Fintype R] in
/-- A label `b` of `r'` adjacent to the label `loc l` of `r` and to no other label of `r` sits in
a slot of mask `1 <<< l`. -/
private theorem slot_single {r r' : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (hq : typeOK q = true) {a b : Label} {l : ℕ} (hl : l < 4)
    (hla : loc l = a) (h : ∀ x, G.adj (r, x) (r', b) ↔ x = a) :
    ∃ s, occ s = some (r', b) ∧ lmask q s = 1 <<< l := by
  have hab : G.adj (r, loc l) (r', b) := by rw [h, hla]
  obtain ⟨s, hs, -, hocc⟩ := (F.adj_iff l _ hl).mp hab
  refine ⟨s, hocc, lmask_one hq hs hl fun l' hl' => ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff, meets_iff F hocc hl', h, ← hla]
  exact ⟨fun e => F.loc_inj l' l hl' hl e, fun e => by rw [e]⟩

omit [Fintype R] in
/-- A label `b` of `r'` adjacent to exactly the labels `loc l1`, `loc l2` of `r` sits in a slot
of mask `(1 <<< l1) ||| (1 <<< l2)`. -/
private theorem slot_double {r r' : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (hq : typeOK q = true) {a1 a2 b : Label} {l1 l2 : ℕ}
    (hl1 : l1 < 4) (hl2 : l2 < 4) (hla1 : loc l1 = a1) (hla2 : loc l2 = a2)
    (h : ∀ x, G.adj (r, x) (r', b) ↔ x = a1 ∨ x = a2) :
    ∃ s, occ s = some (r', b) ∧ lmask q s = (1 <<< l1) ||| (1 <<< l2) := by
  have hab : G.adj (r, loc l1) (r', b) := by rw [h, hla1]; exact Or.inl rfl
  obtain ⟨s, hs, -, hocc⟩ := (F.adj_iff l1 _ hl1).mp hab
  refine ⟨s, hocc, lmask_two hq hs hl1 hl2 fun l' hl' => ?_⟩
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    meets_iff F hocc hl', h, ← hla1, ← hla2]
  constructor
  · rintro (e | e)
    · exact Or.inl (F.loc_inj l' l1 hl' hl1 e)
    · exact Or.inr (F.loc_inj l' l2 hl' hl2 e)
  · rintro (e | e) <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl

omit [Fintype R] in
/-- Completeness: a slot holding a label of `r'` holds a label `b` adjacent to some label of
`r`. -/
private theorem compl {r r' : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (hq : typeOK q = true) {sl : List ℕ}
    (h : ∀ s b x, occ s = some (r', b) → G.adj (r, x) (r', b) → s ∈ sl) :
    ∀ s y, occ s = some y → y.1 = r' → s ∈ sl := by
  rintro s ⟨y1, y2⟩ hs hy
  simp only at hy
  subst hy
  obtain ⟨l, hl, hsl⟩ := slot_meets hq (F.occ_lt s _ hs)
  exact h s y2 (loc l) hs ((meets_iff F hs hl).mp hsl)

omit [Fintype R] in
private theorem two_ne {occ : ℕ → Option (Vertex R)} {r' : R} {b1 b2 : Label} {s1 s2 : ℕ}
    (hb : b1 ≠ b2) (hs1 : occ s1 = some (r', b1)) (hs2 : occ s2 = some (r', b2)) : s1 ≠ s2 := by
  intro h
  rw [h, hs2] at hs1
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hs1
  exact hb hs1.symm

omit [Fintype R] in
/-- **Link shapes.** `hext`: the slots holding labels of the other row are external. `hsend`: a
row with one label adjacent to two labels of the other row, on a link of exactly these two
conflicts, has type `0`. `h4`: in types `4`, `5` no two slots meeting different single labels
hold labels of the other row. -/
theorem link_shape {r r' : R} {q q' : ℕ} {loc loc' : ℕ → Label} {occ occ' : ℕ → Option (Vertex R)}
    (_hrr : r ≠ r') (F : RowFrame G r q loc occ) (F' : RowFrame G r' q' loc' occ')
    (hq : typeOK q = true) (hq' : typeOK q' = true) (hcard : (link G r r').card ≤ 2)
    (hext : ∀ s y, occ s = some y → y.1 = r' → s ∈ extSlots q)
    (hext' : ∀ s y, occ' s = some y → y.1 = r → s ∈ extSlots q')
    (hsend : ∀ x y0 y1 : Label, y0 ≠ y1 →
      (∀ a b, G.adj (r, a) (r', b) ↔ a = x ∧ (b = y0 ∨ b = y1)) → q = 0)
    (hsend' : ∀ x y0 y1 : Label, y0 ≠ y1 →
      (∀ a b, G.adj (r', a) (r, b) ↔ a = x ∧ (b = y0 ∨ b = y1)) → q' = 0)
    (h4 : 4 ≤ q → ∀ s t y z, s ≠ t → occ s = some y → occ t = some z → y.1 = r' → z.1 = r' →
      isSingle (lmask q s) = true → isSingle (lmask q t) = true → lmask q s ≠ lmask q t → False)
    (h4' : 4 ≤ q' → ∀ s t y z, s ≠ t → occ' s = some y → occ' t = some z → y.1 = r → z.1 = r →
      isSingle (lmask q' s) = true → isSingle (lmask q' t) = true →
        lmask q' s ≠ lmask q' t → False) :
    ∃ sl labs sl' labs' : List ℕ,
      linkOK q sl labs = true ∧ linkOK q' sl' labs' = true ∧
      sl.length = labs'.length ∧ sl'.length = labs.length ∧
      (∀ i, i < sl.length → occ (sl.getD i 0) = some (r', loc' (labs'.getD i 0))) ∧
      (∀ i, i < sl'.length → occ' (sl'.getD i 0) = some (r, loc (labs.getD i 0))) ∧
      (∀ s y, occ s = some y → y.1 = r' → s ∈ sl) ∧
      (∀ s y, occ' s = some y → y.1 = r → s ∈ sl') := by
  have hc : (link G r r').card = 0 ∨ (link G r r').card = 1 ∨ (link G r r').card = 2 := by omega
  rcases hc with hc | hc | hc
  · -- no conflict
    rw [Finset.card_eq_zero] at hc
    have hadj : ∀ x y, ¬ G.adj (r, x) (r', y) := by
      intro x y h
      have hm : (x, y) ∈ link G r r' := mem_link.mpr h
      rw [hc] at hm
      exact Finset.notMem_empty _ hm
    refine ⟨[], [], [], [], rfl, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), compl F hq ?_, compl F' hq' ?_⟩
    · intro s b x _ hx
      exact absurd hx (hadj x b)
    · intro s b x _ hx
      exact absurd (G.symm hx) (hadj b x)
  · -- one conflict
    obtain ⟨⟨a, b⟩, hE⟩ := Finset.card_eq_one.mp hc
    have hadj : ∀ x y, G.adj (r, x) (r', y) ↔ x = a ∧ y = b := by
      intro x y
      have h := (mem_link (G := G) (r := r) (s := r') (p := (x, y))).symm
      rw [hE] at h
      simp only [Finset.mem_singleton, Prod.mk.injEq] at h
      exact h
    have hadj' : ∀ y x, G.adj (r', y) (r, x) ↔ x = a ∧ y = b :=
      fun y x => ⟨fun h => (hadj x y).mp (G.symm h), fun h => G.symm ((hadj x y).mpr h)⟩
    obtain ⟨la, hla, hla'⟩ := F.loc_surj a
    obtain ⟨lb, hlb, hlb'⟩ := F'.loc_surj b
    obtain ⟨s, hs, hm⟩ := slot_single F hq (r' := r') (b := b) hla hla'
      (fun x => by rw [hadj]; simp)
    obtain ⟨s', hs', hm'⟩ := slot_single F' hq' (r' := r) (b := a) hlb hlb'
      (fun y => by rw [hadj']; simp)
    refine ⟨[s], [la], [s'], [lb], linkOK_one (hext s _ hs rfl) hla hm,
      linkOK_one (hext' s' _ hs' rfl) hlb hm', rfl, rfl, ?_, ?_, compl F hq ?_, compl F' hq' ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
      simp only [List.getD_cons_zero]
      rw [hs, hlb']
    · intro i hi
      obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
      simp only [List.getD_cons_zero]
      rw [hs', hla']
    · intro t c x ht hx
      obtain ⟨-, rfl⟩ := (hadj x c).mp hx
      rw [F.occ_inj t s _ ht hs]
      exact List.mem_singleton_self _
    · intro t c y ht hy
      obtain ⟨rfl, -⟩ := (hadj' y c).mp hy
      rw [F'.occ_inj t s' _ ht hs']
      exact List.mem_singleton_self _
  · -- two conflicts
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, hne, hE⟩ := Finset.card_eq_two.mp hc
    have hadj : ∀ x y, G.adj (r, x) (r', y) ↔ (x = a1 ∧ y = b1) ∨ (x = a2 ∧ y = b2) := by
      intro x y
      have h := (mem_link (G := G) (r := r) (s := r') (p := (x, y))).symm
      rw [hE] at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      exact h
    by_cases ha : a1 = a2
    · -- a shared label of `r`
      subst ha
      have hb : b1 ≠ b2 := fun h => hne (by rw [h])
      have hadj2 : ∀ x y, G.adj (r, x) (r', y) ↔ x = a1 ∧ (y = b1 ∨ y = b2) := by
        intro x y
        rw [hadj]
        exact and_or_left.symm
      have hadj2' : ∀ y x, G.adj (r', y) (r, x) ↔ x = a1 ∧ (y = b1 ∨ y = b2) :=
        fun y x => ⟨fun h => (hadj2 x y).mp (G.symm h), fun h => G.symm ((hadj2 x y).mpr h)⟩
      have hq0 : q = 0 := hsend a1 b1 b2 hb hadj2
      obtain ⟨la, hla, hla'⟩ := F.loc_surj a1
      obtain ⟨lb1, hlb1, hlb1'⟩ := F'.loc_surj b1
      obtain ⟨lb2, hlb2, hlb2'⟩ := F'.loc_surj b2
      have hlb12 : lb1 ≠ lb2 := fun h => hb (by rw [← hlb1', ← hlb2', h])
      obtain ⟨s1, hs1, hm1⟩ := slot_single F hq (r' := r') (b := b1) hla hla'
        (fun x => by rw [hadj2]; simp)
      obtain ⟨s2, hs2, hm2⟩ := slot_single F hq (r' := r') (b := b2) hla hla'
        (fun x => by rw [hadj2]; simp)
      obtain ⟨s', hs', hm'⟩ := slot_double F' hq' (r' := r) (b := a1) hlb1 hlb2 hlb1' hlb2'
        (fun y => by rw [hadj2']; simp)
      refine ⟨[s1, s2], [la], [s'], [lb1, lb2],
        linkOK_twoone (hext s1 _ hs1 rfl) (hext s2 _ hs2 rfl) (two_ne hb hs1 hs2) hq0 hla hm1 hm2,
        linkOK_onetwo (hext' s' _ hs' rfl) hlb1 hlb2 hlb12 hm', rfl, rfl, ?_, ?_,
        compl F hq ?_, compl F' hq' ?_⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simp only [List.getD_cons_zero]; rw [hs1, hlb1']
        · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [hs2, hlb2']
      · intro i hi
        obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
        simp only [List.getD_cons_zero]
        rw [hs', hla']
      · intro t c x ht hx
        obtain ⟨-, rfl | rfl⟩ := (hadj2 x c).mp hx
        · rw [F.occ_inj t s1 _ ht hs1]; simp
        · rw [F.occ_inj t s2 _ ht hs2]; simp
      · intro t c y ht hy
        obtain ⟨rfl, -⟩ := (hadj2' y c).mp hy
        rw [F'.occ_inj t s' _ ht hs']
        exact List.mem_singleton_self _
    by_cases hb : b1 = b2
    · -- a shared label of `r'`
      subst hb
      have hadj2 : ∀ x y, G.adj (r, x) (r', y) ↔ y = b1 ∧ (x = a1 ∨ x = a2) := by
        intro x y
        rw [hadj]
        constructor
        · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
          · exact ⟨e2, Or.inl e1⟩
          · exact ⟨e2, Or.inr e1⟩
        · rintro ⟨e2, e1 | e1⟩
          · exact Or.inl ⟨e1, e2⟩
          · exact Or.inr ⟨e1, e2⟩
      have hadj2' : ∀ y x, G.adj (r', y) (r, x) ↔ y = b1 ∧ (x = a1 ∨ x = a2) :=
        fun y x => ⟨fun h => (hadj2 x y).mp (G.symm h), fun h => G.symm ((hadj2 x y).mpr h)⟩
      have hq0 : q' = 0 := hsend' b1 a1 a2 ha hadj2'
      obtain ⟨la1, hla1, hla1'⟩ := F.loc_surj a1
      obtain ⟨la2, hla2, hla2'⟩ := F.loc_surj a2
      obtain ⟨lb, hlb, hlb'⟩ := F'.loc_surj b1
      have hla12 : la1 ≠ la2 := fun h => ha (by rw [← hla1', ← hla2', h])
      obtain ⟨s, hs, hm⟩ := slot_double F hq (r' := r') (b := b1) hla1 hla2 hla1' hla2'
        (fun x => by rw [hadj2]; simp)
      obtain ⟨s1', hs1', hm1'⟩ := slot_single F' hq' (r' := r) (b := a1) hlb hlb'
        (fun y => by rw [hadj2']; simp)
      obtain ⟨s2', hs2', hm2'⟩ := slot_single F' hq' (r' := r) (b := a2) hlb hlb'
        (fun y => by rw [hadj2']; simp)
      refine ⟨[s], [la1, la2], [s1', s2'], [lb],
        linkOK_onetwo (hext s _ hs rfl) hla1 hla2 hla12 hm,
        linkOK_twoone (hext' s1' _ hs1' rfl) (hext' s2' _ hs2' rfl) (two_ne ha hs1' hs2') hq0
          hlb hm1' hm2', rfl, rfl, ?_, ?_, compl F hq ?_, compl F' hq' ?_⟩
      · intro i hi
        obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
        simp only [List.getD_cons_zero]
        rw [hs, hlb']
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simp only [List.getD_cons_zero]; rw [hs1', hla1']
        · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [hs2', hla2']
      · intro t c x ht hx
        obtain ⟨rfl, -⟩ := (hadj2 x c).mp hx
        rw [F.occ_inj t s _ ht hs]
        exact List.mem_singleton_self _
      · intro t c y ht hy
        obtain ⟨-, rfl | rfl⟩ := (hadj2' y c).mp hy
        · rw [F'.occ_inj t s1' _ ht hs1']; simp
        · rw [F'.occ_inj t s2' _ ht hs2']; simp
    · -- two independent conflicts
      have hadj' : ∀ y x, G.adj (r', y) (r, x) ↔ (x = a1 ∧ y = b1) ∨ (x = a2 ∧ y = b2) :=
        fun y x => ⟨fun h => (hadj x y).mp (G.symm h), fun h => G.symm ((hadj x y).mpr h)⟩
      have ha' : a2 ≠ a1 := Ne.symm ha
      have hb' : b2 ≠ b1 := Ne.symm hb
      obtain ⟨la1, hla1, hla1'⟩ := F.loc_surj a1
      obtain ⟨la2, hla2, hla2'⟩ := F.loc_surj a2
      obtain ⟨lb1, hlb1, hlb1'⟩ := F'.loc_surj b1
      obtain ⟨lb2, hlb2, hlb2'⟩ := F'.loc_surj b2
      have hla12 : la1 ≠ la2 := fun h => ha (by rw [← hla1', ← hla2', h])
      have hlb12 : lb1 ≠ lb2 := fun h => hb (by rw [← hlb1', ← hlb2', h])
      obtain ⟨s1, hs1, hm1⟩ := slot_single F hq (r' := r') (b := b1) hla1 hla1'
        (fun x => by rw [hadj]; simp [hb])
      obtain ⟨s2, hs2, hm2⟩ := slot_single F hq (r' := r') (b := b2) hla2 hla2'
        (fun x => by rw [hadj]; simp [hb'])
      obtain ⟨s1', hs1', hm1'⟩ := slot_single F' hq' (r' := r) (b := a1) hlb1 hlb1'
        (fun y => by rw [hadj']; simp [ha])
      obtain ⟨s2', hs2', hm2'⟩ := slot_single F' hq' (r' := r) (b := a2) hlb2 hlb2'
        (fun y => by rw [hadj']; simp [ha'])
      have hs12 := two_ne hb hs1 hs2
      have hs12' := two_ne ha hs1' hs2'
      have hq4 : q < 4 := by
        by_contra h
        exact h4 (Nat.le_of_not_lt h) s1 s2 _ _ hs12 hs1 hs2 rfl rfl
          (by rw [hm1]; exact single_shift hla1) (by rw [hm2]; exact single_shift hla2)
          (by rw [hm1, hm2]; exact shift_ne hla1 hla2 hla12)
      have hq4' : q' < 4 := by
        by_contra h
        exact h4' (Nat.le_of_not_lt h) s1' s2' _ _ hs12' hs1' hs2' rfl rfl
          (by rw [hm1']; exact single_shift hlb1) (by rw [hm2']; exact single_shift hlb2)
          (by rw [hm1', hm2']; exact shift_ne hlb1 hlb2 hlb12)
      refine ⟨[s1, s2], [la1, la2], [s1', s2'], [lb1, lb2],
        linkOK_twotwo (hext s1 _ hs1 rfl) (hext s2 _ hs2 rfl) hs12 hq4 hla1 hla2 hla12 hm1 hm2,
        linkOK_twotwo (hext' s1' _ hs1' rfl) (hext' s2' _ hs2' rfl) hs12' hq4' hlb1 hlb2 hlb12
          hm1' hm2', rfl, rfl, ?_, ?_, compl F hq ?_, compl F' hq' ?_⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simp only [List.getD_cons_zero]; rw [hs1, hlb1']
        · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [hs2, hlb2']
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simp only [List.getD_cons_zero]; rw [hs1', hla1']
        · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [hs2', hla2']
      · intro t c x ht hx
        rcases (hadj x c).mp hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rw [F.occ_inj t s1 _ ht hs1]; simp
        · rw [F.occ_inj t s2 _ ht hs2]; simp
      · intro t c y ht hy
        rcases (hadj' y c).mp hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rw [F'.occ_inj t s1' _ ht hs1']; simp
        · rw [F'.occ_inj t s2' _ ht hs2']; simp

end DegreeTwo.Count
