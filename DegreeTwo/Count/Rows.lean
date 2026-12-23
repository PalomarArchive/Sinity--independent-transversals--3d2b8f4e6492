module

public import DegreeTwo.Count.Struct

@[expose] public section

/-!
# A row that is its own block

`block_single`: a row satisfying the one-row donor restriction (`AllowedDonors`) has a frame of
type `qtype G r ∈ {0, 2, 3}`:

* type `0` (no donor): slots `2a`, `2a + 1` hold the neighbours of label `a`;
* type `2` (two donors hitting pairs `{c, p1}`, `{c, p2}`): local labels `c, p1, p2, spare`;
  slots: the two donors, the other neighbour of `p1`, the other neighbour of `p2`, the two
  neighbours of the spare;
* type `3` (three donors hitting the pairs of a triangle `c, p1, p2`): slots: the three donors
  (on `c p1`, `c p2`, `p1 p2`) and the two neighbours of the spare.

All slots are external variables (`descSing`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Helpers: neighbour lists, slot lists, relabeling -/

/-- The neighbours of `x`, as a list (of length at most two, without repetitions). -/
private def nl (G : Graph R) (x : Vertex R) : List (Vertex R) :=
  (Finset.univ.filter fun y => G.adj x y).toList

private theorem mem_nl {x y : Vertex R} : y ∈ nl G x ↔ G.adj x y := by
  simp [nl]

private theorem nl_get {x y : Vertex R} {e : ℕ} (h : (nl G x)[e]? = some y) : G.adj x y :=
  mem_nl.mp (List.mem_of_getElem? h)

private theorem nl_of_adj {x y : Vertex R} (h : G.adj x y) :
    ∃ e, e < 2 ∧ (nl G x)[e]? = some y := by
  obtain ⟨e, he⟩ := List.mem_iff_getElem?.mp (mem_nl.mpr h)
  have hlen : (nl G x).length ≤ 2 := by
    rw [nl, Finset.length_toList]; exact OneRow.card_adj_le G x
  have := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨e, by omega, he⟩

private theorem nl_inj {x y : Vertex R} {e e' : ℕ} (h : (nl G x)[e]? = some y)
    (h' : (nl G x)[e']? = some y) : e = e' := by
  have hnd : (nl G x).Nodup := Finset.nodup_toList _
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp h'
  exact (hnd.getElem_inj_iff).mp (e1.trans e2.symm)

private theorem nl_iff {x y : Vertex R} :
    G.adj x y ↔ (nl G x)[0]? = some y ∨ (nl G x)[1]? = some y := by
  constructor
  · intro h
    obtain ⟨e, he, h'⟩ := nl_of_adj h
    interval_cases e
    · exact Or.inl h'
    · exact Or.inr h'
  · rintro (h | h) <;> exact nl_get h

/-- The neighbour of `x` other than `u`, if any. -/
private def oth (G : Graph R) (x u : Vertex R) : Option (Vertex R) :=
  if h : ∃ y, G.adj x y ∧ y ≠ u then some (Classical.choose h) else none

private theorem oth_spec {x u y : Vertex R} (h : oth G x u = some y) : G.adj x y ∧ y ≠ u := by
  unfold oth at h
  by_cases hy : ∃ y, G.adj x y ∧ y ≠ u
  · rw [dite_eq_left hy] at h
    rw [← Option.some.inj h]
    exact Classical.choose_spec hy
  · rw [dite_eq_right hy] at h
    cases h

private theorem oth_of_adj {x u y : Vertex R} (hu : G.adj x u) (hy : G.adj x y) (hne : y ≠ u) :
    oth G x u = some y := by
  have hex : ∃ y, G.adj x y ∧ y ≠ u := ⟨y, hy, hne⟩
  unfold oth
  rw [dite_eq_left hex]
  obtain ⟨hz, hzu⟩ := Classical.choose_spec hex
  rcases nbr_cases G hu hy (Ne.symm hne) hz with e | e
  · exact absurd e hzu
  · rw [e]

/-- No outside label is adjacent to three labels of a row. -/
private theorem three_lab {r : R} {y : Vertex R} {a b c : Label} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : G.adj (r, a) y) (hb : G.adj (r, b) y) (hc : G.adj (r, c) y) : False := by
  rcases nbr_cases G (G.symm ha) (G.symm hb) (fun e => hab (congrArg Prod.snd e))
    (G.symm hc) with e | e
  · exact hac (congrArg Prod.snd e).symm
  · exact hbc (congrArg Prod.snd e).symm

/-- The slots of a label, when there are two of them. -/
private theorem ex_slots2 {q l a b : ℕ}
    (hL : (List.range (nslots q)).filter (fun s => slotHas q s l) = [a, b]) {P : ℕ → Prop} :
    (∃ s, s < nslots q ∧ slotHas q s l = true ∧ P s) ↔ P a ∨ P b := by
  have ha : a ∈ (List.range (nslots q)).filter (fun s => slotHas q s l) := by rw [hL]; simp
  have hb : b ∈ (List.range (nslots q)).filter (fun s => slotHas q s l) := by rw [hL]; simp
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    have hm : s ∈ (List.range (nslots q)).filter (fun s => slotHas q s l) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr h1, h2⟩
    rw [hL] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Or.inl h3
    · exact Or.inr h3
  · rintro (h | h)
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      exact ⟨a, List.mem_range.mp h1, h2, h⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
      exact ⟨b, List.mem_range.mp h1, h2, h⟩

/-- The standard local labels. -/
private def stdLoc (l : ℕ) : Label := ⟨l % 4, Nat.mod_lt _ (by decide)⟩

private theorem stdLoc_inj : ∀ l l', l < 4 → l' < 4 → stdLoc l = stdLoc l' → l = l' := by
  intro l l' hl hl' h
  have := congrArg Fin.val h
  simp only [stdLoc] at this
  omega

omit [Fintype R] in
private theorem map_rel {σ : Equiv.Perm Label} {o : Option (Vertex R)} {y : Vertex R} :
    o.map (fun z : Vertex R => (z.1, σ z.2)) = some y ↔ o = some (y.1, σ.symm y.2) := by
  cases o with
  | none => simp
  | some z =>
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨y1, y2⟩ := y
    obtain ⟨z1, z2⟩ := z
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; simp

omit [Fintype R] in
/-- A frame of the relabeled graph gives a frame of the graph. -/
private theorem frame_relabel {σ : Equiv.Perm Label} {r : R} {q : ℕ} {loc : ℕ → Label}
    {occ : ℕ → Option (Vertex R)} (F : RowFrame (G.relabel fun _ => σ) r q loc occ) :
    RowFrame G r q (fun l => σ (loc l)) (fun s => (occ s).map fun z => (z.1, σ z.2)) where
  loc_inj l l' hl hl' h := F.loc_inj l l' hl hl' (σ.injective h)
  adj_iff l y hl := by
    have h1 : G.adj (r, σ (loc l)) y ↔
        (G.relabel fun _ => σ).adj (r, loc l) (y.1, σ.symm y.2) := by
      show G.adj (r, σ (loc l)) y ↔ G.adj (r, σ (loc l)) (y.1, σ (σ.symm y.2))
      rw [Equiv.apply_symm_apply]
    refine h1.trans ((F.adj_iff l _ hl).trans ?_)
    simp only [map_rel]
  occ_inj s s' y h h' := F.occ_inj s s' _ (map_rel.mp h) (map_rel.mp h')
  occ_lt s y h := F.occ_lt s _ (map_rel.mp h)

omit [Fintype R] in
private theorem no_pair {q : ℕ} {r : R} (hN : ReceivingRows.Normal G r q)
    {y : Vertex R} {a b : Label}
    (hab : a < b) (ha : G.adj (r, a) y) (hb : G.adj (r, b) y)
    (hp : ¬((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (q = 3 ∧ a = 1 ∧ b = 2))) : False :=
  hp (hN.only y a b hab (G.symm ha) (G.symm hb))

/-! ## Type 0 -/

private def occ0 (G : Graph R) (r : R) (s : ℕ) : Option (Vertex R) :=
  if s < 8 then (nl G (r, OneRow.slotLab s))[s % 2]? else none

private theorem occ0_lt {r : R} {s : ℕ} {y : Vertex R} (h : occ0 G r s = some y) : s < 8 := by
  by_contra hs
  unfold occ0 at h
  rw [ite_eq_right hs] at h
  cases h

private theorem occ0_of_lt {r : R} {s : ℕ} (hs : s < 8) :
    occ0 G r s = (nl G (r, OneRow.slotLab s))[s % 2]? := by
  unfold occ0
  rw [ite_eq_left hs]

private theorem slotLab_eq (s : ℕ) : OneRow.slotLab s = stdLoc (s / 2) := rfl

private theorem occ0_even {r : R} {l : ℕ} (hl : l < 4) :
    occ0 G r (2 * l) = (nl G (r, stdLoc l))[0]? := by
  rw [occ0_of_lt (by omega), slotLab_eq, show 2 * l / 2 = l by omega,
    show 2 * l % 2 = 0 by omega]

private theorem occ0_odd {r : R} {l : ℕ} (hl : l < 4) :
    occ0 G r (2 * l + 1) = (nl G (r, stdLoc l))[1]? := by
  rw [occ0_of_lt (by omega), slotLab_eq, show (2 * l + 1) / 2 = l by omega,
    show (2 * l + 1) % 2 = 1 by omega]

/-! ## Types 2 and 3 in normal form -/

private def occ2 (G : Graph R) (r : R) (u1 u2 : Vertex R) : ℕ → Option (Vertex R)
  | 0 => some u1
  | 1 => some u2
  | 2 => oth G (r, 1) u1
  | 3 => oth G (r, 2) u2
  | 4 => (nl G (r, 3))[0]?
  | 5 => (nl G (r, 3))[1]?
  | _ => none

private theorem occ2_cases {r : R} {u1 u2 y : Vertex R} {s : ℕ}
    (h : occ2 G r u1 u2 s = some y) :
    (s = 0 ∧ y = u1) ∨ (s = 1 ∧ y = u2) ∨ (s = 2 ∧ G.adj (r, 1) y ∧ y ≠ u1) ∨
      (s = 3 ∧ G.adj (r, 2) y ∧ y ≠ u2) ∨
      (s = 4 ∧ G.adj (r, 3) y ∧ (nl G (r, 3))[0]? = some y) ∨
      (s = 5 ∧ G.adj (r, 3) y ∧ (nl G (r, 3))[1]? = some y) := by
  match s, h with
  | 0, h => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, oth_spec h⟩))
  | 3, h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, oth_spec h⟩)))
  | 4, h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nl_get h, h⟩))))
  | 5, h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, nl_get h, h⟩))))
  | s + 6, h =>
    rw [show occ2 G r u1 u2 (s + 6) = none from rfl] at h
    cases h

private theorem frame2N {r : R} (hN : ReceivingRows.Normal G r 2) :
    ∃ occ : ℕ → Option (Vertex R), RowFrame G r 2 stdLoc occ ∧
      ∃ y y', occ 0 = some y ∧ occ 1 = some y' := by
  obtain ⟨u1, h10, h11⟩ := hN.d01
  obtain ⟨u2, h20, h22⟩ := hN.d02
  have g10 := G.symm h10
  have g11 := G.symm h11
  have g20 := G.symm h20
  have g22 := G.symm h22
  have p12 : ∀ z, G.adj (r, 1) z → G.adj (r, 2) z → False := fun z a b =>
    no_pair hN (a := 1) (b := 2) (by decide) a b (by decide)
  have p13 : ∀ z, G.adj (r, 1) z → G.adj (r, 3) z → False := fun z a b =>
    no_pair hN (a := 1) (b := 3) (by decide) a b (by decide)
  have p23 : ∀ z, G.adj (r, 2) z → G.adj (r, 3) z → False := fun z a b =>
    no_pair hN (a := 2) (b := 3) (by decide) a b (by decide)
  have hne : u1 ≠ u2 := by
    intro e
    rw [← e] at g22
    exact p12 u1 g11 g22
  refine ⟨occ2 G r u1 u2, ⟨stdLoc_inj, ?_, ?_, ?_⟩, u1, u2, rfl, rfl⟩
  · intro l y hl
    interval_cases l
    · rw [ex_slots2 (q := 2) (l := 0) (a := 0) (b := 1) (by decide)]
      show G.adj (r, 0) y ↔ some u1 = some y ∨ some u2 = some y
      simp only [Option.some.injEq]
      constructor
      · intro hy
        rcases nbr_cases G g10 g20 hne hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact g10
        · exact g20
    · rw [ex_slots2 (q := 2) (l := 1) (a := 0) (b := 2) (by decide)]
      show G.adj (r, 1) y ↔ some u1 = some y ∨ oth G (r, 1) u1 = some y
      simp only [Option.some.injEq]
      constructor
      · intro hy
        by_cases e : y = u1
        · exact Or.inl e.symm
        · exact Or.inr (oth_of_adj g11 hy e)
      · rintro (rfl | h)
        · exact g11
        · exact (oth_spec h).1
    · rw [ex_slots2 (q := 2) (l := 2) (a := 1) (b := 3) (by decide)]
      show G.adj (r, 2) y ↔ some u2 = some y ∨ oth G (r, 2) u2 = some y
      simp only [Option.some.injEq]
      constructor
      · intro hy
        by_cases e : y = u2
        · exact Or.inl e.symm
        · exact Or.inr (oth_of_adj g22 hy e)
      · rintro (rfl | h)
        · exact g22
        · exact (oth_spec h).1
    · rw [ex_slots2 (q := 2) (l := 3) (a := 4) (b := 5) (by decide)]
      show G.adj (r, 3) y ↔ (nl G (r, 3))[0]? = some y ∨ (nl G (r, 3))[1]? = some y
      exact nl_iff
  · intro s s' y h h'
    rcases occ2_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, a1, n1⟩ | ⟨rfl, a2, n2⟩ |
        ⟨rfl, a3, b0⟩ | ⟨rfl, a3, b1⟩ <;>
      rcases occ2_cases h' with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, a1', n1'⟩ | ⟨rfl, a2', n2'⟩ |
        ⟨rfl, a3', b0'⟩ | ⟨rfl, a3', b1'⟩
    all_goals first
      | rfl
      | exact absurd (nl_inj b0 b1') (by decide)
      | exact absurd (nl_inj b1 b0') (by decide)
      | (exfalso; subst_vars; first
          | contradiction
          | exact p12 y ‹_› ‹_› | exact p13 y ‹_› ‹_›
          | exact p23 y ‹_› ‹_›)
  · intro s y h
    rcases occ2_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      decide

private def occ3 (G : Graph R) (r : R) (u1 u2 u3 : Vertex R) : ℕ → Option (Vertex R)
  | 0 => some u1
  | 1 => some u2
  | 2 => some u3
  | 3 => (nl G (r, 3))[0]?
  | 4 => (nl G (r, 3))[1]?
  | _ => none

private theorem occ3_cases {r : R} {u1 u2 u3 y : Vertex R} {s : ℕ}
    (h : occ3 G r u1 u2 u3 s = some y) :
    (s = 0 ∧ y = u1) ∨ (s = 1 ∧ y = u2) ∨ (s = 2 ∧ y = u3) ∨
      (s = 3 ∧ G.adj (r, 3) y ∧ (nl G (r, 3))[0]? = some y) ∨
      (s = 4 ∧ G.adj (r, 3) y ∧ (nl G (r, 3))[1]? = some y) := by
  match s, h with
  | 0, h => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nl_get h, h⟩)))
  | 4, h => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, nl_get h, h⟩)))
  | s + 5, h =>
    rw [show occ3 G r u1 u2 u3 (s + 5) = none from rfl] at h
    cases h

private theorem frame3N {r : R} (hN : ReceivingRows.Normal G r 3) :
    ∃ occ : ℕ → Option (Vertex R), RowFrame G r 3 stdLoc occ ∧
      ∃ y y' y'', occ 0 = some y ∧ occ 1 = some y' ∧ occ 2 = some y'' := by
  obtain ⟨u1, h10, h11⟩ := hN.d01
  obtain ⟨u2, h20, h22⟩ := hN.d02
  obtain ⟨u3, h31, h32⟩ := hN.d12 rfl
  have g10 := G.symm h10
  have g11 := G.symm h11
  have g20 := G.symm h20
  have g22 := G.symm h22
  have g31 := G.symm h31
  have g32 := G.symm h32
  have p03 : ∀ z, G.adj (r, 0) z → G.adj (r, 3) z → False := fun z a b =>
    no_pair hN (a := 0) (b := 3) (by decide) a b (by decide)
  have p13 : ∀ z, G.adj (r, 1) z → G.adj (r, 3) z → False := fun z a b =>
    no_pair hN (a := 1) (b := 3) (by decide) a b (by decide)
  have p23 : ∀ z, G.adj (r, 2) z → G.adj (r, 3) z → False := fun z a b =>
    no_pair hN (a := 2) (b := 3) (by decide) a b (by decide)
  have hne12 : u1 ≠ u2 := by
    intro e
    rw [← e] at g22
    exact three_lab (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) g10 g11 g22
  have hne13 : u1 ≠ u3 := by
    intro e
    rw [← e] at g32
    exact three_lab (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) g10 g11 g32
  have hne23 : u2 ≠ u3 := by
    intro e
    rw [← e] at g31
    exact three_lab (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) g20 g22 g31
  refine ⟨occ3 G r u1 u2 u3, ⟨stdLoc_inj, ?_, ?_, ?_⟩, u1, u2, u3, rfl, rfl, rfl⟩
  · intro l y hl
    interval_cases l
    · rw [ex_slots2 (q := 3) (l := 0) (a := 0) (b := 1) (by decide)]
      show G.adj (r, 0) y ↔ some u1 = some y ∨ some u2 = some y
      simp only [Option.some.injEq]
      constructor
      · intro hy
        rcases nbr_cases G g10 g20 hne12 hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact g10
        · exact g20
    · rw [ex_slots2 (q := 3) (l := 1) (a := 0) (b := 2) (by decide)]
      show G.adj (r, 1) y ↔ some u1 = some y ∨ some u3 = some y
      simp only [Option.some.injEq]
      constructor
      · intro hy
        rcases nbr_cases G g11 g31 hne13 hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact g11
        · exact g31
    · rw [ex_slots2 (q := 3) (l := 2) (a := 1) (b := 2) (by decide)]
      show G.adj (r, 2) y ↔ some u2 = some y ∨ some u3 = some y
      simp only [Option.some.injEq]
      constructor
      · intro hy
        rcases nbr_cases G g22 g32 hne23 hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact g22
        · exact g32
    · rw [ex_slots2 (q := 3) (l := 3) (a := 3) (b := 4) (by decide)]
      show G.adj (r, 3) y ↔ (nl G (r, 3))[0]? = some y ∨ (nl G (r, 3))[1]? = some y
      exact nl_iff
  · intro s s' y h h'
    rcases occ3_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, a3, b0⟩ | ⟨rfl, a3, b1⟩ <;>
      rcases occ3_cases h' with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, a3', b0'⟩ | ⟨rfl, a3', b1'⟩
    all_goals first
      | rfl
      | exact absurd (nl_inj b0 b1') (by decide)
      | exact absurd (nl_inj b1 b0') (by decide)
      | (exfalso; subst_vars; first
          | contradiction
          | exact p03 y ‹_› ‹_›
          | exact p13 y ‹_› ‹_›)
  · intro s y h
    rcases occ3_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-! ## Blocks of one row -/

private theorem slot_meets {q : ℕ} (hq : q = 0 ∨ q = 2 ∨ q = 3) :
    ∀ s, s < nslots q → ∃ l, l < 4 ∧ slotHas q s l = true := by
  rcases hq with rfl | rfl | rfl <;> decide

omit [Fintype R] in
private theorem block_of_frame {r : R} {q : ℕ} (hq : q = 0 ∨ q = 2 ∨ q = 3) {loc : ℕ → Label}
    {occ : ℕ → Option (Vertex R)} (F : RowFrame G r q loc occ)
    (hd : ∀ s, s < nslots q → occ s = none → isSingle (lmask q s) = true) :
    ∃ B : BlockData G, B.OK ∧ B.d = descSing q ∧ B.rows 0 = r := by
  refine ⟨⟨descSing q, fun _ => r, fun _ => loc, fun _ => occ, occ⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · show descSing q ∈ descs
    rcases hq with rfl | rfl | rfl <;> simp [descs]
  · intro i j hi hj _
    change i < 1 at hi
    change j < 1 at hj
    omega
  · intro i _
    exact F
  · intro i s hi hs
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0
    have hs' : s < nslots q := hs
    have e : ((descSing q).src.getD 0 []).getD s (0, 0) = (0, s) := by
      simp only [descSing, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_map, List.getElem?_range hs', Option.map_some,
        Option.getD_some]
    show occ s = BlockData.srcVal (G := G) ⟨descSing q, fun _ => r, fun _ => loc, fun _ => occ, occ⟩
      (((descSing q).src.getD 0 []).getD s (0, 0))
    rw [e]
    rfl
  · intro e u he i _
    have he' : occ e = some u := he
    have hs := F.occ_lt e u he'
    obtain ⟨l, hl, hsl⟩ := slot_meets hq e hs
    have hadj := (F.adj_iff l u hl).mpr ⟨e, hs, hsl, he'⟩
    exact fun h' => G.cross hadj h'.symm
  · intro g _ e e' u _ _ he he'
    exact F.occ_inj e e' u he he'
  · intro i s _ hs ho
    have hext : extSlots q = List.range (nslots q) := by
      rcases hq with rfl | rfl | rfl <;> rfl
    refine ⟨?_, hd s hs ho⟩
    show s ∈ extSlots q
    rw [hext]
    exact List.mem_range.mpr hs
  · intro h4
    exfalso
    change q = 4 at h4
    rcases hq with h | h | h <;> omega

/-- The frame of a row without donors. -/
theorem frame_type0 {r : R} (h : donors G r = ∅) :
    ∃ (loc : ℕ → Label) (occ : ℕ → Option (Vertex R)), RowFrame G r 0 loc occ := by
  refine ⟨stdLoc, occ0 G r, ⟨stdLoc_inj, ?_, ?_, ?_⟩⟩
  · intro l y hl
    have hL : (List.range (nslots 0)).filter (fun s => slotHas 0 s l) = [2 * l, 2 * l + 1] := by
      interval_cases l <;> decide
    rw [ex_slots2 hL, occ0_even hl, occ0_odd hl]
    exact nl_iff
  · intro s s' y hs hs'
    have h8 := occ0_lt hs
    have h8' := occ0_lt hs'
    rw [occ0_of_lt h8] at hs
    rw [occ0_of_lt h8'] at hs'
    have a := nl_get hs
    have a' := nl_get hs'
    by_cases e : OneRow.slotLab s = OneRow.slotLab s'
    · rw [e] at hs
      have h2 := nl_inj hs hs'
      have hv := congrArg Fin.val e
      simp only [OneRow.slotLab] at hv
      omega
    · have hd := mem_donors_of_two e (G.symm a) (G.symm a')
      rw [h] at hd
      simp at hd
  · intro s y hs
    exact occ0_lt hs

/-- The frame of a row with two donors. -/
theorem frame_type2 {r : R} (h : AllowedDonors G r) (hq : qtype G r = 2) :
    ∃ (loc : ℕ → Label) (occ : ℕ → Option (Vertex R)), RowFrame G r 2 loc occ ∧
      ∃ y y', occ 0 = some y ∧ occ 1 = some y' := by
  obtain ⟨σ, hσ⟩ := ReceivingRows.exists_normal h (by rw [hq]; omega)
  have hN := hσ (fun _ => σ) rfl
  rw [hq] at hN
  obtain ⟨occ, F, y, y', h0, h1⟩ := frame2N hN
  exact ⟨fun l => σ (stdLoc l), fun s => (occ s).map fun z => (z.1, σ z.2), frame_relabel F,
    (y.1, σ y.2), (y'.1, σ y'.2), by simp only [h0, Option.map_some],
    by simp only [h1, Option.map_some]⟩

/-- The frame of a row with three donors. -/
theorem frame_type3 {r : R} (h : AllowedDonors G r) (hq : qtype G r = 3) :
    ∃ (loc : ℕ → Label) (occ : ℕ → Option (Vertex R)), RowFrame G r 3 loc occ ∧
      ∃ y y' y'', occ 0 = some y ∧ occ 1 = some y' ∧ occ 2 = some y'' := by
  obtain ⟨σ, hσ⟩ := ReceivingRows.exists_normal h (by rw [hq]; omega)
  have hN := hσ (fun _ => σ) rfl
  rw [hq] at hN
  obtain ⟨occ, F, y, y', y'', h0, h1, h2⟩ := frame3N hN
  exact ⟨fun l => σ (stdLoc l), fun s => (occ s).map fun z => (z.1, σ z.2), frame_relabel F,
    (y.1, σ y.2), (y'.1, σ y'.2), (y''.1, σ y''.2), by simp only [h0, Option.map_some],
    by simp only [h1, Option.map_some], by simp only [h2, Option.map_some]⟩

/-- **A row satisfying the one-row restriction is a block.** -/
theorem block_single {r : R} (h : AllowedDonors G r) :
    ∃ B : BlockData G, B.OK ∧ B.d = descSing (qtype G r) ∧ B.rows 0 = r := by
  rcases qtype_cases h with hq | hq | hq
  · obtain ⟨loc, occ, F⟩ := frame_type0 (qtype_eq_zero.mp hq)
    rw [hq]
    refine block_of_frame (Or.inl rfl) F fun s hs _ => ?_
    have hs8 : s < 8 := hs
    interval_cases s <;> decide
  · obtain ⟨loc, occ, F, y, y', h0, h1⟩ := frame_type2 h hq
    rw [hq]
    refine block_of_frame (Or.inr (Or.inl rfl)) F fun s hs ho => ?_
    have hs6 : s < 6 := hs
    rcases Nat.lt_or_ge s 2 with hlt | h2
    · interval_cases s
      · rw [h0] at ho; cases ho
      · rw [h1] at ho; cases ho
    · interval_cases s <;> decide
  · obtain ⟨loc, occ, F, y, y', y'', h0, h1, h2⟩ := frame_type3 h hq
    rw [hq]
    refine block_of_frame (Or.inr (Or.inr rfl)) F fun s hs ho => ?_
    have hs5 : s < 5 := hs
    rcases Nat.lt_or_ge s 3 with hlt | h3
    · interval_cases s
      · rw [h0] at ho; cases ho
      · rw [h1] at ho; cases ho
      · rw [h2] at ho; cases ho
    · interval_cases s <;> decide

end DegreeTwo.Count
