module

public import DegreeTwo.Cover.Shared
public import DegreeTwo.ReceivingRows.Defs

@[expose] public section

/-!
# Receiving rows: spare, peripherals, centre, and the normal form

A row is *receiving* when it has a donor (`qtype G r ≠ 0`); by the one-row restriction its type
is then `2` or `3`. The labels of a receiving row are told apart by the number of donors hitting
them (`hitCount`): the spare is hit by none; in type `q_2` the two peripherals are hit by one
donor and the centre by both; in type `q_3` the three other labels are hit by two donors each.

`Normal G r q` is the normal form used by the kernel searches: the donors of `r` hit exactly the
pairs `01`, `02` (and `12` when `q = 3`). Every receiving row is brought to this form by a
relabeling (`DegreeTwo.ReceivingRows.exists_normal` in `Normalize.lean`).

This file also contains the two consequences of `donor_two_link` used throughout: between two
receiving rows a link with at most two conflicts is a matching, and no donor of one lies in the
other.
-/

noncomputable section
open Classical
namespace DegreeTwo

variable {R : Type} [Fintype R]

/-- The number of donors of row `r` that hit its label `a`. -/
def hitCount (G : Graph R) (r : R) (a : Label) : ℕ :=
  ((donors G r).filter fun u => G.adj u (r, a)).card

/-- The spare of a receiving row: the label hit by no donor (`3` in the notes). -/
def IsSpare (G : Graph R) (r : R) (a : Label) : Prop := hitCount G r a = 0

/-- A peripheral of a row of type `q_2`: a label hit by exactly one donor (`1`, `2` in the
notes). -/
def IsPeripheral (G : Graph R) (r : R) (a : Label) : Prop := hitCount G r a = 1

/-- `u` is a common outside neighbour of the rows `r` and `s`, with endpoints `a` and `b`. -/
def Common (G : Graph R) (r s : R) (u : Vertex R) (a b : Label) : Prop :=
  u.1 ≠ r ∧ u.1 ≠ s ∧ G.adj u (r, a) ∧ G.adj u (s, b)

theorem isSpare_iff {G : Graph R} {r : R} {a : Label} :
    IsSpare G r a ↔ ∀ u ∈ donors G r, ¬ G.adj u (r, a) := by
  unfold IsSpare hitCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- A donor of row `r` hits exactly two labels of `r`, and nothing else. -/
theorem donor_hits {G : Graph R} {r : R} {u : Vertex R} (hu : u ∈ donors G r) :
    ∃ a b : Label, a < b ∧ G.adj u (r, a) ∧ G.adj u (r, b) ∧
      ∀ y, G.adj u y → y = (r, a) ∨ y = (r, b) := by
  simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hu
  have hx : G.adj u (r, x) := by
    have hm : x ∈ hits G r u := by rw [he]; simp
    simpa [hits] using hm
  have hy : G.adj u (r, y) := by
    have hm : y ∈ hits G r u := by rw [he]; simp
    simpa [hits] using hm
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨x, y, hlt, hx, hy,
      fun z hz => nbr_cases G hx hy (fun e => hxy (congrArg Prod.snd e)) hz⟩
  · exact ⟨y, x, hlt, hy, hx,
      fun z hz => nbr_cases G hy hx (fun e => hxy (congrArg Prod.snd e).symm) hz⟩

/-- The type of a row is `0`, `2` or `3`. -/
theorem qtype_cases {G : Graph R} {r : R} (h : AllowedDonors G r) :
    qtype G r = 0 ∨ qtype G r = 2 ∨ qtype G r = 3 := by
  unfold AllowedDonors at h
  unfold qtype
  rcases h with h | ⟨h | h, -⟩
  · left
    rw [h]
    rfl
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem qtype_eq_zero {G : Graph R} {r : R} : qtype G r = 0 ↔ donors G r = ∅ := by
  unfold qtype
  exact Finset.card_eq_zero

namespace ReceivingRows
open Cover

/-- Row `r` is a receiving row of type `q` in normal form: its donors hit exactly the pairs
`01`, `02`, and `12` when `q = 3`. -/
structure Normal (G : Graph R) (r : R) (q : ℕ) : Prop where
  type : q = 2 ∨ q = 3
  d01 : ∃ u, G.adj u (r, 0) ∧ G.adj u (r, 1)
  d02 : ∃ u, G.adj u (r, 0) ∧ G.adj u (r, 2)
  d12 : q = 3 → ∃ u, G.adj u (r, 1) ∧ G.adj u (r, 2)
  only : ∀ (u : Vertex R) (a b : Label), a < b → G.adj u (r, a) → G.adj u (r, b) →
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (q = 3 ∧ a = 1 ∧ b = 2)

variable {G : Graph R} {r s : R} {q : ℕ}

private theorem rows_not_three {u : Vertex R} {a b c : Label}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.adj u (r, a)) (hb : G.adj u (r, b)) (hc : G.adj u (r, c)) : False := by
  have hle := Cover.card_label_le G u r
  have hsub : ({a, b, c} : Finset Label) ⊆ Finset.univ.filter fun x : Label => G.adj u (r, x) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at h3
  omega

private theorem rows_exh_iff {a : Label} : exh q a.val = true ↔ a = 0 ∨ (q = 3 ∧ a ≠ 3) := by
  by_cases hq : q = 3
  · subst hq
    revert a
    decide
  · have hb : (q == 3) = false := by simp [hq]
    simp only [exh, hb, hq, false_and, or_false]
    revert a
    decide

private theorem rows_fin_cases {a : Label} (h0 : a ≠ 0) (h3 : a ≠ 3) : a = 1 ∨ a = 2 := by
  revert a
  decide

omit [Fintype R] in
private theorem rows_exh_wit (h : Normal G r q) {a : Label} (ha : exh q a.val = true) :
    ∃ (u w : Vertex R) (b c : Label), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.adj u (r, a) ∧ G.adj u (r, b) ∧
      G.adj w (r, a) ∧ G.adj w (r, c) := by
  rcases rows_exh_iff.mp ha with rfl | ⟨hq, h3⟩
  · obtain ⟨u, hu0, hu1⟩ := h.d01
    obtain ⟨w, hw0, hw2⟩ := h.d02
    exact ⟨u, w, 1, 2, by decide, by decide, by decide, hu0, hu1, hw0, hw2⟩
  · obtain ⟨u1, hu1a, hu1b⟩ := h.d01
    obtain ⟨u2, hu2a, hu2b⟩ := h.d02
    obtain ⟨u3, hu3a, hu3b⟩ := h.d12 hq
    by_cases h0 : a = 0
    · subst h0
      exact ⟨u1, u2, 1, 2, by decide, by decide, by decide, hu1a, hu1b, hu2a, hu2b⟩
    rcases rows_fin_cases h0 h3 with rfl | rfl
    · exact ⟨u1, u3, 0, 2, by decide, by decide, by decide, hu1b, hu1a, hu3a, hu3b⟩
    · exact ⟨u2, u3, 0, 1, by decide, by decide, by decide, hu2b, hu2a, hu3b, hu3a⟩

/-- In type `q_2` every donor hits label `0`. -/
private theorem rows_adj0_two (h : Normal G r 2) {x : Vertex R} (hx : x ∈ donors G r) :
    G.adj x (r, 0) := by
  obtain ⟨a, b, hab, hxa, hxb, -⟩ := donor_hits hx
  rcases h.only x a b hab hxa hxb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h3, -⟩
  · exact hxa
  · exact hxa
  · omega

private theorem rows_uniq0 {u w x : Vertex R} {b c : Label} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hu0 : G.adj u (r, 0)) (hub : G.adj u (r, b)) (hw0 : G.adj w (r, 0))
    (hwc : G.adj w (r, c)) (hx0 : G.adj x (r, 0)) (hxb : G.adj x (r, b)) : x = u := by
  have huw : u ≠ w := by
    rintro rfl
    exact rows_not_three hb.symm hc.symm hbc hu0 hub hwc
  rcases nbr_cases G (G.symm hu0) (G.symm hw0) huw (G.symm hx0) with e | e
  · exact e
  · rw [e] at hxb
    exact (rows_not_three hb.symm hc.symm hbc hw0 hxb hwc).elim

/-- A double hit of `(r, a)` on a link with at most two conflicts empties the donors of `r`. -/
private theorem rows_two_hits_empty (h : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    {a b b' : Label} (hbb : b ≠ b') (h1 : G.adj (r, a) (s, b)) (h2 : G.adj (r, a) (s, b')) :
    donors G r = ∅ := by
  have hsub : ({(a, b), (a, b')} : Finset (Label × Label)) ⊆ link G r s := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_link.mpr h1
    · exact mem_link.mpr h2
  have hcard : ({(a, b), (a, b')} : Finset (Label × Label)).card = 2 :=
    Finset.card_pair (fun e => hbb (congrArg Prod.snd e))
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hl)
  refine donor_two_link h.toCrit hrs a b b' hbb fun x y => ?_
  have hm := mem_link (G := G) (r := r) (s := s) (p := (x, y))
  rw [← heq] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rw [← hm]
  tauto

/-- In normal form, the labels whose two neighbours are donors (`exh`): label `0`, and the
labels `1`, `2` in type `q_3`. -/
theorem Normal.donor_of_exh (h : Normal G r q) {a : Label} (ha : exh q a.val = true)
    {v : Vertex R} (hv : G.adj (r, a) v) : v ∈ donors G r := by
  obtain ⟨u, w, b, c, hab, hac, hbc, hua, hub, hwa, hwc⟩ := rows_exh_wit h ha
  have huw : u ≠ w := by
    rintro rfl
    exact rows_not_three hab hac hbc hua hub hwc
  rcases nbr_cases G (G.symm hua) (G.symm hwa) huw hv with rfl | rfl
  · exact mem_donors_of_two hab hua hub
  · exact mem_donors_of_two hac hwa hwc

/-- A label with `exh` has two different neighbours. -/
theorem Normal.two_of_exh (h : Normal G r q) {a : Label} (ha : exh q a.val = true) :
    ∃ v w : Vertex R, v ≠ w ∧ G.adj (r, a) v ∧ G.adj (r, a) w := by
  obtain ⟨u, w, b, c, hab, hac, hbc, hua, hub, hwa, hwc⟩ := rows_exh_wit h ha
  have huw : u ≠ w := by
    rintro rfl
    exact rows_not_three hab hac hbc hua hub hwc
  exact ⟨u, w, huw, G.symm hua, G.symm hwa⟩

/-- The donors of a normal row, by the pair they hit: a donor is adjacent to `(r, 0)` and one of
`(r, 1)`, `(r, 2)`, or (type `q_3` only) to `(r, 1)` and `(r, 2)`, and to nothing else. -/
theorem Normal.donor_cases (h : Normal G r q) {u : Vertex R} (hu : u ∈ donors G r) :
    ∃ a b : Label, ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (q = 3 ∧ a = 1 ∧ b = 2)) ∧
      G.adj u (r, a) ∧ G.adj u (r, b) ∧ ∀ y, G.adj u y → y = (r, a) ∨ y = (r, b) := by
  obtain ⟨a, b, hab, ha, hb, hrest⟩ := donor_hits hu
  exact ⟨a, b, h.only u a b hab ha hb, ha, hb, hrest⟩

theorem Normal.qtype (h : Normal G r q) : qtype G r = q := by
  obtain ⟨u1, hu1a, hu1b⟩ := h.d01
  obtain ⟨u2, hu2a, hu2b⟩ := h.d02
  have h12 : u1 ≠ u2 := by
    rintro rfl
    exact rows_not_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      hu1a hu1b hu2b
  have hd1 : u1 ∈ donors G r := mem_donors_of_two (by decide) hu1a hu1b
  have hd2 : u2 ∈ donors G r := mem_donors_of_two (by decide) hu2a hu2b
  unfold DegreeTwo.qtype
  rcases h.type with rfl | rfl
  · have he : donors G r = {u1, u2} := by
      apply Finset.Subset.antisymm
      · intro x hx
        have hx0 := rows_adj0_two h hx
        rcases nbr_cases G (G.symm hu1a) (G.symm hu2a) h12 (G.symm hx0) with e | e <;>
          simp [e]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hd1
        · exact hd2
    rw [he, Finset.card_pair h12]
  · obtain ⟨u3, hu3a, hu3b⟩ := h.d12 rfl
    have h13 : u1 ≠ u3 := by
      rintro rfl
      exact rows_not_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
        hu1a hu1b hu3b
    have h23 : u2 ≠ u3 := by
      rintro rfl
      exact rows_not_three (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)
        hu2a hu2b hu3a
    have hd3 : u3 ∈ donors G r := mem_donors_of_two (by decide) hu3a hu3b
    have he : donors G r = {u1, u2, u3} := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨a, b, hc, hxa, hxb, -⟩ := h.donor_cases hx
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · rcases nbr_cases G (G.symm hu1a) (G.symm hu2a) h12 (G.symm hxa) with e | e <;>
            simp [e]
        · rcases nbr_cases G (G.symm hu1a) (G.symm hu2a) h12 (G.symm hxa) with e | e <;>
            simp [e]
        · rcases nbr_cases G (G.symm hu1b) (G.symm hu3a) h13 (G.symm hxa) with e | e <;>
            simp [e]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hd1
        · exact hd2
        · exact hd3
    rw [he, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- In normal form the spare is `3`; the other labels are hit by two donors, except the
peripherals `1`, `2` of type `q_2`, which are hit by one. -/
theorem Normal.hitCount_eq (h : Normal G r q) (a : Label) :
    hitCount G r a = if a = 3 then 0 else if q = 3 ∨ a = 0 then 2 else 1 := by
  unfold hitCount
  by_cases h3 : a = 3
  · rw [ite_eq_left h3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hadj
    subst h3
    obtain ⟨b, c, hc, -, -, hrest⟩ := h.donor_cases hu
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      rcases hrest _ hadj with e | e <;> simp at e
  rw [ite_eq_right h3]
  by_cases hx : exh q a.val = true
  · have hc : q = 3 ∨ a = 0 := by
      rcases rows_exh_iff.mp hx with h0 | ⟨hq, -⟩
      · exact Or.inr h0
      · exact Or.inl hq
    rw [ite_eq_left hc]
    obtain ⟨v, w, hvw, hv, hw⟩ := h.two_of_exh hx
    have he : (donors G r).filter (fun u => G.adj u (r, a)) = {v, w} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hxa⟩
        exact nbr_cases G hv hw hvw (G.symm hxa)
      · rintro (rfl | rfl)
        · exact ⟨h.donor_of_exh hx hv, G.symm hv⟩
        · exact ⟨h.donor_of_exh hx hw, G.symm hw⟩
    rw [he, Finset.card_pair hvw]
  · have hn : ¬ (q = 3 ∨ a = 0) := by
      rintro (hq | h0)
      · exact hx (rows_exh_iff.mpr (Or.inr ⟨hq, h3⟩))
      · exact hx (rows_exh_iff.mpr (Or.inl h0))
    rw [ite_eq_right hn]
    have hq2 : q = 2 := by
      rcases h.type with hq | hq
      · exact hq
      · exact absurd (Or.inl hq) hn
    have ha0 : a ≠ 0 := fun h0 => hn (Or.inr h0)
    subst hq2
    have ha12 : a = 1 ∨ a = 2 := rows_fin_cases ha0 h3
    obtain ⟨u1, hu1a, hu1b⟩ := h.d01
    obtain ⟨u2, hu2a, hu2b⟩ := h.d02
    rw [Finset.card_eq_one]
    rcases ha12 with rfl | rfl
    · refine ⟨u1, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hx1⟩
        exact rows_uniq0 (by decide) (by decide) (by decide) hu1a hu1b hu2a hu2b
          (rows_adj0_two h hd) hx1
      · rintro rfl
        exact ⟨mem_donors_of_two (by decide) hu1a hu1b, hu1b⟩
    · refine ⟨u2, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hx2⟩
        exact rows_uniq0 (by decide) (by decide) (by decide) hu2a hu2b hu1a hu1b
          (rows_adj0_two h hd) hx2
      · rintro rfl
        exact ⟨mem_donors_of_two (by decide) hu2a hu2b, hu2b⟩

theorem Normal.isSpare_iff (h : Normal G r q) (a : Label) : IsSpare G r a ↔ a = 3 := by
  unfold IsSpare
  rw [h.hitCount_eq a]
  split_ifs with h3 hq <;> simp [h3]

/-- A common outside neighbour of two different rows does not end at a label whose two neighbours
are donors. -/
theorem Normal.common_not_exh (h : Normal G r q) (hrs : r ≠ s) {u : Vertex R} {a b : Label}
    (hu : Common G r s u a b) : exh q a.val = false := by
  cases hx : exh q a.val
  · rfl
  · exfalso
    obtain ⟨-, -, hua, hub⟩ := hu
    have hd := h.donor_of_exh hx (G.symm hua)
    obtain ⟨c, d, -, -, -, hrest⟩ := h.donor_cases hd
    rcases hrest _ hub with e | e
    · exact hrs (congrArg Prod.fst e).symm
    · exact hrs (congrArg Prod.fst e).symm

omit [Fintype R] in
theorem Common.symm {u : Vertex R} {a b : Label} (hu : Common G r s u a b) : Common G s r u b a :=
  ⟨hu.2.1, hu.1, hu.2.2.2, hu.2.2.1⟩

/-- Between two receiving rows, a link with at most two conflicts is a matching: by
`donor_two_link` a double hit that is the whole link forces its sender to have no donor. -/
theorem link_matching (h : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    (hr : qtype G r ≠ 0) (hs : qtype G s ≠ 0) :
    (∀ a b b', G.adj (r, a) (s, b) → G.adj (r, a) (s, b') → b = b') ∧
    (∀ a a' b, G.adj (r, a) (s, b) → G.adj (r, a') (s, b) → a = a') := by
  constructor
  · intro a b b' h1 h2
    by_contra hbb
    exact hr (qtype_eq_zero.mpr (rows_two_hits_empty h hrs hl hbb h1 h2))
  · intro a a' b h1 h2
    by_contra haa
    have hl' : (link G s r).card ≤ 2 := by rw [link_swap_card]; exact hl
    exact hs (qtype_eq_zero.mpr (rows_two_hits_empty h hrs.symm hl' haa (G.symm h1) (G.symm h2)))

/-- Hence no donor of `r` lies in the receiving row `s`. -/
theorem donor_outside (h : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    (hs : qtype G s ≠ 0) {u : Vertex R} (hu : u ∈ donors G r) : u.1 ≠ r ∧ u.1 ≠ s := by
  obtain ⟨a, b, hab, ha, hb, -⟩ := donor_hits hu
  refine ⟨G.cross ha, ?_⟩
  intro hus
  have hr : qtype G r ≠ 0 := by
    unfold qtype
    exact Finset.card_ne_zero_of_mem hu
  have ha' : G.adj (s, u.2) (r, a) := by rw [← hus]; exact ha
  have hb' : G.adj (s, u.2) (r, b) := by rw [← hus]; exact hb
  exact (ne_of_lt hab) ((link_matching h hrs hl hr hs).2 a b u.2 (G.symm ha') (G.symm hb'))

end ReceivingRows
end DegreeTwo
