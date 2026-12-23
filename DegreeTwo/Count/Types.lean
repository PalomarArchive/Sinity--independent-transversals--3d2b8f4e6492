module

public import DegreeTwo.Count.Block
public import DegreeTwo.Count.Partners

@[expose] public section

/-!
# What a layout says about donors, spares and receiving rows

For an arbitrary `Layout G`: the type code of a row against its donors (`q_zero_iff`, `qtype_eq`),
the spare (`spare_iff`: the local label `3` of a row with donors), the blocks against
three-conflict links (`link_card_le`, `not_nine`, `nine_of_block`, `blk_card`), and links between
receiving rows of different blocks (`recv_link`, from `Receiving`). Used by orders 11 and 12.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Finite facts -/

private theorem tyMem {q : ℕ} (hq : typeOK q = true) : q ∈ [0, 2, 3, 4, 5] := by
  simp only [typeOK, Bool.or_eq_true, beq_iff_eq] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The number of local labels a slot meets. -/
private theorem slot_cnt : ∀ q ∈ [0, 2, 3, 4, 5], ∀ s, s < nslots q →
    ((Finset.range 4).filter fun l => slotHas q s l = true).card =
      if isSingle (lmask q s) = true then 1 else 2 := by
  decide +kernel

/-- The slots meeting two labels. -/
private def dbl (q : ℕ) : Finset ℕ :=
  (Finset.range (nslots q)).filter fun s => isSingle (lmask q s) = false

private theorem dbl_card : ∀ q ∈ [0, 2, 3, 4, 5],
    (dbl q).card = if q = 0 then 0 else if q = 3 then 3 else 2 := by
  decide +kernel

/-- With donors, the local label `3` is exactly the one met by no double slot. -/
private theorem spare_fact : ∀ q ∈ [2, 3, 4, 5], ∀ l, l < 4 →
    ((∀ s, s < nslots q → isSingle (lmask q s) = false → slotHas q s l = false) ↔ l = 3) := by
  decide +kernel

private theorem descs_t : ∀ d ∈ descs, d.t = if d.ty = 4 then 2 else if d.ty = 5 then 3 else 1 := by
  decide +kernel

private def threeB (d : BDesc) (i j : ℕ) : Bool :=
  (List.range (nslots d.ty)).any fun s => (List.range (nslots d.ty)).any fun s' =>
    (List.range 4).any fun la => (List.range 4).any fun lb =>
      (((d.src.getD i []).getD s (0, 0)).1 == j + 1) &&
        (((d.src.getD i []).getD s' (0, 0)).1 == j + 1) &&
        decide (((d.src.getD i []).getD s (0, 0)).2 < 4) &&
        decide (((d.src.getD i []).getD s' (0, 0)).2 < 4) &&
        (((d.src.getD i []).getD s (0, 0)).2 != ((d.src.getD i []).getD s' (0, 0)).2) &&
        (la != lb) && slotHas d.ty s la && slotHas d.ty s lb && slotHas d.ty s' lb

private theorem three_all : ∀ d ∈ descs, ∀ i, i < d.t → ∀ j, j < d.t → i ≠ j →
    threeB d i j = true := by
  decide +kernel

/-- Two rows of one block: a slot meeting two labels `la`, `lb` and a slot meeting `lb` hold two
different labels of the other row. -/
private theorem descs_three : ∀ d ∈ descs, ∀ i, i < d.t → ∀ j, j < d.t → i ≠ j →
    ∃ s, s < nslots d.ty ∧ ∃ s', s' < nslots d.ty ∧
      ∃ x, x < 4 ∧ ((d.src.getD i []).getD s (0, 0)).1 = j + 1 ∧
        ((d.src.getD i []).getD s (0, 0)).2 = x ∧
      ∃ y, y < 4 ∧ ((d.src.getD i []).getD s' (0, 0)).1 = j + 1 ∧
        ((d.src.getD i []).getD s' (0, 0)).2 = y ∧ x ≠ y ∧
      ∃ la, la < 4 ∧ ∃ lb, lb < 4 ∧ la ≠ lb ∧ slotHas d.ty s la = true ∧
        slotHas d.ty s lb = true ∧ slotHas d.ty s' lb = true := by
  intro d hd i hi j hj hij
  have H := three_all d hd i hi j hj hij
  simp only [threeB, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq, ne_eq] at H
  obtain ⟨s, hs, s', hs', la, hla, lb, hlb, ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, hx⟩, hy⟩, hxy⟩, hlab⟩, hh1⟩, hh2⟩,
    hh3⟩⟩ := H
  exact ⟨s, hs, s', hs', _, hx, e1, rfl, _, hy, e2, rfl, hxy, la, hla, lb, hlb, hlab, hh1, hh2, hh3⟩

private theorem fourth (a0 a1 a2 : Label) : ∃ a3 : Label, a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 := by
  revert a0 a1 a2
  decide

/-! ## Frames and donors -/

private theorem three_le_card' {α : Type} [DecidableEq α] {S : Finset α} {x y z : α}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ S.card := by
  have h3 : ({x, y, z} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hsub : ({x, y, z} : Finset α) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  omega

private theorem link_le_snd {r t : R} {c : Label} (hc : ∀ p ∈ DegreeTwo.link G r t, p.2 = c) :
    (DegreeTwo.link G r t).card ≤ 2 := by
  refine le_trans ?_ (OneRow.card_adj_le G (t, c))
  refine Finset.card_le_card_of_injOn (fun p => ((r, p.1) : Vertex R)) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_coe.mp hp
    have e := hc p hp'
    rw [mem_link] at hp'
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← e]
    exact G.symm hp'
  · intro p hp q hq hpq
    have e1 := hc p (Finset.mem_coe.mp hp)
    have e2 := hc q (Finset.mem_coe.mp hq)
    have hpq' : ((r, p.1) : Vertex R) = (r, q.1) := hpq
    have e3 : p.1 = q.1 := (Prod.mk.inj hpq').2
    exact Prod.ext e3 (e1.trans e2.symm)

section Frame

variable {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}

omit [Fintype R] in
private theorem frame_adj (F : RowFrame G r q loc occ) {l s : ℕ} (hl : l < 4) {u : Vertex R}
    (hs : occ s = some u) : G.adj u (r, loc l) ↔ slotHas q s l = true := by
  constructor
  · intro h
    obtain ⟨s', -, hh, ho⟩ := (F.adj_iff l u hl).mp (G.symm h)
    rw [F.occ_inj s' s u ho hs] at hh
    exact hh
  · intro h
    exact G.symm ((F.adj_iff l u hl).mpr ⟨s, F.occ_lt s u hs, h, hs⟩)

omit [Fintype R] in
private theorem frame_hits (F : RowFrame G r q loc occ) {s : ℕ} {u : Vertex R}
    (hs : occ s = some u) :
    hits G r u = ((Finset.range 4).filter fun l => slotHas q s l = true).image loc := by
  ext a
  obtain ⟨l, hl, rfl⟩ := F.loc_surj a
  simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  rw [frame_adj F hl hs]
  constructor
  · intro h
    exact ⟨l, ⟨hl, h⟩, rfl⟩
  · rintro ⟨l', ⟨hl', h'⟩, e⟩
    rw [← F.loc_inj l' l hl' hl e]
    exact h'

omit [Fintype R] in
private theorem frame_hits_card (F : RowFrame G r q loc occ) {s : ℕ} {u : Vertex R}
    (hs : occ s = some u) :
    (hits G r u).card = ((Finset.range 4).filter fun l => slotHas q s l = true).card := by
  rw [frame_hits F hs]
  apply Finset.card_image_of_injOn
  intro l hl l' hl' e
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl hl'
  exact F.loc_inj l l' hl.1 hl'.1 e

private theorem frame_mem_donors (F : RowFrame G r q loc occ) (hq : typeOK q = true)
    (u : Vertex R) :
    u ∈ donors G r ↔ ∃ s, s < nslots q ∧ isSingle (lmask q s) = false ∧ occ s = some u := by
  simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hex : ∃ s, occ s = some u
    · obtain ⟨s, hs⟩ := hex
      have hlt := F.occ_lt s u hs
      refine ⟨s, hlt, ?_, hs⟩
      rw [frame_hits_card F hs, slot_cnt q (tyMem hq) s hlt] at h
      cases hsg : isSingle (lmask q s)
      · rfl
      · rw [hsg] at h
        simp at h
    · exfalso
      have he : hits G r u = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨l, hl, rfl⟩ := F.loc_surj a
        simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨s, -, -, ho⟩ := (F.adj_iff l u hl).mp (G.symm ha)
        exact hex ⟨s, ho⟩
      rw [he] at h
      simp at h
  · rintro ⟨s, hlt, hsg, hs⟩
    rw [frame_hits_card F hs, slot_cnt q (tyMem hq) s hlt, hsg]
    simp

end Frame

omit [Fintype R] in
/-- A double slot is occupied. -/
private theorem occ_dbl (lay : Layout G) {r : R} {s : ℕ} (hs : s < nslots (lay.q r))
    (hsg : isSingle (lmask (lay.q r) s) = false) : ∃ y, lay.occ r s = some y := by
  rcases ho : lay.occ r s with _ | y
  · have := (lay.dummy hs ho).2
    rw [hsg] at this
    exact absurd this Bool.false_ne_true
  · exact ⟨y, rfl⟩

private theorem donors_eq (lay : Layout G) (r : R) :
    donors G r = (dbl (lay.q r)).image fun s => (lay.occ r s).getD (r, 0) := by
  ext u
  rw [frame_mem_donors (lay.frame r) (lay.q_ok r)]
  simp only [dbl, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨s, hlt, hsg, hs⟩
    exact ⟨s, ⟨hlt, hsg⟩, by rw [hs, Option.getD_some]⟩
  · rintro ⟨s, ⟨hlt, hsg⟩, e⟩
    obtain ⟨y, hy⟩ := occ_dbl lay hlt hsg
    rw [hy, Option.getD_some] at e
    exact ⟨s, hlt, hsg, by rw [hy, e]⟩

private theorem qtype_formula (lay : Layout G) (r : R) :
    qtype G r = if lay.q r = 0 then 0 else if lay.q r = 3 then 3 else 2 := by
  unfold qtype
  rw [donors_eq lay r, Finset.card_image_of_injOn, dbl_card _ (tyMem (lay.q_ok r))]
  intro s hs s' hs' e
  rw [Finset.mem_coe, dbl, Finset.mem_filter, Finset.mem_range] at hs hs'
  obtain ⟨y, hy⟩ := occ_dbl lay hs.1 hs.2
  obtain ⟨y', hy'⟩ := occ_dbl lay hs'.1 hs'.2
  have e' : y = y' := by
    have e2 : (lay.occ r s).getD (r, 0) = (lay.occ r s').getD (r, 0) := e
    rw [hy, hy', Option.getD_some, Option.getD_some] at e2
    exact e2
  rw [← e'] at hy'
  exact (lay.frame r).occ_inj s s' y hy hy'

/-- A row has type code `0` exactly when it receives no donor. -/
theorem Layout.q_zero_iff (lay : Layout G) (r : R) : lay.q r = 0 ↔ donors G r = ∅ := by
  rw [← qtype_eq_zero, qtype_formula lay r]
  split_ifs with h0 h3
  · simp [h0]
  · simp [h0]
  · simp [h0]

/-- The number of donors: `3` for type code `3`, `2` for the type codes `2`, `4`, `5`. -/
theorem Layout.qtype_eq (lay : Layout G) (r : R) :
    qtype G r = if lay.q r = 0 then 0 else if lay.q r = 3 then 3 else 2 :=
  qtype_formula lay r

/-- In a row with donors the spare is the local label `3`. -/
theorem Layout.spare_iff (lay : Layout G) {r : R} (hq : lay.q r ≠ 0) {l : ℕ} (hl : l < 4) :
    IsSpare G r (lay.loc r l) ↔ l = 3 := by
  have F := lay.frame r
  have hq4 : lay.q r ∈ [2, 3, 4, 5] := by
    have := tyMem (lay.q_ok r)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
  rw [isSpare_iff, ← spare_fact _ hq4 l hl]
  constructor
  · intro h s hs hsg
    obtain ⟨y, hy⟩ := occ_dbl lay hs hsg
    have hd : y ∈ donors G r := (frame_mem_donors F (lay.q_ok r) y).mpr ⟨s, hs, hsg, hy⟩
    have := h y hd
    rw [frame_adj F hl hy] at this
    exact Bool.eq_false_iff.mpr this
  · intro h u hu hadj
    obtain ⟨s, hs, hsg, hy⟩ := (frame_mem_donors F (lay.q_ok r) u).mp hu
    rw [frame_adj F hl hy, h s hs hsg] at hadj
    exact Bool.false_ne_true hadj

/-- Rows of different blocks span at most two conflicts. -/
theorem Layout.link_card_le (lay : Layout G) {r r' : R} (h : r' ∉ lay.blk r) :
    (DegreeTwo.link G r r').card ≤ 2 := by
  obtain ⟨sl, labs, sl', labs', hok, -, hlen, -, hocc, -, hin, -⟩ := lay.link r r' h
  have F := lay.frame r
  have key : ∀ p ∈ DegreeTwo.link G r r', ∃ s, s ∈ sl ∧ ∃ l, l < 4 ∧
      slotHas (lay.q r) s l = true ∧ lay.loc r l = p.1 ∧ lay.occ r s = some (r', p.2) := by
    intro p hp
    rw [mem_link] at hp
    obtain ⟨l, hl, hlp⟩ := F.loc_surj p.1
    rw [← hlp] at hp
    obtain ⟨s, -, hsh, ho⟩ := (F.adj_iff l _ hl).mp hp
    exact ⟨s, hin s _ ho rfl, l, hl, hsh, hlp, ho⟩
  have single : ∀ s a l, lmask (lay.q r) s = 1 <<< a → slotHas (lay.q r) s l = true → l = a := by
    intro s a l hm hs
    rw [slotHas, hm, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hs
    exact hs.symm
  unfold linkOK at hok
  split at hok
  · -- no slot
    have he : DegreeTwo.link G r r' = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨s, hs, -⟩ := key p hp
      simp at hs
    rw [he]
    simp
  · -- one slot, one label
    rename_i s a
    have hs0 : lay.occ r s = some (r', lay.loc r' (labs'.getD 0 0)) := hocc 0 (by simp)
    refine link_le_snd (c := lay.loc r' (labs'.getD 0 0)) ?_
    intro p hp
    obtain ⟨s', hs', l, -, -, -, ho⟩ := key p hp
    rw [List.mem_singleton] at hs'
    rw [hs', hs0] at ho
    exact (congrArg Prod.snd (Option.some.inj ho)).symm
  · -- one slot, two labels
    rename_i s a b
    have hs0 : lay.occ r s = some (r', lay.loc r' (labs'.getD 0 0)) := hocc 0 (by simp)
    refine link_le_snd (c := lay.loc r' (labs'.getD 0 0)) ?_
    intro p hp
    obtain ⟨s', hs', l, -, -, -, ho⟩ := key p hp
    rw [List.mem_singleton] at hs'
    rw [hs', hs0] at ho
    exact (congrArg Prod.snd (Option.some.inj ho)).symm
  · -- two single slots, two labels
    rename_i s t a b
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨-, hms⟩, hmt⟩ := hok
    have hs0 : lay.occ r s = some (r', lay.loc r' (labs'.getD 0 0)) := hocc 0 (by simp)
    have ht0 : lay.occ r t = some (r', lay.loc r' (labs'.getD 1 0)) := hocc 1 (by simp)
    have hsub : DegreeTwo.link G r r' ⊆ {(lay.loc r a, lay.loc r' (labs'.getD 0 0)),
        (lay.loc r b, lay.loc r' (labs'.getD 1 0))} := by
      intro p hp
      obtain ⟨s', hs', l, -, hsh, hlp, ho⟩ := key p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hs' with e | e
      · left
        rw [e] at hsh ho
        rw [hs0] at ho
        rw [single s a l hms hsh] at hlp
        exact Prod.ext hlp.symm (congrArg Prod.snd (Option.some.inj ho)).symm
      · right
        rw [e] at hsh ho
        rw [ht0] at ho
        rw [single t b l hmt hsh] at hlp
        exact Prod.ext hlp.symm (congrArg Prod.snd (Option.some.inj ho)).symm
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · -- two single slots, one label
    rename_i s t a
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨-, hms⟩, hmt⟩ := hok
    have hs0 : lay.occ r s = some (r', lay.loc r' (labs'.getD 0 0)) := hocc 0 (by simp)
    have ht0 : lay.occ r t = some (r', lay.loc r' (labs'.getD 1 0)) := hocc 1 (by simp)
    have hsub : DegreeTwo.link G r r' ⊆ {(lay.loc r a, lay.loc r' (labs'.getD 0 0)),
        (lay.loc r a, lay.loc r' (labs'.getD 1 0))} := by
      intro p hp
      obtain ⟨s', hs', l, -, hsh, hlp, ho⟩ := key p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hs' with e | e
      · left
        rw [e] at hsh ho
        rw [hs0] at ho
        rw [single s a l hms hsh] at hlp
        exact Prod.ext hlp.symm (congrArg Prod.snd (Option.some.inj ho)).symm
      · right
        rw [e] at hsh ho
        rw [ht0] at ho
        rw [single t a l hmt hsh] at hlp
        exact Prod.ext hlp.symm (congrArg Prod.snd (Option.some.inj ho)).symm
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · exact absurd hok Bool.false_ne_true

theorem Layout.not_nine (lay : Layout G) {r r' : R} (h : r' ∉ lay.blk r) : ¬ NineCycle G r r' := by
  intro hn
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, _, _, g01, _, _, hl, -⟩ := hn
  have hc := lay.link_card_le h
  have h3 : 3 ≤ (DegreeTwo.link G r r').card := by
    rw [hl]
    exact three_le_card' (x := (a0, b0)) (y := (a0, b1)) (z := (a1, b0)) (by simp) (by simp)
      (by simp) (fun e => g01 (congrArg Prod.snd e)) (fun e => h01 (congrArg Prod.fst e))
      (fun e => h01 (congrArg Prod.fst e))
  omega

omit [Fintype R] in
/-- Different rows of one block span at least three conflicts. -/
theorem Layout.nine_of_block (lay : Layout G) {r s : R} (hs : s ∈ lay.blk r) (hne : s ≠ r) :
    3 ≤ (DegreeTwo.link G r s).card := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  rw [(hall i hi).1] at hs
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.mem_range] at hj
  have hij : i ≠ j := by
    rintro rfl
    exact hne rfl
  obtain ⟨s1, hs1, s2, hs2, x, hx, e1, f1, y, hy, e2, f2, hxy, la, hla, lb, hlb, hlab, hh1, hh2,
    hh3⟩ := descs_three B.d hB.d_mem i hi j hj hij
  have o1 : B.occ i s1 = some (B.rows j, B.loc j x) := by
    rw [hB.src i s1 hi hs1, BlockData.srcVal, e1, f1, ite_eq_right (by omega), Nat.add_sub_cancel]
  have o2 : B.occ i s2 = some (B.rows j, B.loc j y) := by
    rw [hB.src i s2 hi hs2, BlockData.srcVal, e2, f2, ite_eq_right (by omega), Nat.add_sub_cancel]
  have Fi := hB.frame i hi
  have Fj := hB.frame j hj
  have m1 : G.adj (B.rows i, B.loc i la) (B.rows j, B.loc j x) :=
    (Fi.adj_iff la _ hla).mpr ⟨s1, hs1, hh1, o1⟩
  have m2 : G.adj (B.rows i, B.loc i lb) (B.rows j, B.loc j x) :=
    (Fi.adj_iff lb _ hlb).mpr ⟨s1, hs1, hh2, o1⟩
  have m3 : G.adj (B.rows i, B.loc i lb) (B.rows j, B.loc j y) :=
    (Fi.adj_iff lb _ hlb).mpr ⟨s2, hs2, hh3, o2⟩
  have nab : B.loc i la ≠ B.loc i lb := fun e => hlab (Fi.loc_inj la lb hla hlb e)
  have nxy : B.loc j x ≠ B.loc j y := fun e => hxy (Fj.loc_inj x y hx hy e)
  exact three_le_card' (x := (B.loc i la, B.loc j x)) (y := (B.loc i lb, B.loc j x))
    (z := (B.loc i lb, B.loc j y)) (mem_link.mpr m1) (mem_link.mpr m2) (mem_link.mpr m3)
    (fun e => nab (congrArg Prod.fst e)) (fun e => nab (congrArg Prod.fst e))
    (fun e => nxy (congrArg Prod.snd e))

omit [Fintype R] in
theorem Layout.blk_card (lay : Layout G) (r : R) :
    (lay.blk r).card = if lay.q r = 4 then 2 else if lay.q r = 5 then 3 else 1 := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  rw [(hall i hi).1, (hall i hi).2.1, Finset.card_image_of_injOn, Finset.card_range]
  · exact descs_t B.d hB.d_mem
  · intro a ha b hb e
    exact hB.rows_inj a b (Finset.mem_range.mp (Finset.mem_coe.mp ha))
      (Finset.mem_range.mp (Finset.mem_coe.mp hb)) e

/-- **Receiving rows of different blocks** (`nine/more`): at most one conflict; it meets a spare;
and neither row has type `3`. -/
theorem Layout.recv_link (lay : Layout G) (hrec : Receiving G) {r r' : R} (h : r' ∉ lay.blk r)
    (hq : lay.q r ≠ 0) (hq' : lay.q r' ≠ 0) :
    (DegreeTwo.link G r r').card ≤ 1 ∧
      ∀ l l', l < 4 → l' < 4 → G.adj (r, lay.loc r l) (r', lay.loc r' l') →
        lay.q r ≠ 3 ∧ lay.q r' ≠ 3 ∧ (l = 3 ∨ l' = 3) := by
  have hrr : r ≠ r' := by
    rintro rfl
    exact h (lay.mem_blk r)
  have qt := qtype_formula lay r
  have qt' := qtype_formula lay r'
  rw [ite_eq_right hq] at qt
  rw [ite_eq_right hq'] at qt'
  have noconf : (∀ a b, ¬ G.adj (r, a) (r', b)) →
      (DegreeTwo.link G r r').card ≤ 1 ∧
      ∀ l l', l < 4 → l' < 4 → G.adj (r, lay.loc r l) (r', lay.loc r' l') →
        lay.q r ≠ 3 ∧ lay.q r' ≠ 3 ∧ (l = 3 ∨ l' = 3) := by
    intro hno
    have he : DegreeTwo.link G r r' = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p hp => hno p.1 p.2 (mem_link.mp hp)
    refine ⟨by rw [he]; simp, fun l l' _ _ hadj => absurd hadj (hno _ _)⟩
  by_cases h3 : lay.q r = 3
  · rw [ite_eq_left h3] at qt
    apply noconf
    intro a b hab
    have := hrec.q3_nbrs r a (r', b) qt hab
    rw [qt'] at this
    split_ifs at this
  by_cases h3' : lay.q r' = 3
  · rw [ite_eq_left h3'] at qt'
    apply noconf
    intro a b hab
    have := hrec.q3_nbrs r' b (r, a) qt' (G.symm hab)
    rw [qt] at this
    split_ifs at this
  rw [ite_eq_right h3] at qt
  rw [ite_eq_right h3'] at qt'
  obtain ⟨hc, hsp, -⟩ := hrec.q2_link r r' hrr qt qt' (lay.not_nine h)
  refine ⟨hc, fun l l' hl hl' hadj => ⟨h3, h3', ?_⟩⟩
  rcases hsp _ _ hadj with hs | hs
  · exact Or.inl ((lay.spare_iff hq hl).mp hs)
  · exact Or.inr ((lay.spare_iff hq' hl').mp hs)

end DegreeTwo.Count
