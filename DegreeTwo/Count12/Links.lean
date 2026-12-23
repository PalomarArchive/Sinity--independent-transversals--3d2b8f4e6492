module

public import DegreeTwo.Count12.Struct

@[expose] public section

/-!
# What a layout says about the quantities of a credit

For an arbitrary `Layout G`: the number of labels of a row that a slot occupant meets
(`meet_slot`, `meet_none`), exposure (`cntAct_eq`, `sole_iff`), the data of a link between rows
of different blocks (`LinkData`: sender flag, number of conflicts, available labels,
compatibility of receiving rows), and the donors a row sends (`sends_q0`, `sends_unique`,
`donorLab_card`, `donor_double`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Helpers -/

private theorem getD_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

omit [Fintype R] in
private theorem q_cases (lay : Layout G) (r : R) :
    lay.q r = 0 ∨ lay.q r = 2 ∨ lay.q r = 3 ∨ lay.q r = 4 ∨ lay.q r = 5 := by
  have h := lay.q_ok r
  simp only [typeOK, Bool.or_eq_true, beq_iff_eq] at h
  omega

private theorem testBit_single {a l : ℕ} : (1 <<< a).testBit l = true ↔ l = a := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff]
  exact eq_comm

private theorem popc_one (a : ℕ) (ha : a < 4) : popc 4 (1 <<< a) = 1 := by
  interval_cases a <;> decide

private theorem popc_two (a b : ℕ) (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
    popc 4 ((1 <<< a) ||| (1 <<< b)) = 2 := by
  interval_cases a <;> interval_cases b <;> first | decide | omega

/-- The five shapes of `linkOK`. -/
private theorem linkOK_cases {q : ℕ} {sl labs : List ℕ} (h : linkOK q sl labs = true) :
    (sl = [] ∧ labs = []) ∨
    (∃ s a, sl = [s] ∧ labs = [a] ∧ (extSlots q).contains s = true ∧ a < 4 ∧
      lmask q s = 1 <<< a) ∨
    (∃ s a b, sl = [s] ∧ labs = [a, b] ∧ (extSlots q).contains s = true ∧ a < 4 ∧ b < 4 ∧
      a ≠ b ∧ lmask q s = (1 <<< a) ||| (1 <<< b)) ∨
    (∃ s t a b, sl = [s, t] ∧ labs = [a, b] ∧ (extSlots q).contains s = true ∧
      (extSlots q).contains t = true ∧ s ≠ t ∧ q < 4 ∧ a < 4 ∧ b < 4 ∧ a ≠ b ∧
      lmask q s = 1 <<< a ∧ lmask q t = 1 <<< b) ∨
    (∃ s t a, sl = [s, t] ∧ labs = [a] ∧ (extSlots q).contains s = true ∧
      (extSlots q).contains t = true ∧ s ≠ t ∧ q = 0 ∧ a < 4 ∧
      lmask q s = 1 <<< a ∧ lmask q t = 1 <<< a) := by
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩ <;>
    rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩ <;> simp [linkOK] at h ⊢ <;> tauto

omit [Fintype R] in
/-- The labels of row `r` adjacent to `v`, counted by local labels. -/
private theorem meet_loc (lay : Layout G) (r : R) (v : Vertex R) :
    meetCnt G r v = ((Finset.range 4).filter fun l => G.adj (r, lay.loc r l) v).card := by
  have F := lay.frame r
  symm
  unfold meetCnt
  apply Finset.card_bij (fun l _ => lay.loc r l)
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hl.2⟩
  · intro l1 h1 l2 h2 h
    rw [Finset.mem_filter, Finset.mem_range] at h1 h2
    exact F.loc_inj l1 l2 h1.1 h2.1 h
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨l, hl, rfl⟩ := F.loc_surj b
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hb.2⟩, rfl⟩

omit [Fintype R] in
/-- The occupant of slot `s` is adjacent to the local label `l` exactly when the slot meets it. -/
private theorem adj_slot (lay : Layout G) {r : R} {s : ℕ} {v : Vertex R}
    (h : lay.occ r s = some v) {l : ℕ} (hl : l < 4) :
    G.adj (r, lay.loc r l) v ↔ slotHas (lay.q r) s l = true := by
  have F := lay.frame r
  rw [F.adj_iff l v hl]
  constructor
  · rintro ⟨s', -, hsl, hs'⟩
    rw [F.occ_inj s' s v hs' h] at hsl
    exact hsl
  · intro hsl
    exact ⟨s, F.occ_lt s v h, hsl, h⟩

private theorem cntAux_eq (ls : List ℕ) (m a : ℕ) :
    cntAux ls m a = ((Finset.range ls.length).filter fun s =>
      m.testBit s = true ∧ (ls.getD s 0).testBit a = true).card := by
  induction ls generalizing m with
  | nil => simp [cntAux]
  | cons l ls ih =>
    rw [cntAux, ih, Finset.card_filter, Finset.card_filter, List.length_cons,
      Finset.sum_range_succ', Nat.add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro s _
      rw [Nat.testBit_div_two]
      simp
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

private theorem hitters_card_loc (lay : Layout G) (X : PT R) (r : R) {l : ℕ} (hl : l < 4) :
    (hitters G X r (lay.loc r l)).card =
      ((Finset.range (nslots (lay.q r))).filter fun s =>
        (rmask lay X r).testBit s = true ∧ slotHas (lay.q r) s l = true).card := by
  have F := lay.frame r
  have hb : ∀ s, (rmask lay X r).testBit s = true ↔
      s < nslots (lay.q r) ∧ ∃ y, lay.occ r s = some y ∧ X y.1 = some y.2 := by
    intro s
    rw [rmask, testBit_bmask, decide_eq_true_iff]
  have himg : ((Finset.range (nslots (lay.q r))).filter fun s =>
      (rmask lay X r).testBit s = true ∧ slotHas (lay.q r) s l = true).image (lay.occ r) =
      (hitters G X r (lay.loc r l)).image some := by
    ext z
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.mem_filter, hb] at hs
      obtain ⟨-, ⟨hs, y, hy, hx⟩, hsl⟩ := hs
      refine ⟨y, ?_, hy.symm⟩
      rw [hitters, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx, (F.adj_iff l y hl).mpr ⟨s, hs, hsl, hy⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hitters, Finset.mem_filter] at hy
      obtain ⟨-, hx, hadj⟩ := hy
      obtain ⟨s, hs, hsl, hy⟩ := (F.adj_iff l y hl).mp hadj
      refine ⟨s, ?_, hy⟩
      rw [Finset.mem_filter, hb, Finset.mem_range]
      exact ⟨hs, ⟨hs, y, hy, hx⟩, hsl⟩
  rw [← Finset.card_image_of_injective _ (Option.some_injective (Vertex R)), ← himg,
    Finset.card_image_of_injOn]
  intro s hs s' _ he
  rw [Finset.mem_coe, Finset.mem_filter, hb] at hs
  obtain ⟨-, ⟨-, y, hy, -⟩, -⟩ := hs
  exact F.occ_inj s s' y hy (he ▸ hy)

/-! ## Slots -/

omit [Fintype R] in
/-- The occupant of slot `s` of `r` meets `slotSize` labels of `r`. -/
theorem meet_slot (lay : Layout G) {r : R} {s : ℕ} {v : Vertex R} (h : lay.occ r s = some v) :
    meetCnt G r v = slotSize (lay.q r) s := by
  rw [meet_loc lay r v, slotSize, popc_eq_card]
  congr 1
  apply Finset.filter_congr
  intro l hl
  exact adj_slot lay h (Finset.mem_range.mp hl)

omit [Fintype R] in
/-- A vertex in no slot of `r` meets no label of `r`. -/
theorem meet_none (lay : Layout G) {r : R} {v : Vertex R} (h : ∀ s, lay.occ r s ≠ some v) :
    meetCnt G r v = 0 := by
  rw [meet_loc lay r v, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl hadj
  obtain ⟨s, -, -, hs⟩ := ((lay.frame r).adj_iff l v (Finset.mem_range.mp hl)).mp hadj
  exact h s hs

omit [Fintype R] in
theorem meetCnt_eq_zero {A : R} {v : Vertex R} : meetCnt G A v = 0 ↔ ∀ a, ¬ G.adj (A, a) v := by
  rw [meetCnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem meetCnt_le (G : Graph R) (A : R) (v : Vertex R) : meetCnt G A v ≤ 2 := by
  have he : (Finset.univ.filter fun a : Label => G.adj (A, a) v) =
      Finset.univ.filter fun b : Label => G.adj v (A, b) :=
    Finset.filter_congr fun _ _ => ⟨G.symm, G.symm⟩
  rw [meetCnt, he]
  exact Cover.card_label_le G v A

/-- The active slots meeting a local label are its chosen neighbours. -/
theorem cntAct_eq (lay : Layout G) (X : PT R) (r : R) {l : ℕ} (hl : l < 4) :
    cntAct (lay.q r) (rmask lay X r) l = (hitters G X r (lay.loc r l)).card := by
  rw [hitters_card_loc lay X r hl, cntAct, cntAux_eq, lmasks_length]
  rfl

/-- The occupant of slot `s` is the only chosen neighbour of some label exactly when the slot is
exposed in the mask. -/
theorem sole_iff (lay : Layout G) (X : PT R) {r : R} {s : ℕ} {v : Vertex R}
    (h : lay.occ r s = some v) :
    soleAt G X r v ↔ exposedM (lay.q r) (rmask lay X r) s = true := by
  have F := lay.frame r
  unfold soleAt
  simp only [exposedM, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, hc⟩
    obtain ⟨l, hl, rfl⟩ := F.loc_surj a
    exact ⟨l, hl, (adj_slot lay h hl).mp ha, by rw [cntAct_eq lay X r hl]; exact hc⟩
  · rintro ⟨l, hl, hs, hc⟩
    exact ⟨lay.loc r l, (adj_slot lay h hl).mpr hs, by rw [← cntAct_eq lay X r hl]; exact hc⟩

/-- The rows of `U` correspond to the active external slots. -/
theorem uset_card (lay : Layout G) {X : PT R} (_hX : PLegal G X) (A : R) :
    (Uset lay X A).card = popExt (lay.q A) (rmask lay X A) := by
  have F := lay.frame A
  have hq := lay.q_ok A
  have hnd : (extSlots (lay.q A)).Nodup := by
    rcases q_cases lay A with h | h | h | h | h <;> rw [h] <;> decide
  have hb : ∀ s, (rmask lay X A).testBit s = true ↔
      s < nslots (lay.q A) ∧ ∃ y, lay.occ A s = some y ∧ X y.1 = some y.2 := by
    intro s
    rw [rmask, testBit_bmask, decide_eq_true_iff]
  rw [popExt, ← List.toFinset_card_of_nodup (hnd.filter fun s => (rmask lay X A).testBit s)]
  symm
  apply Finset.card_bij (fun s _ => ((lay.occ A s).map Prod.fst).getD A)
  · intro s hs
    simp only [List.mem_toFinset, List.mem_filter] at hs
    obtain ⟨hext, hbit⟩ := hs
    obtain ⟨-, y, hy, hXy⟩ := (hb s).mp hbit
    simp only [hy, Option.map_some, Option.getD_some]
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨l, hl, hsl⟩ := slot_meets hq (F.occ_lt s y hy)
    exact ⟨(lay.ext_iff hy).mp hext, y.2, hXy, lay.loc A l,
      (F.adj_iff l y hl).mpr ⟨s, F.occ_lt s y hy, hsl, hy⟩⟩
  · intro s1 h1 s2 h2 he
    simp only [List.mem_toFinset, List.mem_filter] at h1 h2
    obtain ⟨-, y1, hy1, hX1⟩ := (hb s1).mp h1.2
    obtain ⟨-, y2, hy2, hX2⟩ := (hb s2).mp h2.2
    simp only [hy1, hy2, Option.map_some, Option.getD_some] at he
    have h12 : y1 = y2 := by
      have h3 : some y1.2 = some y2.2 := by rw [← hX1, ← hX2, he]
      exact Prod.ext he (Option.some.inj h3)
    subst h12
    exact F.occ_inj s1 s2 y1 hy1 hy2
  · intro B hB
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    obtain ⟨hout, y, hXy, a, hadj⟩ := hB
    obtain ⟨l, hl, rfl⟩ := F.loc_surj a
    obtain ⟨s, hs, hsl, ho⟩ := (F.adj_iff l (B, y) hl).mp hadj
    refine ⟨s, ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_filter]
      exact ⟨(lay.ext_iff ho).mpr hout, (hb s).mpr ⟨hs, (B, y), ho, hXy⟩⟩
    · simp only [ho, Option.map_some, Option.getD_some]

/-! ## Links between rows of different blocks -/

/-- The data of `LinkAt` for the rows `r`, `r'`: the slots `sl` of `r` hold the labels `labs'` of
`r'` and the slots `sl'` of `r'` hold the labels `labs` of `r`. -/
structure LinkData (lay : Layout G) (r r' : R) (sl labs sl' labs' : List ℕ) : Prop where
  ok : linkOK (lay.q r) sl labs = true
  ok' : linkOK (lay.q r') sl' labs' = true
  len : sl.length = labs'.length
  len' : sl'.length = labs.length
  occ : ∀ i, i < sl.length → lay.occ r (sl.getD i 0) = some (r', lay.loc r' (labs'.getD i 0))
  occ' : ∀ i, i < sl'.length → lay.occ r' (sl'.getD i 0) = some (r, lay.loc r (labs.getD i 0))
  all : ∀ s y, lay.occ r s = some y → y.1 = r' → s ∈ sl
  all' : ∀ s y, lay.occ r' s = some y → y.1 = r → s ∈ sl'

omit [Fintype R] in
theorem exists_linkData (lay : Layout G) {r r' : R} (h : r' ∉ lay.blk r) :
    ∃ sl labs sl' labs', LinkData lay r r' sl labs sl' labs' := by
  obtain ⟨sl, labs, sl', labs', h1, h2, h3, h4, h5, h6, h7, h8⟩ := lay.link r r' h
  exact ⟨sl, labs, sl', labs', ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {lay : Layout G} {r r' : R} {sl labs sl' labs' : List ℕ}

omit [Fintype R] in
theorem LinkData.symm (D : LinkData lay r r' sl labs sl' labs') :
    LinkData lay r' r sl' labs' sl labs :=
  ⟨D.ok', D.ok, D.len', D.len, D.occ', D.occ, D.all', D.all⟩

omit [Fintype R] in
private theorem ld_meet_other (D : LinkData lay r r' sl labs sl' labs') {b : Label}
    (hb : ∀ i, i < labs'.length → b ≠ lay.loc r' (labs'.getD i 0)) : meetCnt G r (r', b) = 0 := by
  apply meet_none lay
  intro s hs
  have hm := D.all s _ hs rfl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have ho := D.occ i hi
  rw [getD_of_lt hi, hs] at ho
  have := congrArg Prod.snd (Option.some.inj ho)
  exact hb i (by rw [← D.len]; exact hi) this

omit [Fintype R] in
private theorem link_card_sum (G : Graph R) (r r' : R) :
    (DegreeTwo.link G r r').card = ∑ b : Label, meetCnt G r (r', b) := by
  rw [DegreeTwo.link, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [meetCnt, Finset.card_filter]

omit [Fintype R] in
private theorem sum_listed (lay : Layout G) (r' : R) {labs' : List ℕ}
    (hl : labs'.Nodup ∧ ∀ i, i < labs'.length → labs'.getD i 0 < 4) (f : Label → ℕ)
    (h0 : ∀ b, (∀ i, i < labs'.length → b ≠ lay.loc r' (labs'.getD i 0)) → f b = 0) :
    ∑ b : Label, f b = ∑ i ∈ Finset.range labs'.length, f (lay.loc r' (labs'.getD i 0)) := by
  have hinj : Set.InjOn (fun i => lay.loc r' (labs'.getD i 0))
      (Finset.range labs'.length : Set ℕ) := by
    intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 := (lay.frame r').loc_inj _ _ (hl.2 i hi) (hl.2 j hj) e
    rw [getD_of_lt hi, getD_of_lt hj] at h1
    exact (List.Nodup.getElem_inj_iff hl.1).mp h1
  rw [← Finset.sum_image hinj]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply h0
  intro i hi e
  exact hb (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, e.symm⟩)

private theorem sum_map_getD (f : ℕ → ℕ) : ∀ l : List ℕ,
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i 0)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_getD f l, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact Nat.add_comm _ _

private theorem popc_bits (q m : ℕ) : ∀ labs : List ℕ,
    popc labs.length (bitsVal q m labs) =
      ((Finset.range labs.length).filter fun i => isFree q m (labs.getD i 0) = true).card
  | [] => by simp [popc, bitsVal]
  | a :: as => by
    have ih := popc_bits q m as
    rw [Finset.card_filter] at ih
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, bitsVal, popc]
    have hmod : ((if isFree q m a = true then 1 else 0) + 2 * bitsVal q m as) % 2 =
        if isFree q m a = true then 1 else 0 := by
      cases isFree q m a <;> simp
    have hdiv :
        ((if isFree q m a = true then 1 else 0) + 2 * bitsVal q m as) / 2 = bitsVal q m as := by
      cases isFree q m a <;> simp; omega
    rw [hmod, hdiv, ih, Nat.add_comm]

/-- `r` sends a donor to `r'` exactly when two of its slots hold labels of `r'` meeting one label
of `r`. -/
theorem LinkData.sends_iff (D : LinkData lay r r' sl labs sl' labs') :
    sendsTo G r r' ↔ (sl.length = 2 ∧ labs.length = 1) := by
  have F := lay.frame r
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b1, b2, hlt, h1, h2, -⟩ := donor_hits ha
    obtain ⟨l, hl, rfl⟩ := F.loc_surj a
    obtain ⟨s1, -, hsl1, ho1⟩ := (F.adj_iff l _ hl).mp h1
    obtain ⟨s2, -, hsl2, ho2⟩ := (F.adj_iff l _ hl).mp h2
    have hne : s1 ≠ s2 := by
      rintro rfl
      rw [ho1] at ho2
      exact absurd (congrArg Prod.snd (Option.some.inj ho2)) (ne_of_lt hlt)
    have m1 := D.all s1 _ ho1 rfl
    have m2 := D.all s2 _ ho2 rfl
    rcases linkOK_cases D.ok with ⟨rfl, rfl⟩ | ⟨s, a, rfl, rfl, -⟩ | ⟨s, a, b, rfl, rfl, -⟩ |
        ⟨s, t, a, b, rfl, rfl, -, -, -, -, -, -, hab, hms, hmt⟩ | ⟨s, t, a, rfl, rfl, -⟩
    · simp at m1
    · simp only [List.mem_singleton] at m1 m2
      exact absurd (m1.trans m2.symm) hne
    · simp only [List.mem_singleton] at m1 m2
      exact absurd (m1.trans m2.symm) hne
    · exfalso
      have hS : ∀ x, slotHas (lay.q r) s x = true → x = a := fun x hx => by
        rw [slotHas, hms] at hx
        exact testBit_single.mp hx
      have hT : ∀ x, slotHas (lay.q r) t x = true → x = b := fun x hx => by
        rw [slotHas, hmt] at hx
        exact testBit_single.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
      rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
      · exact hne rfl
      · exact hab ((hS l hsl1).symm.trans (hT l hsl2))
      · exact hab ((hS l hsl2).symm.trans (hT l hsl1))
      · exact hne rfl
    · simp
  · rintro ⟨h2, h1⟩
    rcases linkOK_cases D.ok with ⟨rfl, rfl⟩ | ⟨s, a, rfl, rfl, -⟩ | ⟨s, a, b, rfl, rfl, -⟩ |
        ⟨s, t, a, b, rfl, rfl, -⟩ | ⟨s, t, a, rfl, rfl, -, -, -, -, ha, hms, hmt⟩
    · simp at h2
    · simp at h2
    · simp at h2
    · simp at h1
    · have hl2 : labs'.length = 2 := by rw [← D.len]; rfl
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl2
      have hxy := linkOK_labs D.ok'
      have o1 := D.occ 0 (by simp)
      have o2 := D.occ 1 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at o1 o2
      have hx4 : x < 4 := by simpa using hxy.2 0 (by simp)
      have hy4 : y < 4 := by simpa using hxy.2 1 (by simp)
      have hne : x ≠ y := by simpa using hxy.1
      have hne' : lay.loc r' x ≠ lay.loc r' y :=
        fun e => hne ((lay.frame r').loc_inj x y hx4 hy4 e)
      have hsa : slotHas (lay.q r) s a = true := by
        rw [slotHas, hms]; exact testBit_single.mpr rfl
      have hta : slotHas (lay.q r) t a = true := by
        rw [slotHas, hmt]; exact testBit_single.mpr rfl
      have a1 : G.adj (r, lay.loc r a) (r', lay.loc r' x) :=
        (F.adj_iff a _ ha).mpr ⟨s, F.occ_lt _ _ o1, hsa, o1⟩
      have a2 : G.adj (r, lay.loc r a) (r', lay.loc r' y) :=
        (F.adj_iff a _ ha).mpr ⟨t, F.occ_lt _ _ o2, hta, o2⟩
      exact ⟨lay.loc r a, mem_donors_of_two hne' a1 a2⟩

omit [Fintype R] in
/-- The number of conflicts between the two rows. -/
theorem LinkData.link_card (D : LinkData lay r r' sl labs sl' labs') :
    (DegreeTwo.link G r r').card = (sl.map (slotSize (lay.q r))).sum := by
  rw [link_card_sum, sum_listed lay r' (linkOK_labs D.ok') _ (fun b hb => ld_meet_other D hb),
    sum_map_getD, D.len]
  apply Finset.sum_congr rfl
  intro i hi
  exact meet_slot lay (D.occ i (by rw [D.len]; exact Finset.mem_range.mp hi))

/-- The free labels of `r'` adjacent to `r` are the free ones among the listed labels. -/
theorem LinkData.avail_eq (D : LinkData lay r r' sl labs sl' labs') (X : PT R) :
    availCnt G X r r' = popc labs'.length (bitsVal (lay.q r') (rmask lay X r') labs') := by
  have F := lay.frame r
  have F' := lay.frame r'
  have hq' := lay.q_ok r'
  have hl := linkOK_labs D.ok'
  rw [popc_bits]
  symm
  unfold availCnt
  apply Finset.card_bij (fun i _ => lay.loc r' (labs'.getD i 0))
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_filter]
    refine ⟨(F'.isFree_iff hq' X (hl.2 i hi.1)).mp hi.2, ?_⟩
    have ho := D.occ i (by rw [D.len]; exact hi.1)
    obtain ⟨l, hl4, hsl⟩ := slot_meets (lay.q_ok r) (F.occ_lt _ _ ho)
    exact ⟨lay.loc r l, (F.adj_iff l _ hl4).mpr ⟨_, F.occ_lt _ _ ho, hsl, ho⟩⟩
  · intro i hi j hj e
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    have h1 := F'.loc_inj _ _ (hl.2 i hi.1) (hl.2 j hj.1) e
    rw [getD_of_lt hi.1, getD_of_lt hj.1] at h1
    exact (List.Nodup.getElem_inj_iff hl.1).mp h1
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨hfree, a, hadj⟩ := hb
    have hex : ∃ i, i < labs'.length ∧ b = lay.loc r' (labs'.getD i 0) := by
      by_contra hcon
      push Not at hcon
      exact (meetCnt_eq_zero.mp (ld_meet_other D hcon)) a hadj
    obtain ⟨i, hi, rfl⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      (F'.isFree_iff hq' X (hl.2 i hi)).mpr hfree⟩, rfl⟩

omit [Fintype R] in
/-- A label of `r'` that is not listed meets no label of `r`. -/
theorem LinkData.meet_other (D : LinkData lay r r' sl labs sl' labs') {b : Label}
    (hb : ∀ i, i < labs'.length → b ≠ lay.loc r' (labs'.getD i 0)) : meetCnt G r (r', b) = 0 :=
  ld_meet_other D hb

/-- **Receiving rows of different blocks** (`nine/more`) in the form of the pair check. -/
theorem LinkData.compat (D : LinkData lay r r' sl labs sl' labs') (hrec : Receiving G)
    (hr : r' ∉ lay.blk r) :
    compat (lay.q r) (spareOf (lay.q r) sl) sl.length sl'.length (lay.q r')
      (spareOf (lay.q r') sl') = true := by
  have hc := D.link_card
  by_cases hq : lay.q r = 0
  · simp [DegreeTwo.Count12.compat, hq]
  by_cases hq' : lay.q r' = 0
  · simp [DegreeTwo.Count12.compat, hq']
  obtain ⟨hle, hsp⟩ := lay.recv_link hrec hr hq hq'
  have F := lay.frame r
  rw [hc] at hle
  rcases linkOK_cases D.ok with ⟨rfl, rfl⟩ | ⟨s, a, rfl, rfl, -, ha, hms⟩ |
      ⟨s, a, b, rfl, rfl, -, ha, hb, hab, hms⟩ |
      ⟨s, t, a, b, rfl, rfl, -, -, -, -, ha, hb, -, hms, hmt⟩ |
      ⟨s, t, a, rfl, rfl, -, -, -, -, ha, hms, hmt⟩
  · simp [DegreeTwo.Count12.compat]
  · have hl1 : labs'.length = 1 := by rw [← D.len]; rfl
    have hl1' : sl'.length = 1 := by rw [D.len']; rfl
    rcases linkOK_cases D.ok' with ⟨rfl, rfl⟩ | ⟨s', a', rfl, rfl, -, ha', hms'⟩ |
        ⟨s', a', b', rfl, rfl, -⟩ | ⟨s', t', a', b', rfl, rfl, -⟩ | ⟨s', t', a', rfl, rfl, -⟩
    · simp at hl1
    · have o := D.occ 0 (by simp)
      simp only [List.getD_cons_zero] at o
      have hsa : slotHas (lay.q r) s a = true := by
        rw [slotHas, hms]; exact testBit_single.mpr rfl
      have hadj := (F.adj_iff a _ ha).mpr ⟨s, F.occ_lt _ _ o, hsa, o⟩
      obtain ⟨h3, h3', h33⟩ := hsp a a' ha ha' hadj
      rcases h33 with rfl | rfl
      · simp [DegreeTwo.Count12.compat, spareOf, hq, hq', h3, h3', hms]
      · simp [DegreeTwo.Count12.compat, spareOf, hq, hq', h3, h3', hms']
    · simp at hl1
    · simp at hl1'
    · simp at hl1'
  · exfalso
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotSize, hms,
      popc_two a b ha hb hab] at hle
    omega
  · exfalso
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotSize, hms, hmt,
      popc_one a ha, popc_one b hb] at hle
    omega
  · exfalso
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotSize, hms, hmt,
      popc_one a ha] at hle
    omega

/-! ## Donors -/

/-- A row sending a donor to a row outside its block has type `0`. -/
theorem sends_q0 (lay : Layout G) {r r' : R} (h : r' ∉ lay.blk r) (hs : sendsTo G r r') :
    lay.q r = 0 := by
  obtain ⟨sl, labs, sl', labs', D⟩ := exists_linkData lay h
  obtain ⟨h2, h1⟩ := D.sends_iff.mp hs
  rcases linkOK_cases D.ok with ⟨rfl, rfl⟩ | ⟨s, a, rfl, rfl, -⟩ | ⟨s, a, b, rfl, rfl, -⟩ |
      ⟨s, t, a, b, rfl, rfl, -⟩ | ⟨s, t, a, rfl, rfl, -, -, -, hq, -⟩
  · simp at h2
  · simp at h2
  · simp at h2
  · simp at h1
  · exact hq

/-- A row of type `0` sends donors to at most one row. -/
theorem sends_unique (lay : Layout G) (hone : OneDonor G) {r r1 r2 : R} (hq : lay.q r = 0)
    (h1 : sendsTo G r r1) (h2 : sendsTo G r r2) : r1 = r2 := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hqt : qtype G r = 0 := qtype_eq_zero.mpr ((lay.q_zero_iff r).mp hq)
  have he : (r, a) = (r, b) := hone hqt ha hb rfl rfl
  rw [← he] at hb
  obtain ⟨c1, c2, -, -, -, hall⟩ := donor_hits ha
  obtain ⟨d1, -, -, hd, -, -⟩ := donor_hits hb
  rcases hall _ hd with e | e
  · exact (congrArg Prod.fst e).symm
  · exact (congrArg Prod.fst e).symm

/-- The donor labels of a row: those with two neighbours in one row. -/
def donorLab (G : Graph R) (B : R) : Finset Label :=
  Finset.univ.filter fun y => ∃ C, (B, y) ∈ donors G C

/-- A donor of `B` to `C` sits in two different slots of `B` meeting a common local label. -/
private theorem donor_slots (lay : Layout G) {B C : R} {y : Label} (h : (B, y) ∈ donors G C) :
    ∃ l, l < 4 ∧ lay.loc B l = y ∧ ∃ s1 s2 c1 c2, s1 ≠ s2 ∧ s1 < nslots (lay.q B) ∧
      s2 < nslots (lay.q B) ∧ slotHas (lay.q B) s1 l = true ∧ slotHas (lay.q B) s2 l = true ∧
      lay.occ B s1 = some (C, c1) ∧ lay.occ B s2 = some (C, c2) := by
  obtain ⟨c1, c2, hlt, h1, h2, -⟩ := donor_hits h
  have F := lay.frame B
  obtain ⟨l, hl, rfl⟩ := F.loc_surj y
  obtain ⟨s1, hs1, hsl1, ho1⟩ := (F.adj_iff l (C, c1) hl).mp h1
  obtain ⟨s2, hs2, hsl2, ho2⟩ := (F.adj_iff l (C, c2) hl).mp h2
  refine ⟨l, hl, rfl, s1, s2, c1, c2, ?_, hs1, hs2, hsl1, hsl2, ho1, ho2⟩
  rintro rfl
  rw [ho1] at ho2
  exact absurd (congrArg Prod.snd (Option.some.inj ho2)) (ne_of_lt hlt)

private theorem descs_q5 : ∀ d ∈ descs, d.ty = 5 → ∀ i, i < d.t →
    ((d.src.getD i []).getD 0 (0, 0)).1 ≠ 0 ∧ ((d.src.getD i []).getD 1 (0, 0)).1 ≠ 0 ∧
    ((d.src.getD i []).getD 0 (0, 0)).1 ≠ ((d.src.getD i []).getD 1 (0, 0)).1 ∧
    ((d.src.getD i []).getD 0 (0, 0)).1 ≤ d.t ∧ ((d.src.getD i []).getD 1 (0, 0)).1 ≤ d.t ∧
    nslots d.ty = 6 := by
  decide +kernel

omit [Fintype R] in
/-- In a row of type `5` the occupants of the slots `0` and `1` lie in different rows. -/
private theorem q5_rows (lay : Layout G) {B : R} (h5 : lay.q B = 5) {y y' : Vertex R}
    (h0 : lay.occ B 0 = some y) (h1 : lay.occ B 1 = some y') : y.1 ≠ y'.1 := by
  obtain ⟨D, hD, ⟨i, hi, rfl⟩, hall⟩ := lay.real B
  obtain ⟨-, hq, -, ho⟩ := hall i hi
  rw [hq] at h5
  rw [ho] at h0 h1
  obtain ⟨n0, n1, n01, l0, l1, h6⟩ := descs_q5 D.d hD.d_mem h5 i hi
  rw [hD.src i 0 hi (by rw [h6]; omega), BlockData.srcVal, ite_eq_right n0] at h0
  rw [hD.src i 1 hi (by rw [h6]; omega), BlockData.srcVal, ite_eq_right n1] at h1
  rw [← Option.some.inj h0, ← Option.some.inj h1]
  intro e
  have := hD.rows_inj _ _ (by omega) (by omega) e
  omega

/-- Two different internal slots of type `4` meeting a common label meet the label `1`. -/
private theorem int_pairs4 : ∀ s1, s1 < nslots 4 → ∀ s2, s2 < nslots 4 → ∀ l, l < 4 → s1 ≠ s2 →
    (!(slotHas 4 s1 l && slotHas 4 s2 l) || l == 1 || (extSlots 4).contains s1 ||
      (extSlots 4).contains s2) = true := by
  decide +kernel

/-- Two different internal slots of type `5` meeting a common label: the label `1` or `2`, or
the slots `0` and `1`. -/
private theorem int_pairs5 : ∀ s1, s1 < nslots 5 → ∀ s2, s2 < nslots 5 → ∀ l, l < 4 → s1 ≠ s2 →
    (!(slotHas 5 s1 l && slotHas 5 s2 l) || l == 1 || l == 2 || (s1 == 0 && s2 == 1) ||
      (s1 == 1 && s2 == 0) ||
      (extSlots 5).contains s1 || (extSlots 5).contains s2) = true := by
  decide +kernel

/-- **Donors sent, by type**: at most `1, 0, 0, 1, 2` for the types `0, 2, 3, 4, 5`. -/
theorem donorLab_card (lay : Layout G) (hone : OneDonor G) (B : R) :
    ((donorLab G B).card : ℤ) ≤ zOf (lay.q B) 0 := by
  have hin : ∀ y C, (B, y) ∈ donors G C → lay.q B ≠ 0 → C ∈ lay.blk B := by
    intro y C h hq
    by_contra hC
    exact hq (sends_q0 lay hC ⟨y, h⟩)
  have hmem : ∀ y, y ∈ donorLab G B ↔ ∃ C, (B, y) ∈ donors G C := by
    intro y
    simp only [donorLab, Finset.mem_filter, Finset.mem_univ, true_and]
  have hemp : lay.q B = 2 ∨ lay.q B = 3 → donorLab G B = ∅ := by
    intro h23
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨C, hC⟩ := (hmem y).mp hy
    have hb := hin y C hC (by omega)
    have hcard := lay.blk_card B
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hcard
    obtain ⟨c1, c2, -, h1, -, -⟩ := donor_hits hC
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hB := lay.mem_blk B
    rw [hx, Finset.mem_singleton] at hB hb
    exact G.cross h1 (hB.trans hb.symm)
  rcases q_cases lay B with h0 | h2 | h3 | h4 | h5
  · have hle : (donorLab G B).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨C1, h1⟩ := (hmem a).mp ha
      obtain ⟨C2, h2⟩ := (hmem b).mp hb
      have := hone (qtype_eq_zero.mpr ((lay.q_zero_iff B).mp h0)) h1 h2 rfl rfl
      exact congrArg Prod.snd this
    have hz : zOf 0 0 = 1 := by decide
    rw [h0, hz]
    omega
  · rw [hemp (Or.inl h2), Finset.card_empty, h2]
    decide
  · rw [hemp (Or.inr h3), Finset.card_empty, h3]
    decide
  · -- type 4
    have hsub : donorLab G B ⊆ {lay.loc B 1} := by
      intro y hy
      obtain ⟨C, hC⟩ := (hmem y).mp hy
      have hb := hin y C hC (by omega)
      obtain ⟨l, hl, rfl, s1, s2, c1, c2, hne, hs1, hs2, hsl1, hsl2, ho1, ho2⟩ :=
        donor_slots lay hC
      have he1 : s1 ∉ extSlots (lay.q B) := fun h => ((lay.ext_iff ho1).mp h) hb
      have he2 : s2 ∉ extSlots (lay.q B) := fun h => ((lay.ext_iff ho2).mp h) hb
      rw [h4] at hs1 hs2 hsl1 hsl2 he1 he2
      have key := int_pairs4 s1 hs1 s2 hs2 l hl hne
      rw [hsl1, hsl2] at key
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem] at key
      rcases key with (h | h) | h
      · rw [h, Finset.mem_singleton]
      · exact absurd h he1
      · exact absurd h he2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have hz : zOf 4 0 = 1 := by decide
    rw [h4, hz]
    omega
  · -- type 5
    have hsub : donorLab G B ⊆ {lay.loc B 1, lay.loc B 2} := by
      intro y hy
      obtain ⟨C, hC⟩ := (hmem y).mp hy
      have hb := hin y C hC (by omega)
      obtain ⟨l, hl, rfl, s1, s2, c1, c2, hne, hs1, hs2, hsl1, hsl2, ho1, ho2⟩ :=
        donor_slots lay hC
      have he1 : s1 ∉ extSlots (lay.q B) := fun h => ((lay.ext_iff ho1).mp h) hb
      have he2 : s2 ∉ extSlots (lay.q B) := fun h => ((lay.ext_iff ho2).mp h) hb
      rw [h5] at hs1 hs2 hsl1 hsl2 he1 he2
      have key := int_pairs5 s1 hs1 s2 hs2 l hl hne
      rw [hsl1, hsl2] at key
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, List.contains_iff_mem] at key
      rcases key with ((((rfl | rfl) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | h) | h
      · simp
      · simp
      · exact (q5_rows lay h5 ho1 ho2 rfl).elim
      · exact (q5_rows lay h5 ho2 ho1 rfl).elim
      · exact absurd h he1
      · exact absurd h he2
    have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hz : zOf 5 0 = 2 := by decide
    rw [h5, hz]
    omega

/-- If the label `x` of `B` meets two labels of a row `A` outside the block of `B`, it is the only
donor label of `B`. -/
theorem donor_double (lay : Layout G) (hone : OneDonor G) {A B : R} (hAB : B ∉ lay.blk A)
    {x : Label} (hx : meetCnt G A (B, x) = 2) : donorLab G B ⊆ {x} := by
  have hd : (B, x) ∈ donors G A := by
    have he : hits G A (B, x) = Finset.univ.filter fun a : Label => G.adj (A, a) (B, x) :=
      Finset.filter_congr fun _ _ => ⟨G.symm, G.symm⟩
    simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he]
    exact hx
  have hA : A ∉ lay.blk B := fun h => hAB (lay.blk_symm h)
  have hq := sends_q0 lay hA ⟨x, hd⟩
  have hqt : qtype G B = 0 := qtype_eq_zero.mpr ((lay.q_zero_iff B).mp hq)
  intro y hy
  simp only [donorLab, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨C, hC⟩ := hy
  have := hone hqt hC hd rfl rfl
  rw [Finset.mem_singleton]
  exact congrArg Prod.snd this

/-- A row of type `0` receives no donor: no vertex has two neighbours in it. -/
theorem no_double_q0 (lay : Layout G) {C : R} (hq : lay.q C = 0) (t : Vertex R) (y y' : Label)
    (h1 : G.adj t (C, y)) (h2 : G.adj t (C, y')) : y = y' := by
  by_contra hne
  have hd := mem_donors_of_two hne h1 h2
  rw [(lay.q_zero_iff C).mp hq] at hd
  exact Finset.notMem_empty _ hd

end DegreeTwo.Count12
