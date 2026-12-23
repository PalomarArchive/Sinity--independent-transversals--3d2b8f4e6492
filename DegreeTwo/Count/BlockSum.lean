module

public import DegreeTwo.Count.Block

@[expose] public section

/-!
# The sum over the fillings of a block

`block_group`: for a block realizing a description `d` and a legal partial transversal `Y`
vacant on the block, the sum of `F i (rows filled) (mask of row i)` over all legal ways `X` to
fill a subset of the block and over the rows `i` of the block left vacant is the computed
`blockSum F d ext`, where `ext` records which external variables are chosen in `Y`.

The legal fillings `X` are encoded by the selections `selOf X ∈ sels t` (`0` for a vacant row,
`l + 1` for the local label `l`); `Xof` decodes them. Under this bijection the mask of a block row
is `maskOf` (`mask_eq`), legality is `selOK` (`legal_iff`) and the number of filled rows is
`filled` (`psize_eq`).
-/

noncomputable section
namespace DegreeTwo.Count
open DegreeTwo.Cover (force force_eq)

/-! ## The seven descriptions -/

/-- The source of slot `s` of row `i`. -/
private def srcAt (d : BDesc) (i s : ℕ) : ℕ × ℕ := (d.src.getD i []).getD s (0, 0)

private theorem descs_len : ∀ d ∈ descs, ∀ i, i < d.t → (d.src.getD i []).length = nslots d.ty := by
  decide +kernel

private theorem descs_src : ∀ d ∈ descs, ∀ i, i < d.t → ∀ s, s < nslots d.ty →
    ((srcAt d i s).1 = 0 → (srcAt d i s).2 < d.nv) ∧
    ((srcAt d i s).1 ≠ 0 → (srcAt d i s).1 - 1 < d.t ∧ (srcAt d i s).2 < 4) := by
  decide +kernel

private theorem descs_groups : ∀ d ∈ descs, ∀ g ∈ d.groups, g.Nodup := by
  decide +kernel

/-! ## Plain forms and list sums -/

private theorem blockSum_eq' (ρ : ℕ → ℕ → ℕ → ℤ) (d : BDesc) (ext : ℕ) :
    blockSum ρ d ext =
      (((sels d.t).filter fun sel => sel.contains 0 && selOK d sel ext).map fun sel =>
        (((List.range d.t).filter fun i => sel.getD i 0 == 0).map fun i =>
          ρ i (filled sel) (maskOf d sel ext i)).sum).sum := by
  simp only [blockSum, force_eq]

private theorem selOK_eq' (d : BDesc) (sel : List ℕ) (ext : ℕ) :
    selOK d sel ext = (List.range d.t).all fun i =>
      sel.getD i 0 == 0 || isFree d.ty (maskOf d sel ext i) (sel.getD i 0 - 1) := by
  simp only [selOK, force_eq]

private theorem getD_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem mem_sels : ∀ (t : ℕ) (sel : List ℕ), sel ∈ sels t ↔ sel.length = t ∧
    ∀ x ∈ sel, x < 5
  | 0, sel => by
    cases sel with
    | nil => simp [sels]
    | cons x l => simp [sels]
  | t + 1, sel => by
    rw [sels, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, hsel⟩
      rw [mem_sels t l] at hl
      rw [List.mem_map] at hsel
      obtain ⟨x, hx, rfl⟩ := hsel
      rw [List.mem_range] at hx
      refine ⟨by simp [hl.1], ?_⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hl.2 y hy
    · intro h
      cases sel with
      | nil => simp at h
      | cons x l =>
        refine ⟨l, (mem_sels t l).2 ⟨?_, ?_⟩, ?_⟩
        · simpa using h.1
        · intro y hy
          exact h.2 y (List.mem_cons_of_mem x hy)
        · rw [List.mem_map]
          exact ⟨x, List.mem_range.2 (h.2 x (by simp)), rfl⟩

private theorem sels_nodup : ∀ t, (sels t).Nodup
  | 0 => by simp [sels]
  | t + 1 => by
    rw [sels, List.nodup_flatMap]
    refine ⟨fun l _ => List.Nodup.map (fun x y h => (List.cons.inj h).1) List.nodup_range, ?_⟩
    refine List.Pairwise.imp ?_ (sels_nodup t)
    intro l l' hne a ha hb
    simp only [List.mem_map] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, h⟩ := hb
    exact hne (List.cons.inj h).2.symm

private theorem sum_filter_imp {α : Type} (l : List α) (o : α → Bool) {q : α → Bool} {f : α → ℤ}
    (h1 : ∀ x, q x = true → o x = true) (h2 : ∀ x ∈ l, o x = true → q x = false → f x = 0) :
    ((l.filter q).map f).sum = ((l.filter o).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun x hx => h2 x (List.mem_cons_of_mem a hx))
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.filter_cons_of_pos (h1 a hq), List.map_cons,
        List.map_cons, List.sum_cons, List.sum_cons, ih']
    · have hq' : q a = false := by simpa using hq
      by_cases ho : o a = true
      · rw [List.filter_cons_of_neg hq, List.filter_cons_of_pos ho, List.map_cons, List.sum_cons,
          h2 a (by simp) ho hq', zero_add, ih']
      · rw [List.filter_cons_of_neg hq, List.filter_cons_of_neg ho, ih']

private theorem list_sum_filter {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (p : α → Bool) (f : α → ℤ) :
    ((l.filter p).map f).sum = ∑ x ∈ l.toFinset.filter (fun x => p x = true), f x := by
  rw [← List.toFinset_filter]
  exact (List.sum_toFinset f (hl.filter p)).symm

private theorem list_toFinset_range (n : ℕ) : (List.range n).toFinset = Finset.range n := by
  ext; simp

/-- `blockSum` as a sum over finite sets. -/
private theorem blockSum_finset (ρ : ℕ → ℕ → ℕ → ℤ) (d : BDesc) (ext : ℕ) :
    blockSum ρ d ext = ∑ sel ∈ (sels d.t).toFinset.filter (fun sel => selOK d sel ext = true),
      ∑ i ∈ (Finset.range d.t).filter (fun i => sel.getD i 0 = 0),
        ρ i (filled sel) (maskOf d sel ext i) := by
  have h1 : ∀ sel : List ℕ, (sel.contains 0 && selOK d sel ext) = true →
      selOK d sel ext = true := by
    intro sel h
    exact (Bool.and_eq_true_iff.1 h).2
  have h2 : ∀ sel ∈ sels d.t, selOK d sel ext = true → (sel.contains 0 && selOK d sel ext) = false →
      (((List.range d.t).filter fun i => sel.getD i 0 == 0).map fun i =>
        ρ i (filled sel) (maskOf d sel ext i)).sum = 0 := by
    intro sel hsel hok hc
    rw [hok, Bool.and_true] at hc
    rw [mem_sels] at hsel
    have hnil : (List.range d.t).filter (fun i => sel.getD i 0 == 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi h0
      rw [List.mem_range] at hi
      have hi' : i < sel.length := by omega
      rw [beq_iff_eq, getD_of_lt hi'] at h0
      have hmem : (0 : ℕ) ∈ sel := h0 ▸ List.getElem_mem hi'
      have hc' : sel.contains 0 = true := List.contains_iff_mem.2 hmem
      rw [hc] at hc'
      exact Bool.false_ne_true hc'
    rw [hnil]
    rfl
  rw [blockSum_eq', sum_filter_imp (sels d.t) (fun sel => selOK d sel ext) h1 h2,
    list_sum_filter _ (sels_nodup d.t)]
  refine Finset.sum_congr rfl fun sel _ => ?_
  rw [list_sum_filter _ List.nodup_range, list_toFinset_range]
  exact Finset.sum_congr (Finset.filter_congr fun i _ => beq_iff_eq) fun _ _ => rfl

private theorem countP_range (t : ℕ) (f : ℕ → ℕ) (p : ℕ → Bool) :
    ((List.range t).map f).countP p = ∑ i ∈ Finset.range t, if p (f i) then 1 else 0 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

/-! ## Bits -/

private theorem testBit_maskAux (sel : List ℕ) (ext : ℕ) : ∀ (l : List (ℕ × ℕ)) (s : ℕ),
    (maskAux sel ext l).testBit s = (decide (s < l.length) && srcAct sel ext (l.getD s (0, 0)))
  | [], s => by simp [maskAux]
  | p :: ps, s => by
    have key : maskAux sel ext (p :: ps) =
        2 ^ 1 * maskAux sel ext ps + (if srcAct sel ext p then 1 else 0) := by
      rw [maskAux]; ring
    have hb : (if srcAct sel ext p then 1 else 0) < 2 ^ 1 := by split <;> norm_num
    rw [key, Nat.testBit_two_pow_mul_add _ hb]
    cases s with
    | zero => cases h : srcAct sel ext p <;> simp [h]
    | succ s =>
      rw [ite_eq_right (show ¬ (s + 1 < 1) by omega), Nat.add_sub_cancel,
        testBit_maskAux sel ext ps s]
      simp

/-! ## Encoding the fillings of the block -/

open Classical

variable {R : Type} [Fintype R] {G : Graph R}

/-- `X` agrees with `Y` outside the block. -/
private def Agree (B : BlockData G) (Y X : PT R) : Prop :=
  ∀ r, (∀ i, i < B.d.t → r ≠ B.rows i) → X r = Y r

/-- The local label of `a` in row `i` of the block. -/
private def labOf (B : BlockData G) (i : ℕ) (a : Label) : ℕ :=
  if h : ∃ l, l < 4 ∧ B.loc i l = a then Classical.choose h else 0

private def code (B : BlockData G) (i : ℕ) : Option Label → ℕ
  | none => 0
  | some a => labOf B i a + 1

/-- The selection of a filling. -/
private def selOf (B : BlockData G) (X : PT R) : List ℕ :=
  (List.range B.d.t).map fun i => code B i (X (B.rows i))

private def dec (B : BlockData G) (i x : ℕ) : Option Label :=
  if x = 0 then none else some (B.loc i (x - 1))

/-- The filling of a selection. -/
private def Xof (B : BlockData G) (Y : PT R) (sel : List ℕ) : PT R := fun r =>
  if h : ∃ i, i < B.d.t ∧ B.rows i = r then
    dec B (Classical.choose h) (sel.getD (Classical.choose h) 0)
  else Y r

omit [Fintype R] in
private theorem labOf_spec {B : BlockData G} (hB : B.OK) {i : ℕ} (hi : i < B.d.t) (a : Label) :
    labOf B i a < 4 ∧ B.loc i (labOf B i a) = a := by
  have h := (hB.frame i hi).loc_surj a
  rw [labOf, dite_eq_left h]
  exact Classical.choose_spec h

omit [Fintype R] in
private theorem labOf_loc {B : BlockData G} (hB : B.OK) {i l : ℕ} (hi : i < B.d.t) (hl : l < 4) :
    labOf B i (B.loc i l) = l := by
  obtain ⟨h1, h2⟩ := labOf_spec hB hi (B.loc i l)
  exact (hB.frame i hi).loc_inj _ _ h1 hl h2

omit [Fintype R] in
private theorem code_eq_zero (B : BlockData G) (i : ℕ) (o : Option Label) :
    code B i o = 0 ↔ o = none := by
  cases o <;> simp [code]

omit [Fintype R] in
private theorem selOf_length (B : BlockData G) (X : PT R) : (selOf B X).length = B.d.t := by
  simp [selOf]

omit [Fintype R] in
private theorem selOf_getD (B : BlockData G) (X : PT R) {i : ℕ} (hi : i < B.d.t) :
    (selOf B X).getD i 0 = code B i (X (B.rows i)) := by
  rw [selOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

omit [Fintype R] in
private theorem selOf_lt {B : BlockData G} (hB : B.OK) (X : PT R) : ∀ x ∈ selOf B X, x < 5 := by
  intro x hx
  rw [selOf, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.mem_range] at hi
  cases X (B.rows i) with
  | none => simp [code]
  | some a =>
    have := (labOf_spec hB hi a).1
    simp only [code]
    omega

omit [Fintype R] in
private theorem Xof_row {B : BlockData G} (hB : B.OK) (Y : PT R) (sel : List ℕ) {i : ℕ}
    (hi : i < B.d.t) : Xof B Y sel (B.rows i) = dec B i (sel.getD i 0) := by
  have h : ∃ j, j < B.d.t ∧ B.rows j = B.rows i := ⟨i, hi, rfl⟩
  have hs := Classical.choose_spec h
  have hj : Classical.choose h = i := hB.rows_inj _ _ hs.1 hi hs.2
  simp only [Xof]
  rw [dite_eq_left h, hj]

omit [Fintype R] in
private theorem Xof_out (B : BlockData G) (Y : PT R) (sel : List ℕ) {r : R}
    (hr : ∀ i, i < B.d.t → r ≠ B.rows i) : Xof B Y sel r = Y r := by
  have h : ¬ ∃ j, j < B.d.t ∧ B.rows j = r := fun ⟨j, hj, he⟩ => hr j hj he.symm
  simp only [Xof]
  rw [dite_eq_right h]

omit [Fintype R] in
private theorem Xof_selOf {B : BlockData G} (hB : B.OK) {Y X : PT R} (hX : Agree B Y X) :
    Xof B Y (selOf B X) = X := by
  funext r
  by_cases h : ∃ i, i < B.d.t ∧ B.rows i = r
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Xof_row hB Y _ hi, selOf_getD B X hi]
    cases X (B.rows i) with
    | none => simp [dec, code]
    | some a =>
      rw [show code B i (some a) = labOf B i a + 1 from rfl, dec,
        ite_eq_right (show labOf B i a + 1 ≠ 0 by omega), Nat.add_sub_cancel,
          (labOf_spec hB hi a).2]
  · push Not at h
    rw [Xof_out B Y _ (fun i hi => (h i hi).symm)]
    exact (hX r (fun i hi => (h i hi).symm)).symm

omit [Fintype R] in
private theorem selOf_Xof {B : BlockData G} (hB : B.OK) (Y : PT R) {sel : List ℕ}
    (hl : sel.length = B.d.t) (h5 : ∀ x ∈ sel, x < 5) : selOf B (Xof B Y sel) = sel := by
  apply List.ext_getElem (by rw [selOf_length, hl])
  intro i h1 h2
  have hi : i < B.d.t := by rw [selOf_length] at h1; exact h1
  have hx : sel.getD i 0 < 5 := by
    rw [getD_of_lt h2]
    exact h5 _ (List.getElem_mem h2)
  rw [← getD_of_lt h1, ← getD_of_lt h2, selOf_getD B _ hi, Xof_row hB Y sel hi]
  by_cases h0 : sel.getD i 0 = 0
  · rw [h0]
    simp [dec, code]
  · rw [dec, ite_eq_right h0]
    show labOf B i (B.loc i (sel.getD i 0 - 1)) + 1 = sel.getD i 0
    rw [labOf_loc hB hi (by omega)]
    omega

/-! ## Masks -/

private theorem srcAct_zero (sel : List ℕ) (ext e : ℕ) : srcAct sel ext (0, e) = ext.testBit e := by
  simp [srcAct]

private theorem srcAct_succ (sel : List ℕ) (ext a e : ℕ) :
    srcAct sel ext (a + 1, e) = (sel.getD a 0 == e + 1) := by
  simp [srcAct]

omit [Fintype R] in
private theorem srcVal_zero (B : BlockData G) (e : ℕ) : B.srcVal (0, e) = B.ev e := by
  simp [BlockData.srcVal]

omit [Fintype R] in
private theorem srcVal_succ (B : BlockData G) (a e : ℕ) :
    B.srcVal (a + 1, e) = some (B.rows a, B.loc a e) := by
  simp [BlockData.srcVal]

omit [Fintype R] in
private theorem testBit_extOf (B : BlockData G) (Y : PT R) (e : ℕ) :
    (extOf B.ev B.d.nv Y).testBit e =
      decide (e < B.d.nv ∧ ∃ u, B.ev e = some u ∧ Y u.1 = some u.2) := by
  rw [extOf, testBit_bitsum]

omit [Fintype R] in
private theorem srcAct_eq {B : BlockData G} (hB : B.OK) {Y X : PT R} (hX : Agree B Y X)
    (p : ℕ × ℕ) (hp0 : p.1 = 0 → p.2 < B.d.nv) (hp1 : p.1 ≠ 0 → p.1 - 1 < B.d.t ∧ p.2 < 4) :
    srcAct (selOf B X) (extOf B.ev B.d.nv Y) p =
      decide (∃ y, B.srcVal p = some y ∧ X y.1 = some y.2) := by
  obtain ⟨a, e⟩ := p
  cases a with
  | zero =>
    have he : e < B.d.nv := hp0 rfl
    rw [srcAct_zero, srcVal_zero, testBit_extOf, decide_eq_decide]
    constructor
    · rintro ⟨-, u, hu, hYu⟩
      refine ⟨u, hu, ?_⟩
      rw [hX u.1 (hB.ev_out e u hu)]
      exact hYu
    · rintro ⟨u, hu, hXu⟩
      refine ⟨he, u, hu, ?_⟩
      rw [← hX u.1 (hB.ev_out e u hu)]
      exact hXu
  | succ a =>
    obtain ⟨ha, he⟩ := hp1 (Nat.add_one_ne_zero a)
    have ha' : a < B.d.t := by simpa using ha
    have hiff : (∃ y, some (B.rows a, B.loc a e) = some y ∧ X y.1 = some y.2) ↔
        X (B.rows a) = some (B.loc a e) := by
      constructor
      · rintro ⟨y, hy, h⟩
        cases hy
        exact h
      · intro h
        exact ⟨_, rfl, h⟩
    rw [srcAct_succ, srcVal_succ]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, beq_iff_eq]
    rw [hiff, selOf_getD B X ha']
    cases X (B.rows a) with
    | none =>
      simp only [code]
      constructor
      · intro h
        omega
      · intro h
        cases h
    | some b =>
      simp only [code, Option.some.injEq]
      constructor
      · intro h
        have : labOf B a b = e := by omega
        rw [← this, (labOf_spec hB ha' b).2]
      · intro h
        rw [h, labOf_loc hB ha' he]

omit [Fintype R] in
/-- The mask of a block row is the mask computed from the selection. -/
private theorem mask_eq {B : BlockData G} (hB : B.OK) {Y X : PT R} (hX : Agree B Y X) {i : ℕ}
    (hi : i < B.d.t) :
    bmask (B.occ i) B.d.ty X = maskOf B.d (selOf B X) (extOf B.ev B.d.nv Y) i := by
  apply Nat.eq_of_testBit_eq
  intro s
  rw [testBit_bmask, maskOf, testBit_maskAux, descs_len B.d hB.d_mem i hi]
  by_cases hs : s < nslots B.d.ty
  · obtain ⟨h0, h1⟩ := descs_src B.d hB.d_mem i hi s hs
    rw [srcAct_eq hB hX ((B.d.src.getD i []).getD s (0, 0)) h0 h1, ← hB.src i s hi hs]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
  · simp [hs]

/-! ## Legality and size -/

private theorem legal_iff {B : BlockData G} (hB : B.OK) {Y X : PT R} (hY : PLegal G Y)
    (hX : Agree B Y X) :
    PLegal G X ↔ selOK B.d (selOf B X) (extOf B.ev B.d.nv Y) = true := by
  rw [selOK_eq', List.all_eq_true]
  have key : ∀ i, i < B.d.t →
      (((selOf B X).getD i 0 == 0 ||
        isFree B.d.ty (maskOf B.d (selOf B X) (extOf B.ev B.d.nv Y) i) ((selOf B X).getD i 0 - 1))
          = true ↔ ∀ a, X (B.rows i) = some a → a ∈ freeAt G X (B.rows i)) := by
    intro i hi
    rw [← mask_eq hB hX hi, selOf_getD B X hi]
    cases X (B.rows i) with
    | none => simp [code]
    | some a =>
      have hl := labOf_spec hB hi a
      simp only [code]
      have hb : (labOf B i a + 1 == 0) = false := by simp
      rw [hb, Bool.false_or, Nat.add_sub_cancel,
        (hB.frame i hi).isFree_iff hB.typeOK X hl.1, hl.2]
      constructor
      · intro h a' ha'
        cases ha'
        exact h
      · intro h
        exact h a rfl
  constructor
  · intro hL i hi
    rw [List.mem_range] at hi
    rw [key i hi]
    intro a ha
    rw [mem_freeAt]
    intro j b hb
    exact hL _ _ _ _ ha hb
  · intro h
    have h' : ∀ i, i < B.d.t → ∀ a, X (B.rows i) = some a → a ∈ freeAt G X (B.rows i) :=
      fun i hi => (key i hi).1 (h i (List.mem_range.2 hi))
    intro r r' a b ha hb hadj
    by_cases hr : ∃ i, i < B.d.t ∧ B.rows i = r
    · obtain ⟨i, hi, rfl⟩ := hr
      exact (mem_freeAt.1 (h' i hi a ha)) r' b hb hadj
    · by_cases hr' : ∃ i, i < B.d.t ∧ B.rows i = r'
      · obtain ⟨i, hi, rfl⟩ := hr'
        exact (mem_freeAt.1 (h' i hi b hb)) r a ha (G.symm hadj)
      · push Not at hr hr'
        rw [hX r (fun i hi => (hr i hi).symm)] at ha
        rw [hX r' (fun i hi => (hr' i hi).symm)] at hb
        exact hY _ _ _ _ ha hb hadj

private theorem psize_eq {B : BlockData G} (hB : B.OK) {Y X : PT R}
    (hvac : ∀ i, i < B.d.t → Y (B.rows i) = none) (hX : Agree B Y X) :
    psize X = psize Y + filled (selOf B X) := by
  have hinj : Set.InjOn B.rows (Finset.range B.d.t : Set ℕ) := by
    intro i hi j hj h
    exact hB.rows_inj i j (by simpa using hi) (by simpa using hj) h
  have hsplit : ∀ Z : PT R, psize Z =
      ∑ i ∈ Finset.range B.d.t, (if Z (B.rows i) ≠ none then 1 else 0) +
      ∑ r ∈ ((Finset.range B.d.t).image B.rows)ᶜ, (if Z r ≠ none then 1 else 0) := by
    intro Z
    rw [psize, Finset.card_filter,
      ← Finset.sum_add_sum_compl ((Finset.range B.d.t).image B.rows), Finset.sum_image hinj]
  have hout : ∀ r ∈ ((Finset.range B.d.t).image B.rows)ᶜ, X r = Y r := by
    intro r hr
    rw [Finset.mem_compl, Finset.mem_image] at hr
    apply hX r
    intro i hi he
    exact hr ⟨i, Finset.mem_range.2 hi, he.symm⟩
  have hf :
      filled (selOf B X) = ∑ i ∈ Finset.range B.d.t, (if X (B.rows i) ≠ none then 1 else 0) := by
    rw [filled, selOf, countP_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases X (B.rows i) <;> simp [code]
  have h1 : ∑ i ∈ Finset.range B.d.t, (if Y (B.rows i) ≠ none then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [hvac i (Finset.mem_range.1 hi)]
  have h2 : ∑ r ∈ ((Finset.range B.d.t).image B.rows)ᶜ, (if X r ≠ none then 1 else 0) =
      ∑ r ∈ ((Finset.range B.d.t).image B.rows)ᶜ, (if Y r ≠ none then 1 else 0) :=
    Finset.sum_congr rfl fun r hr => by rw [hout r hr]
  rw [hsplit X, hsplit Y, hf, h1, h2]
  omega

/-! ## The statements -/

/-- The pattern of chosen external variables is admissible for the size of `Y`. -/
theorem block_extOK (B : BlockData G) (hB : B.OK) (Y : PT R) :
    extOK B.d (extOf B.ev B.d.nv Y) (psize Y) = true := by
  rw [extOK, Bool.and_eq_true_iff, decide_eq_true_iff, List.all_eq_true]
  refine ⟨by rw [extOf]; exact bitsum_lt _ _, ?_⟩
  intro g hg
  rw [decide_eq_true_iff]
  have hnd : g.Nodup := descs_groups B.d hB.d_mem g hg
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _), psize]
  apply Finset.card_le_card_of_injOn (fun e => ((B.ev e).map Prod.fst).getD (B.rows 0))
  · intro e he
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at he
    obtain ⟨_, hb⟩ := he
    rw [testBit_extOf, decide_eq_true_iff] at hb
    obtain ⟨-, u, hu, hYu⟩ := hb
    simp [hu, hYu]
  · intro e he e' he' heq
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at he he'
    obtain ⟨hem, hb⟩ := he
    obtain ⟨hem', hb'⟩ := he'
    rw [testBit_extOf, decide_eq_true_iff] at hb hb'
    obtain ⟨-, u, hu, hYu⟩ := hb
    obtain ⟨-, u', hu', hYu'⟩ := hb'
    simp only [hu, hu', Option.map_some, Option.getD_some] at heq
    have hu2 : u.2 = u'.2 := by
      rw [heq] at hYu
      rw [hYu] at hYu'
      exact Option.some.inj hYu'
    have huu : u = u' := Prod.ext heq hu2
    subst huu
    exact hB.ev_inj g hg e e' u hem hem' hu hu'

/-- **The block group.** -/
theorem block_group (B : BlockData G) (hB : B.OK) (Y : PT R) (hY : PLegal G Y)
    (hvac : ∀ i, i < B.d.t → Y (B.rows i) = none) (F : ℕ → ℕ → ℕ → ℤ) :
    ∑ X ∈ (legalPT G).filter (fun X => ∀ r, (∀ i, i < B.d.t → r ≠ B.rows i) → X r = Y r),
      ∑ i ∈ (Finset.range B.d.t).filter (fun i => X (B.rows i) = none),
        F i (psize X - psize Y) (bmask (B.occ i) B.d.ty X) =
    blockSum F B.d (extOf B.ev B.d.nv Y) := by
  rw [blockSum_finset]
  refine Finset.sum_nbij' (selOf B) (Xof B Y) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    rw [Finset.mem_filter, mem_legalPT] at hX
    rw [Finset.mem_filter, List.mem_toFinset, mem_sels]
    exact ⟨⟨selOf_length B X, selOf_lt hB X⟩, (legal_iff hB hY hX.2).1 hX.1⟩
  · intro sel hsel
    rw [Finset.mem_filter, List.mem_toFinset, mem_sels] at hsel
    obtain ⟨⟨hl, h5⟩, hok⟩ := hsel
    have hag : Agree B Y (Xof B Y sel) := by
      intro r hr
      exact Xof_out B Y sel hr
    rw [Finset.mem_filter, mem_legalPT]
    refine ⟨?_, hag⟩
    rw [legal_iff hB hY hag, selOf_Xof hB Y hl h5]
    exact hok
  · intro X hX
    rw [Finset.mem_filter] at hX
    exact Xof_selOf hB hX.2
  · intro sel hsel
    rw [Finset.mem_filter, List.mem_toFinset, mem_sels] at hsel
    exact selOf_Xof hB Y hsel.1.1 hsel.1.2
  · intro X hX
    rw [Finset.mem_filter] at hX
    have hag : Agree B Y X := hX.2
    refine Finset.sum_congr ?_ ?_
    · apply Finset.filter_congr
      intro i hi
      rw [Finset.mem_range] at hi
      rw [selOf_getD B X hi, code_eq_zero]
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [psize_eq hB hvac hag, Nat.add_sub_cancel_left, mask_eq hB hag hi.1]

end DegreeTwo.Count
