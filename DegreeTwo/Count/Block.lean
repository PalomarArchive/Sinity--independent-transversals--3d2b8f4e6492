module

public import DegreeTwo.Count.Mask

@[expose] public section

/-!
# Blocks and layouts: consequences of the definitions

What `BlockData.OK` and `Layout` give for every row: its frame, which slots are external, the
validity of its masks, and that the blocks partition the rows.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Finite facts about the seven descriptions -/

private theorem descs_basic : ∀ d ∈ descs, typeOK d.ty = true ∧ 1 ≤ d.t ∧ d.t ≤ 3 := by
  decide +kernel

private theorem descs_src : ∀ d ∈ descs, ∀ i, i < d.t → ∀ s, s < nslots d.ty →
    (s ∈ extSlots d.ty ↔ ((d.src.getD i []).getD s (0, 0)).1 = 0) ∧
    (((d.src.getD i []).getD s (0, 0)).1 ≠ 0 → ((d.src.getD i []).getD s (0, 0)).1 - 1 < d.t) := by
  decide +kernel

private theorem descs_pair02 : ∀ d ∈ descs, 4 ≤ d.ty → nslots d.ty = 6 ∧ ∀ i, i < d.t →
    ((d.src.getD i []).getD 0 (0, 0)).1 = ((d.src.getD i []).getD 2 (0, 0)).1 ∧
    ((d.src.getD i []).getD 0 (0, 0)).1 ≠ 0 := by
  decide +kernel

private theorem descs_pair13 : ∀ d ∈ descs, d.ty = 5 → nslots d.ty = 6 ∧ ∀ i, i < d.t →
    ((d.src.getD i []).getD 1 (0, 0)).1 = ((d.src.getD i []).getD 3 (0, 0)).1 ∧
    ((d.src.getD i []).getD 1 (0, 0)).1 ≠ 0 := by
  decide +kernel

omit [Fintype R] in
theorem BlockData.OK.typeOK {B : BlockData G} (h : B.OK) : typeOK B.d.ty = true :=
  (descs_basic B.d h.d_mem).1

omit [Fintype R] in
/-- A slot is external exactly when its occupant lies outside the block. -/
theorem BlockData.OK.ext_iff {B : BlockData G} (h : B.OK) {i s : ℕ} {y : Vertex R}
    (hi : i < B.d.t) (hs : B.occ i s = some y) :
    s ∈ extSlots B.d.ty ↔ ∀ i', i' < B.d.t → y.1 ≠ B.rows i' := by
  have hs' : s < nslots B.d.ty := (h.frame i hi).occ_lt s y hs
  obtain ⟨hext, hlt⟩ := descs_src B.d h.d_mem i hi s hs'
  rw [hext]
  rw [h.src i s hi hs', BlockData.srcVal] at hs
  by_cases hp : ((B.d.src.getD i []).getD s (0, 0)).1 = 0
  · rw [ite_eq_left hp] at hs
    exact iff_of_true hp (h.ev_out _ y hs)
  · rw [ite_eq_right hp] at hs
    refine iff_of_false hp ?_
    intro hall
    exact hall _ (hlt hp) (by rw [← Option.some.inj hs])

omit [Fintype R] in
/-- In types `4`, `5` the slots `0` and `2` hold labels of one row. -/
theorem BlockData.OK.pair02 {B : BlockData G} (h : B.OK) (hty : 4 ≤ B.d.ty) {i : ℕ}
    {y y' : Vertex R} (hi : i < B.d.t) (h0 : B.occ i 0 = some y) (h2 : B.occ i 2 = some y') :
    y.1 = y'.1 := by
  obtain ⟨h6, hpr⟩ := descs_pair02 B.d h.d_mem hty
  obtain ⟨heq, hne⟩ := hpr i hi
  have hne2 : ((B.d.src.getD i []).getD 2 (0, 0)).1 ≠ 0 := by rw [← heq]; exact hne
  rw [h.src i 0 hi (by rw [h6]; omega), BlockData.srcVal, ite_eq_right hne] at h0
  rw [h.src i 2 hi (by rw [h6]; omega), BlockData.srcVal, ite_eq_right hne2] at h2
  rw [← Option.some.inj h0, ← Option.some.inj h2, heq]

omit [Fintype R] in
/-- In type `5` the slots `1` and `3` hold labels of one row. -/
theorem BlockData.OK.pair13 {B : BlockData G} (h : B.OK) (hty : B.d.ty = 5) {i : ℕ}
    {y y' : Vertex R} (hi : i < B.d.t) (h1 : B.occ i 1 = some y) (h3 : B.occ i 3 = some y') :
    y.1 = y'.1 := by
  obtain ⟨h6, hpr⟩ := descs_pair13 B.d h.d_mem hty
  obtain ⟨heq, hne⟩ := hpr i hi
  have hne2 : ((B.d.src.getD i []).getD 3 (0, 0)).1 ≠ 0 := by rw [← heq]; exact hne
  rw [h.src i 1 hi (by rw [h6]; omega), BlockData.srcVal, ite_eq_right hne] at h1
  rw [h.src i 3 hi (by rw [h6]; omega), BlockData.srcVal, ite_eq_right hne2] at h3
  rw [← Option.some.inj h1, ← Option.some.inj h3, heq]

omit [Fintype R] in
/-- The mask of a row of a block is valid. -/
theorem BlockData.OK.validM {B : BlockData G} (h : B.OK) {i : ℕ} (hi : i < B.d.t) (X : PT R) :
    validM B.d.ty (bmask (B.occ i) B.d.ty X) = true := by
  have key : ∀ s s', s ≠ s' → ∀ y y' : Vertex R, B.occ i s = some y → B.occ i s' = some y' →
      y.1 = y'.1 → X y.1 = some y.2 → X y'.1 = some y'.2 → False := by
    intro s s' hne y y' hy hy' h1 hx hx'
    have h2 : y.2 = y'.2 := by
      rw [h1] at hx
      rw [hx] at hx'
      exact Option.some.inj hx'
    have hyy : y = y' := Prod.ext h1 h2
    subst hyy
    exact hne ((h.frame i hi).occ_inj s s' y hy hy')
  have e1 : (decide (4 ≤ B.d.ty) && (bmask (B.occ i) B.d.ty X).testBit 0 &&
      (bmask (B.occ i) B.d.ty X).testBit 2) = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_bmask] at hc
    obtain ⟨⟨h4, -, y, hy, hx⟩, -, y', hy', hx'⟩ := hc
    exact key 0 2 (by decide) y y' hy hy' (h.pair02 h4 hi hy hy') hx hx'
  have e2 : ((B.d.ty == 5) && (bmask (B.occ i) B.d.ty X).testBit 1 &&
      (bmask (B.occ i) B.d.ty X).testBit 3) = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, testBit_bmask] at hc
    obtain ⟨⟨h5, -, y, hy, hx⟩, -, y', hy', hx'⟩ := hc
    exact key 1 3 (by decide) y y' hy hy' (h.pair13 h5 hi hy hy') hx hx'
  unfold DegreeTwo.Count.validM
  rw [e1, e2]
  rfl

variable (lay : Layout G)

omit [Fintype R] in
theorem Layout.q_ok (r : R) : typeOK (lay.q r) = true := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  rw [(hall i hi).2.1]
  exact hB.typeOK

omit [Fintype R] in
theorem Layout.frame (r : R) : RowFrame G r (lay.q r) (lay.loc r) (lay.occ r) := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  obtain ⟨-, hq, hl, ho⟩ := hall i hi
  rw [hq, hl, ho]
  exact hB.frame i hi

omit [Fintype R] in
theorem Layout.mem_blk (r : R) : r ∈ lay.blk r := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  rw [(hall i hi).1]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

omit [Fintype R] in
theorem Layout.blk_eq {r s : R} (h : s ∈ lay.blk r) : lay.blk s = lay.blk r := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  rw [(hall i hi).1] at h ⊢
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp h
  exact (hall i' (Finset.mem_range.mp hi')).1

omit [Fintype R] in
theorem Layout.blk_symm {r s : R} (h : s ∈ lay.blk r) : r ∈ lay.blk s := by
  rw [lay.blk_eq h]
  exact lay.mem_blk r

omit [Fintype R] in
theorem Layout.ext_iff {r : R} {s : ℕ} {y : Vertex R} (h : lay.occ r s = some y) :
    s ∈ extSlots (lay.q r) ↔ y.1 ∉ lay.blk r := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  obtain ⟨hb, hq, -, ho⟩ := hall i hi
  rw [ho] at h
  rw [hq, hb, hB.ext_iff hi h]
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  constructor
  · intro H i' hi' he
    exact H i' hi' he.symm
  · intro H i' hi' he
    exact H i' hi' he.symm

omit [Fintype R] in
theorem Layout.dummy {r : R} {s : ℕ} (hs : s < nslots (lay.q r)) (h : lay.occ r s = none) :
    s ∈ extSlots (lay.q r) ∧ isSingle (lmask (lay.q r) s) = true := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  obtain ⟨-, hq, -, ho⟩ := hall i hi
  rw [hq] at hs ⊢
  rw [ho] at h
  exact hB.dummy i s hi hs h

omit [Fintype R] in
theorem Layout.validM (X : PT R) (r : R) : validM (lay.q r) (rmask lay X r) = true := by
  obtain ⟨B, hB, ⟨i, hi, rfl⟩, hall⟩ := lay.real r
  obtain ⟨-, hq, -, ho⟩ := hall i hi
  unfold rmask
  rw [hq, ho]
  exact hB.validM hi X

omit [Fintype R] in
theorem Layout.rmask_lt (X : PT R) (r : R) : rmask lay X r < 2 ^ nslots (lay.q r) :=
  bmask_lt _ _ _

theorem Layout.popc_le (X : PT R) (r : R) : popc (nslots (lay.q r)) (rmask lay X r) ≤ psize X :=
  (lay.frame r).popc_le X

theorem Layout.freeCnt_eq (X : PT R) (r : R) :
    freeCnt (lay.q r) (rmask lay X r) = (freeAt G X r).card :=
  (lay.frame r).freeCnt_eq (lay.q_ok r) X

/-- The number of rows chosen outside the block, the size of the block and the number of vacant
rows outside the block add up to at most the number of rows: this is the coefficient
`n - t - k` of the vacant base in `Hsc`. -/
theorem Layout.vacant_out (X : PT R) (r : R) :
    (Finset.univ.filter fun r' => r' ∉ lay.blk r ∧ X r' = none).card =
      Fintype.card R - (lay.blk r).card - kOut lay X r := by
  have h2 : (Finset.univ.filter fun r' => r' ∉ lay.blk r ∧ X r' = none).card + kOut lay X r =
      (Finset.univ.filter fun r' => r' ∉ lay.blk r).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun r' => r' ∉ lay.blk r)
      (fun r' => X r' = none)]
    unfold kOut
    congr 2 <;> ext x <;> simp
  have h1 :
      (lay.blk r).card + (Finset.univ.filter fun r' => r' ∉ lay.blk r).card = Fintype.card R := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R))
      (fun r' => r' ∈ lay.blk r)]
    congr 2; ext x; simp
  omega

end DegreeTwo.Count
