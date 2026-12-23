module

public import DegreeTwo.Count.Block
public import DegreeTwo.Count.Rows
public import DegreeTwo.Count.NineBlock
public import DegreeTwo.Count.Partners
public import DegreeTwo.Count.LinkShape

@[expose] public section

/-!
# A layout from the structural restrictions

`Restricted.layout`: the blocks are the classes of "equal or joined by a three-conflict link"
(`NineCycle`): single rows, the two rows of a separate nine-cycle, the three rows of a folded
one. They are disjoint by `sep_partner`, `tog_partner`. Every block gets a `BlockData`
(`block_single`, `block_pair`, `block_triple`), chosen once per block, and the links between
rows of different blocks have the shapes of `link_shape`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The block of a row: the row and its partners. -/
def blkOf (G : Graph R) (r : R) : Finset R := Finset.univ.filter fun t => t = r ∨ NineCycle G r t

/-- `B` is a block on exactly the rows `T`. -/
def BlockFor (G : Graph R) (T : Finset R) (B : BlockData G) : Prop :=
  B.OK ∧ ∀ t, t ∈ T ↔ ∃ i, i < B.d.t ∧ B.rows i = t

theorem mem_blkOf {r t : R} : t ∈ blkOf G r ↔ t = r ∨ NineCycle G r t := by
  simp only [blkOf, Finset.mem_filter, Finset.mem_univ, true_and]

theorem self_mem_blkOf (r : R) : r ∈ blkOf G r := mem_blkOf.2 (Or.inl rfl)

/-- A block whose rows form a class `P` of the partner relation. -/
private theorem block_of_class {r : R} (B : BlockData G) (hB : B.OK) (P : R → Prop) (hr : P r)
    (hcls : ∀ x, P x → ∀ t, t ∈ blkOf G x ↔ P t)
    (hrows : ∀ t, P t ↔ ∃ i, i < B.d.t ∧ B.rows i = t)
    (hty : ∀ t, P t → (B.d.ty = 0 ↔ donors G t = ∅)) :
    ∃ B : BlockData G, BlockFor G (blkOf G r) B ∧ (∀ t, t ∈ blkOf G r → blkOf G t = blkOf G r) ∧
      ∀ t, t ∈ blkOf G r → (B.d.ty = 0 ↔ donors G t = ∅) := by
  refine ⟨B, ⟨hB, fun t => (hcls r hr t).trans (hrows t)⟩, fun t ht => ?_,
    fun t ht => hty t ((hcls r hr t).1 ht)⟩
  have hPt : P t := (hcls r hr t).1 ht
  exact Finset.ext fun x => (hcls t hPt x).trans (hcls r hr x).symm

private theorem exists_block_single (h : Restricted G) {r : R} (hno : ∀ s, ¬ NineCycle G r s) :
    ∃ B : BlockData G, BlockFor G (blkOf G r) B ∧ (∀ t, t ∈ blkOf G r → blkOf G t = blkOf G r) ∧
      ∀ t, t ∈ blkOf G r → (B.d.ty = 0 ↔ donors G t = ∅) := by
  obtain ⟨B, hB, hd, h0⟩ := block_single (h.sparse.allowed r)
  have ht : B.d.t = 1 := by rw [hd]; rfl
  have hty : B.d.ty = qtype G r := by rw [hd]; rfl
  refine block_of_class B hB (fun t => t = r) rfl ?_ ?_ ?_
  · intro x hx t
    beta_reduce at hx ⊢
    rw [hx, mem_blkOf]
    exact ⟨fun h' => h'.resolve_right (hno t), Or.inl⟩
  · intro t
    rw [ht]
    constructor
    · intro e
      exact ⟨0, by omega, by rw [h0, e]⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 := by omega
      rw [this, h0]
  · intro t e
    beta_reduce at e
    rw [hty, e]
    exact qtype_eq_zero

private theorem exists_block_sep (h : Restricted G) {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label}
    {u v w : Vertex R} (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w)
    (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2)
    (hs : NineSeparate G r s a3 b3 u v w) :
    ∃ B : BlockData G, BlockFor G (blkOf G r) B ∧ (∀ t, t ∈ blkOf G r → blkOf G t = blkOf G r) ∧
      ∀ t, t ∈ blkOf G r → (B.d.ty = 0 ↔ donors G t = ∅) := by
  obtain ⟨B, hB, hd, h0, h1⟩ := block_pair hn ha3 hb3 hs
  obtain ⟨hpr, hps⟩ := sep_partner h hn ha3 hb3 hs
  have hrs : NineCycle G r s := nineCycle_iff.2 ⟨_, _, _, _, _, _, _, _, _, hn⟩
  have hsr : NineCycle G s r := nineCycle_symm h hrs
  have ht : B.d.t = 2 := by rw [hd]; rfl
  have hty : B.d.ty = 4 := by rw [hd]; rfl
  obtain ⟨dr, ds⟩ := nine_donors hn
  refine block_of_class B hB (fun t => t = r ∨ t = s) (Or.inl rfl) ?_ ?_ ?_
  · intro x hx t
    beta_reduce at hx ⊢
    rcases hx with hx | hx <;> rw [hx, mem_blkOf]
    · constructor
      · rintro (e | e)
        · exact Or.inl e
        · exact Or.inr (hpr t e)
      · rintro (e | e)
        · exact Or.inl e
        · exact Or.inr (by rw [e]; exact hrs)
    · constructor
      · rintro (e | e)
        · exact Or.inr e
        · exact Or.inl (hps t e)
      · rintro (e | e)
        · exact Or.inr (by rw [e]; exact hsr)
        · exact Or.inl e
  · intro t
    rw [ht]
    constructor
    · rintro (e | e)
      · exact ⟨0, by omega, by rw [h0, e]⟩
      · exact ⟨1, by omega, by rw [h1, e]⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact Or.inl h0
      · exact Or.inr h1
  · intro t e
    beta_reduce at e
    rw [hty]
    rcases e with e | e <;> rw [e]
    · exact iff_of_false (by omega) dr
    · exact iff_of_false (by omega) ds

private theorem exists_block_tog (h : Restricted G) {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label}
    {u v w : Vertex R} (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w)
    (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2)
    (htg : NineTogether G r s a3 b3 u v w) :
    ∃ B : BlockData G, BlockFor G (blkOf G r) B ∧ (∀ t, t ∈ blkOf G r → blkOf G t = blkOf G r) ∧
      ∀ t, t ∈ blkOf G r → (B.d.ty = 0 ↔ donors G t = ∅) := by
  obtain ⟨B, j, _, hB, hd, h0, h1, h2⟩ := block_triple hn ha3 hb3 htg
  obtain ⟨hru, hsu, du, hpr, hps, hpu⟩ := tog_partner h hn ha3 hb3 htg
  have hrs : NineCycle G r s := nineCycle_iff.2 ⟨_, _, _, _, _, _, _, _, _, hn⟩
  have hsr : NineCycle G s r := nineCycle_symm h hrs
  have hur : NineCycle G u.1 r := nineCycle_symm h hru
  have hus : NineCycle G u.1 s := nineCycle_symm h hsu
  have ht : B.d.t = 3 := by rw [hd]; rfl
  have hty : B.d.ty = 5 := by rw [hd]; rfl
  obtain ⟨dr, ds⟩ := nine_donors hn
  refine block_of_class B hB (fun t => t = r ∨ t = s ∨ t = u.1) (Or.inl rfl) ?_ ?_ ?_
  · intro x hx t
    beta_reduce at hx ⊢
    rcases hx with hx | hx | hx <;> rw [hx, mem_blkOf]
    · constructor
      · rintro (e | e)
        · exact Or.inl e
        · exact Or.inr (hpr t e)
      · rintro (e | e | e)
        · exact Or.inl e
        · exact Or.inr (by rw [e]; exact hrs)
        · exact Or.inr (by rw [e]; exact hru)
    · constructor
      · rintro (e | e)
        · exact Or.inr (Or.inl e)
        · rcases hps t e with e' | e'
          · exact Or.inl e'
          · exact Or.inr (Or.inr e')
      · rintro (e | e | e)
        · exact Or.inr (by rw [e]; exact hsr)
        · exact Or.inl e
        · exact Or.inr (by rw [e]; exact hsu)
    · constructor
      · rintro (e | e)
        · exact Or.inr (Or.inr e)
        · rcases hpu t e with e' | e'
          · exact Or.inl e'
          · exact Or.inr (Or.inl e')
      · rintro (e | e | e)
        · exact Or.inr (by rw [e]; exact hur)
        · exact Or.inr (by rw [e]; exact hus)
        · exact Or.inl e
  · intro t
    rw [ht]
    constructor
    · rintro (e | e | e)
      · exact ⟨0, by omega, by rw [h0, e]⟩
      · exact ⟨1, by omega, by rw [h1, e]⟩
      · exact ⟨2, by omega, by rw [h2, e]⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  · intro t e
    beta_reduce at e
    rw [hty]
    rcases e with e | e | e <;> rw [e]
    · exact iff_of_false (by omega) dr
    · exact iff_of_false (by omega) ds
    · exact iff_of_false (by omega) du

/-- Every row lies in a block; rows of one block have the same `blkOf`; and the block has type
`0` exactly when its rows receive no donor. -/
theorem exists_block (h : Restricted G) (r : R) :
    ∃ B : BlockData G, BlockFor G (blkOf G r) B ∧ (∀ t, t ∈ blkOf G r → blkOf G t = blkOf G r) ∧
      ∀ t, t ∈ blkOf G r → (B.d.ty = 0 ↔ donors G t = ∅) := by
  by_cases hno : ∀ s, ¬ NineCycle G r s
  · exact exists_block_single h hno
  · obtain ⟨s, hs⟩ := _root_.not_forall_not.mp hno
    obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hn⟩ := nineCycle_iff.1 hs
    have hc : ∀ x y z : Label, ∃ c : Label, c ≠ x ∧ c ≠ y ∧ c ≠ z := by decide
    obtain ⟨a3, ha3⟩ := hc a0 a1 a2
    obtain ⟨b3, hb3⟩ := hc b0 b1 b2
    rcases h.nine hn ha3 hb3 with htg | hsep
    · exact exists_block_tog h hn ha3 hb3 htg
    · exact exists_block_sep h hn ha3 hb3 hsep

theorem blkOf_eq (h : Restricted G) {r t : R} (ht : t ∈ blkOf G r) : blkOf G t = blkOf G r := by
  obtain ⟨_, _, he, _⟩ := exists_block h r
  exact he t ht

/-! ## One block chosen per class -/

/-- A block on the rows `T`, of type `0` exactly when they receive no donor. -/
private def AsmQ (G : Graph R) (T : Finset R) (B : BlockData G) : Prop :=
  BlockFor G T B ∧ ∀ t, t ∈ T → (B.d.ty = 0 ↔ donors G t = ∅)

private theorem exists_asmQ (h : Restricted G) (r : R) : ∃ B, AsmQ G (blkOf G r) B := by
  obtain ⟨B, hB, _, hty⟩ := exists_block h r
  exact ⟨B, hB, hty⟩

/-- The block chosen for the class of `r`. -/
private def asmB (h : Restricted G) (r : R) : BlockData G := Classical.choose (exists_asmQ h r)

private theorem asmB_spec (h : Restricted G) (r : R) : AsmQ G (blkOf G r) (asmB h r) :=
  Classical.choose_spec (exists_asmQ h r)

private theorem choose_congr {T T' : Finset R} (e : T = T') (p : ∃ B, AsmQ G T B)
    (p' : ∃ B, AsmQ G T' B) : Classical.choose p = Classical.choose p' := by
  subst e
  rfl

/-- All rows of a block use the same chosen block. -/
private theorem asmB_eq (h : Restricted G) {r t : R} (ht : t ∈ blkOf G r) :
    asmB h t = asmB h r := by
  unfold asmB
  exact choose_congr (blkOf_eq h ht) _ _

private theorem exists_asmIdx (h : Restricted G) (r : R) :
    ∃ i, i < (asmB h r).d.t ∧ (asmB h r).rows i = r :=
  ((asmB_spec h r).1.2 r).1 (self_mem_blkOf r)

/-- The position of `r` in its chosen block. -/
private def asmIdx (h : Restricted G) (r : R) : ℕ := Classical.choose (exists_asmIdx h r)

private theorem asmIdx_spec (h : Restricted G) (r : R) :
    asmIdx h r < (asmB h r).d.t ∧ (asmB h r).rows (asmIdx h r) = r :=
  Classical.choose_spec (exists_asmIdx h r)

private theorem mem_of_lt (h : Restricted G) {r : R} {i : ℕ} (hi : i < (asmB h r).d.t) :
    (asmB h r).rows i ∈ blkOf G r :=
  ((asmB_spec h r).1.2 _).2 ⟨i, hi, rfl⟩

private theorem asmIdx_of (h : Restricted G) {r : R} {i : ℕ} (hi : i < (asmB h r).d.t) :
    asmIdx h ((asmB h r).rows i) = i := by
  have he := asmB_eq h (mem_of_lt h hi)
  obtain ⟨h1, h2⟩ := asmIdx_spec h ((asmB h r).rows i)
  rw [he] at h1 h2
  exact (asmB_spec h r).1.1.rows_inj _ _ h1 hi h2

private theorem real_of (h : Restricted G) (r : R) :
    ∃ B : BlockData G, B.OK ∧ (∃ i, i < B.d.t ∧ B.rows i = r) ∧
    ∀ i, i < B.d.t → blkOf G (B.rows i) = (Finset.range B.d.t).image B.rows ∧
      (asmB h (B.rows i)).d.ty = B.d.ty ∧
      (asmB h (B.rows i)).loc (asmIdx h (B.rows i)) = B.loc i ∧
      (asmB h (B.rows i)).occ (asmIdx h (B.rows i)) = B.occ i := by
  refine ⟨asmB h r, (asmB_spec h r).1.1, exists_asmIdx h r, fun i hi => ?_⟩
  have hm := mem_of_lt h hi
  rw [asmIdx_of h hi, asmB_eq h hm, blkOf_eq h hm]
  refine ⟨?_, rfl, rfl, rfl⟩
  ext x
  rw [(asmB_spec h r).1.2 x, Finset.mem_image]
  simp only [Finset.mem_range]

/-! ## Links -/

private theorem frame_of (h : Restricted G) (r : R) :
    RowFrame G r (asmB h r).d.ty ((asmB h r).loc (asmIdx h r)) ((asmB h r).occ (asmIdx h r)) := by
  have F := (asmB_spec h r).1.1.frame _ (asmIdx_spec h r).1
  rwa [(asmIdx_spec h r).2] at F

/-- The hypotheses of `link_shape` on the side of `r`. -/
private theorem side (h : Restricted G) {r r' : R} (hr' : r' ∉ blkOf G r) :
    (∀ s y, (asmB h r).occ (asmIdx h r) s = some y → y.1 = r' → s ∈ extSlots (asmB h r).d.ty) ∧
    (∀ x y0 y1 : Label, y0 ≠ y1 →
      (∀ a b, G.adj (r, a) (r', b) ↔ a = x ∧ (b = y0 ∨ b = y1)) → (asmB h r).d.ty = 0) ∧
    (4 ≤ (asmB h r).d.ty → ∀ s t y z, s ≠ t → (asmB h r).occ (asmIdx h r) s = some y →
      (asmB h r).occ (asmIdx h r) t = some z → y.1 = r' → z.1 = r' →
      isSingle (lmask (asmB h r).d.ty s) = true → isSingle (lmask (asmB h r).d.ty t) = true →
      lmask (asmB h r).d.ty s ≠ lmask (asmB h r).d.ty t → False) := by
  have hB := (asmB_spec h r).1.1
  have hi := (asmIdx_spec h r).1
  have hrr : r ≠ r' := by
    intro e
    apply hr'
    rw [← e]
    exact self_mem_blkOf r
  have hext : ∀ s y, (asmB h r).occ (asmIdx h r) s = some y → y.1 = r' →
      s ∈ extSlots (asmB h r).d.ty := by
    intro s y hs hy
    refine (hB.ext_iff hi hs).2 fun i' hi' e => hr' ?_
    rw [← hy, e]
    exact mem_of_lt h hi'
  refine ⟨hext, fun x y0 y1 hy hl => ((asmB_spec h r).2 r (self_mem_blkOf r)).2
    (h.sparse.senders r r' hrr x y0 y1 hy hl), ?_⟩
  intro h4 s t y z hst hs ht hy hz hs1 ht1 hl
  have es := hext s y hs hy
  have et := hext t z ht hz
  have hq := hB.typeOK
  have h45 : (asmB h r).d.ty = 4 ∨ (asmB h r).d.ty = 5 := by
    simp only [typeOK, Bool.or_eq_true, beq_iff_eq] at hq
    omega
  rcases h45 with h4' | h5
  · have hsep := hB.sep34 h4' (asmIdx h r)
    have hyz : y.1 = z.1 := hy.trans hz.symm
    rw [h4'] at es et hs1 ht1 hl
    have hx4 : extSlots 4 = [1, 3, 4, 5] := rfl
    rw [hx4] at es et
    simp only [List.mem_cons, List.not_mem_nil, or_false] at es et
    rcases es with rfl | rfl | rfl | rfl <;> rcases et with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hs1 (by decide)
      | exact absurd ht1 (by decide)
      | exact hst rfl
      | exact hl (by decide)
      | exact hsep y z hi hs (Or.inl ht) hyz
      | exact hsep y z hi hs (Or.inr ht) hyz
      | exact hsep z y hi ht (Or.inl hs) hyz.symm
      | exact hsep z y hi ht (Or.inr hs) hyz.symm
  · rw [h5] at es et hl
    have hx5 : extSlots 5 = [4, 5] := rfl
    rw [hx5] at es et
    simp only [List.mem_cons, List.not_mem_nil, or_false] at es et
    rcases es with rfl | rfl <;> rcases et with rfl | rfl <;>
      first
      | exact hst rfl
      | exact hl (by decide)

private theorem link_of (h : Restricted G) {r r' : R} (hr' : r' ∉ blkOf G r) :
    LinkAt (fun r => (asmB h r).d.ty) (fun r => (asmB h r).loc (asmIdx h r))
      (fun r => (asmB h r).occ (asmIdx h r)) r r' := by
  have hrr : r ≠ r' := by
    intro e
    apply hr'
    rw [← e]
    exact self_mem_blkOf r
  have hnc : ¬ NineCycle G r r' := fun hc => hr' (mem_blkOf.2 (Or.inr hc))
  have hr : r ∉ blkOf G r' := by
    intro hm
    rcases mem_blkOf.1 hm with e | hc
    · exact hrr e
    · exact hnc (nineCycle_symm h hc)
  have hcard := (h.sparse.links r r' hrr).resolve_right hnc
  obtain ⟨e1, s1, f1⟩ := side h hr'
  obtain ⟨e2, s2, f2⟩ := side h hr
  exact link_shape hrr (frame_of h r) (frame_of h r') (asmB_spec h r).1.1.typeOK
    (asmB_spec h r').1.1.typeOK hcard e1 e2 s1 s2 f1 f2

/-- **The structural restrictions give a layout.** -/
theorem Restricted.layout (h : Restricted G) : Nonempty (Layout G) :=
  ⟨{ q := fun r => (asmB h r).d.ty
     loc := fun r => (asmB h r).loc (asmIdx h r)
     occ := fun r => (asmB h r).occ (asmIdx h r)
     blk := blkOf G
     real := real_of h
     link := fun _ _ hr' => link_of h hr' }⟩

end DegreeTwo.Count
