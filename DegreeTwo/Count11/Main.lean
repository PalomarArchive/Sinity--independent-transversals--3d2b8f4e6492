module

public import DegreeTwo.Count11.Pairs
public import DegreeTwo.Count11.Terms

@[expose] public section

/-!
# The counting bound for eleven rows from a checked certificate

`count_of_good11`: if the scores `S`, the additions `E` and the parameters `P` pass the checks
(`Good11 S E P`), the graph has a `Layout`, `P.n` rows, satisfies `Receiving` and the two counts
of row types, and the bound holds for `P.n - 1` rows, then `P.al 0 ≤ P.be (P.n - 1) * count
G`. -/

noncomputable section
open Classical
namespace DegreeTwo.Count11
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The score of the vacant row `i` with the three additions, scaled. -/
def Hrow11 (lay : Layout G) (S : Scores) (E : Extra) (P : Prm) (X : PT R) (i : R) : ℤ :=
  P.L * (Hrow lay S P X i + E.x (psize X) (lay.q i) (rmask lay X i))

/-- **The scores have a nonnegative sum**: the hit terms by `hits_nonneg`, the row-type terms by
`types_nonneg`, the deletion terms by `del_nonneg`. -/
theorem scores_nonneg11 (lay : Layout G) (hrec : Receiving G) {S : Scores} {E : Extra} {P : Prm}
    (hg : Good11 S E P) (hcard : Fintype.card R = P.n) (hb : BoundAt (P.n - 1))
    (h0 : 2 * (Finset.univ.filter fun r => lay.q r = 2).card +
        (Finset.univ.filter fun r => lay.q r = 4).card ≤
      (Finset.univ.filter fun r => lay.q r = 0).card)
    (h3 : (Finset.univ.filter fun r => lay.q r = 3).card ≤ 1) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, Hrow11 lay S E P X i := by
  have h1 := hits_nonneg lay hrec hg hcard
  have h2 := types_nonneg lay E P.n hcard hg.uv_nonneg h0 h3
  have h3' := del_nonneg lay E P.n hcard hg.two_le hb hg.mv_ok
  have hpt : ∀ X ∈ legalPT G, ∀ i ∈ vacant X, Hrow11 lay S E P X i =
      P.L * ((Hrow lay S P X i + E.e (psize X) (lay.q i) (rmask lay X i) *
          (2 * (psize X : ℤ) - (hitsM (lay.q i) (rmask lay X i) : ℤ))) +
        (Lw E P.n (psize X) (lay.q i) +
          ((freeAt G X i).card : ℤ) * Lw E P.n (psize X + 1) (lay.q i)) +
        ((if psize X + 1 == P.n then dlDef (E.mv (lay.q i)) (rmask lay X i) else 0) -
          (if psize X == 0 then c0Def P.n (E.mv (lay.q i)) else 0))) := by
    intro X _ i hi
    have hj : psize X < P.n := by
      have h1 := card_vacant X
      have h2 : 0 < (vacant X).card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    unfold Hrow11
    rw [hg.x_eq _ _ _ hj (lay.q_ok i) (lay.rmask_lt X i) (lay.validM X i) (lay.popc_le X i)]
    unfold xDef adjv
    rw [Layout.freeCnt_eq lay X i]
    ring
  rw [Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl (hpt X hX)]
  refine le_of_le_of_eq (mul_nonneg hg.L_nonneg (add_nonneg (add_nonneg h1 h2) h3')) ?_
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]

/-- The telescoping terms have a nonnegative sum, block by block. -/
theorem blocks_nonneg11 (lay : Layout G) {S : Scores} {E : Extra} {P : Prm} (hg : Good11 S E P)
    (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
      (P.be (psize X) * ((freeAt G X i).card : ℤ) - P.al (psize X) - Hrow11 lay S E P X i) := by
  refine block_sum G lay.blk (Layout.mem_blk lay) (fun r s h => Layout.blk_eq lay h) _ ?_
  intro r Y hY hvacY
  obtain ⟨B, hB, ⟨i0, hi0, hri0⟩, hBr⟩ := lay.real r
  have hblk : lay.blk r = (Finset.range B.d.t).image B.rows := by
    rw [← hri0]; exact (hBr i0 hi0).1
  have hmem : ∀ x, x ∈ lay.blk r ↔ ∃ i, i < B.d.t ∧ B.rows i = x := by
    intro x; rw [hblk, Finset.mem_image]; simp only [Finset.mem_range]
  have hinj : Set.InjOn B.rows (Finset.range B.d.t : Set ℕ) := by
    intro a ha b hb hab
    exact hB.rows_inj a b (Finset.mem_range.mp (Finset.mem_coe.mp ha))
      (Finset.mem_range.mp (Finset.mem_coe.mp hb)) hab
  have hcardblk : (lay.blk r).card = B.d.t := by
    rw [hblk, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hvac : ∀ i, i < B.d.t → Y (B.rows i) = none := fun i hi =>
    hvacY _ ((hmem _).2 ⟨i, hi, rfl⟩)
  have hle : psize Y + B.d.t ≤ P.n := by
    have h1 := card_vacant Y
    have h2 : (lay.blk r).card ≤ (vacant Y).card :=
      Finset.card_le_card fun x hx => mem_vacant.mpr (hvacY x hx)
    omega
  have hout : ∀ x, x ∉ lay.blk r ↔ ∀ i, i < B.d.t → x ≠ B.rows i := by
    intro x; rw [hmem]; constructor
    · intro h i hi hx; exact h ⟨i, hi, hx.symm⟩
    · rintro h ⟨i, hi, hx⟩; exact h i hi hx.symm
  have hfilt : (legalPT G).filter (fun X => ∀ i, i ∉ lay.blk r → X i = Y i) =
      (legalPT G).filter (fun X => ∀ x, (∀ i, i < B.d.t → x ≠ B.rows i) → X x = Y x) := by
    apply Finset.filter_congr
    intro X _
    exact forall_congr' fun x => by rw [hout x]
  have hYsub : ∀ x, Y x ≠ none → x ∉ lay.blk r := fun x hx hxb => hx (hvacY x hxb)
  have hterm : ∀ X ∈ (legalPT G).filter
        (fun X => ∀ x, (∀ i, i < B.d.t → x ≠ B.rows i) → X x = Y x),
      ∀ i ∈ (Finset.range B.d.t).filter (fun i => X (B.rows i) = none),
      P.be (psize X) * ((freeAt G X (B.rows i)).card : ℤ) - P.al (psize X) -
          Hrow11 lay S E P X (B.rows i) =
        resid S P B.d.t (psize Y) (psize Y + (psize X - psize Y)) B.d.ty
          (bmask (B.occ i) B.d.ty X) -
          P.L * E.x (psize Y + (psize X - psize Y)) B.d.ty (bmask (B.occ i) B.d.ty X) := by
    intro X hX i hi
    rw [Finset.mem_filter] at hX hi
    have hi' := Finset.mem_range.mp hi.1
    obtain ⟨hblki, hqi, -, hocci⟩ := hBr i hi'
    have hbi : lay.blk (B.rows i) = lay.blk r := by rw [hblki, hblk]
    have hXY : ∀ x, x ∉ lay.blk r → X x = Y x := fun x hx => hX.2 x ((hout x).1 hx)
    have hk : kOut lay X (B.rows i) = psize Y := by
      unfold kOut psize
      rw [hbi]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hXx⟩; rwa [← hXY x hx]
      · intro hYx; exact ⟨hYsub x hYx, by rwa [hXY x (hYsub x hYx)]⟩
    have hpY : psize Y ≤ psize X := by
      unfold psize
      apply Finset.card_le_card
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hYx; rwa [hXY x (hYsub x hYx)]
    have hsz : psize Y + (psize X - psize Y) = psize X := by omega
    have hc : (lay.blk (B.rows i)).card = B.d.t := by rw [hbi, hcardblk]
    rw [hsz, ← Layout.freeCnt_eq lay X (B.rows i)]
    unfold Hrow11 Hrow resid
    rw [hk, hc]
    unfold rmask
    rw [hqi, hocci]
    ring
  have hsum : ∑ X ∈ (legalPT G).filter (fun X => ∀ i, i ∉ lay.blk r → X i = Y i),
      ∑ i ∈ (lay.blk r).filter (fun i => X i = none),
        (P.be (psize X) * ((freeAt G X i).card : ℤ) - P.al (psize X) - Hrow11 lay S E P X i) =
      ∑ X ∈ (legalPT G).filter (fun X => ∀ x, (∀ i, i < B.d.t → x ≠ B.rows i) → X x = Y x),
        ∑ i ∈ (Finset.range B.d.t).filter (fun i => X (B.rows i) = none),
          (resid S P B.d.t (psize Y) (psize Y + (psize X - psize Y)) B.d.ty
            (bmask (B.occ i) B.d.ty X) -
            P.L * E.x (psize Y + (psize X - psize Y)) B.d.ty (bmask (B.occ i) B.d.ty X)) := by
    refine Finset.sum_congr hfilt fun X hX => ?_
    rw [hblk, Finset.filter_image, Finset.sum_image]
    · exact Finset.sum_congr rfl (hterm X hX)
    · intro a ha b hb hab
      exact hB.rows_inj a b
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) hab
  have hgrp := block_group B hB Y hY hvac
    (fun _ dd mask => resid S P B.d.t (psize Y) (psize Y + dd) B.d.ty mask -
      P.L * E.x (psize Y + dd) B.d.ty mask)
  have hext := hg.block B.d hB.d_mem (psize Y) (extOf B.ev B.d.nv Y) hle (block_extOK B hB Y)
  calc (0 : ℤ) ≤ _ := hext
    _ = _ := hgrp.symm
    _ = _ := hsum.symm

/-- **Soundness of the counting certificate of order eleven.** -/
theorem count_of_good11 (lay : Layout G) (hrec : Receiving G) {S : Scores} {E : Extra} {P : Prm}
    (hg : Good11 S E P) (hcard : Fintype.card R = P.n) (hb : BoundAt (P.n - 1))
    (h0 : 2 * (Finset.univ.filter fun r => lay.q r = 2).card +
        (Finset.univ.filter fun r => lay.q r = 4).card ≤
      (Finset.univ.filter fun r => lay.q r = 0).card)
    (h3 : (Finset.univ.filter fun r => lay.q r = 3).card ≤ 1) :
    P.al 0 ≤ P.be (P.n - 1) * (count G : ℤ) :=
  telescope G P.n hcard (by have := hg.two_le; omega) P.al P.be (fun X i => Hrow11 lay S E P X i)
    hg.rel (blocks_nonneg11 lay hg hcard) (scores_nonneg11 lay hrec hg hcard hb h0 h3)

end DegreeTwo.Count11
