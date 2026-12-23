module

public import DegreeTwo.Count.BlockSum
public import DegreeTwo.Count.PairSound

@[expose] public section

/-!
# The counting bound from a checked certificate

`count_of_good`: if the scores `S` and parameters `P` pass the checks (`Good S P`) and the graph
has a `Layout` and `P.n` rows, then `P.al 0 ≤ P.be (P.n - 1) * count G`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The external slots form a list without repetitions of slots. -/
private theorem extSlots_ok {q : ℕ} (hq : typeOK q = true) :
    (extSlots q).Nodup ∧ ∀ s ∈ extSlots q, s < nslots q := by
  have : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    simp only [typeOK, Bool.or_eq_true, beq_iff_eq] at hq; omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The score of a vacant row covers its payments to the rows outside its block: the difference
is the sum of the rates of its dummy slots, which are nonnegative. -/
theorem Hrow_ge (lay : Layout G) {S : Scores} {P : Prm} (hg : Good S P)
    (hcard : Fintype.card R = P.n) {X : PT R} (_hX : PLegal G X) {r : R} (hr : X r = none) :
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), pay lay S P X r j ≤ Hrow lay S P X r := by
  have hj : psize X < P.n := by
    have h1 := card_vacant X
    have h2 : 0 < (vacant X).card := Finset.card_pos.mpr ⟨r, mem_vacant.mpr hr⟩
    omega
  have hbase : ∑ j' ∈ Finset.univ.filter (fun j' => j' ∉ lay.blk r),
      (if X j' = none then S.v (psize X) (lay.q r) (rmask lay X r) + P.de (psize X)
        else S.w (psize X) (lay.q r) (rmask lay X r)) =
      ((P.n - (lay.blk r).card - kOut lay X r : ℕ) : ℤ) *
          (S.v (psize X) (lay.q r) (rmask lay X r) + P.de (psize X)) +
        (kOut lay X r : ℤ) * S.w (psize X) (lay.q r) (rmask lay X r) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_filter,
      Finset.filter_filter, nsmul_eq_mul, nsmul_eq_mul, Layout.vacant_out lay X r, hcard]
    rfl
  have hrate : ∑ j' ∈ Finset.univ.filter (fun j' => j' ∉ lay.blk r),
      ∑ s ∈ (Finset.range (nslots (lay.q r))).filter
          (fun s => ∃ y, lay.occ r s = some y ∧ y.1 = j'),
        S.rt (psize X) (lay.q r) (rmask lay X r) s =
      ∑ s ∈ Finset.range (nslots (lay.q r)),
        if (∃ y, lay.occ r s = some y ∧ y.1 ∉ lay.blk r)
        then S.rt (psize X) (lay.q r) (rmask lay X r) s else 0 := by
    calc _ = ∑ j' ∈ Finset.univ.filter (fun j' => j' ∉ lay.blk r),
          ∑ s ∈ Finset.range (nslots (lay.q r)),
            if (∃ y, lay.occ r s = some y ∧ y.1 = j')
            then S.rt (psize X) (lay.q r) (rmask lay X r) s else 0 :=
          Finset.sum_congr rfl fun j' _ => Finset.sum_filter _ _
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases h : lay.occ r s with _ | y
        · simp
        · simp only [Option.some.injEq, exists_eq_left', Finset.sum_ite_eq, Finset.mem_filter,
            Finset.mem_univ, true_and]
  have hext : ∑ s ∈ Finset.range (nslots (lay.q r)),
        (if (∃ y, lay.occ r s = some y ∧ y.1 ∉ lay.blk r)
          then S.rt (psize X) (lay.q r) (rmask lay X r) s else 0)
      ≤ sumRt S (psize X) (lay.q r) (rmask lay X r) (extSlots (lay.q r)) := by
    obtain ⟨hnd, hlt⟩ := extSlots_ok (lay.q_ok r)
    unfold sumRt
    rw [← List.sum_toFinset _ hnd]
    rw [← Finset.sum_subset (s₁ := (extSlots (lay.q r)).toFinset)
      (fun s hs => Finset.mem_range.mpr (hlt s (List.mem_toFinset.mp hs)))]
    · apply Finset.sum_le_sum
      intro s hs
      have hsE := List.mem_toFinset.mp hs
      split_ifs with hc
      · exact le_rfl
      · rcases hocc : lay.occ r s with _ | y
        · have hbit : (rmask lay X r).testBit s = false := by
            unfold rmask
            rw [testBit_bmask]
            simp [hocc]
          exact hg.dummy (psize X) (lay.q r) (rmask lay X r) s hj (lay.q_ok r) (lay.rmask_lt X r)
            (lay.validM X r) (lay.popc_le X r) hsE (lay.dummy (hlt s hsE) hocc).2 hbit
        · exact absurd ⟨y, hocc, (lay.ext_iff hocc).1 hsE⟩ hc
    · intro s _ hs
      rw [ite_eq_right]
      rintro ⟨y, hocc, hy⟩
      exact hs (List.mem_toFinset.mpr ((lay.ext_iff hocc).2 hy))
  unfold pay
  rw [Finset.sum_add_distrib, hbase, hrate]
  unfold Hrow Hsc
  linarith [hext]

/-- The scores have a nonnegative sum. -/
theorem scores_nonneg (lay : Layout G) {S : Scores} {P : Prm} (hg : Good S P)
    (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, P.L * Hrow lay S P X i := by
  have h1 := pairs_nonneg lay hg hcard
  have h2 : ∑ X ∈ legalPT G, ∑ i ∈ vacant X, ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk i),
        pay lay S P X i j
      ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, Hrow lay S P X i := by
    apply Finset.sum_le_sum
    intro X hX
    apply Finset.sum_le_sum
    intro i hi
    exact Hrow_ge lay hg hcard (mem_legalPT.mp hX) (mem_vacant.mp hi)
  simp only [← Finset.mul_sum]
  exact mul_nonneg hg.L_nonneg (h1.trans h2)

/-- The telescoping terms have a nonnegative sum, block by block. -/
theorem blocks_nonneg (lay : Layout G) {S : Scores} {P : Prm} (hg : Good S P)
    (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
      (P.be (psize X) * ((freeAt G X i).card : ℤ) - P.al (psize X) - P.L * Hrow lay S P X i) := by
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
          P.L * Hrow lay S P X (B.rows i) =
        resid S P B.d.t (psize Y) (psize Y + (psize X - psize Y)) B.d.ty
          (bmask (B.occ i) B.d.ty X) := by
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
    unfold Hrow resid
    rw [hk, hc]
    unfold rmask
    rw [hqi, hocci]
  have hsum : ∑ X ∈ (legalPT G).filter (fun X => ∀ i, i ∉ lay.blk r → X i = Y i),
      ∑ i ∈ (lay.blk r).filter (fun i => X i = none),
        (P.be (psize X) * ((freeAt G X i).card : ℤ) - P.al (psize X) - P.L * Hrow lay S P X i) =
      ∑ X ∈ (legalPT G).filter (fun X => ∀ x, (∀ i, i < B.d.t → x ≠ B.rows i) → X x = Y x),
        ∑ i ∈ (Finset.range B.d.t).filter (fun i => X (B.rows i) = none),
          resid S P B.d.t (psize Y) (psize Y + (psize X - psize Y)) B.d.ty
            (bmask (B.occ i) B.d.ty X) := by
    refine Finset.sum_congr hfilt fun X hX => ?_
    rw [hblk, Finset.filter_image, Finset.sum_image]
    · exact Finset.sum_congr rfl (hterm X hX)
    · intro a ha b hb hab
      exact hB.rows_inj a b
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) hab
  have hgrp := block_group B hB Y hY hvac
    (fun _ dd mask => resid S P B.d.t (psize Y) (psize Y + dd) B.d.ty mask)
  have hext := hg.block B.d hB.d_mem (psize Y) (extOf B.ev B.d.nv Y) hle (block_extOK B hB Y)
  calc (0 : ℤ) ≤ _ := hext
    _ = _ := hgrp.symm
    _ = _ := hsum.symm

/-- **Soundness of the counting certificate.** -/
theorem count_of_good (lay : Layout G) {S : Scores} {P : Prm} (hg : Good S P)
    (hcard : Fintype.card R = P.n) : P.al 0 ≤ P.be (P.n - 1) * (count G : ℤ) :=
  telescope G P.n hcard hg.n_pos P.al P.be (fun X i => P.L * Hrow lay S P X i) hg.rel
    (blocks_nonneg lay hg hcard) (scores_nonneg lay hg hcard)

end DegreeTwo.Count
