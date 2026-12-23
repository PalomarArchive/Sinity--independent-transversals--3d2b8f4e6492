module

public import DegreeTwo.Count.BlockSum
public import DegreeTwo.Count12.PairDir
public import DegreeTwo.Count12.Score
public import DegreeTwo.Count12.Del
public import DegreeTwo.Count12.FamOne
public import DegreeTwo.Count12.FamFour

@[expose] public section

/-!
# The counting bound for twelve rows from a checked certificate

`count_of_good12`: if the scores `S` and parameters `P` pass the checks (`Good12 S P`), the graph
has a `Layout` and `P.n` rows, satisfies the restrictions on receiving rows and on donors from
rows of type `0`, and the bound holds for `P.n - 1` rows, then
`P.al 0 ≤ P.be (P.n - 1) * count G`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- Exchanging the sums over partial transversals and their vacant rows. -/
private theorem sum_swap (G : Graph R) (g : PT R → R → ℤ) :
    ∑ X ∈ legalPT G, ∑ r ∈ vacant X, g X r =
      ∑ r, ∑ X ∈ (legalPT G).filter (fun X => X r = none), g X r := by
  simp only [vacant, Finset.sum_filter]
  exact Finset.sum_comm

/-- **The four families of credits** (`qpfull/bivar/twelve/README.md`): for every family `i < 12`,
`fee_i · (λ_i R + credits)` has a nonnegative sum over all legal partial transversals and their
vacant rows. -/
theorem credits_nonneg (lay : Layout G) (hone : OneDonor G) {S : Sc12} {P : Prm}
    (hg : Good12 S P) (hcard : Fintype.card R = P.n) (i : ℕ) (hi : i < 12) :
    0 ≤ ∑ X ∈ legalPT G, ∑ r ∈ vacant X,
      (if psize X < S.f0 then 0 else S.fee (psize X) (lay.q r) (rmask lay X r) i *
        (lamOf i * roomAt lay X r +
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), credAt lay i X r j)) := by
  rw [sum_swap G]
  refine Finset.sum_nonneg fun r _ => ?_
  have key := class_sum G r (fun X => Vset lay X r) (fun X _ hX => vset_ok lay hX)
    (fun X0 X _ _ hX => vset_cls lay hX)
    (fun X => if psize X < S.f0 then 0 else S.fee (psize X) (lay.q r) (rmask lay X r) i)
    (fun X => lamOf i * roomAt lay X r +
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), credAt lay i X r j)
    (fun X _ hXr => by
      show 0 ≤ (if psize X < S.f0 then 0 else S.fee (psize X) (lay.q r) (rmask lay X r) i)
      split_ifs
      · exact le_rfl
      · have hj : psize X < P.n := by
          have h1 := card_vacant X
          have h2 : 0 < (vacant X).card := Finset.card_pos.mpr ⟨r, mem_vacant.mpr hXr⟩
          omega
        exact (hg.sign _ _ _ hj (lay.q_ok r) (lay.rmask_lt X r) (lay.validM X r)
          (lay.popc_le X r)).2.2.2 i hi)
    (fun X0 X _ _ hX => by rw [psize_cls lay hX, rmask_cls lay hX])
    (fun X0 hX0 hA => if h : i < 9 then class_credit_one lay hone hX0 hA i h
      else class_credit_four lay hX0 hA i (by omega) hi)
  refine le_of_le_of_eq key (Finset.sum_congr rfl fun X _ => ?_)
  simp only [ite_mul, zero_mul]

/-- The scores have a nonnegative sum. -/
theorem scores_nonneg12 (lay : Layout G) (hrec : Receiving G) (hone : OneDonor G) {S : Sc12}
    {P : Prm} (hg : Good12 S P) (hcard : Fintype.card R = P.n) (hb : BoundAt (P.n - 1)) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, P.L * Hrow12 lay S P X i := by
  have hP := pairs_nonneg12 lay hrec hg hcard
  have hD := del_nonneg lay hg hcard hb
  have hC : 0 ≤ ∑ X ∈ legalPT G, ∑ r ∈ vacant X,
      (if psize X < S.f0 then 0 else
        ∑ i ∈ Finset.range 12, S.fee (psize X) (lay.q r) (rmask lay X r) i *
          (lamOf i * roomAt lay X r +
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), credAt lay i X r j)) := by
    calc (0 : ℤ) ≤ ∑ i ∈ Finset.range 12, ∑ X ∈ legalPT G, ∑ r ∈ vacant X,
          (if psize X < S.f0 then 0 else S.fee (psize X) (lay.q r) (rmask lay X r) i *
            (lamOf i * roomAt lay X r +
              ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), credAt lay i X r j)) :=
          Finset.sum_nonneg fun i hi =>
            credits_nonneg lay hone hg hcard i (Finset.mem_range.mp hi)
      _ = ∑ X ∈ legalPT G, ∑ r ∈ vacant X, ∑ i ∈ Finset.range 12,
          (if psize X < S.f0 then 0 else S.fee (psize X) (lay.q r) (rmask lay X r) i *
            (lamOf i * roomAt lay X r +
              ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), credAt lay i X r j)) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun X _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun r _ => by
          split_ifs <;> simp
  have h2 := Finset.sum_le_sum fun X (hX : X ∈ legalPT G) => Finset.sum_le_sum
    fun r (hr : r ∈ vacant X) =>
      Hrow12_ge lay hg hcard hone (mem_legalPT.mp hX) (mem_vacant.mp hr)
  simp only [Finset.sum_add_distrib] at h2
  simp only [← Finset.mul_sum]
  exact mul_nonneg hg.L_nonneg (by linarith)

/-- The telescoping terms have a nonnegative sum, block by block. -/
theorem blocks_nonneg12 (lay : Layout G) {S : Sc12} {P : Prm} (hg : Good12 S P)
    (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
      (P.be (psize X) * ((freeAt G X i).card : ℤ) - P.al (psize X) -
        P.L * Hrow12 lay S P X i) := by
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
          P.L * Hrow12 lay S P X (B.rows i) =
        resid12 S P B.d.t (psize Y) (psize Y + (psize X - psize Y)) B.d.ty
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
    unfold Hrow12 resid12
    rw [hk, hc]
    unfold rmask
    rw [hqi, hocci]
  have hsum : ∑ X ∈ (legalPT G).filter (fun X => ∀ i, i ∉ lay.blk r → X i = Y i),
      ∑ i ∈ (lay.blk r).filter (fun i => X i = none),
        (P.be (psize X) * ((freeAt G X i).card : ℤ) - P.al (psize X) - P.L * Hrow12 lay S P X i) =
      ∑ X ∈ (legalPT G).filter (fun X => ∀ x, (∀ i, i < B.d.t → x ≠ B.rows i) → X x = Y x),
        ∑ i ∈ (Finset.range B.d.t).filter (fun i => X (B.rows i) = none),
          resid12 S P B.d.t (psize Y) (psize Y + (psize X - psize Y)) B.d.ty
            (bmask (B.occ i) B.d.ty X) := by
    refine Finset.sum_congr hfilt fun X hX => ?_
    rw [hblk, Finset.filter_image, Finset.sum_image]
    · exact Finset.sum_congr rfl (hterm X hX)
    · intro a ha b hb hab
      exact hB.rows_inj a b
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) hab
  have hgrp := block_group B hB Y hY hvac
    (fun _ dd mask => resid12 S P B.d.t (psize Y) (psize Y + dd) B.d.ty mask)
  have hext := hg.block B.d hB.d_mem (psize Y) (extOf B.ev B.d.nv Y) hle (block_extOK B hB Y)
  calc (0 : ℤ) ≤ _ := hext
    _ = _ := hgrp.symm
    _ = _ := hsum.symm

/-- **Soundness of the counting certificate of order twelve.** -/
theorem count_of_good12 (lay : Layout G) (hrec : Receiving G) (hone : OneDonor G) {S : Sc12}
    {P : Prm} (hg : Good12 S P) (hcard : Fintype.card R = P.n) (hb : BoundAt (P.n - 1)) :
    P.al 0 ≤ P.be (P.n - 1) * (count G : ℤ) :=
  telescope G P.n hcard (le_trans (by decide) hg.n_pos) P.al P.be
    (fun X i => P.L * Hrow12 lay S P X i) hg.rel
    (blocks_nonneg12 lay hg hcard) (scores_nonneg12 lay hrec hone hg hcard hb)

end DegreeTwo.Count12
