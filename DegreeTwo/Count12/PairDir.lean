module

public import DegreeTwo.Count12.Links

@[expose] public section

/-!
# The directed sums of a pair of rows (order twelve)

`pair_dir12`: for rows `r`, `r'` of different blocks, both vacant in `Y`, the payments `pay12` of
`r` to `r'` over `Y` and its extensions by a legal choice in `r'` add up to the computed `dir12`
of the state of `r` and the report of `r'`. `pairs_nonneg12`: all payments between rows of
different blocks have a nonnegative sum (pair grouping `Count.pair_sum` and
`Good12.pair`). -/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

private theorem getD_of_lt12 {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem map_eq_range12 (f : ℕ → ℤ) (l : List ℕ) :
    l.map f = (List.range l.length).map (fun i => f (l.getD i 0)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_of_lt12 (by simpa using h1)]

private theorem linkOK_shape12 {q : ℕ} {sl labs : List ℕ} (h : linkOK q sl labs = true) :
    sl = [] ∨ (∃ s, sl = [s]) ∨ ∃ s t, sl = [s, t] ∧ s ≠ t := by
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨s, rfl⟩)
  · refine Or.inr (Or.inr ⟨s, t, rfl, ?_⟩)
    rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩ <;> simp [linkOK] at h <;> tauto
  · rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩ <;> simp [linkOK] at h

private theorem sum_range_list12 (f : ℕ → ℤ) : ∀ n : ℕ,
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      sum_range_list12 f n]
    simp

/-- The credits to a row of `V` do not read the `sole` flag. -/
private theorem occPay_zero (S : Sc12) (j q mask : ℕ) (sl : List ℕ) (so cp : Bool)
    (ct b av dq opp : ℕ) :
    occPay S j q mask sl 0 so cp ct b av dq opp = occPay S j q mask sl 0 false cp ct b
      av dq opp := by
  simp [occPay, rebate, credit]

/-- **The directed sum of a pair.** -/
theorem pair_dir12 (lay : Layout G) (S : Sc12) (P : Prm) {r r' : R} (_hr : r' ∉ lay.blk r)
    {sl labs sl' labs' : List ℕ} (D : LinkData lay r r' sl labs sl' labs')
    (Y : PT R) (_hY : PLegal G Y) (_h1 : Y r = none) (h2 : Y r' = none) :
    pay12 lay S P Y r r' + ∑ b ∈ freeAt G Y r', pay12 lay S P (ext Y r' b) r r' =
        dir12 S P (psize Y) (lay.q r) (rmask lay Y r) sl labs (freeCnt (lay.q r') (rmask lay Y r'))
          (bitsVal (lay.q r') (rmask lay Y r') labs') (lay.q r')
            (hitsM (lay.q r') (rmask lay Y r')) ∧
      itemOK (psize Y) (lay.q r) (rmask lay Y r) sl labs = true := by
  have F := lay.frame r
  obtain ⟨hnd', hlt'⟩ := linkOK_labs D.ok'
  have hcp : (sl.length == 2 && labs.length == 1) = decide (sendsTo G r r') := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, D.sends_iff]
    simp
  have hmem : ∀ s ∈ sl, ∃ b, lay.occ r s = some (r', b) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have ho := D.occ i hi
    rw [getD_of_lt12 hi] at ho
    exact ⟨_, ho⟩
  have hnd : sl.Nodup := by
    rcases linkOK_shape12 D.ok with h | ⟨s, h⟩ | ⟨s, t, h, hst⟩ <;> subst h
    · exact List.nodup_nil
    · exact List.nodup_singleton s
    · simp [hst]
  have hT : (Finset.range (nslots (lay.q r))).filter
      (fun s => ∃ y, lay.occ r s = some y ∧ y.1 = r') = sl.toFinset := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨-, y, hy, hy1⟩
      exact D.all s y hy hy1
    · intro hs
      obtain ⟨b, hb⟩ := hmem s hs
      exact ⟨F.occ_lt s _ hb, _, hb, rfl⟩
  have hbase : ∀ X : PT R, pay lay S.base P X r r' =
      (if X r' = none then S.base.v (psize X) (lay.q r) (rmask lay X r) + P.de (psize X)
        else S.base.w (psize X) (lay.q r) (rmask lay X r)) +
      sumRt S.base (psize X) (lay.q r) (rmask lay X r) sl := by
    intro X
    unfold pay sumRt
    rw [hT, List.sum_toFinset _ hnd]
  have hslot : ∀ s b, lay.occ r s = some (r', b) →
      rmask lay (ext Y r' b) r = rmask lay Y r ||| 1 <<< s :=
    fun s b hs => bmask_ext_slot F.occ_inj Y h2 hs (F.occ_lt s _ hs)
  have hn : ∀ b, (∀ i, i < labs'.length → b ≠ lay.loc r' (labs'.getD i 0)) →
      rmask lay (ext Y r' b) r = rmask lay Y r := by
    intro b hb
    apply bmask_ext_none Y h2
    intro u he
    have hu := D.all u _ he rfl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    have hi' : i < labs'.length := by rw [← D.len]; exact hi
    have ho := D.occ i hi
    rw [getD_of_lt12 hi, he] at ho
    exact hb i hi' (by simpa using ho)
  -- the payment at `Y`
  have hY0 : pay12 lay S P Y r r' =
      cst S (psize Y) (lay.q r) (rmask lay Y r) sl false (sl.length == 2 && labs.length == 1)
        (hitsM (lay.q r') (rmask lay Y r')) + P.de (psize Y) := by
    unfold pay12 credAt cst
    simp only [h2, mul_zero, Finset.sum_const_zero, ite_self, sub_zero]
    rw [hbase, ite_eq_left h2, lay.hits_eq, hcp]
    simp only [decide_eq_true_eq, Bool.false_eq_true, ite_false]
    ring
  -- the payment at an extension
  have hX : ∀ b, pay12 lay S P (ext Y r' b) r r' =
      occPay S (psize Y + 1) (lay.q r) (rmask lay (ext Y r' b) r) sl (meetCnt G r (r', b))
        (decide (soleAt G (ext Y r' b) r (r', b))) (sl.length == 2 && labs.length == 1)
        (sl.map (slotSize (lay.q r))).sum (freeCnt (lay.q r') (rmask lay Y r'))
        (popc sl.length (bitsVal (lay.q r') (rmask lay Y r') labs')) (lay.q r')
        (hitsM (lay.q r') (rmask lay Y r')) := by
    intro b
    have hb2 : (ext Y r' b) r' = some b := ext_same _ _ _
    have hps : psize (ext Y r' b) = psize Y + 1 := psize_ext h2 b
    have hhit : hitsOn G (ext Y r' b) r' = hitsM (lay.q r') (rmask lay Y r') := by
      rw [hitsOn_ext_self, lay.hits_eq]
    have hfree : (freeAt G (ext Y r' b) r').card = freeCnt (lay.q r') (rmask lay Y r') := by
      rw [freeAt_ext_self, lay.freeCnt_eq]
    have hav : availCnt G (ext Y r' b) r r' =
        popc sl.length (bitsVal (lay.q r') (rmask lay Y r') labs') := by
      have := D.avail_eq Y
      unfold availCnt at this ⊢
      rw [freeAt_ext_self, this, D.len]
    unfold pay12 credAt occPay cst
    rw [hbase, hb2, hps, hhit]
    simp only [Option.some_ne_none, ite_false]
    rw [hfree, hav, D.link_card, hcp]
    simp only [decide_eq_true_eq, ite_true]
    unfold rebate
    rw [sum_range_list12]
  have hsole : ∀ s b, lay.occ r s = some (r', b) →
      decide (soleAt G (ext Y r' b) r (r', b)) =
        exposedM (lay.q r) (rmask lay (ext Y r' b) r) s := by
    intro s b hs
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact sole_iff lay _ hs
  have hsum := free_sum lay hlt' hnd' Y (fun b => pay12 lay S P (ext Y r' b) r r')
    (occPay S (psize Y + 1) (lay.q r) (rmask lay Y r) sl 0 false
      (sl.length == 2 && labs.length == 1)
      (sl.map (slotSize (lay.q r))).sum (freeCnt (lay.q r') (rmask lay Y r'))
      (popc sl.length (bitsVal (lay.q r') (rmask lay Y r') labs')) (lay.q r')
      (hitsM (lay.q r') (rmask lay Y r')))
    (fun i => occPay S (psize Y + 1) (lay.q r) (rmask lay Y r ||| 1 <<< sl.getD i 0) sl
      (slotSize (lay.q r) (sl.getD i 0))
      (exposedM (lay.q r) (rmask lay Y r ||| 1 <<< sl.getD i 0) (sl.getD i 0))
      (sl.length == 2 && labs.length == 1)
      (sl.map (slotSize (lay.q r))).sum (freeCnt (lay.q r') (rmask lay Y r'))
      (popc sl.length (bitsVal (lay.q r') (rmask lay Y r') labs')) (lay.q r')
      (hitsM (lay.q r') (rmask lay Y r')))
    (fun b hb => by
      rw [hX b, hn b hb, D.meet_other hb, occPay_zero])
    (fun i hi => by
      have ho := D.occ i (by rw [D.len]; exact hi)
      rw [hX, hsole _ _ ho, hslot _ _ ho, meet_slot lay ho])
  refine ⟨?_, ?_⟩
  · rw [hY0, hsum, ← lay.freeCnt_eq Y r', ← D.len]
    unfold dir12
    rw [map_eq_range12 (fun s => occPay S (psize Y + 1) (lay.q r) (rmask lay Y r ||| 1 <<< s) sl
      (slotSize (lay.q r) s) (exposedM (lay.q r) (rmask lay Y r ||| 1 <<< s) s)
      (sl.length == 2 && labs.length == 1)
      (sl.map (slotSize (lay.q r))).sum (freeCnt (lay.q r') (rmask lay Y r'))
      (popc sl.length (bitsVal (lay.q r') (rmask lay Y r') labs')) (lay.q r')
      (hitsM (lay.q r') (rmask lay Y r'))) sl]
    ring
  · simp only [itemOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨lay.rmask_lt Y r, lay.validM Y r⟩, lay.popc_le Y r⟩, D.ok⟩, ?_⟩
    intro s hs
    obtain ⟨b, hb⟩ := hmem s hs
    simp only [Bool.not_eq_true']
    exact testBit_bmask_vacant Y hb h2

/-- **All payments between rows of different blocks have a nonnegative sum.** -/
theorem pairs_nonneg12 (lay : Layout G) (hrec : Receiving G) {S : Sc12} {P : Prm}
    (hg : Good12 S P) (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk i),
      pay12 lay S P X i j := by
  have key := pair_sum G (fun i j => j ∉ lay.blk i) (fun i j hij hji => hij (lay.blk_symm hji))
    (fun i hi => hi (lay.mem_blk i)) (pay12 lay S P) ?main
  case main =>
    intro i j hij Y hY hi hj
    obtain ⟨sl, labs, sl', labs', D⟩ := exists_linkData lay hij
    have hji : i ∉ lay.blk j := fun h => hij (lay.blk_symm h)
    obtain ⟨e1, it1⟩ := pair_dir12 lay S P hij D Y hY hi hj
    obtain ⟨e2, it2⟩ := pair_dir12 lay S P hji D.symm Y hY hj hi
    have hk : psize Y + 2 ≤ P.n := by
      have hc := card_vacant Y
      have hne : i ≠ j := by
        intro he
        subst he
        exact hij (lay.mem_blk _)
      have hsub : ({i, j} : Finset R) ⊆ vacant Y := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_vacant.2 hi
        · exact mem_vacant.2 hj
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      omega
    rw [e1, e2]
    exact hg.pair (psize Y) hk _ _ sl labs _ _ sl' labs' (lay.q_ok i) (lay.q_ok j) it1 it2
      D.len D.len' (D.compat hrec hij)
  convert key

end DegreeTwo.Count12
