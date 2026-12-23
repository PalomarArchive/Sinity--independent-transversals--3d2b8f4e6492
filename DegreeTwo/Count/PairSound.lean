module

public import DegreeTwo.Count.Block

@[expose] public section

/-!
# Pair groups

`pair_dir`: for two rows of different blocks and a legal partial transversal `Y` avoiding both,
the payments of one row to the other, at `Y` and at the legal extensions of `Y` in the other row,
add up to the directed sum `dirv` of `Defs.lean`. `pairs_nonneg`: hence all payments together
are nonnegative when the pair check holds.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

private theorem getD_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem map_eq_range (f : ℕ → ℤ) (l : List ℕ) :
    l.map f = (List.range l.length).map (fun i => f (l.getD i 0)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_of_lt (by simpa using h1)]

/-- The slot lists allowed by `linkOK`. -/
private theorem linkOK_shape {q : ℕ} {sl labs : List ℕ} (h : linkOK q sl labs = true) :
    sl = [] ∨ (∃ s, sl = [s]) ∨ ∃ s t, sl = [s, t] ∧ s ≠ t := by
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨s, rfl⟩)
  · refine Or.inr (Or.inr ⟨s, t, rfl, ?_⟩)
    rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩ <;> simp [linkOK] at h <;> tauto
  · rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩ <;> simp [linkOK] at h

/-- A sum over `s` whose terms outside `A ⊆ s` all equal `c`. -/
private theorem sum_split {α : Type} [DecidableEq α] (s A : Finset α) (hA : A ⊆ s) (g : α → ℤ)
    (c : ℤ) (hg : ∀ b ∈ s, b ∉ A → g b = c) :
    ∑ b ∈ s, g b = ((s.card - A.card : ℕ) : ℤ) * c + ∑ b ∈ A, g b := by
  rw [← Finset.sum_sdiff hA]
  congr 1
  rw [Finset.sum_congr rfl (fun b hb => hg b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2),
    Finset.sum_const, Finset.card_sdiff_of_subset hA, nsmul_eq_mul]

/-- `popc` and `pick` of the availability bits, as sums over the listed labels. -/
private theorem bits_aux (q m : ℕ) : ∀ (labs : List ℕ) (d : ℕ → ℤ),
    popc labs.length (bitsVal q m labs) =
        (∑ i ∈ Finset.range labs.length, if isFree q m (labs.getD i 0) = true then 1 else 0) ∧
      pick ((List.range labs.length).map d) (bitsVal q m labs) =
        ∑ i ∈ Finset.range labs.length, if isFree q m (labs.getD i 0) = true then d i else 0
  | [], d => by simp [popc, pick, bitsVal]
  | a :: as, d => by
    obtain ⟨ih1, ih2⟩ : _ ∧ pick ((List.range as.length).map fun i => d (i + 1)) (bitsVal q m as) =
        ∑ i ∈ Finset.range as.length, if isFree q m (as.getD i 0) = true then d (i + 1) else 0 :=
      bits_aux q m as (fun i => d (i + 1))
    have hr : (List.range (as.length + 1)).map d =
        d 0 :: (List.range as.length).map (fun i => d (i + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [List.length_cons, hr, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, bitsVal, popc, pick]
    have hmod : ((if isFree q m a = true then 1 else 0) + 2 * bitsVal q m as) % 2 =
        if isFree q m a = true then 1 else 0 := by
      cases isFree q m a <;> simp
    have hdiv :
        ((if isFree q m a = true then 1 else 0) + 2 * bitsVal q m as) / 2 = bitsVal q m as := by
      cases isFree q m a <;> simp; omega
    simp only [hmod, hdiv]
    rw [← ih1, ← ih2]
    constructor
    · exact Nat.add_comm _ _
    · rw [add_comm]
      congr 1
      cases isFree q m a <;> rfl

/-- **Counting the legal extensions in a row by the listed labels.** The labels
`lay.loc r' labs'[i]` are distinct, and label `i` is free exactly when bit `i` of `bitsVal` is
set. A function `F` of the extension label that is constant (`c`) away from the listed labels
and takes the value `d i` at label `i` sums to `(free - listed free) * c + pick d bits`. -/
theorem free_sum (lay : Layout G) {r' : R} {labs' : List ℕ}
    (hlabs' : ∀ i, i < labs'.length → labs'.getD i 0 < 4) (hnd' : labs'.Nodup)
    (Y : PT R) (F : Label → ℤ) (c : ℤ) (d : ℕ → ℤ)
    (hc : ∀ b, (∀ i, i < labs'.length → b ≠ lay.loc r' (labs'.getD i 0)) → F b = c)
    (hd : ∀ i, i < labs'.length → F (lay.loc r' (labs'.getD i 0)) = d i) :
    ∑ b ∈ freeAt G Y r', F b =
      (((freeAt G Y r').card - popc labs'.length (bitsVal (lay.q r') (rmask lay Y r') labs') :
          ℕ) : ℤ) * c +
        pick ((List.range labs'.length).map d) (bitsVal (lay.q r') (rmask lay Y r') labs') := by
  have F' := lay.frame r'
  have hq' := lay.q_ok r'
  have hfree : ∀ i, i < labs'.length → (isFree (lay.q r') (rmask lay Y r') (labs'.getD i 0) = true ↔
      lay.loc r' (labs'.getD i 0) ∈ freeAt G Y r') :=
    fun i hi => F'.isFree_iff hq' Y (hlabs' i hi)
  have hJ : ∀ i ∈ (Finset.range labs'.length).filter
      (fun i => isFree (lay.q r') (rmask lay Y r') (labs'.getD i 0) = true),
      i < labs'.length ∧ lay.loc r' (labs'.getD i 0) ∈ freeAt G Y r' := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.1, (hfree i hi.1).1 hi.2⟩
  have hinj : Set.InjOn (fun i => lay.loc r' (labs'.getD i 0))
      ↑((Finset.range labs'.length).filter
        (fun i => isFree (lay.q r') (rmask lay Y r') (labs'.getD i 0) = true)) := by
    intro i hi j hj he
    have hi' := (hJ i hi).1
    have hj' := (hJ j hj).1
    have he' := F'.loc_inj _ _ (hlabs' i hi') (hlabs' j hj') he
    rw [getD_of_lt hi', getD_of_lt hj'] at he'
    exact (hnd'.getElem_inj_iff).1 he'
  have hA : ((Finset.range labs'.length).filter
      (fun i => isFree (lay.q r') (rmask lay Y r') (labs'.getD i 0) = true)).image
        (fun i => lay.loc r' (labs'.getD i 0)) ⊆ freeAt G Y r' := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact (hJ i hi).2
  have hout : ∀ b ∈ freeAt G Y r', b ∉ ((Finset.range labs'.length).filter
      (fun i => isFree (lay.q r') (rmask lay Y r') (labs'.getD i 0) = true)).image
        (fun i => lay.loc r' (labs'.getD i 0)) → F b = c := by
    intro b hb hbA
    apply hc
    intro i hi he
    apply hbA
    rw [Finset.mem_image]
    refine ⟨i, ?_, he.symm⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hi, (hfree i hi).2 (by rw [← he]; exact hb)⟩
  have hsJ : ∑ i ∈ (Finset.range labs'.length).filter
        (fun i => isFree (lay.q r') (rmask lay Y r') (labs'.getD i 0) = true),
        F (lay.loc r' (labs'.getD i 0)) =
      ∑ i ∈ (Finset.range labs'.length).filter
        (fun i => isFree (lay.q r') (rmask lay Y r') (labs'.getD i 0) = true), d i :=
    Finset.sum_congr rfl fun i hi => hd i (hJ i hi).1
  rw [sum_split (freeAt G Y r') _ hA F c hout, Finset.card_image_of_injOn hinj,
    Finset.sum_image hinj, hsJ, Finset.sum_filter, Finset.card_filter,
    (bits_aux _ _ labs' d).1, (bits_aux _ _ labs' d).2]

/-- **The directed sum of a pair.** `sl`, `labs`, `sl'`, `labs'` describe the link as in `LinkAt`
(only the half concerning the slots of `r` is used). -/
theorem pair_dir (lay : Layout G) (S : Scores) (P : Prm) {r r' : R} (_hr : r' ∉ lay.blk r)
    {sl labs labs' : List ℕ} (hl : linkOK (lay.q r) sl labs = true)
      (hlen : sl.length = labs'.length)
    (hlabs' : ∀ i, i < labs'.length → labs'.getD i 0 < 4)
    (hnd' : labs'.Nodup)
    (hocc : ∀ i, i < sl.length → lay.occ r (sl.getD i 0) = some (r', lay.loc r' (labs'.getD i 0)))
    (hall : ∀ s y, lay.occ r s = some y → y.1 = r' → s ∈ sl)
    (Y : PT R) (_hY : PLegal G Y) (_h1 : Y r = none) (h2 : Y r' = none) :
    pay lay S P Y r r' + ∑ b ∈ freeAt G Y r', pay lay S P (ext Y r' b) r r' =
        dirv S P (psize Y) (lay.q r) (rmask lay Y r) sl (freeCnt (lay.q r') (rmask lay Y r'))
          (bitsVal (lay.q r') (rmask lay Y r') labs') ∧
      itemOK (psize Y) (lay.q r) (rmask lay Y r) sl labs = true := by
  have F := lay.frame r
  have hmem : ∀ s ∈ sl, ∃ b, lay.occ r s = some (r', b) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have ho := hocc i hi
    rw [getD_of_lt hi] at ho
    exact ⟨_, ho⟩
  have hnd : sl.Nodup := by
    rcases linkOK_shape hl with rfl | ⟨s, rfl⟩ | ⟨s, t, rfl, hst⟩
    · exact List.nodup_nil
    · exact List.nodup_singleton s
    · simp [hst]
  have hT : (Finset.range (nslots (lay.q r))).filter
      (fun s => ∃ y, lay.occ r s = some y ∧ y.1 = r') = sl.toFinset := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨-, y, hy, hy1⟩
      exact hall s y hy hy1
    · intro hs
      obtain ⟨b, hb⟩ := hmem s hs
      exact ⟨F.occ_lt s _ hb, _, hb, rfl⟩
  have hpay : ∀ X : PT R, pay lay S P X r r' =
      (if X r' = none then S.v (psize X) (lay.q r) (rmask lay X r) + P.de (psize X)
        else S.w (psize X) (lay.q r) (rmask lay X r)) +
      sumRt S (psize X) (lay.q r) (rmask lay X r) sl := by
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
    have hu := hall u _ he rfl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    have hi' : i < labs'.length := by rw [← hlen]; exact hi
    have ho := hocc i hi
    rw [getD_of_lt hi, he] at ho
    exact hb i hi' (by simpa using ho)
  have hg : ∀ b ∈ freeAt G Y r', pay lay S P (ext Y r' b) r r' =
      cost1 S (psize Y) (lay.q r) (rmask lay (ext Y r' b) r) sl := by
    intro b _
    rw [hpay, ite_eq_right (by rw [ext_same]; exact Option.some_ne_none b), psize_ext h2]
    rfl
  have hsum : ∑ b ∈ freeAt G Y r', pay lay S P (ext Y r' b) r r' =
      (((freeAt G Y r').card - popc sl.length (bitsVal (lay.q r') (rmask lay Y r') labs') :
          ℕ) : ℤ) * cost1 S (psize Y) (lay.q r) (rmask lay Y r) sl +
        pick (sl.map fun s => cost1 S (psize Y) (lay.q r) (rmask lay Y r ||| 1 <<< s) sl)
          (bitsVal (lay.q r') (rmask lay Y r') labs') := by
    rw [Finset.sum_congr rfl hg, map_eq_range, hlen]
    refine free_sum lay hlabs' hnd' Y _ (cost1 S (psize Y) (lay.q r) (rmask lay Y r) sl)
      (fun i => cost1 S (psize Y) (lay.q r) (rmask lay Y r ||| 1 <<< sl.getD i 0) sl)
      (fun b hb => by rw [hn b hb]) (fun i hi => ?_)
    rw [hslot _ _ (hocc i (by rw [hlen]; exact hi))]
  refine ⟨?_, ?_⟩
  · rw [hpay Y, ite_eq_left h2, hsum, lay.freeCnt_eq Y r']
    unfold dirv cost0
    ring
  · simp only [itemOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨lay.rmask_lt Y r, lay.validM Y r⟩, lay.popc_le Y r⟩, hl⟩, ?_⟩
    intro s hs
    obtain ⟨b, hb⟩ := hmem s hs
    simp only [Bool.not_eq_true']
    exact testBit_bmask_vacant Y hb h2

/-- The labels listed by a link are different local labels. -/
theorem linkOK_labs {q : ℕ} {sl labs : List ℕ} (h : linkOK q sl labs = true) :
    labs.Nodup ∧ ∀ i, i < labs.length → labs.getD i 0 < 4 := by
  have key :
      labs = [] ∨ (∃ a, labs = [a] ∧ a < 4) ∨ ∃ a b, labs = [a, b] ∧ a < 4 ∧ b < 4 ∧ a ≠ b := by
    rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩ <;>
      rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩ <;> simp [linkOK] at h ⊢ <;> tauto
  rcases key with rfl | ⟨a, rfl, ha⟩ | ⟨a, b, rfl, ha, hb, hab⟩
  · simp
  · refine ⟨List.nodup_singleton a, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    exact ha
  · refine ⟨by simp [hab], fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact ha
    · exact hb

/-- **All payments between rows of different blocks have a nonnegative sum.** -/
theorem pairs_nonneg (lay : Layout G) {S : Scores} {P : Prm} (hg : Good S P)
    (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk i),
      pay lay S P X i j := by
  have key := pair_sum G (fun i j => j ∉ lay.blk i) (fun i j hij hji => hij (lay.blk_symm hji))
    (fun i hi => hi (lay.mem_blk i)) (pay lay S P) ?main
  case main =>
    intro i j hij Y hY hi hj
    obtain ⟨sl, labs, sl', labs', hl, hl', hlen, hlen', hocc, hocc', hall, hall'⟩ :=
      lay.link i j hij
    have hji : i ∉ lay.blk j := fun h => hij (lay.blk_symm h)
    obtain ⟨hnd, hlt⟩ := linkOK_labs hl
    obtain ⟨hnd', hlt'⟩ := linkOK_labs hl'
    obtain ⟨e1, it1⟩ := pair_dir lay S P hij hl hlen hlt' hnd' hocc hall Y hY hi hj
    obtain ⟨e2, it2⟩ := pair_dir lay S P hji hl' hlen' hlt hnd hocc' hall' Y hY hj hi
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
    exact hg.pair (psize Y) hk _ _ sl labs _ _ sl' labs' (lay.q_ok i) (lay.q_ok j) it1
      it2 hlen hlen'
  convert key

end DegreeTwo.Count
