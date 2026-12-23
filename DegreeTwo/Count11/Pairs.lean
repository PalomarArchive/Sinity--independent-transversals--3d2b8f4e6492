module

public import DegreeTwo.Count.Main
public import DegreeTwo.Count.Hits
public import DegreeTwo.Count.Types
public import DegreeTwo.Count11.Defs

@[expose] public section

/-!
# Counting hits (`qpfull/bivar/README.md`, first addition)

The vacant row `r` pays `e * (4 - b)` more to every row `r'` outside its block, `b` being the
number of free labels of `r'` (`pay11`). These payments sum to at most `e * (2 j - h_r)`
(`Hrow_ge11`: the `j` chosen labels send at most `2 j` hits, `h_r` of them to `r`, and every
blocked label of another row receives one), and all payments between rows of different blocks
have a nonnegative sum by the pair groups (`pairs_nonneg11`). The pair groups skip the
combinations of roles that `Receiving` excludes (`link_role`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count11
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The external slots form a list without repetitions of slots. -/
private theorem extSlots_ok11 {q : ℕ} (hq : typeOK q = true) :
    (extSlots q).Nodup ∧ ∀ s ∈ extSlots q, s < nslots q := by
  have : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    simp only [typeOK, Bool.or_eq_true, beq_iff_eq] at hq; omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The score of a vacant row covers its payments to the rows outside its block: the difference
is the sum of the rates of its dummy slots, which are nonnegative. -/
private theorem hrow_pay (lay : Layout G) {S : Scores} {P : Prm} (hd : DummyOK S P)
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
    obtain ⟨hnd, hlt⟩ := extSlots_ok11 (lay.q_ok r)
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
          exact hd (psize X) (lay.q r) (rmask lay X r) s hj (lay.q_ok r) (lay.rmask_lt X r)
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

private theorem role_ne_zero {q : ℕ} {sl labs : List ℕ} (h : role q sl labs ≠ 0) :
    q ≠ 0 ∧ sl.length = labs.length ∧ sl.length ≠ 0 := by
  refine ⟨fun h1 => h ?_, ?_, fun h3 => h ?_⟩
  · simp [role, h1]
  · by_contra h2
    exact h (by simp [role, h2])
  · simp [role, h3]

private theorem link_shape11 {q : ℕ} {sl labs : List ℕ} (h : linkOK q sl labs = true)
    (h1 : sl.length = labs.length) (h2 : sl.length ≠ 0) :
    (∃ s a, sl = [s] ∧ labs = [a] ∧ a < 4 ∧ lmask q s = 1 <<< a) ∨
    (∃ s t a b, sl = [s, t] ∧ labs = [a, b] ∧ a < 4 ∧ b < 4 ∧ a ≠ b ∧ lmask q s = 1 <<< a ∧
      lmask q t = 1 <<< b) := by
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩ <;>
    rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h1 h2
  all_goals first
    | (exfalso; omega)
    | (left
       simp only [linkOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
       exact ⟨s, a, rfl, rfl, h.1.2, h.2⟩)
    | (right
       simp only [linkOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
         decide_eq_true_eq] at h
       obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, ha⟩, hb⟩, hab⟩, hs⟩, ht⟩ := h
       exact ⟨s, t, a, b, rfl, rfl, ha, hb, hab, hs, ht⟩)
    | (exfalso; simp [linkOK] at h)

private theorem slotHas_of {q s a : ℕ} (h : lmask q s = 1 <<< a) : slotHas q s a = true := by
  rw [slotHas, h, Nat.one_shiftLeft, Nat.testBit_two_pow]
  exact decide_eq_true rfl

private theorem role_single {q s a : ℕ} (hq : q ≠ 0) (hq3 : q ≠ 3) (ha : a < 4)
    (hm : lmask q s = 1 <<< a) : role q [s] [a] = if a = 3 then 2 else 1 := by
  unfold role
  rw [show [s].getD 0 0 = s from rfl, hm]
  interval_cases a <;> simp [hq, hq3]

/-- The directed payment of the vacant row `r` to the row `r'` outside its block, with the hit
term. -/
def pay11 (lay : Layout G) (S : Scores) (E : Extra) (P : Prm) (X : PT R) (r r' : R) : ℤ :=
  pay lay S P X r r' +
    E.e (psize X) (lay.q r) (rmask lay X r) * (4 - ((freeAt G X r').card : ℤ))

/-- The payment with the hit term is the payment of the shifted scores. -/
theorem pay11_eq (lay : Layout G) (S : Scores) (E : Extra) (P : Prm) (X : PT R) (r r' : R) :
    pay11 lay S E P X r r' = pay lay (shiftS S E.e (freeAt G X r').card) P X r r' := by
  simp only [pay11, pay, shiftS]
  split_ifs <;> ring

/-- **Roles of a link** (`nine/more`, through `Layout.recv_link`): the two sides of a link
between rows of different blocks never have an excluded combination of roles. -/
theorem link_role (lay : Layout G) (hrec : Receiving G) {r r' : R} (h : r' ∉ lay.blk r)
    {sl labs sl' labs' : List ℕ} (hl : linkOK (lay.q r) sl labs = true)
    (hl' : linkOK (lay.q r') sl' labs' = true)
    (hlen : sl.length = labs'.length) (hlen' : sl'.length = labs.length)
    (hocc : ∀ i, i < sl.length →
      lay.occ r (sl.getD i 0) = some (r', lay.loc r' (labs'.getD i 0)))
    (hocc' : ∀ i, i < sl'.length →
      lay.occ r' (sl'.getD i 0) = some (r, lay.loc r (labs.getD i 0))) :
    excl (role (lay.q r) sl labs) (role (lay.q r') sl' labs') sl.length = false := by
  by_cases hx : role (lay.q r) sl labs = 0
  · simp [excl, hx]
  by_cases hy : role (lay.q r') sl' labs' = 0
  · simp [excl, hy]
  obtain ⟨hq, hsl, hsl0⟩ := role_ne_zero hx
  obtain ⟨hq', hsl', hsl0'⟩ := role_ne_zero hy
  have F := lay.frame r
  obtain ⟨hcard, hsp⟩ := lay.recv_link hrec h hq hq'
  rcases link_shape11 hl hsl hsl0 with ⟨s, a, rfl, rfl, ha, hm⟩ |
      ⟨s, t, a, b, rfl, rfl, ha, hb, hab, hs, ht⟩
  · rcases link_shape11 hl' hsl' hsl0' with ⟨s', a', rfl, rfl, ha', hm'⟩ |
        ⟨s', t', a', b', rfl, rfl, -⟩
    · have o : lay.occ r s = some (r', lay.loc r' a') := hocc 0 (by simp)
      have hadj : G.adj (r, lay.loc r a) (r', lay.loc r' a') :=
        (F.adj_iff a _ ha).mpr ⟨s, F.occ_lt s _ o, slotHas_of hm, o⟩
      obtain ⟨h3, h3', hsp3⟩ := hsp a a' ha ha' hadj
      rw [role_single hq h3 ha hm, role_single hq' h3' ha' hm']
      rcases hsp3 with rfl | rfl <;> split_ifs <;> first | rfl | (exfalso; omega)
    · exact absurd hlen (by simp)
  · exfalso
    have o1 : lay.occ r s = some (r', lay.loc r' (labs'.getD 0 0)) := hocc 0 (by simp)
    have o2 : lay.occ r t = some (r', lay.loc r' (labs'.getD 1 0)) := hocc 1 (by simp)
    have m1 : G.adj (r, lay.loc r a) (r', lay.loc r' (labs'.getD 0 0)) :=
      (F.adj_iff a _ ha).mpr ⟨s, F.occ_lt s _ o1, slotHas_of hs, o1⟩
    have m2 : G.adj (r, lay.loc r b) (r', lay.loc r' (labs'.getD 1 0)) :=
      (F.adj_iff b _ hb).mpr ⟨t, F.occ_lt t _ o2, slotHas_of ht, o2⟩
    have hne : lay.loc r a ≠ lay.loc r b := fun e => hab (F.loc_inj a b ha hb e)
    have h2 : 1 < (DegreeTwo.link G r r').card :=
      Finset.one_lt_card.mpr ⟨(lay.loc r a, lay.loc r' (labs'.getD 0 0)), mem_link.mpr m1,
        (lay.loc r b, lay.loc r' (labs'.getD 1 0)), mem_link.mpr m2,
        fun e => hne (congrArg Prod.fst e)⟩
    omega

/-- **All payments between rows of different blocks have a nonnegative sum.** -/
theorem pairs_nonneg11 (lay : Layout G) (hrec : Receiving G) {S : Scores} {E : Extra} {P : Prm}
    (hg : Good11 S E P) (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk i),
      pay11 lay S E P X i j := by
  have key := pair_sum G (fun i j => j ∉ lay.blk i) (fun i j hij hji => hij (lay.blk_symm hji))
    (fun i hi => hi (lay.mem_blk i)) (pay11 lay S E P) ?main
  case main =>
    intro i j hij Y hY hi hj
    obtain ⟨sl, labs, sl', labs', hl, hl', hlen, hlen', hocc, hocc', hall, hall'⟩ :=
      lay.link i j hij
    have hji : i ∉ lay.blk j := fun h => hij (lay.blk_symm h)
    obtain ⟨hnd, hlt⟩ := linkOK_labs hl
    obtain ⟨hnd', hlt'⟩ := linkOK_labs hl'
    have s1 : pay11 lay S E P Y i j + ∑ b ∈ freeAt G Y j, pay11 lay S E P (ext Y j b) i j =
        pay lay (shiftS S E.e (freeAt G Y j).card) P Y i j +
          ∑ b ∈ freeAt G Y j, pay lay (shiftS S E.e (freeAt G Y j).card) P (ext Y j b) i j := by
      rw [pay11_eq]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pay11_eq, freeAt_ext_self]
    have s2 : pay11 lay S E P Y j i + ∑ a ∈ freeAt G Y i, pay11 lay S E P (ext Y i a) j i =
        pay lay (shiftS S E.e (freeAt G Y i).card) P Y j i +
          ∑ a ∈ freeAt G Y i, pay lay (shiftS S E.e (freeAt G Y i).card) P (ext Y i a) j i := by
      rw [pay11_eq]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pay11_eq, freeAt_ext_self]
    obtain ⟨e1, it1⟩ := pair_dir lay (shiftS S E.e (freeAt G Y j).card) P hij hl hlen hlt' hnd'
      hocc hall Y hY hi hj
    obtain ⟨e2, it2⟩ := pair_dir lay (shiftS S E.e (freeAt G Y i).card) P hji hl' hlen' hlt hnd
      hocc' hall' Y hY hj hi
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
    rw [s1, s2, e1, e2, ← lay.freeCnt_eq Y j, ← lay.freeCnt_eq Y i]
    exact hg.pair (psize Y) hk _ _ sl labs _ _ sl' labs' (lay.q_ok i) (lay.q_ok j) it1 it2 hlen
      hlen' (link_role lay hrec hij hl hl' hlen hlen' hocc hocc')
  convert key

/-- The score of a vacant row with the hit term covers its payments to the rows outside its
block. -/
theorem Hrow_ge11 (lay : Layout G) {S : Scores} {E : Extra} {P : Prm} (hg : Good11 S E P)
    (hcard : Fintype.card R = P.n) {X : PT R} (hX : PLegal G X) {r : R} (hr : X r = none) :
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), pay11 lay S E P X r j ≤
      Hrow lay S P X r + E.e (psize X) (lay.q r) (rmask lay X r) *
        (2 * (psize X : ℤ) - (hitsM (lay.q r) (rmask lay X r) : ℤ)) := by
  have hj : psize X < P.n := by
    have h1 := card_vacant X
    have h2 : 0 < (vacant X).card := Finset.card_pos.mpr ⟨r, mem_vacant.mpr hr⟩
    omega
  have hpay := hrow_pay lay hg.dummy hcard hX hr
  have he : 0 ≤ E.e (psize X) (lay.q r) (rmask lay X r) :=
    hg.e_nonneg _ _ _ hj (lay.q_ok r) (lay.rmask_lt X r) (lay.validM X r) (lay.popc_le X r)
  have hT : r ∉ Finset.univ.filter (fun j => j ∉ lay.blk r) :=
    fun h => (Finset.mem_filter.1 h).2 (lay.mem_blk r)
  have hb := blocked_sum_le G X r _ hT
  rw [Layout.hits_eq lay X r] at hb
  have hcast : ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), (4 - ((freeAt G X j).card : ℤ)) =
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), (((4 - (freeAt G X j).card : ℕ)) : ℤ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : (freeAt G X j).card ≤ 4 := by simpa using Finset.card_le_univ (freeAt G X j)
    omega
  have hb' := (Nat.cast_le (α := ℤ)).2 hb
  push_cast at hb'
  have hle : ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), (4 - ((freeAt G X j).card : ℤ)) ≤
      2 * (psize X : ℤ) - (hitsM (lay.q r) (rmask lay X r) : ℤ) := by
    rw [hcast]
    linarith
  unfold pay11
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hle he]

/-- **The scores with the hit terms have a nonnegative sum.** -/
theorem hits_nonneg (lay : Layout G) (hrec : Receiving G) {S : Scores} {E : Extra} {P : Prm}
    (hg : Good11 S E P) (hcard : Fintype.card R = P.n) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
      (Hrow lay S P X i + E.e (psize X) (lay.q i) (rmask lay X i) *
        (2 * (psize X : ℤ) - (hitsM (lay.q i) (rmask lay X i) : ℤ))) := by
  have h1 := pairs_nonneg11 lay hrec hg hcard
  refine h1.trans (Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun i hi => ?_)
  exact Hrow_ge11 lay hg hcard (mem_legalPT.mp hX) (mem_vacant.mp hi)

end DegreeTwo.Count11
