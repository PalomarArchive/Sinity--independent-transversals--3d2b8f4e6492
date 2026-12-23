module

public import DegreeTwo.Count12.Links

@[expose] public section

/-!
# The score of a vacant row covers its payments (order twelve)

`Hrow12_ge`: for a legal partial transversal and a vacant row, the score `Hrow12` is at least the
sum of the payments `pay12` to the rows outside the block, plus the deletion term, plus (at the
sizes with fees) `fee_i · (λ_i R + credits of family i)` for the twelve families. The difference
consists of the rates of dummy slots (nonnegative by `DummyOK`), of `e · (2 j - hits)` (the chosen
labels send at most `2 j` hits: `Count.hits_sum_le`) and of `s · (1 - number of rows receiving a
donor)` (`sends_unique`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The external slots form a list without repetitions of slots. -/
private theorem extSlots_ok {q : ℕ} (hq : typeOK q = true) :
    (extSlots q).Nodup ∧ ∀ s ∈ extSlots q, s < nslots q := by
  have : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    simp only [typeOK, Bool.or_eq_true, beq_iff_eq] at hq; omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The base score covers the base payments (as `Count.Hrow_ge`, from `DummyOK` alone). -/
theorem base_ge (lay : Layout G) {S : Scores} {P : Prm} (hd : DummyOK S P)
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

theorem lamSum_eq (f : ℕ → ℤ) : lamSum f = ∑ i ∈ Finset.range 12, lamOf i * f i := by
  unfold lamSum lamOf
  rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-- **The score covers the payments.** -/
theorem Hrow12_ge (lay : Layout G) {S : Sc12} {P : Prm} (hg : Good12 S P)
    (hcard : Fintype.card R = P.n) (hone : OneDonor G) {X : PT R} (hX : PLegal G X) {r : R}
    (hr : X r = none) :
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), pay12 lay S P X r j +
        delAt P.n (S.mv (lay.q r)) (psize X) (rmask lay X r) +
        (if psize X < S.f0 then 0 else
          ∑ i ∈ Finset.range 12, S.fee (psize X) (lay.q r) (rmask lay X r) i *
            (lamOf i * roomAt lay X r +
              ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), credAt lay i X r j)) ≤
      Hrow12 lay S P X r := by
  have hj : psize X < P.n := by
    have h1 := card_vacant X
    have h2 : 0 < (vacant X).card := Finset.card_pos.mpr ⟨r, mem_vacant.mpr hr⟩
    omega
  obtain ⟨he, hs, hs0, -⟩ := hg.sign (psize X) (lay.q r) (rmask lay X r) hj (lay.q_ok r)
    (lay.rmask_lt X r) (lay.validM X r) (lay.popc_le X r)
  have h1 := base_ge lay hg.dummy hcard hX hr
  have hrT : r ∉ Finset.univ.filter (fun j => j ∉ lay.blk r) := by
    rw [Finset.mem_filter]; exact fun h => h.2 (Layout.mem_blk lay r)
  have h2 : S.e (psize X) (lay.q r) (rmask lay X r) *
        ∑ r' ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), (hitsOn G X r' : ℤ) ≤
      S.e (psize X) (lay.q r) (rmask lay X r) *
        (2 * (psize X : ℤ) - hitsM (lay.q r) (rmask lay X r)) := by
    apply mul_le_mul_of_nonneg_left _ he
    have h := hits_sum_le G X r _ hrT
    rw [Layout.hits_eq lay X r] at h
    have hc : ((∑ r' ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), hitsOn G X r' : ℕ) : ℤ) +
        (hitsM (lay.q r) (rmask lay X r) : ℤ) ≤ 2 * (psize X : ℤ) := by exact_mod_cast h
    push_cast at hc
    linarith
  have h3 : ∑ r' ∈ Finset.univ.filter (fun j => j ∉ lay.blk r),
      (if sendsTo G r r' then S.s (psize X) (lay.q r) (rmask lay X r) else 0) ≤
      S.s (psize X) (lay.q r) (rmask lay X r) := by
    rw [← Finset.sum_filter]
    by_cases hq : lay.q r = 0
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.filter (fun j => j ∉ lay.blk r)).filter
          (fun r' => sendsTo G r r')).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact sends_unique lay hone hq (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have hc' : (((Finset.univ.filter (fun j => j ∉ lay.blk r)).filter
          (fun r' => sendsTo G r r')).card : ℤ) ≤ 1 := by exact_mod_cast hc
      calc _ ≤ 1 * S.s (psize X) (lay.q r) (rmask lay X r) := mul_le_mul_of_nonneg_right hc' hs
        _ = _ := one_mul _
    · rw [hs0 hq]; simp
  have h4 : ∑ i ∈ Finset.range 12, S.fee (psize X) (lay.q r) (rmask lay X r) i *
        (lamOf i * roomAt lay X r +
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), credAt lay i X r j) =
      roomAt lay X r * lamSum (S.fee (psize X) (lay.q r) (rmask lay X r)) +
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r),
          ∑ i ∈ Finset.range 12,
            S.fee (psize X) (lay.q r) (rmask lay X r) i * credAt lay i X r j := by
    rw [lamSum_eq, Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ.filter (fun j => j ∉ lay.blk r)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    ring
  have hpay : ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), pay12 lay S P X r j =
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), pay lay S.base P X r j +
        S.e (psize X) (lay.q r) (rmask lay X r) *
          ∑ r' ∈ Finset.univ.filter (fun j => j ∉ lay.blk r), (hitsOn G X r' : ℤ) +
        ∑ r' ∈ Finset.univ.filter (fun j => j ∉ lay.blk r),
          (if sendsTo G r r' then S.s (psize X) (lay.q r) (rmask lay X r) else 0) -
        (if psize X < S.f0 then 0 else
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk r),
            ∑ i ∈ Finset.range 12,
              S.fee (psize X) (lay.q r) (rmask lay X r) i * credAt lay i X r j) := by
    unfold pay12
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    split_ifs <;> simp
  rw [hpay]
  unfold Hrow at h1
  unfold Hrow12 Hsc12
  unfold roomAt at h4 ⊢
  by_cases hf : psize X < S.f0
  · simp only [hf, ↓reduceIte]
    linarith
  · simp only [hf, ↓reduceIte]
    linarith

end DegreeTwo.Count12
