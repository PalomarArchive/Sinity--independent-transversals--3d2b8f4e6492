module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A product inequality for independent coins that may abstain. -/

namespace Transversals
open Finset
noncomputable section

variable {ι : Type*} [LinearOrder ι]

/-- The product over the unordered pairs, using the order to choose representatives. -/
def pairProduct (s : Finset ι) (f : ι → ι → ℝ) : ℝ :=
  ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), f i j

theorem pairProduct_insert (s : Finset ι) (f : ι → ι → ℝ) (hf : ∀ i j, f i j = f j i)
    {i : ι} (hi : i ∉ s) :
    pairProduct (insert i s) f = (∏ j ∈ s, f i j) * pairProduct s f := by
  unfold pairProduct
  simp only [prod_filter, prod_insert hi, lt_irrefl, ite_false, one_mul, prod_mul_distrib]
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => hi (e.symm ▸ hj)) with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le, hf j i]

def coinPairs (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  pairProduct s fun i j => 1 - a i * b j - b i * a j

theorem coins_insert (s : Finset ι) (a b : ι → ℝ) {i : ι} (hi : i ∉ s) :
    coinPairs (insert i s) a b =
      (∏ j ∈ s, (1 - a i * b j - b i * a j)) * coinPairs s a b :=
  pairProduct_insert s (fun i j => 1 - a i * b j - b i * a j) (by intros; ring) hi

namespace Coins

private def Good (x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1

private lemma nonneg {x y u v : ℝ} (h : Good x y) (g : Good u v) :
    0 ≤ 1 - x * v - y * u := by
  have hx := mul_le_of_le_one_right h.1 (show v ≤ 1 by linarith [g.1, g.2.2])
  have hy := mul_le_of_le_one_right h.2.1 (show u ≤ 1 by linarith [g.2.1, g.2.2])
  linarith [h.2.2]

private lemma scale {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ha' : A ≤ 1) (hb' : B ≤ 1) :
    ∃ u v : ℝ, Good u v ∧ min 1 (A + B) * (1 - u) = A ∧ min 1 (A + B) * (1 - v) = B := by
  let c := min 1 (A + B)
  have hc : 0 ≤ c := le_min zero_le_one (add_nonneg ha hb)
  have ac : A ≤ c := le_min ha' (le_add_of_nonneg_right hb)
  have bc : B ≤ c := le_min hb' (le_add_of_nonneg_left ha)
  change ∃ u v : ℝ, Good u v ∧ c * (1 - u) = A ∧ c * (1 - v) = B
  rcases hc.eq_or_lt with h | h
  · refine ⟨0, 0, ⟨le_rfl, le_rfl, by norm_num⟩, ?_, ?_⟩ <;> linarith
  have hA : c * (1 - (1 - A / c)) = A := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ h.ne']
  have hB : c * (1 - (1 - B / c)) = B := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ h.ne']
  refine ⟨1 - A / c, 1 - B / c, ⟨?_, ?_, ?_⟩, hA, hB⟩
  · exact sub_nonneg.mpr ((div_le_one h).mpr ac)
  · exact sub_nonneg.mpr ((div_le_one h).mpr bc)
  · apply le_of_mul_le_mul_left _ h
    linarith [show c ≤ A + B from min_le_right _ _]

/-- A pair with aligned biases can be replaced by one coin, paying scale c. -/
private lemma contract {x y z w : ℝ} (h : Good x y) (g : Good z w)
    (bias : 0 ≤ (x - y) * (z - w)) :
    ∃ u v c : ℝ, Good u v ∧ 0 ≤ c ∧ 1 - x*w - y*z ≤ c ∧
      c * (1-u) = (1-x)*(1-z) ∧ c * (1-v) = (1-y)*(1-w) ∧
      ∀ a b : ℝ, Good a b →
        (1 - x*b - y*a)*(1 - z*b - w*a) ≤ 1 - u*b - v*a := by
  have hx : 0 ≤ 1-x := by linarith [h.2.1, h.2.2]
  have hy : 0 ≤ 1-y := by linarith [h.1, h.2.2]
  have hz : 0 ≤ 1-z := by linarith [g.2.1, g.2.2]
  have hw : 0 ≤ 1-w := by linarith [g.1, g.2.2]
  let c := min 1 ((1-x)*(1-z)+(1-y)*(1-w))
  obtain ⟨u,v,huv,hA,hB⟩ := scale (mul_nonneg hx hz) (mul_nonneg hy hw)
    ((mul_le_of_le_one_right hx (sub_le_self _ g.1)).trans (sub_le_self _ h.1))
    ((mul_le_of_le_one_right hy (sub_le_self _ g.2.1)).trans (sub_le_self _ h.2.1))
  have hd : 1 - x*w - y*z ≤ c := by
    apply le_min
    · linarith [mul_nonneg h.1 g.2.1, mul_nonneg h.2.1 g.1]
    · linarith [mul_nonneg (sub_nonneg.mpr h.2.2) (sub_nonneg.mpr g.2.2)]
  refine ⟨u,v,c,huv, (nonneg h g).trans hd, hd, hA, hB, ?_⟩
  intro a b hab
  have hc : c ≤ 1 := min_le_left _ _
  have hu : (1-x)*(1-z) ≤ 1-u := hA.ge.trans
    (mul_le_of_le_one_left (by linarith [huv.2.1, huv.2.2]) hc)
  have hv : (1-y)*(1-w) ≤ 1-v := hB.ge.trans
    (mul_le_of_le_one_left (by linarith [huv.1, huv.2.2]) hc)
  have h₁ := mul_nonneg (mul_nonneg hab.1 hab.2.1) bias
  have h₂ := mul_nonneg (sub_nonneg.mpr hab.2.2)
    (add_nonneg (mul_nonneg hab.2.1 (mul_nonneg h.1 g.1))
      (mul_nonneg hab.1 (mul_nonneg h.2.1 g.2.1)))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hu hab.2.1,
    mul_le_mul_of_nonneg_left hv hab.1]

omit [LinearOrder ι] in
/-- Among three biases, two weakly agree in sign. -/
private lemma aligned (s : Finset ι) (h : 2 < s.card) (d : ι → ℝ) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 0 ≤ d i * d j := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp h
  rcases le_total 0 (d i) with u | u
  · rcases le_total 0 (d j) with v | v
    · exact ⟨i,hi,j,hj,hij,mul_nonneg u v⟩
    rcases le_total 0 (d k) with w | w
    · exact ⟨i,hi,k,hk,hik,mul_nonneg u w⟩
    · exact ⟨j,hj,k,hk,hjk,mul_nonneg_of_nonpos_of_nonpos v w⟩
  · rcases le_total (d j) 0 with v | v
    · exact ⟨i,hi,j,hj,hij,mul_nonneg_of_nonpos_of_nonpos u v⟩
    rcases le_total (d k) 0 with w | w
    · exact ⟨i,hi,k,hk,hik,mul_nonneg_of_nonpos_of_nonpos u w⟩
    · exact ⟨j,hj,k,hk,hjk,mul_nonneg v w⟩

private def Bound (s : Finset ι) : Prop :=
  ∀ a b : ι → ℝ, (∀ i ∈ s, Good (a i) (b i)) →
    coinPairs s a b ≤ (∏ i ∈ s, (1 - a i)) + ∏ i ∈ s, (1 - b i)

/-- Apply the inductive bound with one distinguished coin replaced. -/
private lemma replaceCoin (s : Finset ι) (a b : ι → ℝ) {i : ι} (hi : i ∉ s)
    (hs : ∀ k ∈ s, Good (a k) (b k)) (ih : Bound (insert i s))
    {u v : ℝ} (h : Good u v) :
    (∏ k ∈ s, (1-u*b k-v*a k)) * coinPairs s a b ≤
      (1-u) * (∏ k ∈ s, (1-a k)) + (1-v) * ∏ k ∈ s, (1-b k) := by
  let A := fun k => if k = i then u else a k
  let B := fun k => if k = i then v else b k
  have hA (k) (hk : k ∈ s) : A k = a k := ite_eq_right (ne_of_mem_of_not_mem hk hi)
  have hB (k) (hk : k ∈ s) : B k = b k := ite_eq_right (ne_of_mem_of_not_mem hk hi)
  have hg : ∀ k ∈ insert i s, Good (A k) (B k) := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simpa [A,B] using h
    · rw [hA k hk, hB k hk]
      exact hs k hk
  have eq : coinPairs s A B = coinPairs s a b := by
    refine prod_congr rfl fun j hj => prod_congr rfl fun k hk => ?_
    have hk' := (mem_filter.mp hk).1
    simp only [hA j hj, hB j hj, hA k hk', hB k hk']
  have H := ih A B hg
  rw [coins_insert s A B hi, eq, prod_insert hi, prod_insert hi,
    show A i = u from ite_eq_left rfl, show B i = v from ite_eq_left rfl] at H
  simpa +contextual only [hA, hB] using H

private lemma step (s : Finset ι) (a b : ι → ℝ) {i j : ι}
    (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j)
    (hs : ∀ k ∈ s, Good (a k) (b k)) (gi : Good (a i) (b i)) (gj : Good (a j) (b j))
    (bias : 0 ≤ (a i - b i) * (a j - b j)) (ih : Bound (insert i s)) :
    coinPairs (insert i (insert j s)) a b ≤
      (∏ k ∈ insert i (insert j s), (1-a k)) + ∏ k ∈ insert i (insert j s), (1-b k) := by
  obtain ⟨u,v,c,hg,hc,hd,hA,hB,hk⟩ := contract gi gj bias
  have hn : 0 ≤ coinPairs s a b := by
    refine prod_nonneg fun k k' => prod_nonneg fun l l' => ?_
    exact nonneg (hs k k') (hs l (mem_filter.mp l').1)
  have hp : (∏ k ∈ s, (1-a i*b k-b i*a k)*(1-a j*b k-b j*a k)) ≤
      ∏ k ∈ s, (1-u*b k-v*a k) := by
    apply prod_le_prod₀
    · exact fun k k' => mul_nonneg (nonneg gi (hs k k')) (nonneg gj (hs k k'))
    · exact fun k k' => hk _ _ (hs k k')
  have hij : i ∉ insert j s := by simp [hne,hi]
  rw [coins_insert _ _ _ hij, coins_insert _ _ _ hj, prod_insert hj,
      prod_insert hij, prod_insert hij, prod_insert hj, prod_insert hj]
  rw [prod_mul_distrib] at hp
  calc
    _ = (1-a i*b j-b i*a j) *
        (((∏ k ∈ s, (1-a i*b k-b i*a k)) * ∏ k ∈ s, (1-a j*b k-b j*a k)) *
          coinPairs s a b) := by ring
    _ ≤ c * ((∏ k ∈ s, (1-u*b k-v*a k)) * coinPairs s a b) := by
      exact mul_le_mul hd (mul_le_mul_of_nonneg_right hp hn)
        (mul_nonneg (mul_nonneg (prod_nonneg fun k k' => nonneg gi (hs k k'))
          (prod_nonneg fun k k' => nonneg gj (hs k k'))) hn) hc
    _ ≤ c * ((1-u) * (∏ k ∈ s, (1-a k)) + (1-v) * ∏ k ∈ s, (1-b k)) :=
      mul_le_mul_of_nonneg_left (replaceCoin s a b hi hs ih hg) hc
    _ = _ := by rw [mul_add, ← mul_assoc, hA, ← mul_assoc c, hB]; ring

private theorem bound (s : Finset ι) : Bound s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a b g
    by_cases h : 2 < s.card
    · obtain ⟨i,hi,j,hj,hne,hbias⟩ := aligned s h (fun i => a i - b i)
      let t := (s.erase j).erase i
      have hit : i ∉ t := notMem_erase _ _
      have hjt : j ∉ t := fun h => notMem_erase _ _ (mem_of_mem_erase h)
      have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hne,hi⟩
      have he : insert i t = s.erase j := insert_erase hi'
      have ht : insert i (insert j t) = s := by rw [insert_comm, he, insert_erase hj]
      have gt : ∀ k ∈ t, Good (a k) (b k) :=
        fun k hk => g k (mem_of_mem_erase (mem_of_mem_erase hk))
      have ind : Bound (insert i t) := he.symm ▸ ih _ (erase_ssubset hj)
      simpa only [ht] using step t a b hit hjt hne gt (g i hi) (g j hj) hbias ind
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h0 | h1 | h2
    · rw [card_eq_zero.mp h0]
      simp [coinPairs, pairProduct]
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
      have gi := g i (mem_singleton_self _)
      simp [coinPairs, pairProduct, prod_filter]
      linarith [gi.2.2]
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
      have gi := g i (by simp)
      have gj := g j (by simp)
      have h' : i ∉ ({j} : Finset ι) := by simpa
      rw [coins_insert _ _ _ h', prod_insert h', prod_insert h']
      simp [coinPairs, pairProduct, prod_filter]
      linarith only [mul_nonneg (sub_nonneg.mpr gi.2.2) (sub_nonneg.mpr gj.2.2)]

end Coins

/-- The product of all pairwise nonconflict factors is bounded by the sum of
the probabilities of seeing no first outcome and seeing no second outcome. -/
theorem coins (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, a i + b i ≤ 1) :
    (∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (1 - a i * b j - b i * a j)) ≤
      (∏ i ∈ s, (1 - a i)) + ∏ i ∈ s, (1 - b i) :=
  Coins.bound s a b fun i hi => ⟨ha i hi, hb i hi, hab i hi⟩

end
end Transversals
