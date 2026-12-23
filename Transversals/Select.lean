module

public import Transversals.SparseAPI

@[expose] public section

/-! Selection by simultaneous avoidance of conflicts and excessive loads. -/

namespace Transversals.Sparse
open Finset Transversals.Batch
open scoped Classical
noncomputable section

private theorem budget_prod {κ : Type} (A : Finset κ) (x : κ → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1) :
    1 - ∑ e ∈ A, x e ≤ ∏ e ∈ A, (1 - x e) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ih =>
    rw [sum_insert he, prod_insert he]
    have hn := sum_nonneg (s := A) (fun j _ => (hx j).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx e).2.le))
    linarith only [mul_nonneg (hx e).1 hn]

private theorem small_exp : Real.exp (-h) ≤ 1 - 1/300 := by
  have ht := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    (show |-h| ≤ 1 by norm_num [h]))
  unfold h at *
  linarith only [ht]

private theorem tune : 1 * (Real.exp tilt - 1 - tilt) ≤ gap * tilt / 2 := by
  rw [one_mul]
  refine ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    (show |tilt| ≤ 1 by norm_num [tilt, gap, K]))).trans ?_
  norm_num [tilt, gap, K]

private theorem load_cost {d m : ℕ} (hd : 4096 ≤ d) (hm : m ≤ 8192*d^2) :
    (m : ℝ) * (1 / (d:ℝ)^4) ≤ 1/900 := by
  have hd' : (4096 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have hm' : (m : ℝ) ≤ 8192*(d:ℝ)^2 := by exact_mod_cast hm
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hs : 8192 * (900:ℝ) ≤ (d:ℝ)^2 := by
    nlinarith only [hd', sq_nonneg ((d:ℝ) - 4096)]
  linarith only [hm', mul_le_mul_of_nonneg_right hs (sq_nonneg (d:ℝ))]

/-- From conditional tests to a count. Events with empty support carry zero weight. -/
private theorem count_avoid {ι α κ : Type} [Fintype ι] [Fintype α] [Nonempty α] [Fintype κ]
    (B : κ → (ι → α) → Prop) (U : κ → Finset ι) (x : κ → ℝ)
    (hu : ∀ e (u v : ι → α), (∀ i ∈ U e, u i = v i) → (B e u ↔ B e v))
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1) (hzero : ∀ e, ¬(U e).Nonempty → x e = 0)
    (hsum : ∀ i, ∑ e ∈ univ.filter (fun e => i ∈ U e), x e ≤ 1/300)
    (test : ∀ S e, e ∉ S → Control B S h →
      safeAvg B S (fun w => if B e w then 1 else 0) ≤
        x e * safeAvg B S (fun _ => 1)) :
    (Fintype.card α * Real.exp (-h)) ^ Fintype.card ι ≤
      ((univ.filter fun u => ∀ e, ¬ B e u).card : ℝ) := by
  have budget (i : ι) : Real.exp (-h) ≤ ∏ e ∈ univ.filter (fun e => i ∈ U e), (1-x e) :=
    small_exp.trans ((sub_le_sub_left (hsum i) 1).trans (budget_prod _ x hx))
  let A := univ.filter fun e => (U e).Nonempty
  have hA : (∏ e ∈ A, (1 - x e)) = ∏ e, (1 - x e) := by
    apply prod_subset (subset_univ A)
    intro e _ he
    have hz := hzero e fun hn => he (mem_filter.mpr ⟨mem_univ e, hn⟩)
    rw [hz, sub_zero]
  have ha := support_budget U x h hx budget univ A (by
    intro e he
    obtain ⟨i, hi⟩ := (mem_filter.mp he).2
    exact ⟨i, mem_univ _, hi⟩)
  rw [hA, card_univ] at ha
  have hb := ha.trans (avoidance_bound B U x h hu hx budget test)
  have hcard : (0 : ℝ) < Fintype.card (ι → α) := by positivity
  simp only [safeAvg, avg, mem_univ, forall_const, sum_boole] at hb
  have hh := (le_div_iff₀ hcard).mp hb
  rw [Fintype.card_fun, Nat.cast_pow, mul_comm, ← neg_mul, mul_comm (-h),
    Real.exp_natCast_mul, ← mul_pow] at hh
  exact hh

private theorem exp_two {n : ℕ} (hn : n ≤ 2) : Real.exp (h * n) ≤ 2 := by
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show (n:ℝ) ≤ 2 by exact_mod_cast hn) (show 0 ≤ h by norm_num [h]))).trans ?_
  have ht := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    (show |h * 2| ≤ 1 by norm_num [h]))
  unfold h at *
  linarith only [ht]

private theorem zero_off {ι α : Type} (w : ι → α → ℝ) (i : ι)
    (hi : ¬ ∃ a, w i a ≠ 0) (a : α) : w i a = 0 :=
  by_contra fun hn => hi ⟨a, hn⟩

/-- Select assignments avoiding both binary conflicts and excessive loads. -/
theorem selection {d : ℕ} {L : ℝ} (hs : Scale d L) : Selection d L := by
  intro ι α κ τ _ _ _ _ _ Bad supp w T p hp hsupp hdep hrisk hfreq hw havg hdeg H hT hH
  let W := fun j => univ.filter fun i => ∃ a, w j i a ≠ 0
  let B : κ ⊕ τ → (ι → α) → Prop := Sum.elim Bad (fun j u => H < load (w j) u)
  let U : κ ⊕ τ → Finset ι := Sum.elim supp W
  let x : κ ⊕ τ → ℝ := Sum.elim (fun _ => 2*p)
    (fun j => if (W j).Nonempty then 1/(d:ℝ)^4 else 0)
  have hd : (4096 : ℝ) ≤ d := by exact_mod_cast hs.large
  have hu : ∀ e (u v : ι → α), (∀ i ∈ U e, u i = v i) → (B e u ↔ B e v) := by
    rintro (e | j) u v huv
    · exact hdep e u v huv
    · have hh : load (w j) u = load (w j) v := by
        apply sum_congr rfl
        intro i _
        by_cases hi : ∃ a, w j i a ≠ 0
        · rw [huv i (mem_filter.mpr ⟨mem_univ i, hi⟩)]
        · rw [zero_off (w j) i hi, zero_off (w j) i hi]
      change H < load (w j) u ↔ H < load (w j) v
      rw [hh]
  have hx : ∀ e, 0 ≤ x e ∧ x e < 1 := by
    rintro (e | j)
    · change 0 ≤ 2*p ∧ 2*p < 1
      constructor <;> linarith [hp.1, hp.2]
    · simp only [x, Sum.elim_inr]
      split
      · have hh : 1 < (d:ℝ)^4 := one_lt_pow₀ (by linarith) (by decide)
        exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by rwa [one_mul])⟩
      · exact ⟨le_rfl, zero_lt_one⟩
  have hz : ∀ e, ¬ (U e).Nonempty → x e = 0 := by
    rintro (e | j) hn
    · exact (hn (hsupp e).1).elim
    · exact ite_eq_right hn
  have hsum : ∀ i, ∑ e ∈ univ.filter (fun e => i ∈ U e), x e ≤ 1/300 := by
    intro i
    rw [sum_filter, Fintype.sum_sum_type]
    change (∑ e, if i ∈ supp e then 2*p else 0) +
      (∑ j, if i ∈ W j then (if (W j).Nonempty then 1/(d:ℝ)^4 else 0) else 0) ≤ 1/300
    rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul]
    have hb : ∑ j ∈ univ.filter (fun j => i ∈ W j),
        (if (W j).Nonempty then 1 / (d:ℝ)^4 else 0) ≤ 1/900 := by
      rw [sum_congr (s₂ := univ.filter (fun j => i ∈ W j)) (g := fun _ => 1/(d:ℝ)^4)
        rfl (fun j hj => ite_eq_left (show (W j).Nonempty from ⟨i,(mem_filter.mp hj).2⟩)),
        sum_const, nsmul_eq_mul]
      apply load_cost hs.large
      simpa [W] using hdeg i
    linarith only [hb, hfreq i]
  have test : ∀ S e, e ∉ S → Control B S h →
      safeAvg B S (fun u => if B e u then 1 else 0) ≤
        x e * safeAvg B S (fun _ => 1) := by
    rintro S (e | j) _ hc
    · have hm := hc (supp e) (fun u => if Bad e u then 1 else 0)
        (fun u => by split <;> simp) (by
          intro u v huv
          simp only [hdep e u v huv])
      apply hm.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (exp_two (hsupp e).2) (hrisk e)
          (avg_nonneg fun u => by split <;> simp) (by norm_num))
        (safeAvg_nonneg _ _ fun _ => zero_le_one)
    · have hmean := mul_le_mul_of_nonneg_left (havg j) (Real.exp_pos h).le
      by_cases hj : (W j).Nonempty
      · have hm := hc.load_margin (Sum.inr j) (w j) hs.pos (hw j)
          (show (0:ℝ) ≤ d by positivity) (show 0 ≤ tilt by norm_num [tilt,gap,K])
          (T := H) (fun _ hbad => hbad)
          (show Real.exp h * avg (load (w j)) ≤ 1*d by rw [one_mul]; exact hmean.trans hT)
          ((add_le_add_left hmean (gap*d)).trans hH) tune
        simp only [x, Sum.elim_inr, ite_eq_left hj]
        exact hm.trans (mul_le_mul_of_nonneg_right hs.tail
          (safeAvg_nonneg _ _ fun _ => zero_le_one))
      · have hn : 0 ≤ Real.exp h * avg (load (w j)) :=
          mul_nonneg (Real.exp_pos _).le (avg_nonneg fun u => sum_nonneg
            (fun i _ => (hw j i (u i)).1))
        have hH0 : 0 ≤ H := (add_nonneg (hn.trans hmean)
          (show 0 ≤ gap*d by unfold gap; positivity)).trans hH
        have hz' (u : ι → α) : load (w j) u = 0 := by
          apply sum_eq_zero
          intro i _
          exact zero_off (w j) i (fun hi => hj ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩) _
        simp [B, x, hj, hz', not_lt.mpr hH0, safeAvg]
  have hc := count_avoid B U x hu hx hz hsum test
  simpa [B, Sum.forall, not_lt] using hc

end
end Transversals.Sparse
