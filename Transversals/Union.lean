module

public import Transversals.Bernoulli
public import Transversals.SmallSets
public import Transversals.Rates

@[expose] public section

namespace Transversals

open Finset
open scoped Classical

/-- Sum the weights of a covered set, allowing several witnesses for one point. -/
private theorem cover_weight {α ι : Type} [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (A : Finset α) (C : Finset ι) (event : ι → Finset α)
    (hc : ∀ a ∈ A, ∃ c ∈ C, a ∈ event c) :
    ∑ a ∈ A, w a ≤ ∑ c ∈ C, ∑ a ∈ event c, w a := by
  let f := fun a c => if a ∈ event c then w a else 0
  have hf (a c) : 0 ≤ f a c := by unfold f; split <;> simp [hw]
  calc
    _ ≤ ∑ a ∈ A, ∑ c ∈ C, f a c := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨c,hc,he⟩ := hc a ha
      have h := single_le_sum (f := f a) (fun b _ => hf a b) hc
      simpa only [f,ite_eq_left he] using h
    _ ≤ ∑ a, ∑ c ∈ C, f a c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
        sum_nonneg fun c _ => hf a c
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      simp [f]

private theorem certificate_budget {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (j : ℕ)
    (X : State n d) (hx : X.card ≤ n) :
    (∑ c ∈ (univ : Finset (Finset (Fin n))) ×ˢ (X.powerset ×ˢ
      (univ : Finset (State n d)).filter (fun T => T.card ≤ 2*n)),
      prob d j ^ c.2.2.card * Real.exp (-(rate j * delta j / 2)) ^ n) ≤ err j := by
  obtain ⟨hp,_,hr⟩ := prob_bounds hd j
  have hk : 2 ≤ rate j := by
    unfold rate
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := j)]
  have hsum := small_sets (n := n) hp hk hr
  have herr : err j ≤ 1 := by
    unfold err
    have h : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  simp only [sum_product, sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset,
    Fintype.card_fin, card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← sum_mul]
  calc
    _ ≤ (2:ℝ)^n * (2^n * (((rate j/2)^2 * Real.exp 2)^n *
        Real.exp (-(rate j * delta j / 2)) ^ n)) := by
      have hx' := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hx
      rw [mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine mul_le_mul hx' ?_ ?_ (by positivity)
      · exact mul_le_mul_of_nonneg_right hsum (by positivity)
      · exact mul_nonneg (sum_nonneg fun _ _ => pow_nonneg hp _) (by positivity)
    _ = (4 * (rate j / 2)^2 * Real.exp 2 * Real.exp (-(rate j * delta j / 2)))^n := by
      simp only [← mul_pow]
      congr 1
      ring
    _ ≤ err j ^ n := pow_le_pow_left₀ (by positivity) (stage_error j) _
    _ ≤ err j := pow_le_of_le_one (by unfold err; positivity) herr (by omega)

theorem bad_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (j : ℕ) (X : State n d)
    (hx : X.card ≤ n) (W : Finset (Fin n) → State n d → State n d → State n d)
    (Bad : State n d → Prop) [DecidablePred Bad]
    (hb : ∀ P, Bad P → ∃ (S : Finset (Fin n)) (U T : State n d),
      U ⊆ X ∧ T ⊆ P ∧ T.card ≤ 2*n ∧ delta j * n * d ≤ ((W S U T).card : ℝ) ∧
        Disjoint P (W S U T)) :
    (∑ P ∈ univ.filter Bad, bern (prob d j) P) ≤ err j := by
  obtain ⟨hp,hp1,_⟩ := prob_bounds hd j
  let C := (univ : Finset (Finset (Fin n))) ×ˢ (X.powerset ×ˢ
    (univ : Finset (State n d)).filter (fun T => T.card ≤ 2*n))
  let event := fun c : Finset (Fin n) × State n d × State n d =>
    let D := W c.1 c.2.1 c.2.2
    if delta j * n * d ≤ (D.card : ℝ) then
      univ.filter (fun P => c.2.2 ⊆ P ∧ Disjoint P D) else ∅
  refine (cover_weight _ (bern_nonneg hp hp1) _ C event ?_).trans ?_
  · intro P hP
    obtain ⟨S,U,T,hU,hT,hsize,hD,hdis⟩ := hb P (mem_filter.mp hP).2
    exact ⟨(S,U,T),by simp [C,hU,hsize],by simp [event,hD,hT,hdis]⟩
  · refine le_trans ?_ (certificate_budget hn hd j X hx)
    refine sum_le_sum fun c _ => ?_
    dsimp only [event]
    split
    next h =>
      exact (bern_event hp hp1 _ _).trans
        (mul_le_mul_of_nonneg_left (avoid_prob hd _ h) (pow_nonneg hp _))
    next =>
      rw [sum_empty]
      exact mul_nonneg (pow_nonneg hp _) (by positivity)

end Transversals
