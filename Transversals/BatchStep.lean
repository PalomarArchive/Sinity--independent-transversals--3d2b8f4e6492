module

public import Transversals.SparseAPI

@[expose] public section

/-! A batch of row choices with few conflicts and small loads on target palettes. -/
namespace Transversals.Sparse
open Finset Transversals.Batch
open scoped Classical
noncomputable section
variable {n d t : ℕ} {G : SimpleGraph (V n d)} {L : ℝ} {S : Finset (Fin n)}

namespace Step

abbrev Slot (S : Finset (Fin n)) (t : ℕ) := ↥S × Fin t

variable (G : SimpleGraph (V n d)) (p : Scheme S d t)

def point (a : Slot S t) := pick p a.1 a.2

/-- Neighbors visible among the offered slots are bounded by the total
number of neighbors in the batch. -/
def near (v : V n d) : Finset (Slot S t) :=
  univ.filter fun a => G.Adj v (point p a)

theorem near_le (v : V n d) : (near G p v).card ≤ hits G v S := by
  let N := fun i => ({i} : Finset (Fin n)) ×ˢ nbrs G v i
  calc
    _ ≤ (S.biUnion N).card := by
      apply card_le_card_of_injOn (point p)
      · intro a ha
        exact mem_biUnion.mpr ⟨a.1.val,a.1.property,mem_product.mpr
          ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩⟩⟩
      · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ he
        have hij : i = j := Subtype.ext (congrArg Prod.fst he)
        subst j
        exact Prod.ext rfl ((p i).injective (congrArg Prod.snd he))
    _ ≤ ∑ i ∈ S, (N i).card := card_biUnion_le
    _ = hits G v S := by simp [N,hits]

abbrev Edge := { e : Slot S t × Slot S t //
  e.1.1 ≠ e.2.1 ∧ G.Adj (point p e.1) (point p e.2) }

def support (e : Edge G p) : Finset ↥S := {e.val.1.1,e.val.2.1}

def bad (e : Edge G p) (u : ↥S → Fin t) : Prop :=
  u e.val.1.1 = e.val.1.2 ∧ u e.val.2.1 = e.val.2.2

def available (i : ↥S) : Finset (Fin t × Slot S t) :=
  univ.biUnion fun x => ({x} : Finset (Fin t)) ×ˢ near G p (pick p i x)

theorem available_le (i : ↥S) (hb : ∀ v, (hits G v S : ℝ) ≤ cap d) :
    ((available G p i).card : ℝ) ≤ t * cap d := by
  have he : (available G p i).card ≤ ∑ x, (near G p (pick p i x)).card := by
    apply card_biUnion_le.trans
    simp
  calc
    _ ≤ ((∑ x, (near G p (pick p i x)).card : ℕ) : ℝ) := by exact_mod_cast he
    _ = ∑ x, ((near G p (pick p i x)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _ : Fin t, cap d := sum_le_sum fun x _ =>
      (Nat.cast_le.mpr (near_le G p _)).trans (hb _)
    _ = _ := by simp

theorem incidence_le (i : ↥S) (hb : ∀ v, (hits G v S : ℝ) ≤ cap d) :
    ((univ.filter fun e => i ∈ support G p e).card : ℝ) ≤ 2*(t:ℝ)*cap d := by
  let A := univ.filter fun e : Edge G p => e.val.1.1 = i
  let B := univ.filter fun e : Edge G p => e.val.2.1 = i
  have ha : A.card ≤ (available G p i).card := by
    apply card_le_card_of_injOn (fun e : Edge G p => (e.val.1.2,e.val.2))
    · intro e he
      have hi := (mem_filter.mp he).2
      refine mem_biUnion.mpr ⟨e.val.1.2,mem_univ _,mem_product.mpr
        ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
      rw [← hi]
      exact e.property.2
    · intro e he f hf h
      have hh := Prod.mk.inj h
      exact Subtype.ext (Prod.ext (Prod.ext
        ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hh.1)
        hh.2)
  have hb' : B.card ≤ (available G p i).card := by
    apply card_le_card_of_injOn (fun e : Edge G p => (e.val.2.2,e.val.1))
    · intro e he
      have hi := (mem_filter.mp he).2
      refine mem_biUnion.mpr ⟨e.val.2.2,mem_univ _,mem_product.mpr
        ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
      rw [← hi]
      exact e.property.2.symm
    · intro e he f hf h
      have hh := Prod.mk.inj h
      exact Subtype.ext (Prod.ext hh.2 (Prod.ext
        ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hh.1))
  have hs : (univ.filter fun e => i ∈ support G p e) ⊆ A ∪ B := by
    intro e he
    simpa [A,B,support,eq_comm] using he
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ha hb'))
  have hr : ((univ.filter fun e => i ∈ support G p e).card : ℝ) ≤
      ((available G p i).card : ℝ) + (available G p i).card := by exact_mod_cast hcard
  linarith only [hr, available_le G p i hb]


theorem incidence_budget (i : ↥S) [dec : DecidablePred (fun e => i ∈ support G p e)] (hb : ∀ v, (hits G v S : ℝ) ≤ cap d)
    (ht : 98*(d:ℝ)/100 ≤ t) (htp : (0:ℝ) < t) :
    ((univ.filter fun e => i ∈ support G p e).card : ℝ) * (1/(t:ℝ)^2) ≤ 1/900 := by
  have he : ((univ.filter fun e => i ∈ support G p e).card : ℝ) ≤ 2*(t:ℝ)*cap d := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (incidence_le G p i hb)
    intro e h
    simp only [mem_filter] at h ⊢
    exact h
  apply (mul_le_mul_of_nonneg_right he
    (show (0:ℝ) ≤ 1/(t:ℝ)^2 by positivity)).trans
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0<(t:ℝ)^2)]
  have hcap : 1800 * cap d ≤ t := by norm_num [cap,K]; linarith
  linarith only [mul_le_mul_of_nonneg_left hcap htp.le]

local instance (priority := high) rowEq : DecidableEq ↥S := Classical.typeDecidableEq _

theorem edge_mean [Nonempty (Fin t)] (e : Edge G p) :
    avg (fun u => if bad G p e u then 1 else 0) = 1/(t:ℝ)^2 := by
  let f (z : Slot S t) (u : ↥S → Fin t) : ℝ := if u z.1 = z.2 then 1 else 0
  have single (z : Slot S t) : avg (f z) = 1/(t:ℝ) := by
    have h := avg_product (α := Fin t) ({z.1} : Finset ↥S)
      (fun _ x => if x = z.2 then (1 : ℝ) else 0)
    simp only [prod_singleton] at h
    refine h.trans ?_
    simp [avg]
  have he : (fun u => if bad G p e u then (1:ℝ) else 0) =
      (fun u => f e.val.1 u * f e.val.2 u) := by
    funext u
    simp only [bad,f]
    by_cases h : u e.val.1.1 = e.val.1.2 <;> simp [h]
  rw [he]
  refine (avg_indep {e.val.1.1} (f e.val.1) (f e.val.2) ?_ ?_).trans ?_
  · intro u v h
    simp only [f,h _ (mem_singleton_self _)]
  · intro u v h
    simp only [f,h e.val.2.1 (by simpa using e.property.1.symm)]
  · exact (congrArg₂ (· * ·) (single _) (single _)).trans (by ring)

variable (A : Fin n → Finset (Fin (2*d)))

def costs (r : Fin n) (i : ↥S) (x : Fin t) : ℝ :=
  ((A r).filter fun y => G.Adj (pick p i x) (r,y)).card

theorem costs_le (loc : Local G L) (r : Fin n) (i : ↥S) (x : Fin t) :
    0 ≤ costs G p A r i x ∧ costs G p A r i x ≤ L := by
  refine ⟨Nat.cast_nonneg _, le_trans (Nat.cast_le.mpr (card_le_card ?_)) (loc (pick p i x) r)⟩
  exact fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩

theorem cost_support (hG : ∀ v, (univ.filter (G.Adj v)).card ≤ 2*d) (htu : t ≤ 2*d) (i : ↥S)
    [dec : DecidablePred (fun r => ∃ x, costs G p A r i x ≠ 0)] :
    (univ.filter fun r => ∃ x, costs G p A r i x ≠ 0).card ≤ 8192*d^2 := by
  let rows (x : Fin t) := (univ.filter (G.Adj (pick p i x))).image Prod.fst
  have hr (x) : (rows x).card ≤ 2*d := card_image_le.trans (hG _)
  have hs : (univ.filter fun r => ∃ x, costs G p A r i x ≠ 0) ⊆ univ.biUnion rows := by
    intro r h
    obtain ⟨x,hx⟩ := (mem_filter.mp h).2
    unfold costs at hx
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hx))
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
      ⟨(r,y),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩⟩
  apply le_trans (card_le_card hs)
  apply (card_biUnion_le_card_mul _ rows (2*d) (fun x _ => hr x)).trans
  rw [card_univ,Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_right d htu]

/-- Count the incidences from the target end. There are at most t target
labels, cancelling the t possible choices in each batch row. -/
theorem cost_mean (hA : ∀ i, (A i).card ≤ t)
    (hb : ∀ v, (hits G v S : ℝ) ≤ cap d) (ht : (0:ℝ) < t)
    [Nonempty (Fin t)] (r : Fin n) :
    avg (load (costs G p A r)) ≤ cap d := by
  have he : (∑ i, ∑ x, costs G p A r i x) =
      ∑ y ∈ A r, ((near G p (r,y)).card : ℝ) := by
    calc
      _ = ∑ a : Slot S t, ∑ y ∈ A r, if G.Adj (r,y) (point p a) then (1:ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro x _
        rw [sum_boole]
        unfold costs
        congr 2
        apply filter_congr
        intro y _
        exact G.adj_comm _ _
      _ = _ := by rw [sum_comm]; simp only [sum_boole,near]
  refine (avg_load (costs G p A r)).trans_le ?_
  simp only [avg,Fintype.card_fin,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ ht,he]
  calc
    _ ≤ ∑ _ ∈ A r, cap d := sum_le_sum fun y _ =>
      (Nat.cast_le.mpr (near_le G p _)).trans (hb _)
    _ = ((A r).card:ℝ) * cap d := by simp
    _ ≤ (t:ℝ) * cap d := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hA _))
      (by unfold cap; positivity)
    _ = _ := mul_comm _ _

theorem budget (d : ℕ) : Real.exp h * cap d ≤ d ∧ Real.exp h * cap d + gap*d ≤ loss d := by
  have he : Real.exp h ≤ 200/199 := by
    apply (Real.exp_bound_div_one_sub_of_interval (show 0 ≤ h by norm_num [h])
      (show h < 1 by norm_num [h])).trans
    norm_num [h]
  have he' := mul_le_mul_of_nonneg_right he (show 0 ≤ cap d by unfold cap; positivity)
  norm_num [cap,gap,K,loss] at he' ⊢
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]

end Step

-- Pass the decidability instances explicitly to avoid reducing the entire edge enumeration.
private theorem select_subset (sel : Selection d L) :
  ∀ {ι α κ τ : Type} [Fintype ι] [Fintype α] [Fintype κ] [Fintype τ] [Nonempty α]
    (Bad : κ → (ι → α) → Prop) (supp : κ → Finset ι) (w : τ → ι → α → ℝ)
    (T p : ℝ),
    (0 ≤ p ∧ p ≤ 1/4) →
    (∀ e, (supp e).Nonempty ∧ (supp e).card ≤ 2) →
    (∀ e (u v : ι → α), (∀ i ∈ supp e, u i = v i) → (Bad e u ↔ Bad e v)) →
    (∀ e, avg (fun u => if Bad e u then 1 else 0) ≤ p) →
    (∀ i, ∀ [_dec : DecidablePred (fun e => i ∈ supp e)],
      ((univ.filter fun e => i ∈ supp e).card : ℝ) * p ≤ 1/900) →
    (∀ j i a, 0 ≤ w j i a ∧ w j i a ≤ L) →
    (∀ j, avg (load (w j)) ≤ T) →
    (∀ i, ∀ [_dec : DecidablePred (fun j => ∃ a, w j i a ≠ 0)],
      (univ.filter fun j => ∃ a, w j i a ≠ 0).card ≤ 8192*d^2) →
    ∀ (H : ℝ), Real.exp h * T ≤ d → Real.exp h * T + gap*d ≤ H →
    ∀ (U : Finset (ι → α)), (∀ u, (∀ e, ¬Bad e u) → (∀ j, load (w j) u ≤ H) → u ∈ U) →
    (Fintype.card α * Real.exp (-h)) ^ Fintype.card ι ≤ (U.card : ℝ) := by
  intro ι α κ τ _ _ _ _ _ bad supp w T p hp hs he ha hi hw ht hc H h₁ h₂ U hu
  refine (sel bad supp w T p hp hs he ha (fun i => @hi i _) hw ht (fun i => @hc i _) H h₁ h₂).trans
    (Nat.cast_le.mpr (card_le_card ?_))
  intro u h
  exact hu u (mem_filter.mp h).2.1 (mem_filter.mp h).2.2

/-- Apply the selection bound to the ordered slot conflicts and to target
palette loads. Each surviving assignment gives a safe batch. -/
theorem batch_step (hs : Scale d L) (sel : Selection d L)
    (hG : ∀ v, (univ.filter (G.Adj v)).card ≤ 2*d) (loc : Local G L)
    (ht : 98*(d:ℝ)/100 ≤ t) (htu : t ≤ 2*d)
    (hb : ∀ v, (hits G v S : ℝ) ≤ cap d) : Step G S t := by
  intro p A hA
  have hd : (4096:ℝ) ≤ d := by exact_mod_cast hs.large
  have ht2 : (2:ℝ) ≤ t := by linarith
  have htp : (0:ℝ)<t := by linarith
  have htNat : 0<t := by exact_mod_cast htp
  let : Nonempty (Fin t) := ⟨⟨0,htNat⟩⟩
  have hprob : 0 ≤ 1/(t:ℝ)^2 ∧ 1/(t:ℝ)^2 ≤ 1/4 :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩
  have hsupp (e : Step.Edge G p) :
      (Step.support G p e).Nonempty ∧ (Step.support G p e).card ≤ 2 := by
    exact ⟨⟨_,mem_insert_self _ _⟩, (card_insert_le _ _).trans (by simp)⟩
  have hdepends (e : Step.Edge G p) (u v : ↥S → Fin t)
      (he : ∀ i ∈ Step.support G p e, u i = v i) : Step.bad G p e u ↔ Step.bad G p e v := by
    simp only [Step.bad, he e.val.1.1 (by simp [Step.support]),
      he e.val.2.1 (by simp [Step.support])]
  suffices hh : ((Fintype.card (Fin t) : ℝ) * Real.exp (-h)) ^ Fintype.card ↥S ≤
      ((univ.filter fun u => safeBatch G p A u).card : ℝ) by
    rwa [Fintype.card_fin,Fintype.card_coe] at hh
  refine select_subset sel (Step.bad G p) (Step.support G p) (Step.costs G p A)
    (cap d) (1/(t:ℝ)^2) hprob hsupp hdepends (fun e => (Step.edge_mean G p e).le)
    (fun i dec => @Step.incidence_budget _ _ _ _ G p i dec hb ht htp)
    (Step.costs_le G p A loc) (Step.cost_mean G p A hA hb htp)
    (fun i dec => @Step.cost_support _ _ _ _ G p A hG htu i dec)
    (loss d) (Step.budget d).1 (Step.budget d).2 _ ?_
  intro u hbad hload
  refine mem_filter.mpr ⟨mem_univ _, ?_, hload⟩
  intro i j hne hadj
  exact hbad ⟨((i,u i),(j,u j)),hne,hadj⟩ ⟨rfl,rfl⟩

end
end Transversals.Sparse
