module

public import RingExamples.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Larger rows, and rows made of blocks

`count_of_larger_rows`: a lower bound for all instances with rows of size `s` gives one for
rows of any sizes `|L r| ≥ s`, by averaging over the subsets of `s` labels in each row.

`count_of_blocks`: if the labels are grouped into blocks of `m`, each independent
transversal of the graph of blocks lifts in at least `m ^ |R|` ways.

`larger_rows` and `four_classes` apply both to the bound `2 ^ (n + 1)` for rows of four
labels and maximum degree two, which is a hypothesis here.
-/

@[expose] public section

namespace RingExamples
open Finset

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The graph on the labels chosen by `S`. -/
def restrict (G : SimpleGraph (Σ r, L r)) (S : ∀ r, Finset (L r)) :
    SimpleGraph (Σ r, {a // a ∈ S r}) :=
  G.comap fun v => ⟨v.1, v.2.1⟩

/-- If every choice of `s` labels in each row leaves at least `B` independent transversals,
the whole graph has at least `B * ∏ (|L r| / s)`. -/
theorem count_of_larger_rows (G : SimpleGraph (Σ r, L r)) {s B : ℕ} (hs : 1 ≤ s)
    (hL : ∀ r, s ≤ Fintype.card (L r))
    (H : ∀ S : ∀ r, Finset (L r), (∀ r, (S r).card = s) → B ≤ count (restrict G S)) :
    B * ∏ r, Fintype.card (L r) ≤ s ^ Fintype.card R * count G := by
  classical
  let T : Finset (∀ r, L r) := univ.filter (Independent G)
  have hT : count G = T.card := by
    rw [count, Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp [T]
  let P : Finset (∀ r, Finset (L r)) := Fintype.piFinset fun r => powersetCard s univ
  have hP : P.card = ∏ r, (Fintype.card (L r)).choose s := by
    simp [P, Fintype.card_piFinset, card_powersetCard]
  have hres (S : ∀ r, Finset (L r)) :
      count (restrict G S) = (T.filter fun x => ∀ r, x r ∈ S r).card := by
    rw [count, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun x _ r => (x r).1) ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq, T, mem_filter, mem_univ, true_and]
      exact ⟨fun r t hrt => hx r t hrt, fun r => (x r).2⟩
    · intro x y _ _ h
      exact funext fun r => Subtype.ext (congrFun h r)
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq, T, mem_filter, mem_univ, true_and] at hx
      exact ⟨fun r => ⟨x r, hx.2 r⟩, fun r t hrt => hx.1 r t hrt, rfl⟩
  have hthrough (x : ∀ r, L r) : (P.filter fun S => ∀ r, x r ∈ S r).card =
      ∏ r, (Fintype.card (L r) - 1).choose (s - 1) := by
    have : (P.filter fun S => ∀ r, x r ∈ S r) =
        Fintype.piFinset fun r => (powersetCard s univ).filter fun A => x r ∈ A := by
      ext S
      simp only [P, mem_filter, Fintype.mem_piFinset]
      exact forall_and.symm
    rw [this, Fintype.card_piFinset]
    refine prod_congr rfl fun r _ => ?_
    have : ((powersetCard s univ).filter fun A => x r ∈ A) =
        (powersetCard (s - 1) (univ.erase (x r))).image (insert (x r)) := by
      ext A
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨A.erase (x r), ⟨erase_subset_erase _ (subset_univ _),
          by rw [card_erase_of_mem h2, h1]⟩, insert_erase h2⟩
      · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
        have h3 : x r ∉ A := fun h => absurd (h1 h) (by simp)
        exact ⟨by rw [card_insert_of_notMem h3]; omega, mem_insert_self _ _⟩
    rw [this, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]
    intro A hA A' hA' h
    have h1 : x r ∉ A := fun h => absurd ((mem_powersetCard.mp hA).1 h) (by simp)
    have h2 : x r ∉ A' := fun h => absurd ((mem_powersetCard.mp hA').1 h) (by simp)
    rw [← erase_insert h1, ← erase_insert h2]
    exact congrArg (fun A => A.erase (x r)) h
  have hdouble : ∑ S ∈ P, (T.filter fun x => ∀ r, x r ∈ S r).card =
      T.card * ∏ r, (Fintype.card (L r) - 1).choose (s - 1) := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, hthrough, sum_const, smul_eq_mul]
  have h1 : (∏ r, (Fintype.card (L r)).choose s) * B ≤
      T.card * ∏ r, (Fintype.card (L r) - 1).choose (s - 1) := by
    rw [← hdouble, ← hP, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun S hS => ?_
    rw [← hres]
    exact H S fun r => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hS r)).2
  have h2 (r) : (Fintype.card (L r)).choose s * s =
      Fintype.card (L r) * (Fintype.card (L r) - 1).choose (s - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card (L r) = m + 1 :=
      ⟨Fintype.card (L r) - 1, by have := hL r; omega⟩
    rw [hm]
    exact (Nat.add_one_mul_choose_eq m t).symm
  have h3 : 0 < ∏ r, (Fintype.card (L r) - 1).choose (s - 1) :=
    prod_pos fun r _ => Nat.choose_pos (by have := hL r; omega)
  have h4 : (∏ r, (Fintype.card (L r)).choose s) * s ^ Fintype.card R =
      (∏ r, Fintype.card (L r)) * ∏ r, (Fintype.card (L r) - 1).choose (s - 1) := by
    rw [← prod_mul_distrib, ← prod_congr rfl fun r _ => h2 r, prod_mul_distrib, prod_const,
      card_univ]
  rw [hT]
  refine Nat.le_of_mul_le_mul_right ?_ h3
  calc B * (∏ r, Fintype.card (L r)) * ∏ r, (Fintype.card (L r) - 1).choose (s - 1)
      = ((∏ r, (Fintype.card (L r)).choose s) * B) * s ^ Fintype.card R := by
        rw [mul_assoc, ← h4]
        ring
    _ ≤ (T.card * ∏ r, (Fintype.card (L r) - 1).choose (s - 1)) * s ^ Fintype.card R :=
        Nat.mul_le_mul_right _ h1
    _ = _ := by ring

variable {K : R → Type*} [∀ r, Fintype (K r)]

/-- The graph of blocks: two blocks are adjacent if some of their labels are. -/
def blocks (G : SimpleGraph (Σ r, L r)) (π : ∀ r, L r → K r) : SimpleGraph (Σ r, K r) where
  Adj u v := u ≠ v ∧ ∃ a b, π u.1 a = u.2 ∧ π v.1 b = v.2 ∧ G.Adj ⟨u.1, a⟩ ⟨v.1, b⟩
  symm := ⟨fun _ _ ⟨h, a, b, h1, h2, h3⟩ => ⟨h.symm, b, a, h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [(r : R) → Fintype (K r)] in
/-- If every block has `m` labels, each independent transversal of the graph of blocks
comes from at least `m ^ |R|` independent transversals. -/
theorem count_of_blocks (G : SimpleGraph (Σ r, L r)) (π : ∀ r, L r → K r) {m : ℕ}
    (hm : ∀ r k, {a | π r a = k}.ncard = m) :
    m ^ Fintype.card R * count (blocks G π) ≤ count G := by
  classical
  let e (r) (k : K r) : Fin m ≃ {a // π r a = k} :=
    (finCongr (by rw [← hm r k, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl)).trans
      (Fintype.equivFin {a // π r a = k}).symm
  let A : Set (∀ r, K r) := {y | Independent (blocks G π) y}
  let g (p : (R → Fin m) × (∀ r, K r)) : ∀ r, L r := fun r => (e r (p.2 r) (p.1 r)).1
  have hg (p) (r) : π r (g p r) = p.2 r := (e r (p.2 r) (p.1 r)).2
  have hinj : Function.Injective g := by
    rintro ⟨f, y⟩ ⟨f', y'⟩ h
    have h1 : y = y' := funext fun r => by
      have h2 := hg (f, y) r
      rw [h, hg] at h2
      exact h2.symm
    subst h1
    refine Prod.ext (funext fun r => ?_) rfl
    exact (e r (y r)).injective (Subtype.ext (congrFun h r))
  have hsub : g '' (Set.univ ×ˢ A) ⊆ {x | Independent G x} := by
    rintro _ ⟨⟨f, y⟩, ⟨-, hy⟩, rfl⟩ r s hrs hadj
    refine hy r s hrs ⟨fun h => hrs (congrArg Sigma.fst h), _, _, hg (f, y) r, hg (f, y) s, hadj⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at h1
  exact h1

/-! ### Rows of four labels -/

/-- The sharp bound for maximum degree two: at least `2 ^ (n + 1)` independent transversals
in every graph with `n ≥ 1` rows of four labels. -/
def DegreeTwoBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Σ _ : Fin n, Fin 4),
    (∀ v, crossDegree G v ≤ 2) → 2 ^ (n + 1) ≤ count G

/-- The same bound with rows and labels from any types. -/
theorem DegreeTwoBound.apply (H : DegreeTwoBound) [Nonempty R] (G : SimpleGraph (Σ r, L r))
    (h4 : ∀ r, Fintype.card (L r) = 4) (hd : ∀ v, crossDegree G v ≤ 2) :
    2 ^ (Fintype.card R + 1) ≤ count G := by
  classical
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let l (r : R) : Fin 4 ≃ L r := (finCongr (h4 r).symm).trans (Fintype.equivFin (L r)).symm
  let φ (v : Σ _ : Fin (Fintype.card R), Fin 4) : Σ r, L r := ⟨e v.1, l _ v.2⟩
  have hφ : Function.Injective φ := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    obtain rfl := e.injective h1
    exact congrArg (Sigma.mk i) ((l _).injective (eq_of_heq h2))
  refine (H _ Fintype.card_pos (G.comap φ) fun v => ?_).trans ?_
  · refine le_trans ?_ (hd (φ v))
    refine Set.ncard_le_ncard_of_injOn φ ?_ hφ.injOn (Set.toFinite _)
    rintro u ⟨h1, h2⟩
    exact ⟨fun h => h1 (e.injective h), h2⟩
  · refine Set.ncard_le_ncard_of_injOn
      (fun x r => l r (x (e.symm r))) ?_ ?_ (Set.toFinite _)
    · intro x hx r s hrs hadj
      refine hx (e.symm r) (e.symm s) (fun h => hrs (e.symm.injective h)) ?_
      have h1 (r) : φ ⟨e.symm r, x (e.symm r)⟩ = ⟨r, l r (x (e.symm r))⟩ := by
        have h2 : e (e.symm r) = r := e.apply_symm_apply r
        exact Sigma.ext h2 (by simp only [φ]; rw [h2])
      change G.Adj (φ _) (φ _)
      rw [h1, h1]
      exact hadj
    · intro x _ y _ h
      funext i
      have key (j) (hj : j = i) (h1 : x j = y j) : x i = y i := by
        subst hj
        exact h1
      exact key _ (e.symm_apply_apply i) ((l _).injective (congrFun h (e i)))

/-- Rows of any sizes `|L r| ≥ 4`: at least `2 ^ (n + 1) * ∏ (|L r| / 4)`. -/
theorem larger_rows (H : DegreeTwoBound) [Nonempty R] (G : SimpleGraph (Σ r, L r))
    (hL : ∀ r, 4 ≤ Fintype.card (L r)) (hd : ∀ v, crossDegree G v ≤ 2) :
    2 ^ (Fintype.card R + 1) * ∏ r, Fintype.card (L r) ≤ 4 ^ Fintype.card R * count G := by
  classical
  refine count_of_larger_rows G (by norm_num) hL fun S hS =>
    H.apply _ (fun r => by rw [Fintype.card_coe, hS]) fun v => ?_
  refine le_trans ?_ (hd ⟨v.1, v.2.1⟩)
  refine Set.ncard_le_ncard_of_injOn (fun u => ⟨u.1, u.2.1⟩) (fun u hu => hu) ?_ (Set.toFinite _)
  rintro ⟨i, a⟩ _ ⟨j, b⟩ _ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  subst h1
  exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq h2))

/-- Rows of `4 * m` labels in four classes of `m`, each class joined to at most two classes
of other rows: with `d = 2 * m` there are at least `2 * d ^ n` independent transversals. -/
theorem four_classes (H : DegreeTwoBound) [Nonempty R] (G : SimpleGraph (Σ r, L r)) {m : ℕ}
    (π : ∀ r, L r → Fin 4) (hm : ∀ r k, {a | π r a = k}.ncard = m)
    (hd : ∀ v, crossDegree (blocks G π) v ≤ 2) :
    2 * (2 * m) ^ Fintype.card R ≤ count G := by
  refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_left _
    (H.apply (blocks G π) (fun _ => Fintype.card_fin 4) hd)).trans (count_of_blocks G π hm))
  rw [mul_pow, pow_succ]
  ring

end RingExamples
