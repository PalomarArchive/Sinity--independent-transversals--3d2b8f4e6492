module

public import DegreeTwo.Ring
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Uniform label marginals

In a ring, and in every graph on one or two rows attaining the bound, each label occurs in a
quarter of the independent transversals.
-/

noncomputable section
open Classical
namespace DegreeTwo.Equality

variable {R : Type} [Fintype R]

/-- The independent transversals through the label `v`. -/
def through (G : Graph R) (v : Vertex R) : Finset (Choice R) :=
  Finset.univ.filter fun x => Legal G x ∧ x v.1 = v.2

/-- Every label occurs in a quarter of the independent transversals. -/
def Uniform (G : Graph R) : Prop := ∀ v, 4 * (through G v).card = count G

/-- (Stated for every instance: on the rows left after a deletion they differ syntactically.) -/
theorem count_eq_card (G : Graph R) [Fintype (Choice R)] [DecidablePred fun x => Legal G x] :
    count G = (Finset.univ.filter fun x : Choice R => Legal G x).card := by
  unfold count
  rw [Fintype.card_subtype]

theorem through_card (G : Graph R) (v : Vertex R) [Fintype (Choice R)]
    [DecidablePred fun x : Choice R => Legal G x ∧ x v.1 = v.2] :
    (Finset.univ.filter fun x : Choice R => Legal G x ∧ x v.1 = v.2).card = (through G v).card := by
  unfold through
  congr!

theorem count_eq_sum_through (G : Graph R) (r : R) : count G = ∑ b, (through G (r, b)).card := by
  rw [count_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun x : Choice R => x r)
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]
  rfl

theorem uniform_of_const {G : Graph R}
    (h : ∀ r b b', (through G (r, b)).card = (through G (r, b')).card) : Uniform G := by
  rintro ⟨r, b⟩
  rw [count_eq_sum_through G r, Finset.sum_congr rfl (fun b' _ => h r b' b)]
  simp

/-! ## Rings -/

/-- Exchange the two directions if `δ`, and shift the free bit by `ε`. -/
def shift (δ : Bool) (ε : Fin 2) : Equiv.Perm (Bool × Fin 2) :=
  Equiv.prodCongr (if δ then Equiv.boolNot else Equiv.refl _) (Equiv.addRight ε)

theorem exists_shift : ∀ q q' : Bool × Fin 2, ∃ δ ε, shift δ ε q = q' := by decide

theorem shift_fst : ∀ (δ : Bool) (ε : Fin 2) (q q' : Bool × Fin 2),
    (shift δ ε q).1 = (shift δ ε q').1 ↔ q.1 = q'.1 := by decide

theorem ring_uniform {G : Graph R} {σ : Equiv.Perm R} {p : R → (Label ≃ Bool × Fin 2)}
    (hσ : Cyclic σ) (ha : RingAdj G σ p) : Uniform G := by
  apply uniform_of_const
  intro r b b'
  obtain ⟨δ, ε, hs⟩ := exists_shift (p r b) (p r b')
  let e : Choice R ≃ Choice R :=
    Equiv.piCongrRight fun i => (p i).trans ((shift δ ε).trans (p i).symm)
  have he : ∀ x i, p i (e x i) = shift δ ε (p i (x i)) := by
    intro x i
    simp [e]
  apply Finset.card_equiv e
  intro x
  simp only [through, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ring_legal_iff hσ ha, ring_legal_iff hσ ha]
  simp only [he, shift_fst]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply (p r).injective
    rw [he, h, hs]
  · intro h
    have h' := he x r
    rw [h, ← hs] at h'
    exact (p r).injective ((shift δ ε).injective h').symm

/-- The number of independent transversals of a ring presentation, for any positive number of
rows. -/
theorem ring_count {G : Graph R} {σ : Equiv.Perm R} {p : R → (Label ≃ Bool × Fin 2)}
    (hσ : Cyclic σ) (ha : RingAdj G σ p) (o : R) : count G = 2 ^ (Fintype.card R + 1) := by
  unfold count
  rw [Fintype.card_congr (ringEquiv hσ (p := p) (G := G) ha o)]
  simp [pow_succ, mul_comm]

/-! ## One and two rows -/

theorem uniform_one (G : Graph R) (h : Fintype.card R = 1) : Uniform G := by
  have hsub : ∀ a b : R, a = b := fun a b => Fintype.card_le_one_iff.mp (by omega) a b
  have hl : ∀ x, Legal G x := fun x i j e => G.cross e (hsub i j)
  apply uniform_of_const
  intro r b b'
  apply Finset.card_equiv (Equiv.piCongrRight fun _ => Equiv.swap b b')
  intro x
  simp only [through, Finset.mem_filter, Finset.mem_univ, true_and, hl]
  constructor
  · intro h
    simp [h]
  · intro h
    have : Equiv.swap b b' (x r) = b' := h
    exact (Equiv.swap b b').injective (this.trans (Equiv.swap_apply_left b b').symm)

theorem two_le_through (G : Graph R) (h : Fintype.card R = 2) (v : Vertex R) :
    2 ≤ (through G v).card := by
  obtain ⟨r, b⟩ := v
  obtain ⟨s, hs⟩ : ∃ s, s ≠ r := Fintype.exists_ne_of_one_lt_card (by omega) r
  have hall : ∀ t, t = r ∨ t = s := by
    intro t
    by_contra hc
    push Not at hc
    have : ({t, r, s} : Finset R).card ≤ 2 := h ▸ Finset.card_le_univ _
    rw [Finset.card_eq_three.mpr ⟨t, r, s, hc.1, hc.2, hs.symm, rfl⟩] at this
    omega
  let A : Finset Label := Finset.univ.filter fun c => G.adj (r, b) (s, c)
  have hA : A.card ≤ 2 := by
    refine le_trans ?_ (G.cap (r, b))
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c => (s, c)) _ _ (Set.toFinite _)
    · intro c hc
      simpa [A] using hc
    · intro c _ c' _ e
      exact congrArg Prod.snd e
  have hB : 2 ≤ Aᶜ.card := by
    rw [Finset.card_compl]
    simp only [Label, Fintype.card_fin]
    omega
  refine le_trans hB ?_
  apply Finset.card_le_card_of_injOn (fun c => Function.update (fun _ => b) s c)
  · intro c hc
    have hc' : ¬ G.adj (r, b) (s, c) := by simpa [A] using hc
    simp only [through, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    refine ⟨?_, by simp [Function.update_of_ne hs.symm]⟩
    intro i j e
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · exact G.cross e rfl
    · rw [Function.update_self, Function.update_of_ne hs.symm] at e
      exact hc' e
    · rw [Function.update_self, Function.update_of_ne hs.symm] at e
      exact hc' (G.symm e)
    · exact G.cross e rfl
  · intro c _ c' _ e
    have := congrFun e s
    simpa using this

theorem uniform_two (G : Graph R) (h : Fintype.card R = 2) (hs : Sharp G) : Uniform G := by
  rintro ⟨r, b⟩
  have hsum := count_eq_sum_through G r
  have hc : count G = 8 := by
    unfold Sharp at hs
    rw [hs, h]
    norm_num
  have h2 := fun b => two_le_through G h (r, b)
  rw [hc] at hsum ⊢
  rw [Fin.sum_univ_four] at hsum
  have h0 := h2 0
  have h1 := h2 1
  have h3 := h2 2
  have h4 := h2 3
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

end DegreeTwo.Equality
