module

public import DegreeTwo.Basic

@[expose] public section

/-! A legal choice on a ring has a single direction. The other bit is free in every row. -/
noncomputable section
open Classical
namespace DegreeTwo

variable {R : Type} {G : Graph R} {σ : Equiv.Perm R}
  {p : R → (Label ≃ Bool × Fin 2)}

/-- The adjacency part of a ring presentation, retaining the chosen cyclic order
and the names of both ports in each row. -/
abbrev RingAdj (G : Graph R) (σ : Equiv.Perm R) (p : R → (Label ≃ Bool × Fin 2)) : Prop :=
  ∀ i j a b, G.adj (i,a) (j,b) ↔
    (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
    (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

theorem ring_legal_iff (hσ : Cyclic σ) (ha : RingAdj G σ p) (x : Choice R) :
    Legal G x ↔ ∀ i j, (p i (x i)).1 = (p j (x j)).1 := by
  constructor
  · intro hx
    have forward (i j : R) (hi : (p i (x i)).1 = true) : (p j (x j)).1 = true := by
      obtain ⟨k, rfl⟩ := hσ i j
      induction k with
      | zero => exact hi
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        generalize hr : (σ^[k]) i = r at ih ⊢
        cases e : (p (σ r) (x (σ r))).1 with
        | false => exact (hx r (σ r) ((ha _ _ _ _).mpr (.inl ⟨rfl, ih, e⟩))).elim
        | true => rfl
    intro i j
    rw [Bool.eq_iff_iff]
    exact ⟨forward i j, forward j i⟩
  · intro h i j hxy
    have he := h i j
    rcases (ha _ _ _ _).mp hxy with ⟨_, hi, hj⟩ | ⟨_, hj, hi⟩ <;>
      simp [hi, hj] at he

/-- Legal assignments, encoded using the direction at one chosen row. -/
def ringEquiv (hσ : Cyclic σ) (ha : RingAdj G σ p) (o : R) :
    {x : Choice R // Legal G x} ≃ Bool × (R → Fin 2) where
  toFun x := ((p o (x.val o)).1, fun i => (p i (x.val i)).2)
  invFun y := ⟨fun i => (p i).symm (y.1, y.2 i), by
    apply (ring_legal_iff hσ ha _).mpr
    intro i j
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (p i).symm ((p o (x.val o)).1, (p i (x.val i)).2) = x.val i
    rw [(ring_legal_iff hσ ha x.val).mp x.property o i]
    simp
  right_inv y := by simp

theorem ring_sharp [Fintype R] (hn : 3 ≤ Fintype.card R) (h : Ring G) : Sharp G := by
  obtain ⟨σ, p, hσ, ha⟩ := h
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card R by omega)
  unfold Sharp count
  rw [Fintype.card_congr (ringEquiv hσ (p := p) (G := G) ha o)]
  simp [Fintype.card_fun, pow_succ, mul_comm]

/-- A prescribed label fixes the common direction and can be used at its row. -/
theorem ring_realizes [Fintype R] (_hn : 3 ≤ Fintype.card R) (h : Ring G) (i : R) (a : Label) :
    ∃ x, Legal G x ∧ x i = a := by
  obtain ⟨σ, p, hσ, ha⟩ := h
  refine ⟨fun j => (p j).symm (p i a), ?_, (p i).symm_apply_apply a⟩
  apply (ring_legal_iff hσ (p := p) (G := G) ha _).mpr
  intro j k
  simp

end DegreeTwo
