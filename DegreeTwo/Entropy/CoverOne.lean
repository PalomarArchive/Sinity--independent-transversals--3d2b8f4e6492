module

public import DegreeTwo.Entropy.CoverBridge
public import DegreeTwo.Entropy.CoverWing

@[expose] public section

/-! # The finite inequalities for the groups with one root -/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

theorem four : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

/-- The field `one` of `Layout.Finite`. -/
theorem one_ok (hC : KernelCerts reps rootReps) (hL : L.Good) : ∀ v ∈ L.single,
    GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x v := by
  intro v hv
  have hv := (mem_filter.mp hv).2
  by_cases hq : qtype G v.1 = 0
  · by_cases hb : ∃ A, qtype G A = 2 ∧ role G A = 1 ∧ L.br A = v
    · obtain ⟨A, h2, h1, rfl⟩ := hb
      exact one_bridge hC hL h2 h1
    · exact one_ordinary hC hL hv hq fun A h2 h1 h => hb ⟨A, h2, h1, h⟩
  obtain ⟨k, hk⟩ : ∃ k, v = L.lab v.1 k :=
    ⟨(L.σ v.1).symm v.2, Prod.ext rfl (Equiv.apply_symm_apply _ _).symm⟩
  generalize v.1 = A at hk hq
  subst hk
  have root : ∀ k, L.lab A k ∈ L.roots A → L.hub (L.lab A k) ≠ none := fun k h => by
    rw [(hL.hub_iff _ _).mpr h]; exact Option.some_ne_none _
  rcases hL.qtype_cases A with h | h2 | h3
  · exact absurd h hq
  · have wing : ∀ p ∈ Layout.wings, L.hub (L.lab A p.2) = none →
        GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x (L.lab A p.2) := by
      intro p hp hv
      refine one_wing hC hL h2 hp (fun hm => ?_) hv
      -- a mutual wing is a donor
      obtain ⟨q, hq', hm', -, e2, -⟩ := hL.mate A p hp hm
      refine hL.single_not_donor hv (L.d A p.1).1 (hL.mem_donors_iff.mpr ⟨q.1, ?_, e2⟩)
      rcases Layout.wings_cases hq' with rfl | rfl <;> simp [L.dix_two hm'.1]
    have := four k
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd hv (root 0 (by simp [Layout.roots, h2]))
    · exact wing (1, 1) (by simp [Layout.wings]) hv
    · exact wing (2, 2) (by simp [Layout.wings]) hv
    · exact one_spare hC hL hv hq
  · have := four k
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd hv (root 0 (by simp [Layout.roots, h3]))
    · exact absurd hv (root 1 (by simp [Layout.roots, h3]))
    · exact absurd hv (root 2 (by simp [Layout.roots, h3]))
    · exact one_spare hC hL hv hq

end DegreeTwo.Entropy
