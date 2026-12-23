module

public import DegreeTwo.Entropy.CoverHubsCore

@[expose] public section

/-!
# The finite inequality for hubs

The group of a row `A` that receives donors has its roots in `A` and the rows of its donors
(`hubRows`). At every outside choice the residual star on these rows is one of the explicit stars of
`CoverCheckDefs`: `center0Star`, `center1Star`, `center2Star` for a row of type 2 by its role
(`hub_role0`, `hub_role1`, `hub_role2`), `coreStar` for a row of type 3 (`hub_type3`).
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

theorem Layout.Good.roots_card_two (hL : L.Good) {A : R} (h2 : qtype G A = 2) :
    (L.roots A).card = 3 := by
  have m1 : (1 : ℕ) ∈ L.dix A := by simp [L.dix_two h2]
  have m2 : (2 : ℕ) ∈ L.dix A := by simp [L.dix_two h2]
  have e : L.roots A = {L.lab A 0, L.d A 1, L.d A 2} := by
    ext v; simp [Layout.roots, L.dix_two h2, h2]; tauto
  rw [e]
  exact card_eq_three.mpr ⟨_, _, _, fun e => hL.d_ne_row m1 (congrArg Prod.fst e).symm, fun e =>
    hL.d_ne_row m2 (congrArg Prod.fst e).symm,
    hL.d_ne m1 m2 (by norm_num), rfl⟩

/-- The field `hub` of `Layout.Finite`. -/
theorem hub_ok (hC : KernelCerts reps rootReps) (hL : L.Good) : ∀ A ∈ Layout.hubs L,
    GROUP * RR * ((L.roots A).card * (legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.hubScore x A := by
  intro A hA
  have hq : qtype G A ≠ 0 := (mem_filter.mp hA).2
  have key : ∃ d, (L.roots A).card = d ∧ ∀ x : Choice ↥((L.hubRows A)ᶜ),
      (fiber G (L.hubRows A) x).Nonempty → HubFiber L A d x := by
    rcases hL.qtype_cases A with h | h2 | h3
    · exact absurd h hq
    · refine ⟨3, hL.roots_card_two h2, fun x hne => ?_⟩
      have hr := hL.role_le A h2
      rcases (by omega : role G A = 0 ∨ role G A = 1 ∨ role G A = 2) with h | h | h
      · exact hub_role0 hC hL h2 h x hne
      · exact hub_role1 hC hL h2 h x hne
      · exact hub_role2 hC hL h2 h x hne
    · refine ⟨6, ?_, fun x hne => hub_type3 hC hL h3 x hne⟩
      have := hL.roots_three h3 fun _ => 1
      simp only [sum_const, nsmul_eq_mul, mul_one, Fintype.card_fin, card_univ] at this
      norm_num at this
      exact_mod_cast this
  obtain ⟨d, hd, h⟩ := key
  rw [hd]
  exact sum_legal_le_of_fiber (G := G) (D := L.hubRows A) (d := d) (f := fun z => L.hubScore z A) h

end DegreeTwo.Entropy
