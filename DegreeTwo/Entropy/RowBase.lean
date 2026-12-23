module

public import DegreeTwo.Entropy.Good

@[expose] public section

/-!
# Facts used by the row inequality and by the atoms

Neighbours lie in the star; sums over the subsets of a set split along a partition; lists of small
sets as masks.
-/

noncomputable section
open Classical Finset DegreeTwo.Cover
namespace DegreeTwo.Entropy
variable {R : Type} [Fintype R] {G : Graph R}

theorem binom_eq_choose : ∀ n k, binom n k = n.choose k
  | n, 0 => by simp [binom]
  | 0, k+1 => by simp [binom]
  | n+1, k+1 => by
    rw [binom, binom_eq_choose n k, binom_eq_choose n (k+1), Nat.choose_succ_succ]

/-! ## Splitting a sum over subsets -/

theorem sum_split {α β : Type} [DecidableEq α] [AddCommMonoid β] {N T : Finset α} (h : N ⊆ T)
    (f : Finset α → β) :
    ∑ E ∈ T.powerset, f E = ∑ S ∈ N.powerset, ∑ Q ∈ (T \ N).powerset, f (S ∪ Q) := by
  rw [← sum_product']
  refine sum_nbij' (fun E => (E ∩ N, E \ N)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨inter_subset_right, sdiff_subset_sdiff (mem_powerset.mp hE) (Subset.refl N)⟩
  · intro p hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    exact mem_powerset.mpr (union_subset (hp.1.trans h) (hp.2.trans sdiff_subset))
  · intro E _
    ext a
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro p hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    have h2 : ∀ a ∈ p.2, a ∉ N := fun a ha => (mem_sdiff.mp (hp.2 ha)).2
    have h1 := hp.1
    refine Prod.ext ?_ ?_
    · ext a
      simp only [mem_union, mem_inter]
      constructor
      · rintro ⟨h | h, hN⟩
        · exact h
        · exact absurd hN (h2 a h)
      · exact fun h => ⟨Or.inl h, h1 h⟩
    · ext a
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro ⟨h | h, hN⟩
        · exact absurd (h1 h) hN
        · exact h
      · exact fun h => ⟨Or.inr h, h2 a h⟩
  · intro E _
    congr 1
    ext a
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto

/-- A sum over subsets of a function of the size. -/
theorem sum_by_card {α : Type} [DecidableEq α] (T : Finset α) (f : ℕ → ℝ) :
    ∑ E ∈ T.powerset, f E.card = ∑ q ∈ range (T.card + 1), (T.card.choose q : ℝ) * f q := by
  rw [sum_powerset_apply_card f]
  exact sum_congr rfl fun _ _ => nsmul_eq_mul _ _

/-- `RR` times the order weights are the integers of the checker. -/
theorem RR_ow {r : ℕ} (h : r ≤ 12) : (RR : ℝ) * ow 12 r = rankProb r := by
  unfold ow RR rankProb
  interval_cases r <;> norm_num [Nat.choose]

/-! ## Neighbours and stars -/

namespace Layout
variable {L : Layout G}

omit [Fintype R] in
theorem exists_lab (A : R) (a : Label) : ∃ b, (A, a) = L.lab A b :=
  ⟨(L.σ A).symm a, by unfold lab; rw [Equiv.apply_symm_apply]⟩

end Layout
end DegreeTwo.Entropy
