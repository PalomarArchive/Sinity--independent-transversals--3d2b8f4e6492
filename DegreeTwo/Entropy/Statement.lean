module

public import DegreeTwo.Entropy.Chain
public import DegreeTwo.SmallOrders

@[expose] public section

/-!
# The entropy argument: its statement, and the general form of the deletion fees

`LargeStrict` is what the entropy argument has to prove: a graph with at least thirteen rows that
satisfies the reductions has *more* than `2 ^ (n + 1)` transversals, if the bound holds for fewer
rows. It does not mention smallest counterexamples, so it also covers the equality case.
`mainBound_of_largeStrict` derives `MainBound` from it.

`sum_charge_nonneg` is the only place where the bound for fewer rows is used. It needs
`count G ≤ 2 ^ (n + 1)`, not the strict inequality.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete

/-- **The goal of the entropy argument.** -/
def LargeStrict : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), 13 ≤ Fintype.card R →
    (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) → Reduced G →
    2 ^ (Fintype.card R + 1) < count G

theorem mainBound_of_largeStrict (h : LargeStrict) : MainBound :=
  mainBound_of_large fun R _ G hmin hred hn => (h R G hn hmin hred).le

variable {R : Type} [Fintype R] {G : Graph R}

/-- Deleting the rows `D` and rewiring in any of the ways `M i` loses at most a factor `2 ^ |D|`, if
`G` has at most `2 ^ (n + 1)` transversals. -/
theorem card_mul_count_le {ι : Type} [Fintype ι] {D : Finset R} (M : ι → Move G D)
    (hD0 : D.Nonempty) (hD : D.card < Fintype.card R)
    (hsmall : ∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m)
    (hle : count G ≤ 2 ^ (Fintype.card R + 1)) :
    Fintype.card ι * count G ≤ 2 ^ D.card * ∑ i, count (rewire (M i)) := by
  have hpos := hD0.card_pos
  have hc : Fintype.card ↥(Dᶜ) = Fintype.card R - D.card := by
    rw [Fintype.card_coe, card_compl]
  have hi : ∀ i, count G ≤ 2 ^ D.card * count (rewire (M i)) := fun i => by
    have h1 : 2 ^ (Fintype.card ↥(Dᶜ) + 1) ≤ count (rewire (M i)) :=
      hsmall _ (by omega) (by omega) _ (rewire (M i)) rfl
    calc count G ≤ 2 ^ (Fintype.card R + 1) := hle
      _ = 2 ^ D.card * 2 ^ (Fintype.card ↥(Dᶜ) + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  rw [mul_sum, ← smul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun i _ => hi i

/-- Sums over the legal assignments, by outside choices. -/
theorem sum_legal_eq (D : Finset R) (f : Choice R → ℤ) :
    ∑ x ∈ legal G, f x =
      ∑ x : Choice ↥(Dᶜ), ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)),
        f (glue D x y) := by
  unfold legal
  rw [sum_filter, ← (splitEquiv D).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter]
  rfl

/-- **Deletion fees.** If for every outside choice the charge summed over the completions is at
least a multiple of `2 ^ |D| · (number
of moves that keep the choice legal) - (number of moves) · (number of
completions)`, then the total charge is nonnegative. -/
theorem sum_charge_nonneg {ι : Type} [Fintype ι] {D : Finset R} (M : ι → Move G D)
    (hD0 : D.Nonempty) (hD : D.card < Fintype.card R)
    (hsmall : ∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m)
    (hle : count G ≤ 2 ^ (Fintype.card R + 1)) (charge : Choice R → ℤ) (κ : ℕ)
    (h : ∀ x : Choice ↥(Dᶜ), OutLegal G D x →
      (κ : ℤ) * (2 ^ D.card * ((univ.filter fun i => Legal (rewire (M i)) x).card : ℤ) -
        Fintype.card ι * ext G D x) ≤
        ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)), charge (glue D x y)) :
    0 ≤ ∑ x ∈ legal G, charge x := by
  have hx : ∀ x : Choice ↥(Dᶜ),
      (κ : ℤ) * (2 ^ D.card * ((univ.filter fun i => Legal (rewire (M i)) x).card : ℤ) -
        Fintype.card ι * ext G D x) ≤
        ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)), charge (glue D x y) := by
    intro x
    by_cases hl : OutLegal G D x
    · exact h x hl
    · have h1 : (univ.filter fun i => Legal (rewire (M i)) x) = ∅ :=
        filter_eq_empty_iff.mpr fun i _ hL => hl fun a b e => hL a b (Or.inl e)
      have h2 : (univ.filter fun y : Choice ↥D => Legal G (glue D x y)) = ∅ := by
        refine filter_eq_empty_iff.mpr fun y _ hL => hl fun a b e => ?_
        have := hL a.1 b.1
        rw [glue, dite_eq_right (mem_compl.mp a.2), glue, dite_eq_right (mem_compl.mp b.2)] at this
        exact this e
      rw [h1, h2]
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_sub, sum_empty]
      have : (0 : ℤ) ≤ κ * (Fintype.card ι * ext G D x) := by positivity
      linarith
  rw [sum_legal_eq D]
  refine le_trans ?_ (sum_le_sum fun x _ => hx x)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum]
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  have key := card_mul_count_le M hD0 hD hsmall hle
  have e1 : ∑ i, count (rewire (M i)) = ∑ x,
      (univ.filter fun i => Legal (rewire (M i)) x).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold count
    rw [Fintype.card_subtype, card_filter]
  rw [e1, count_eq_sum_ext G D] at key
  exact_mod_cast key

end DegreeTwo.Entropy
