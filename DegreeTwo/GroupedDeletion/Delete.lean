module

public import DegreeTwo.Delete

@[expose] public section

/-!
# The grouped deletion inequality

`Delete.deletion` asks for `2^|D| · (surviving weight) ≤ W · (completions)` at every outside
choice. Here the same conclusion is derived when the inequality only holds in sum over the
groups of a partition of the outside choices (`deletion_grouped`).
`sum_nonneg_of_updSum` is the form used for margins: a sum over all choices is nonnegative when
it is nonnegative over the four choices in one row, the other rows being fixed.
-/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete

variable {R : Type} [Fintype R]

/-- The weight of the moves under which the outside choice `x` stays independent. -/
def surv {ι : Type} [Fintype ι] {G : Graph R} {D : Finset R} (w : ι → ℕ) (M : ι → Move G D)
    (x : Choice ↥(Dᶜ)) : ℕ :=
  ∑ i, (if Legal (rewire (M i)) x then w i else 0)

/-- The deletion inequality from its sum over all outside choices. -/
theorem deletion_total {ι : Type} [Fintype ι] (G : Graph R) (D : Finset R) (w : ι → ℕ)
    (M : ι → Move G D)
    (h : 2 ^ D.card * ∑ x, surv w M x ≤ (∑ i, w i) * ∑ x, ext G D x) :
    2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ (∑ i, w i) * count G := by
  have lhs : ∑ i, w i * count (rewire (M i)) = ∑ x, surv w M x := by
    unfold surv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold count
    rw [Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [lhs, count_eq_sum_ext G D]
  exact h

/-- **Grouped deletion inequality.** Delete the rows `D` and rewire by a weighted family of
moves. Partition the outside choices into the fibres of a map `g`. If in every fibre the
surviving weight, summed over the fibre and times `2^|D|`, is at most the total weight times
the number of completions summed over the fibre, then
`2^|D| · Σ w_i N(G_i) ≤ (Σ w_i) · N(G)`. -/
theorem deletion_grouped {ι γ : Type} [Fintype ι] (G : Graph R) (D : Finset R) (w : ι → ℕ)
    (M : ι → Move G D) (g : Choice ↥(Dᶜ) → γ)
    (h : ∀ c : γ, 2 ^ D.card * ∑ x ∈ Finset.univ.filter (fun x => g x = c), surv w M x
      ≤ (∑ i, w i) * ∑ x ∈ Finset.univ.filter (fun x => g x = c), ext G D x) :
    2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ (∑ i, w i) * count G := by
  apply deletion_total
  have hm : ∀ x ∈ (Finset.univ : Finset (Choice ↥(Dᶜ))), g x ∈ Finset.univ.image g :=
    fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hm (surv w M),
    ← Finset.sum_fiberwise_of_maps_to hm (ext G D), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => h c

/-- The sum of `φ` over the four choices in row `b`, the other rows as in `x`. -/
def updSum {S : Type} [DecidableEq S] (b : S) (φ : Choice S → ℤ) (x : Choice S) : ℤ :=
  ∑ l : Label, φ (Function.update x b l)

theorem sum_updSum {S : Type} [Fintype S] [DecidableEq S] (b : S) (φ : Choice S → ℤ) :
    ∑ x, updSum b φ x = 4 * ∑ x, φ x := by
  let e : Choice S × Label ≃ Choice S × Label :=
    { toFun := fun p => (Function.update p.1 b p.2, p.1 b)
      invFun := fun p => (Function.update p.1 b p.2, p.1 b)
      left_inv := fun p => by
        obtain ⟨x, l⟩ := p
        simp only [Function.update_idem, Function.update_eq_self, Function.update_self]
      right_inv := fun p => by
        obtain ⟨x, l⟩ := p
        simp only [Function.update_idem, Function.update_eq_self, Function.update_self] }
  unfold updSum
  have h1 : ∑ x : Choice S, ∑ l : Label, φ (Function.update x b l) =
      ∑ p : Choice S × Label, (fun q : Choice S × Label => φ q.1) (e p) :=
    (Fintype.sum_prod_type' (fun x l => φ (Function.update x b l))).symm
  rw [h1, Equiv.sum_comp e (fun q : Choice S × Label => φ q.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  norm_num

theorem sum_nonneg_of_updSum {S : Type} [Fintype S] [DecidableEq S] (b : S) (φ : Choice S → ℤ)
    (h : ∀ x, 0 ≤ updSum b φ x) : 0 ≤ ∑ x, φ x := by
  have h1 := sum_updSum b φ
  have h2 : 0 ≤ ∑ x, updSum b φ x := Finset.sum_nonneg fun x _ => h x
  linarith

end DegreeTwo.GroupedDeletion
