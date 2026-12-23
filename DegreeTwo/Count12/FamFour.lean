module

public import DegreeTwo.Count12.CreditFour
public import DegreeTwo.Count12.ClassRows

@[expose] public section

/-!
# The fourth family of credits in a layout

`class_credit_four`: for the class of a vacant row `A` and a family `9 ≤ i < 12`
(`p = i % 3 + 2`), `∑ (λ R + ∑ credits) ≥ 0` over the class. The targets are all unselected labels
of the rows of `U` (`tgFour`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The unselected labels of the rows of `U`. -/
def tgFour (lay : Layout G) (X0 : PT R) (A : R) : Finset (Vertex R) :=
  Finset.univ.filter fun t => t.1 ∈ Uset lay X0 A ∧ t.2 ≠ cur X0 t.1

/-- A sum over the targets is a sum over the rows of `U` and their unselected labels. -/
private theorem sum_tg {M : Type} [AddCommMonoid M] (lay : Layout G) (X0 : PT R) (A : R)
    (f : Vertex R → M) :
    ∑ t ∈ tgFour lay X0 A, f t =
      ∑ B ∈ Uset lay X0 A, ∑ y ∈ Finset.univ.filter (fun y : Label => y ≠ cur X0 B), f (B, y) := by
  calc ∑ t ∈ tgFour lay X0 A, f t
      = ∑ B, ∑ y : Label, if (B ∈ Uset lay X0 A ∧ y ≠ cur X0 B) then f (B, y) else 0 := by
        rw [tgFour, Finset.sum_filter, Fintype.sum_prod_type]
    _ = ∑ B ∈ Uset lay X0 A, ∑ y : Label,
          if (B ∈ Uset lay X0 A ∧ y ≠ cur X0 B) then f (B, y) else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun B _ hB => ?_).symm
        simp only [hB, false_and, ite_false, Finset.sum_const_zero]
    _ = _ := by
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.sum_filter]
        simp only [hB, true_and]

/-- The neighbours of a vertex outside `A` and those in `A` number at most two. -/
private theorem deg_out_add_meet (A : R) (t : Vertex R) :
    (Finset.univ.filter fun v : Vertex R => G.adj t v ∧ v.1 ≠ A).card + meetCnt G A t ≤ 2 := by
  have h1 : (Finset.univ.filter fun v : Vertex R => G.adj t v ∧ v.1 ≠ A) =
      (Finset.univ.filter fun v : Vertex R => G.adj t v).filter (fun v => ¬ v.1 = A) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  have h2 : meetCnt G A t ≤
      ((Finset.univ.filter fun v : Vertex R => G.adj t v).filter (fun v => v.1 = A)).card := by
    refine Finset.card_le_card_of_injOn (fun a => (A, a)) ?_ ?_
    · intro a ha
      have ha' : G.adj (A, a) t := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, G.symm ha'⟩, rfl⟩
    · intro a _ b _ h
      exact (Prod.mk.inj h).2
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun v : Vertex R => G.adj t v) (fun v : Vertex R => v.1 = A)
  have h4 := OneRow.card_adj_le G t
  rw [h1]
  omega

omit [Fintype R] in
/-- The incidences between the rows `A` and `B`, counted by the labels of `B`. -/
private theorem link_card_eq (A B : R) :
    (DegreeTwo.link G A B).card = ∑ y : Label, meetCnt G A (B, y) := by
  rw [DegreeTwo.link, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [meetCnt, Finset.card_filter]

/-- The hits on the targets are the hits on the rows of `U`: a chosen label is not hit. -/
theorem hitT_four (lay : Layout G) {X0 X : PT R} {A : R} (hX : X ∈ cls G X0 A (Vset lay X0 A)) :
    hitT G X (tgFour lay X0 A) = ∑ B ∈ Uset lay X0 A, hitsOn G X B := by
  have hXl : PLegal G X := (mem_cls.mp hX).1
  rw [hitT, sum_tg]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hXB := (cur_cls lay hX hB).2
  rw [hitsOn]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
  have hyx : y = cur X0 B := by
    by_contra hne
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  subst hyx
  rw [Finset.card_eq_zero, hitters, Finset.filter_eq_empty_iff]
  rintro ⟨r, b⟩ _ ⟨hr, hadj⟩
  exact hXl B r _ b hXB hr hadj

/-- The incidences of the targets outside `A`: three labels with at most two neighbours each,
minus the conflicts of the unselected labels with `A`. -/
theorem cap_four (lay : Layout G) {X0 : PT R} {A : R} (_hA : X0 A = none) :
    ((∑ t ∈ tgFour lay X0 A,
        (Finset.univ.filter fun v : Vertex R => G.adj t v ∧ v.1 ≠ A).card : ℕ) : ℤ) ≤
      ∑ B ∈ Uset lay X0 A, (6 - ((DegreeTwo.link G A B).card : ℤ) +
        (meetCnt G A (B, cur X0 B) : ℤ)) := by
  rw [Nat.cast_sum, sum_tg]
  refine Finset.sum_le_sum fun B _ => ?_
  have hle : ∀ y : Label,
      (((Finset.univ.filter fun v : Vertex R => G.adj (B, y) v ∧ v.1 ≠ A).card : ℕ) : ℤ) ≤
        2 - (meetCnt G A (B, y) : ℤ) := by
    intro y
    have := deg_out_add_meet (G := G) A (B, y)
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ.filter fun y : Label => y ≠ cur X0 B)
    fun y _ => hle y
  refine le_trans hsum (le_of_eq ?_)
  have herase := Finset.sum_erase_add (Finset.univ : Finset Label)
    (fun y => (2 : ℤ) - (meetCnt G A (B, y) : ℤ)) (Finset.mem_univ (cur X0 B))
  rw [Finset.filter_ne' Finset.univ (cur X0 B)]
  have hall : ∑ y : Label, ((2 : ℤ) - (meetCnt G A (B, y) : ℤ)) =
      8 - ((DegreeTwo.link G A B).card : ℤ) := by
    rw [Finset.sum_sub_distrib, link_card_eq, Nat.cast_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  linarith

/-- **Family IV.** -/
theorem class_credit_four (lay : Layout G) {X0 : PT R} (hX0 : PLegal G X0)
    {A : R} (hA : X0 A = none) (i : ℕ) (h9 : 9 ≤ i) (hi : i < 12) :
    0 ≤ ∑ X ∈ cls G X0 A (Vset lay X0 A), (lamOf i * roomAt lay X A +
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk A), credAt lay i X A j) := by
  have hp : ((i % 3 + 2 : ℕ) : ℤ) = ((i % 3 : ℕ) : ℤ) + 2 := by omega
  have hT : ∀ t ∈ tgFour lay X0 A, t.1 ∉ Vset lay X0 A := by
    intro t ht hV
    have hU := (Finset.mem_filter.mp ht).2.1
    obtain ⟨_, y, hy, a, ha⟩ := (mem_Uset lay).mp hU
    obtain ⟨_, y', hy', hn⟩ := (mem_Vset lay).mp hV
    rw [hy] at hy'
    cases hy'
    exact hn a ha
  have hTA : ∀ t ∈ tgFour lay X0 A, t.1 ≠ A := by
    intro t ht he
    have hU := (Finset.mem_filter.mp ht).2.1
    obtain ⟨_, y, hy, _⟩ := (mem_Uset lay).mp hU
    rw [he, hA] at hy
    cases hy
  have key : ∀ X ∈ cls G X0 A (Vset lay X0 A), (lamOf i * roomAt lay X A +
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk A), credAt lay i X A j) =
      ((((i % 3 : ℕ) : ℤ) + 2) - 1) * roomAt lay X0 A +
        (∑ B ∈ Uset lay X0 A, (6 - ((DegreeTwo.link G A B).card : ℤ) +
          (meetCnt G A (B, cur X0 B) : ℤ))) -
        (((i % 3 : ℕ) : ℤ) + 2) * (hitT G X (tgFour lay X0 A) : ℤ) +
        ∑ C ∈ Vset lay X0 A, 2 * pos ((((i % 3 : ℕ) : ℤ) + 2) - ((alt G A X C).card : ℤ)) := by
    intro X hX
    have hsplit := out_split lay X A (credAt lay i X A) (fun B hB => by simp [credAt, hB])
    rw [hsplit, uset_cls lay hX, vset_cls lay hX, roomAt_cls lay hX]
    have hV : ∑ C ∈ Vset lay X0 A, credAt lay i X A C =
        ∑ C ∈ Vset lay X0 A, 2 * pos ((((i % 3 : ℕ) : ℤ) + 2) - ((alt G A X C).card : ℤ)) := by
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [cred_V lay (by rw [vset_cls lay hX]; exact hC) i, creditV, ite_eq_right (by omega)]
    have hU : ∑ B ∈ Uset lay X0 A, credAt lay i X A B =
        ∑ B ∈ Uset lay X0 A, ((6 - ((DegreeTwo.link G A B).card : ℤ) +
          (meetCnt G A (B, cur X0 B) : ℤ)) - (((i % 3 : ℕ) : ℤ) + 2) * (hitsOn G X B : ℤ)) := by
      refine Finset.sum_congr rfl fun B hB => ?_
      have hc : cur X B = cur X0 B := cur_spec (cur_cls lay hX hB).2
      rw [cred_U lay (by rw [uset_cls lay hX]; exact hB) i, hc, creditU, ite_eq_right (by omega)]
    rw [hU, hV, Finset.sum_sub_distrib, ← Finset.mul_sum, hitT_four lay hX, Nat.cast_sum, lamOf]
    ring
  rw [Finset.sum_congr rfl key]
  have h := credit_abs_four hX0 hA (vset_ok lay hA) (tgFour lay X0 A) hT (i % 3 + 2) (by omega)
    (roomAt lay X0 A) (fixedHits_le_room lay hX0 hA _ hTA) _ (cap_four lay hA)
  rw [hp] at h
  exact h

end DegreeTwo.Count12
