module

public import DegreeTwo.Basic

@[expose] public section

/-! At most three rows: each of the at most `4n` conflicts kills `4^(n-2)` choices. -/

noncomputable section
open Classical
namespace DegreeTwo

variable {R : Type} [Fintype R]

namespace Few

lemma ncard_eq_sum {V : Type} [Fintype V] (P : V → Prop) :
    {y | P y}.ncard = ∑ y, if P y then 1 else 0 := by
  rw [← Set.fintypeCard_eq_ncard]
  change Fintype.card {y // P y} = _
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

/-- Choices through two prescribed labels in distinct rows. -/
lemma card_through (u v : Vertex R) (huv : u.1 ≠ v.1) :
    (Finset.univ.filter (fun x : Choice R => x u.1 = u.2 ∧ x v.1 = v.2)).card
      = 4 ^ (Fintype.card R - 2) := by
  let t : R → Finset Label := fun r =>
    if r = u.1 then {u.2} else if r = v.1 then {v.2} else Finset.univ
  have hset : Finset.univ.filter (fun x : Choice R => x u.1 = u.2 ∧ x v.1 = v.2)
      = Fintype.piFinset t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hu, hv⟩ r
      by_cases h1 : r = u.1
      · subst h1; simp [t, hu]
      · by_cases h2 : r = v.1
        · subst h2; simp [t, h1, hv]
        · simp [t, h1, h2]
    · intro h
      have hu : x u.1 = u.2 := by simpa [t] using h u.1
      have hv : x v.1 = v.2 := by simpa [t, Ne.symm huv] using h v.1
      exact ⟨hu, hv⟩
  rw [hset, Fintype.card_piFinset]
  have hc : ∀ r, (t r).card = if r = u.1 ∨ r = v.1 then 1 else 4 := by
    intro r
    by_cases h1 : r = u.1
    · subst h1; simp [t]
    · by_cases h2 : r = v.1
      · subst h2; simp [t, h1]
      · simp [t, h1, h2]
  simp only [hc]
  rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
  congr 1
  have hpair : Finset.univ.filter (fun r => r = u.1 ∨ r = v.1) = {u.1, v.1} := by
    ext r; simp
  have h2 : (Finset.univ.filter (fun r => r = u.1 ∨ r = v.1)).card = 2 := by
    rw [hpair, Finset.card_pair huv]
  have := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset R)) (fun r : R => r = u.1 ∨ r = v.1)
  rw [Finset.card_univ] at this
  omega

end Few

open Few in
theorem bound_small (G : Graph R) (h1 : 1 ≤ Fintype.card R) (h3 : Fintype.card R ≤ 3) :
    Bound G := by
  unfold Bound count
  rw [Fintype.card_subtype]
  have htot : (Finset.univ : Finset (Choice R)).card = 4 ^ Fintype.card R := by
    rw [Finset.card_univ, Fintype.card_fun]; simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Choice R))) (fun x => Legal G x)
  rw [htot] at hsplit
  rcases Nat.lt_or_ge (Fintype.card R) 2 with hlt | hge
  · have hsub : ∀ a b : R, a = b :=
      fun a b => Fintype.card_le_one_iff.mp (by omega) a b
    have hB : (Finset.univ.filter (fun x : Choice R => ¬ Legal G x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hx fun i j e => G.cross e (hsub i j)
    have hn : Fintype.card R = 1 := by omega
    rw [hn] at hsplit ⊢
    norm_num at hsplit ⊢
    omega
  · let T : Vertex R × Vertex R → Finset (Choice R) := fun p =>
      Finset.univ.filter (fun x : Choice R => x p.1.1 = p.1.2 ∧ x p.2.1 = p.2.2)
    have key : 2 * (Finset.univ.filter (fun x : Choice R => ¬ Legal G x)).card ≤
        ∑ p : Vertex R × Vertex R, if G.adj p.1 p.2 then (T p).card else 0 := by
      calc 2 * (Finset.univ.filter (fun x : Choice R => ¬ Legal G x)).card
          = ∑ x ∈ Finset.univ.filter (fun x : Choice R => ¬ Legal G x), 2 := by
            simp [mul_comm]
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Choice R => ¬ Legal G x),
              ∑ p : Vertex R × Vertex R, if G.adj p.1 p.2 ∧ x ∈ T p then 1 else 0 := by
            apply Finset.sum_le_sum
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            unfold Legal at hx
            push Not at hx
            obtain ⟨i, j, e⟩ := hx
            have hij : i ≠ j := G.cross e
            let p1 : Vertex R × Vertex R := ((i, x i), (j, x j))
            let p2 : Vertex R × Vertex R := ((j, x j), (i, x i))
            have hne : p1 ≠ p2 := by
              intro h; apply hij; exact congrArg (fun p => p.1.1) h
            calc 2 = ∑ p ∈ {p1, p2}, (if G.adj p.1 p.2 ∧ x ∈ T p then 1 else 0) := by
                  rw [Finset.sum_pair hne]
                  simp [p1, p2, T, e, G.symm e]
              _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ ≤ ∑ x, ∑ p : Vertex R × Vertex R, if G.adj p.1 p.2 ∧ x ∈ T p then 1 else 0 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ∑ p : Vertex R × Vertex R, if G.adj p.1 p.2 then (T p).card else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : G.adj p.1 p.2
            · simp only [hp, true_and, if_true]
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              simp [T]
            · simp [hp]
    have hterm : ∀ p : Vertex R × Vertex R,
        (if G.adj p.1 p.2 then (T p).card else 0) =
          4 ^ (Fintype.card R - 2) * (if G.adj p.1 p.2 then 1 else 0) := by
      intro p
      by_cases hp : G.adj p.1 p.2
      · simp only [hp, if_true, mul_one]
        exact card_through p.1 p.2 (G.cross hp)
      · simp [hp]
    have hE : ∑ p : Vertex R × Vertex R, (if G.adj p.1 p.2 then 1 else 0) ≤
        8 * Fintype.card R := by
      rw [Fintype.sum_prod_type]
      calc ∑ u : Vertex R, ∑ v : Vertex R, (if G.adj u v then 1 else 0)
          ≤ ∑ u : Vertex R, 2 := by
            apply Finset.sum_le_sum
            intro u _
            have := G.cap u
            rw [ncard_eq_sum] at this
            exact this
        _ = 8 * Fintype.card R := by
            simp [Vertex, Label, Fintype.card_prod]
            ring
    simp only [hterm, ← Finset.mul_sum] at key
    have final : 2 * (Finset.univ.filter (fun x : Choice R => ¬ Legal G x)).card ≤
        4 ^ (Fintype.card R - 2) * (8 * Fintype.card R) :=
      le_trans key (Nat.mul_le_mul_left _ hE)
    have hn : Fintype.card R = 2 ∨ Fintype.card R = 3 := by omega
    rcases hn with hn | hn <;> rw [hn] at final hsplit ⊢ <;> norm_num at final hsplit ⊢ <;> omega

end DegreeTwo
