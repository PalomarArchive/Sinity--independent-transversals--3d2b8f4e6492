module

public import DegreeTwo.Count12.Class

@[expose] public section

/-!
# The credits from changing one choice (`qpfull/bivar/twelve/README.md`, "Three credits from
changing one choice")

Pure graph theory. `Tg` is a set of *targets* (vertices in rows outside `V`); `X` runs over a
class. A singly blocked target whose blocker lies in a row `C` of `V` is released by the changes
of the choice in `C` to a possible choice not adjacent to it; conversely a free target is blocked
again by choosing one of its at most two neighbours. `relCnt` counts the first kind of pairs
(member, target, change); summed over the class it is at most twice the number of free targets
(`rel_le_free`), and for each member it is bounded below in two ways (`rel_ge_one`,
`rel_ge_two`). The two inequalities `credit_abs_one`, `credit_abs_two` follow.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The number of pairs (singly blocked target `t` whose blocker is the chosen label of a row `C`
of `V`, possible choice of `C` not adjacent to `t`). -/
def relCnt (G : Graph R) (A : R) (V : Finset R) (Tg : Finset (Vertex R)) (X : PT R) : ℕ :=
  ∑ C ∈ V, ∑ t ∈ Tg,
    if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then
      ((alt G A X C).filter fun y => ¬ G.adj t (C, y)).card
    else 0

/-! ## Counting helpers -/

/-- A vertex has at most two neighbours in the rows of `V`. -/
private theorem nbr_rows (G : Graph R) (t : Vertex R) (V : Finset R) :
    ∑ C ∈ V, (Finset.univ.filter fun y : Label => G.adj t (C, y)).card ≤ 2 := by
  have h : ∑ C ∈ V, (Finset.univ.filter fun y : Label => G.adj t (C, y)).card =
      ((V ×ˢ (Finset.univ : Finset Label)).filter fun p => G.adj t p).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.card_filter]
  rw [h]
  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    (OneRow.card_adj_le G t)

private theorem row_nbr_le (G : Graph R) (t : Vertex R) (C : R) (s : Finset Label) :
    (s.filter fun y => G.adj t (C, y)).card ≤ 2 := by
  have h := nbr_rows G t {C}
  rw [Finset.sum_singleton] at h
  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) h

omit [Fintype R] in
private theorem row_nbr_le_one (G : Graph R) (t : Vertex R) (C : R) (s : Finset Label)
    (h : ∀ y y', G.adj t (C, y) → G.adj t (C, y') → y = y') :
    (s.filter fun y => G.adj t (C, y)).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => h a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

omit [Fintype R] in
private theorem cur_ext_self (X : PT R) (C : R) (y : Label) : cur (ext X C y) C = y := by
  simp [cur, ext]

private theorem X_cur {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V) {C : R}
    (hC : C ∈ V) : X C = some (cur X C) := by
  obtain ⟨y, hy, -⟩ := (mem_cls.1 hX).2.2 C hC
  rw [cur_spec hy]
  exact hy

/-- After changing the choice of `C` to `y`, a target singly blocked by `(C, y)` and not adjacent
to the old choice was free before. -/
private theorem free_of_release (X : PT R) (C : R) (y : Label) (t : Vertex R)
    (h1 : (hitters G (ext X C y) t.1 t.2).card = 1) (h2 : G.adj t (C, y))
    (h3 : ¬ G.adj t (C, cur X C)) : (hitters G X t.1 t.2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨r, b⟩ hv
  rw [hitters, Finset.mem_filter] at hv
  obtain ⟨-, hXv, hadj⟩ := hv
  by_cases hrC : r = C
  · apply h3
    rw [← hrC]
    have hc : cur X r = b := by simp [cur, hXv]
    rw [hc]
    exact hadj
  · have hm : ((r, b) : Vertex R) ∈ hitters G (ext X C y) t.1 t.2 := by
      rw [hitters, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hadj⟩
      show Function.update X C (some y) r = some b
      rw [Function.update_of_ne hrC]
      exact hXv
    have hm2 : ((C, y) : Vertex R) ∈ hitters G (ext X C y) t.1 t.2 := by
      rw [hitters, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, h2⟩
      simp [ext]
    have := Finset.card_le_one.1 h1.le _ hm _ hm2
    exact hrC (congrArg Prod.fst this)

/-- The targets singly blocked from row `C`. -/
private def Nset (G : Graph R) (X : PT R) (Tg : Finset (Vertex R)) (C : R) : Finset (Vertex R) :=
  Tg.filter fun t => (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C)

/-- The releasing changes of a target. -/
private def fcnt (G : Graph R) (A : R) (X : PT R) (C : R) (t : Vertex R) : ℕ :=
  ((alt G A X C).filter fun y => ¬ G.adj t (C, y)).card

private theorem relCnt_eq (A : R) (V : Finset R) (Tg : Finset (Vertex R)) (X : PT R) :
    (relCnt G A V Tg X : ℤ) = ∑ C ∈ V, ∑ t ∈ Nset G X Tg C, (fcnt G A X C t : ℤ) := by
  unfold relCnt Nset fcnt
  push_cast
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.sum_filter]

private theorem Nset_card_le (X : PT R) (Tg : Finset (Vertex R)) (C : R) :
    (Nset G X Tg C).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) (OneRow.card_adj_le G (C, cur X C))
  intro t ht
  rw [Nset, Finset.mem_filter] at ht
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, G.symm ht.2.2⟩

/-- A target lies in at most one `Nset`: its blocker is unique. -/
private theorem Nset_disj {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V)
    (_Tg : Finset (Vertex R)) (t : Vertex R) :
    ∑ C ∈ V, (if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then (1 : ℤ) else 0) ≤
      1 := by
  rw [Finset.sum_boole]
  have : (V.filter fun C => (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun C hC C' hC' => ?_
    rw [Finset.mem_filter] at hC hC'
    have hm : ((C, cur X C) : Vertex R) ∈ hitters G X t.1 t.2 := by
      rw [hitters, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, X_cur hX hC.1, hC.2.2⟩
    have hm' : ((C', cur X C') : Vertex R) ∈ hitters G X t.1 t.2 := by
      rw [hitters, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, X_cur hX hC'.1, hC'.2.2⟩
    exact congrArg Prod.fst (Finset.card_le_one.1 hC.2.1.le _ hm _ hm')
  exact_mod_cast this

/-- Every singly blocked target has a fixed blocker or is blocked from a row of `V`. -/
private theorem singT_le {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V)
    (Tg : Finset (Vertex R)) :
    singT G X Tg ≤ fixedHits G X0 V Tg + ∑ C ∈ V, (Nset G X Tg C).card := by
  have hN : ∀ C, (Nset G X Tg C).card = ∑ t ∈ Tg,
      if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then 1 else 0 :=
    fun C => Finset.card_filter _ _
  have hS : singT G X Tg = ∑ t ∈ Tg, if (hitters G X t.1 t.2).card = 1 then 1 else 0 :=
    Finset.card_filter _ _
  simp only [hN]
  rw [hS]
  unfold fixedHits
  rw [Finset.sum_comm (s := V), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h1
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
    have hvm : v ∈ hitters G X t.1 t.2 := by rw [hv]; exact Finset.mem_singleton_self v
    by_cases hvV : v.1 ∈ V
    · have hadj : G.adj t v := (Finset.mem_filter.1 hvm).2.2
      rw [hitters_V hX t hvm hvV] at hadj
      have hP : (hitters G X t.1 t.2).card = 1 ∧ G.adj t (v.1, cur X v.1) := ⟨h1, hadj⟩
      have := Finset.single_le_sum (f := fun C =>
        if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hvV
      simp only [ite_eq_left hP] at this
      omega
    · have hvf : v ∈ (hitters G X0 t.1 t.2).filter (fun v => v.1 ∉ V) := by
        rw [← hitters_fixed hX t]
        exact Finset.mem_filter.2 ⟨hvm, hvV⟩
      have := Finset.card_pos.2 ⟨v, hvf⟩
      omega
  · exact Nat.zero_le _

private theorem elem_ineq (lam n g : ℤ) (h0 : 0 ≤ n) (h2 : n ≤ 2) (_hg : 0 ≤ g) (_hl : 0 ≤ lam) :
    lam * n - 2 * pos (lam - g) ≤ n * g := by
  unfold pos
  split_ifs with h <;> nlinarith

/-- The common lower bound: each target blocked from `C` has at least `g C - e t` releasing
changes. -/
private theorem rel_base {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V)
    (Tg : Finset (Vertex R)) (lam : ℕ) (g : R → ℤ) (e : Vertex R → ℤ)
    (hg : ∀ C ∈ V, 0 ≤ g C) (he : ∀ t, 0 ≤ e t)
    (hf : ∀ C ∈ V, ∀ t ∈ Nset G X Tg C, g C - e t ≤ (fcnt G A X C t : ℤ))
    (Rb : ℤ) (hR : (fixedHits G X0 V Tg : ℤ) ≤ Rb) :
    (lam : ℤ) * (singT G X Tg : ℤ) - lam * Rb - ∑ t ∈ Tg, e t -
        ∑ C ∈ V, 2 * pos ((lam : ℤ) - g C) ≤ (relCnt G A V Tg X : ℤ) := by
  rw [relCnt_eq]
  have h2 : ∀ C ∈ V, ((Nset G X Tg C).card : ℤ) * g C - ∑ t ∈ Nset G X Tg C, e t ≤
      ∑ t ∈ Nset G X Tg C, (fcnt G A X C t : ℤ) := by
    intro C hC
    have := Finset.sum_le_sum (hf C hC)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have h3 : ∑ C ∈ V, ∑ t ∈ Nset G X Tg C, e t ≤ ∑ t ∈ Tg, e t := by
    unfold Nset
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    have hrw : ∀ C, (if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then e t else 0) =
        e t * (if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then (1 : ℤ) else 0) := by
      intro C
      split_ifs <;> simp
    simp only [hrw]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (he t) (Nset_disj hX Tg t)
  have h4 : ∀ C ∈ V, (lam : ℤ) * ((Nset G X Tg C).card : ℤ) - 2 * pos ((lam : ℤ) - g C) ≤
      ((Nset G X Tg C).card : ℤ) * g C := by
    intro C hC
    have := Nset_card_le (G := G) X Tg C
    exact elem_ineq _ _ _ (by positivity) (by exact_mod_cast this) (hg C hC) (by positivity)
  have h5 : (singT G X Tg : ℤ) ≤ (fixedHits G X0 V Tg : ℤ) + ∑ C ∈ V,
      ((Nset G X Tg C).card : ℤ) := by
    exact_mod_cast singT_le hX Tg
  have s2 := Finset.sum_le_sum h2
  have s4 := Finset.sum_le_sum h4
  rw [Finset.sum_sub_distrib] at s2 s4
  rw [← Finset.mul_sum] at s4
  have h6 :
      (lam : ℤ) * (singT G X Tg : ℤ) ≤ (lam : ℤ) * (Rb + ∑ C ∈ V, ((Nset G X Tg C).card : ℤ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [mul_add] at h6
  linarith

/-- The releasing changes plus the non-releasing ones are all possible choices. -/
private theorem fcnt_add (A : R) (X : PT R) (C : R) (t : Vertex R) :
    (fcnt G A X C t : ℤ) + (((alt G A X C).filter fun y => G.adj t (C, y)).card : ℤ) =
      ((alt G A X C).card : ℤ) := by
  have := Finset.card_filter_add_card_filter_not (s := alt G A X C) (fun y => G.adj t (C, y))
  unfold fcnt
  omega

/-- **The upper bound.** Summed over a class, the releasing changes number at most twice the free
targets: the reverse change selects one of the at most two neighbours of a free target. -/
theorem rel_le_free {X0 : PT R} {A : R} {V : Finset R} (_hX0 : PLegal G X0) (_hV : VOK G X0 A V)
    (Tg : Finset (Vertex R)) (_hT : ∀ t ∈ Tg, t.1 ∉ V) :
    ∑ X ∈ cls G X0 A V, (relCnt G A V Tg X : ℤ) ≤ ∑ X ∈ cls G X0 A V, 2 * (freeT G X Tg : ℤ) := by
  have key : ∀ C ∈ V, ∀ t ∈ Tg,
      ∑ X ∈ cls G X0 A V, (((if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then
        ((alt G A X C).filter fun y => ¬ G.adj t (C, y)).card else 0 : ℕ) : ℤ)) ≤
      ∑ X ∈ cls G X0 A V, (if (hitters G X t.1 t.2).card = 0 then (1 : ℤ) else 0) *
        ((Finset.univ.filter fun y : Label => G.adj t (C, y)).card : ℤ) := by
    intro C hC t _
    let Φ : PT R → Label → ℤ := fun X y =>
      if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) ∧ ¬ G.adj t (C, y) then 1 else 0
    have e1 : ∀ X, (((if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then
        ((alt G A X C).filter fun y => ¬ G.adj t (C, y)).card else 0 : ℕ) : ℤ)) =
        ∑ y ∈ alt G A X C, Φ X y := by
      intro X
      by_cases hP : (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C)
      · rw [ite_eq_left hP]
        have : ∀ y, Φ X y = if ¬ G.adj t (C, y) then 1 else 0 := by
          intro y
          simp only [Φ, hP.1, hP.2, true_and]
        simp only [this]
        rw [Finset.sum_boole]
      · rw [ite_eq_right hP]
        symm
        apply Finset.sum_eq_zero
        intro y _
        simp only [Φ]
        rw [ite_eq_right]
        exact fun h => hP ⟨h.1, h.2.1⟩
    rw [Finset.sum_congr rfl fun X _ => e1 X, class_swap hC Φ]
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases h0 : (hitters G X t.1 t.2).card = 0
    · rw [ite_eq_left h0, one_mul]
      calc ∑ y ∈ alt G A X C, Φ (ext X C y) (cur X C)
          ≤ ∑ y ∈ alt G A X C, if G.adj t (C, y) then (1 : ℤ) else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            show (if (hitters G (ext X C y) t.1 t.2).card = 1 ∧ G.adj t (C, cur (ext X C y) C) ∧
              ¬ G.adj t (C, cur X C) then (1 : ℤ) else 0) ≤ _
            rw [cur_ext_self]
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd h1.2.1 h2
            · norm_num
            · exact le_refl _
        _ = (((alt G A X C).filter fun y => G.adj t (C, y)).card : ℤ) := Finset.sum_boole _ _
        _ ≤ ((Finset.univ.filter fun y : Label => G.adj t (C, y)).card : ℤ) := by
            exact_mod_cast Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.subset_univ _))
    · rw [ite_eq_right h0, zero_mul]
      apply Finset.sum_nonpos
      intro y _
      show (if (hitters G (ext X C y) t.1 t.2).card = 1 ∧ G.adj t (C, cur (ext X C y) C) ∧
        ¬ G.adj t (C, cur X C) then (1 : ℤ) else 0) ≤ 0
      rw [cur_ext_self, ite_eq_right]
      rintro ⟨h1, h2, h3⟩
      exact h0 (free_of_release X C y t h1 h2 h3)
  have total : ∑ X ∈ cls G X0 A V, (relCnt G A V Tg X : ℤ) = ∑ C ∈ V, ∑ t ∈ Tg,
      ∑ X ∈ cls G X0 A V, (((if (hitters G X t.1 t.2).card = 1 ∧ G.adj t (C, cur X C) then
        ((alt G A X C).filter fun y => ¬ G.adj t (C, y)).card else 0 : ℕ) : ℤ)) := by
    simp only [relCnt, Nat.cast_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_comm
  rw [total]
  calc _ ≤ ∑ C ∈ V, ∑ t ∈ Tg, ∑ X ∈ cls G X0 A V,
          (if (hitters G X t.1 t.2).card = 0 then (1 : ℤ) else 0) *
            ((Finset.univ.filter fun y : Label => G.adj t (C, y)).card : ℤ) :=
        Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun t ht => key C hC t ht
    _ = ∑ C ∈ V, ∑ X ∈ cls G X0 A V, ∑ t ∈ Tg,
          (if (hitters G X t.1 t.2).card = 0 then (1 : ℤ) else 0) *
            ((Finset.univ.filter fun y : Label => G.adj t (C, y)).card : ℤ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ X ∈ cls G X0 A V, ∑ C ∈ V, ∑ t ∈ Tg,
          (if (hitters G X t.1 t.2).card = 0 then (1 : ℤ) else 0) *
            ((Finset.univ.filter fun y : Label => G.adj t (C, y)).card : ℤ) := Finset.sum_comm
    _ = ∑ X ∈ cls G X0 A V, ∑ t ∈ Tg, ∑ C ∈ V,
          (if (hitters G X t.1 t.2).card = 0 then (1 : ℤ) else 0) *
            ((Finset.univ.filter fun y : Label => G.adj t (C, y)).card : ℤ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ X ∈ cls G X0 A V, ∑ t ∈ Tg,
          (if (hitters G X t.1 t.2).card = 0 then (1 : ℤ) else 0) *
            ∑ C ∈ V, ((Finset.univ.filter fun y : Label => G.adj t (C, y)).card : ℤ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ X ∈ cls G X0 A V, ∑ t ∈ Tg,
          (if (hitters G X t.1 t.2).card = 0 then (1 : ℤ) else 0) * 2 := by
        refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun t _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
        have := nbr_rows G t V
        exact_mod_cast this
    _ = ∑ X ∈ cls G X0 A V, 2 * (freeT G X Tg : ℤ) := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [← Finset.sum_mul, Finset.sum_boole, freeT]
        ring

/-- **The lower bound of family I.** `δ C = 0` only if no target has two neighbours in `C`; then
all other possible choices of `C` release a target blocked from `C`, and otherwise all but one.
At most `Rb` singly blocked targets have a fixed blocker, and a chosen label blocks at most two
targets. -/
theorem rel_ge_one {X0 X : PT R} {A : R} {V : Finset R} (_hV : VOK G X0 A V)
    (hX : X ∈ cls G X0 A V) (Tg : Finset (Vertex R)) (_hT : ∀ t ∈ Tg, t.1 ∉ V) (lam : ℕ)
    (δ : R → ℕ)
    (hδ : ∀ C ∈ V, δ C = 0 → ∀ t ∈ Tg, ∀ y y', G.adj t (C, y) → G.adj t (C, y') → y = y')
    (Rb : ℤ) (hR : (fixedHits G X0 V Tg : ℤ) ≤ Rb) :
    (lam : ℤ) * (singT G X Tg : ℤ) - lam * Rb -
        ∑ C ∈ V, 2 * pos ((lam : ℤ) - pos (((alt G A X C).card : ℤ) - 1 - δ C)) ≤
      (relCnt G A V Tg X : ℤ) := by
  have h := rel_base (A := A) hX Tg lam
    (fun C => pos (((alt G A X C).card : ℤ) - 1 - δ C)) (fun _ => 0)
    (fun C _ => by unfold pos; split_ifs <;> omega) (fun _ => le_refl 0) ?_ Rb hR
  · simp only [Finset.sum_const_zero, sub_zero] at h
    exact h
  · intro C hC t ht
    have ht' := (Finset.mem_filter.1 ht).1
    have hadd := fcnt_add (G := G) A X C t
    have hk : (((alt G A X C).filter fun y => G.adj t (C, y)).card : ℤ) ≤ 1 + δ C := by
      by_cases h0 : δ C = 0
      · have := row_nbr_le_one G t C (alt G A X C) (hδ C hC h0 t ht')
        rw [h0]
        push_cast
        omega
      · have := row_nbr_le G t C (alt G A X C)
        omega
    simp only [sub_zero]
    unfold pos
    split_ifs <;> omega

/-- **The lower bound of family II.** At most `Zb` targets have two neighbours in one row of `V`;
each of them loses one releasing change. -/
theorem rel_ge_two {X0 X : PT R} {A : R} {V : Finset R} (_hV : VOK G X0 A V)
    (hX : X ∈ cls G X0 A V) (Tg : Finset (Vertex R)) (_hT : ∀ t ∈ Tg, t.1 ∉ V) (lam : ℕ)
    (Zb : ℤ) (hZ : ((donorT G V Tg).card : ℤ) ≤ Zb)
    (Rb : ℤ) (hR : (fixedHits G X0 V Tg : ℤ) ≤ Rb) :
    (lam : ℤ) * (singT G X Tg : ℤ) - lam * Rb - Zb -
        ∑ C ∈ V, 2 * pos ((lam : ℤ) - (((alt G A X C).card : ℤ) - 1)) ≤
      (relCnt G A V Tg X : ℤ) := by
  have h := rel_base (A := A) hX Tg lam
    (fun C => ((alt G A X C).card : ℤ) - 1) (fun t => if t ∈ donorT G V Tg then 1 else 0)
    (fun C hC => by
      have := Finset.card_pos.2 ⟨_, cur_mem_alt hX hC⟩
      show (0 : ℤ) ≤ ((alt G A X C).card : ℤ) - 1
      omega)
    (fun t => by split_ifs <;> norm_num) ?_ Rb hR
  · have hD : ∑ t ∈ Tg, (if t ∈ donorT G V Tg then (1 : ℤ) else 0) ≤ Zb := by
      rw [Finset.sum_boole]
      have : (Tg.filter fun t => t ∈ donorT G V Tg).card ≤ (donorT G V Tg).card :=
        Finset.card_le_card fun t ht => (Finset.mem_filter.1 ht).2
      have : ((Tg.filter fun t => t ∈ donorT G V Tg).card : ℤ) ≤ (donorT G V Tg).card := by
        exact_mod_cast this
      linarith
    linarith
  · intro C hC t ht
    have ht' := (Finset.mem_filter.1 ht).1
    have hadd := fcnt_add (G := G) A X C t
    by_cases hD : t ∈ donorT G V Tg
    · have := row_nbr_le G t C (alt G A X C)
      simp only [ite_eq_left hD]
      omega
    · have huniq : ∀ y y', G.adj t (C, y) → G.adj t (C, y') → y = y' := by
        intro y y' hy hy'
        by_contra hne
        exact hD (Finset.mem_filter.2 ⟨ht', C, hC, y, y', hne, hy, hy'⟩)
      have := row_nbr_le_one G t C (alt G A X C) huniq
      simp only [ite_eq_right hD]
      omega

/-- **Family I** in abstract form. -/
theorem credit_abs_one {X0 : PT R} {A : R} {V : Finset R} (hX0 : PLegal G X0)
    (hV : VOK G X0 A V) (Tg : Finset (Vertex R)) (hT : ∀ t ∈ Tg, t.1 ∉ V) (lam : ℕ) (δ : R → ℕ)
    (hδ : ∀ C ∈ V, δ C = 0 → ∀ t ∈ Tg, ∀ y y', G.adj t (C, y) → G.adj t (C, y') → y = y')
    (Rb : ℤ) (hR : (fixedHits G X0 V Tg : ℤ) ≤ Rb) :
    0 ≤ ∑ X ∈ cls G X0 A V, ((lam : ℤ) * Rb + 2 * (freeT G X Tg : ℤ) - lam * (singT G X Tg : ℤ) +
      ∑ C ∈ V, 2 * pos ((lam : ℤ) - pos (((alt G A X C).card : ℤ) - 1 - δ C))) := by
  have h := rel_le_free hX0 hV Tg hT
  have h2 : ∑ X ∈ cls G X0 A V, (2 * (freeT G X Tg : ℤ) - (relCnt G A V Tg X : ℤ)) ≤
      ∑ X ∈ cls G X0 A V, ((lam : ℤ) * Rb + 2 * (freeT G X Tg : ℤ) - lam * (singT G X Tg : ℤ) +
        ∑ C ∈ V, 2 * pos ((lam : ℤ) - pos (((alt G A X C).card : ℤ) - 1 - δ C))) := by
    refine Finset.sum_le_sum fun X hX => ?_
    have := rel_ge_one hV hX Tg hT lam δ hδ Rb hR
    linarith
  rw [Finset.sum_sub_distrib] at h2
  linarith

/-- **Families II and III** in abstract form. -/
theorem credit_abs_two {X0 : PT R} {A : R} {V : Finset R} (hX0 : PLegal G X0)
    (hV : VOK G X0 A V) (Tg : Finset (Vertex R)) (hT : ∀ t ∈ Tg, t.1 ∉ V) (lam : ℕ)
    (Zb : ℤ) (hZ : ((donorT G V Tg).card : ℤ) ≤ Zb)
    (Rb : ℤ) (hR : (fixedHits G X0 V Tg : ℤ) ≤ Rb) :
    0 ≤ ∑ X ∈ cls G X0 A V, ((lam : ℤ) * Rb + 2 * (freeT G X Tg : ℤ) - lam * (singT G X Tg : ℤ) +
      Zb + ∑ C ∈ V, 2 * pos ((lam : ℤ) - (((alt G A X C).card : ℤ) - 1))) := by
  have h := rel_le_free hX0 hV Tg hT
  have h2 : ∑ X ∈ cls G X0 A V, (2 * (freeT G X Tg : ℤ) - (relCnt G A V Tg X : ℤ)) ≤
      ∑ X ∈ cls G X0 A V, ((lam : ℤ) * Rb + 2 * (freeT G X Tg : ℤ) - lam * (singT G X Tg : ℤ) +
        Zb + ∑ C ∈ V, 2 * pos ((lam : ℤ) - (((alt G A X C).card : ℤ) - 1))) := by
    refine Finset.sum_le_sum fun X hX => ?_
    have := rel_ge_two hV hX Tg hT lam Zb hZ Rb hR
    linarith
  rw [Finset.sum_sub_distrib] at h2
  linarith

end DegreeTwo.Count12
