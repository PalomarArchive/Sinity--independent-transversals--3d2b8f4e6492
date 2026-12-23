module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# The cut condition for one piece

`P` is a piece of `2 d` labels and `Γ` its conflicts. The condition on `S, T ⊆ P` is
`d |S| + d |T| ≤ 2 d² + (number of pairs in S × T without conflict)`. It holds if `Γ` lies in a
`d`-regular graph (`cut_regular`), and if all degrees are at most `d` and `S ∪ T` is all of `P` or
has no triangle (`cut_free`).
-/

open Classical Finset
namespace RegularPieces

variable {V : Type*} (Γ : V → V → Prop)

/-- One for a conflict. -/
noncomputable def g (x y : V) : ℤ := if Γ x y then 1 else 0

/-- The number of conflicts between two sets. -/
noncomputable def ed (A B : Finset V) : ℤ := ∑ x ∈ A, ∑ y ∈ B, g Γ x y

variable {Γ}

theorem g_nonneg (x y : V) : 0 ≤ g Γ x y := by unfold g; split_ifs <;> norm_num
theorem g_le (x y : V) : g Γ x y ≤ 1 := by unfold g; split_ifs <;> norm_num

theorem ed_comm (hs : ∀ x y, Γ x y → Γ y x) (A B : Finset V) : ed Γ A B = ed Γ B A := by
  unfold ed
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold g
  simp only [show Γ y x ↔ Γ x y from ⟨hs _ _, hs _ _⟩]

theorem ed_union_right {A B C : Finset V} (h : Disjoint B C) : ed Γ A (B ∪ C) = ed Γ A B +
    ed Γ A C := by
  unfold ed
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_union h

theorem ed_union_left {A B C : Finset V} (h : Disjoint A B) : ed Γ (A ∪ B) C =
    ed Γ A C + ed Γ B C :=
  sum_union h

theorem ed_le (A B : Finset V) : ed Γ A B ≤ A.card * B.card := by
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => g_le x y).trans_eq ?_
  simp

theorem free_card (A B : Finset V) :
    (((A ×ˢ B).filter fun c => ¬Γ c.1 c.2).card : ℤ) = A.card * B.card - ed Γ A B := by
  have h1 := card_filter_add_card_filter_not (s := A ×ˢ B) (fun c => Γ c.1 c.2)
  have h2 : (((A ×ˢ B).filter fun c => Γ c.1 c.2).card : ℤ) = ed Γ A B := by
    rw [card_filter, sum_product]
    push_cast
    rfl
  rw [card_product] at h1
  have : (((A ×ˢ B).filter fun c => Γ c.1 c.2).card : ℤ) +
    ((A ×ˢ B).filter fun c => ¬Γ c.1 c.2).card = A.card * B.card := by exact_mod_cast h1
  linarith

/-- **Missing degrees in a graph without triangles.** -/
theorem missing (hs : ∀ x y, Γ x y → Γ y x) (hi : ∀ x, ¬Γ x x) {U : Finset V} {d : ℤ}
    (hU : (U.card : ℤ) ≤ 2 * d) (hdeg : ∀ x ∈ U, ∑ y ∈ U, g Γ x y ≤ d)
    (tri : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Γ x y → Γ y z → Γ x z → False) (n : ℕ) :
    ∀ (I : Finset V) (s : ℤ), I.card ≤ n → I ⊆ U →
      (∀ x ∈ I, ∑ y ∈ U, g Γ x y ≤ s + ∑ y ∈ I, g Γ x y) →
      (U.card : ℤ) ≤ I.card + 2 * s →
      (d - (2 * d - U.card) - s) * (2 * d - U.card) ≤ ∑ x ∈ I, (d - ∑ y ∈ U, g Γ x y) := by
  induction n with
  | zero =>
    intro I s hn hIU hI hu
    rw [card_eq_zero.mp (Nat.le_zero.mp hn)] at hu ⊢
    rw [card_empty] at hu
    rw [sum_empty]
    push_cast at hu
    nlinarith
  | succ n ih =>
    intro I s hn hIU hI hu
    by_cases he : ∃ x ∈ I, ∃ y ∈ I, Γ x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := he
      have hne : y ≠ x := fun e => hi x (e ▸ hxy)
      have hy' : y ∈ I.erase x := mem_erase.mpr ⟨hne, hy⟩
      have hc : ((I.erase x).erase y).card + 2 = I.card := by
        rw [card_erase_of_mem hy', card_erase_of_mem hx]
        have : 0 < (I.erase x).card := card_pos.mpr ⟨y, hy'⟩
        rw [card_erase_of_mem hx] at this
        omega
      have two : ∀ z ∈ U, g Γ x z + g Γ y z ≤ 1 := by
        intro z hz
        by_cases h1 : Γ x z <;> by_cases h2 : Γ y z <;> simp [g, h1, h2]
        exact tri x (hIU hx) y (hIU hy) z hz hxy h2 h1
      have hsplit : ∀ f : V → ℤ, ∑ z ∈ I, f z = f x + (f y + ∑ z ∈ (I.erase x).erase y, f z) :=
        fun f => by rw [add_sum_erase _ f hy', add_sum_erase _ f hx]
      have h := ih ((I.erase x).erase y) (s + 1) (by omega)
        (((erase_subset _ _).trans (erase_subset _ _)).trans hIU) (fun z hz => by
          have hzI := mem_of_mem_erase (mem_of_mem_erase hz)
          have h1 := hI z hzI
          rw [hsplit] at h1
          have h2 := two z (hIU hzI)
          have h3 : g Γ z x = g Γ x z := by
            unfold g; simp only [show Γ z x ↔ Γ x z from ⟨hs _ _, hs _ _⟩]
          have h4 : g Γ z y = g Γ y z := by
            unfold g; simp only [show Γ z y ↔ Γ y z from ⟨hs _ _, hs _ _⟩]
          linarith) (by
          have : (((I.erase x).erase y).card : ℤ) + 2 = I.card := by exact_mod_cast hc
          linarith)
      have h1 : ∑ z ∈ U, g Γ x z + ∑ z ∈ U, g Γ y z ≤ U.card := by
        rw [← sum_add_distrib]
        exact (sum_le_sum two).trans_eq (by simp)
      rw [hsplit]
      linarith
    · push Not at he
      have h0 : ∀ x ∈ I, ∑ y ∈ U, g Γ x y ≤ s := fun x hx => by
        have := hI x hx
        have h1 : ∑ y ∈ I, g Γ x y = 0 := sum_eq_zero fun y hy => ite_eq_right (he x hx y hy)
        rw [h1] at this
        linarith
      rcases le_total (d - s) (2 * d - U.card) with h | h
      · have : 0 ≤ ∑ x ∈ I, (d - ∑ y ∈ U, g Γ x y) :=
          sum_nonneg fun x hx => sub_nonneg.mpr (hdeg x (hIU hx))
        nlinarith
      · have h1 : (I.card : ℤ) * (d - s) ≤ ∑ x ∈ I, (d - ∑ y ∈ U, g Γ x y) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun x hx => by linarith [h0 x hx]
        have h2 : d - (2 * d - U.card) - s ≤ I.card := by linarith
        refine le_trans ?_ h1
        calc (d - (2 * d - U.card) - s) * (2 * d - U.card)
            ≤ (d - (2 * d - U.card) - s) * (d - s) := mul_le_mul_of_nonneg_left h (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by linarith)

variable {P : Finset V} {d : ℕ} (hP : P.card = 2 * d)
include hP

theorem cut_free (hs : ∀ x y, Γ x y → Γ y x) (hi : ∀ x, ¬Γ x x)
    (hdeg : ∀ x ∈ P, (P.filter fun y => Γ x y).card ≤ d) {S T : Finset V} (hS : S ⊆ P) (hT : T ⊆ P)
    (tri : (∃ o ∈ P, o ∉ S ∧ o ∉ T) → ∀ x y z, (x ∈ S ∨ x ∈ T) → (y ∈ S ∨ y ∈ T) → (z ∈ S ∨ z ∈ T) →
      Γ x y → Γ y z → Γ x z → False) :
    d * S.card + d * T.card ≤ 2 * d * d + ((S ×ˢ T).filter fun c => ¬Γ c.1 c.2).card := by
  have tri' : S ∪ T ≠ P → ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, ∀ z ∈ S ∪ T,
      Γ x y → Γ y z → Γ x z → False := fun h x hx y hy z hz => by
    obtain ⟨o, ho, hoU⟩ := exists_of_ssubset ((union_subset hS hT).ssubset_of_ne h)
    rw [mem_union, not_or] at hoU
    exact tri ⟨o, ho, hoU⟩ x y z (mem_union.mp hx) (mem_union.mp hy) (mem_union.mp hz)
  set I := S ∩ T with hI
  set A := S \ T with hA
  set B := T \ S with hB
  have dIA : Disjoint I A := disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have dIB : Disjoint I B := disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have dBA : Disjoint (I ∪ B) A := disjoint_left.mpr fun x h1 h2 => by
    rcases mem_union.mp h1 with h | h
    · exact (mem_sdiff.mp h2).2 (mem_inter.mp h).2
    · exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h).1
  have eS : S = I ∪ A := by ext x; simp only [hI, hA, mem_union, mem_inter, mem_sdiff]; tauto
  have eT : T = I ∪ B := by ext x; simp only [hI, hB, mem_union, mem_inter, mem_sdiff]; tauto
  have eU : S ∪ T = (I ∪ B) ∪ A := by
    ext x; simp only [hI, hA, hB, mem_union, mem_inter, mem_sdiff]; tauto
  have cS : (S.card : ℤ) = I.card + A.card := by
    conv_lhs => rw [eS, card_union_of_disjoint dIA]
    push_cast; rfl
  have cT : (T.card : ℤ) = I.card + B.card := by
    conv_lhs => rw [eT, card_union_of_disjoint dIB]
    push_cast; rfl
  have cU : ((S ∪ T).card : ℤ) = I.card + B.card + A.card := by
    rw [eU, card_union_of_disjoint dBA, card_union_of_disjoint dIB]
    push_cast; rfl
  have hUP : S ∪ T ⊆ P := union_subset hS hT
  have cUP : ((S ∪ T).card : ℤ) ≤ 2 * d := by exact_mod_cast (card_le_card hUP).trans_eq hP
  -- the conflicts
  have e1 : ed Γ S T = ed Γ I (S ∪ T) + ed Γ A B := by
    have : ed Γ S T = ed Γ I T + (ed Γ A I + ed Γ A B) := by
      conv_lhs => rw [eS, ed_union_left dIA]
      conv_lhs => arg 2; rw [eT, ed_union_right dIB]
    rw [this, ed_comm hs A I, eU, ed_union_right dBA, ← eT]
    ring
  have e2 := ed_le (Γ := Γ) A B
  have hdegU : ∀ x ∈ S ∪ T, ∑ y ∈ S ∪ T, g Γ x y ≤ d := by
    intro x hx
    have h1 : ∑ y ∈ P, g Γ x y ≤ d := by
      have := hdeg x (hUP hx)
      rw [card_filter] at this
      unfold g
      exact_mod_cast this
    exact (sum_le_sum_of_subset_of_nonneg hUP fun y _ _ => g_nonneg x y).trans h1
  have hIU : I ⊆ S ∪ T := inter_subset_left.trans subset_union_left
  have e3 : ed Γ I (S ∪ T) ≤ d * I.card -
      max 0 (((I.card : ℤ) - d) * (2 * d - (S ∪ T).card)) := by
    have h1 : ed Γ I (S ∪ T) = d * I.card - ∑ x ∈ I, (d - ∑ y ∈ S ∪ T, g Γ x y) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ed]
      ring
    rw [h1]
    have h2 : 0 ≤ ∑ x ∈ I, ((d : ℤ) - ∑ y ∈ S ∪ T, g Γ x y) :=
      sum_nonneg fun x hx => sub_nonneg.mpr (hdegU x (hIU hx))
    refine sub_le_sub_left (max_le h2 ?_) _
    by_cases hU : S ∪ T = P
    · have : ((S ∪ T).card : ℤ) = 2 * d := by rw [hU, hP]; push_cast; rfl
      rw [this, sub_self, mul_zero]
      exact h2
    · have := missing hs hi cUP hdegU (tri' hU) I.card I ((S ∪ T).card - I.card) le_rfl hIU
        (fun x _ => by
          have : ∑ y ∈ S ∪ T, g Γ x y = ∑ y ∈ (S ∪ T) \ I, g Γ x y + ∑ y ∈ I, g Γ x y :=
            (sum_sdiff hIU).symm
          have h3 : ∑ y ∈ (S ∪ T) \ I, g Γ x y ≤ ((S ∪ T) \ I).card :=
            (sum_le_sum fun y _ => g_le x y).trans_eq (by simp)
          rw [card_sdiff_of_subset hIU, Nat.cast_sub (card_le_card hIU)] at h3
          linarith)
        (by
          have : (I.card : ℤ) ≤ (S ∪ T).card := by exact_mod_cast card_le_card hIU
          linarith)
      refine le_trans (le_of_eq ?_) this
      ring
  have goal : (d : ℤ) * S.card + d * T.card ≤
      2 * d * d + ((S ×ˢ T).filter fun c => ¬Γ c.1 c.2).card := by
    rw [free_card, e1]
    have m1 := le_max_left 0 (((I.card : ℤ) - d) * (2 * d - (S ∪ T).card))
    have m2 := le_max_right 0 (((I.card : ℤ) - d) * (2 * d - (S ∪ T).card))
    rw [cU] at m2 e3
    rw [cU] at m1
    rw [cS, cT]
    linarith
  exact_mod_cast goal

theorem cut_regular {H : V → V → Prop} (hs : ∀ x y, H x y → H y x)
    (hΓ : ∀ x ∈ P, ∀ y ∈ P, Γ x y → H x y) (hreg : ∀ x ∈ P, (P.filter fun y => H x y).card = d)
    {S T : Finset V} (hS : S ⊆ P) (hT : T ⊆ P) :
    d * S.card + d * T.card ≤ 2 * d * d + ((S ×ˢ T).filter fun c => ¬Γ c.1 c.2).card := by
  have hdeg : ∀ x ∈ P, ∑ y ∈ P, g H x y = d := fun x hx => by
    have := hreg x hx
    rw [card_filter] at this
    unfold g
    exact_mod_cast this
  have h1 : ((S ×ˢ T).filter fun c => ¬H c.1 c.2).card ≤
      ((S ×ˢ T).filter fun c => ¬Γ c.1 c.2).card :=
    card_le_card fun c hc => by
      rw [mem_filter, mem_product] at hc ⊢
      exact ⟨hc.1, fun h => hc.2 (hΓ _ (hS hc.1.1) _ (hT hc.1.2) h)⟩
  have h2 : ed H S P = d * S.card := by
    unfold ed
    rw [sum_congr rfl fun x hx => hdeg x (hS hx), sum_const, nsmul_eq_mul, mul_comm]
  have h3 : ed H (P \ T) P = d * (P \ T).card := by
    unfold ed
    rw [sum_congr rfl fun x hx => hdeg x (sdiff_subset hx), sum_const, nsmul_eq_mul, mul_comm]
  have h4 : ed H S P = ed H S T + ed H S (P \ T) := by
    rw [← ed_union_right disjoint_sdiff, union_sdiff_of_subset hT]
  have h5 : ed H (P \ T) P = ed H (P \ T) S + ed H (P \ T) (P \ S) := by
    rw [← ed_union_right disjoint_sdiff, union_sdiff_of_subset hS]
  have h6 := ed_le (Γ := H) (P \ T) (P \ S)
  have c1 : ((P \ T).card : ℤ) = 2 * d - T.card := by
    rw [card_sdiff_of_subset hT, Nat.cast_sub (card_le_card hT), hP]; push_cast; rfl
  have c2 : ((P \ S).card : ℤ) = 2 * d - S.card := by
    rw [card_sdiff_of_subset hS, Nat.cast_sub (card_le_card hS), hP]; push_cast; rfl
  have goal : (d : ℤ) * S.card + d * T.card ≤
      2 * d * d + ((S ×ˢ T).filter fun c => ¬H c.1 c.2).card := by
    rw [free_card]
    rw [ed_comm hs (P \ T) S] at h5
    rw [c1] at h3 h6
    rw [c2] at h6
    linarith
  have goal' : d * S.card + d * T.card ≤
      2 * d * d + ((S ×ˢ T).filter fun c => ¬H c.1 c.2).card := by exact_mod_cast goal
  omega

end RegularPieces
