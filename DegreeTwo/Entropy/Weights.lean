module

public import DegreeTwo.Entropy.Good
public import DegreeTwo.Entropy.LogCert
public import DegreeTwo.Entropy.WeightsData

@[expose] public section

/-!
# The weights

`Layout.Good.c_pos` and `Layout.Good.weight`: the fields `c_pos` and `weight` of `Layout.Checks`.
The weight before the transfers is conserved on the cells that fix the exterior of a star. The
transfers cancel in pairs on a cell. They never use up the weight, by the caps.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy

variable {R : Type} [Fintype R] {G : Graph R}

theorem tr_fst (i j r : ℕ) : (tr i j r).1 = dlt i j r := by
  unfold tr dlt
  cases TRANSFERS.find? fun e => e.1 == i && e.2.1 == j <;> rfl

/-! ## States -/

theorem mem_freeOn {S : Finset R} {x : Choice R} {r : R} {a : Label} :
    a ∈ freeOn G S x r ↔ ∀ j ∈ S, ¬ G.adj (r, a) (j, x j) := by simp [freeOn]

theorem self_freeOn {x : Choice R} (hx : Legal G x) (S : Finset R) (r : R) : x r ∈ freeOn G S x r :=
  mem_freeOn.mpr fun j _ => hx r j

/-- The number of free labels and the state. -/
theorem state_cases {x : Choice R} (hx : Legal G x) (E : Finset R) (A : R) :
    let m := (freeOn G E x A).card
    0 < m ∧ m < 5 ∧
      ((qtype G A = 0 ∧ stateOn G E x A = m) ∨
      (qtype G A ≠ 0 ∧ hitsOn G E x A = 0 ∧ stateOn G E x A = 4 + m) ∨
      (m < 3 ∧ stateOn G E x A = 8 + m) ∨ stateOn G E x A = 11) := by
  intro m
  have h0 : 0 < m := card_pos.mpr ⟨_, self_freeOn hx E A⟩
  have h4 : m ≤ 4 := (card_le_univ _).trans (by simp)
  refine ⟨h0, by omega, ?_⟩
  unfold stateOn stateOf
  by_cases hq : qtype G A = 0
  · exact Or.inl ⟨hq, ite_eq_left hq⟩
  rw [ite_eq_right hq]
  by_cases hu : hitsOn G E x A = 0
  · exact Or.inr (Or.inl ⟨hq, hu, ite_eq_left hu⟩)
  rw [ite_eq_right hu]
  by_cases h1 : hitsOn G E x A = 1
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ite_eq_left h1⟩))
    obtain ⟨u, hu'⟩ := card_pos.mp (Nat.pos_of_ne_zero hu)
    obtain ⟨hd, hE, hs⟩ := mem_filter.mp hu'
    obtain ⟨a, b, hab, ea, eb⟩ := exists_two_of_mem_donors hd
    have hsub : freeOn G E x A ⊆ univ \ {a, b} := by
      intro c hc
      rw [mem_sdiff, mem_insert, mem_singleton]
      refine ⟨mem_univ _, ?_⟩
      have hc' := mem_freeOn.mp hc u.1 hE
      rw [show x u.1 = u.2 from hs] at hc'
      rintro (rfl | rfl)
      · exact hc' (G.symm ea)
      · exact hc' (G.symm eb)
    have := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_pair hab] at this
    have h : (univ : Finset Label).card = 4 := by simp
    omega
  · rw [ite_eq_right h1]
    exact Or.inr (Or.inr (Or.inr rfl))

theorem state_range {x : Choice R} (hx : Legal G x) (E : Finset R) (A : R) :
    0 < stateOn G E x A ∧ stateOn G E x A < 12 := by
  obtain ⟨h0, h5, h⟩ := state_cases hx E A
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> rw [h] <;> omega

/-! ## Switches -/

/-- The assignment with row `j` changed to `w`. -/
abbrev upd (x : Choice R) (j : R) (w : Label) : Choice R := Function.update x j w

theorem legal_upd {x : Choice R} (hx : Legal G x) {j : R} {w : Label} (hw : w ∈ free G x j) :
    Legal G (upd x j w) := by
  have hf := fun k => mem_freeOn.mp hw k (mem_univ k)
  intro i k e
  by_cases hi : i = j <;> by_cases hk : k = j
  · exact G.cross e (hi.trans hk.symm)
  · subst hi
    rw [upd, Function.update_self, Function.update_of_ne hk] at e
    exact hf k e
  · subst hk
    rw [upd, Function.update_self, Function.update_of_ne hi] at e
    exact hf i (G.symm e)
  · rw [upd, Function.update_of_ne hi, Function.update_of_ne hk] at e
    exact hx i k e

theorem free_upd_self (x : Choice R) (j : R) (w : Label) : free G (upd x j w) j = free G x j := by
  ext a
  rw [free, free, mem_freeOn, mem_freeOn]
  refine forall₂_congr fun k _ => ?_
  by_cases hk : k = j
  · subst hk
    exact ⟨fun _ e => G.cross e rfl, fun _ e => G.cross e rfl⟩
  · rw [upd, Function.update_of_ne hk]

theorem state_upd_self (x : Choice R) (j : R) (w : Label) :
    state G (upd x j w) j = state G x j := by
  unfold state stateOn
  rw [show freeOn G univ (upd x j w) j = freeOn G univ x j from free_upd_self x j w]
  congr 1
  unfold hitsOn
  congr 1
  refine filter_congr fun u hu => and_congr_right fun _ => ?_
  obtain ⟨a, _, _, ea, _⟩ := exists_two_of_mem_donors hu
  unfold Sel
  rw [upd, Function.update_of_ne (G.cross ea)]

namespace Layout
variable {L : Layout G}

theorem Good.A_notMem_star (h : L.Good) (A : R) (a : Label) : A ∉ L.star (A, a) :=
  fun e => h.T_not A (h.star_T A a e)

/-! ## The factor for the past -/

/-- **The field `c_pos`.** -/
theorem c_pos (L : Layout G) (A : R) (E : Finset R) (x : Choice R) (hx : Legal G x) :
    0 < L.c A E x := by
  obtain ⟨h1, h2⟩ := state_range hx E A
  have h : 0 < pt E.card (stateOn G E x A) := by
    have := past_pos (min E.card 12) (by omega) _ h2 h1
    unfold ptN at this
    rwa [min_assoc, min_self] at this
  unfold c
  have hU : (0 : ℝ) < (UNIT : ℝ) := by unfold UNIT; norm_num
  exact div_pos (by exact_mod_cast h) hU

/-! ## The transfers cancel -/

/-- One switch in `gain`, without the division. -/
def swTerm (A : R) (r : ℕ) (x y : Choice R) : ℝ :=
  if (free G x A).card = 1 ∧ (free G y A).card ≠ 1 then (tr (state G x A) (state G y A) r).1 / UNIT
  else if (free G x A).card ≠ 1 ∧
    (free G y A).card = 1 then -((tr (state G y A) (state G x A) r).1 / UNIT)
  else 0

theorem swTerm_anti (A : R) (r : ℕ) (x y : Choice R) :
    swTerm (G := G) A r x y + swTerm (G := G) A r y x = 0 := by
  unfold swTerm
  by_cases h1 : (free G x A).card = 1 <;> by_cases h2 : (free G y A).card = 1 <;> simp [h1, h2]

theorem gain_eq (L : Layout G) (x : Choice R) (A : R) (E : Finset R) : L.gain x A E =
    ∑ j ∈ L.T A \ E, ∑ w ∈ (free G x j).erase (x j),
      swTerm (G := G) A E.card x (upd x j w) / ((free G x j).erase (x j)).card := rfl

theorem sum_gain (h : L.Good) {A : R} {S : Finset R} {x₀ : Choice R} (v : Label) :
    ∑ x ∈ (cell G S x₀).filter (fun x => x A = v), L.gain x A (S ∩ L.T A) = 0 := by
  simp only [gain_eq]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨hjT, hjE⟩ := mem_sdiff.mp hj
  have hjS : j ∉ S := fun e => hjE (mem_inter.mpr ⟨e, hjT⟩)
  have hjA : j ≠ A := fun e => h.T_not A (e ▸ hjT)
  rw [sum_sigma']
  refine sum_involution (fun p _ => (⟨upd p.1 j p.2, p.1 j⟩ : Σ _ : Choice R, Label)) ?_ ?_ ?_ ?_
  · rintro ⟨x, w⟩ hp
    obtain ⟨hx, hw⟩ := mem_sigma.mp hp
    obtain ⟨hw1, hw2⟩ := mem_erase.mp hw
    have hl := (mem_cell.mp (mem_filter.mp hx).1).1
    simp only at hw1 hw2 hl ⊢
    have e1 : upd (upd x j w) j (x j) = x := by simp [upd]
    have e2 :
        ((free G (upd x j w) j).erase (upd x j w j)).card = ((free G x j).erase (x j)).card := by
      rw [free_upd_self, show upd x j w j = w from Function.update_self .., card_erase_of_mem hw2,
        card_erase_of_mem (self_free hl j)]
    rw [e1, e2, ← add_div, swTerm_anti, zero_div]
  · rintro ⟨x, w⟩ hp _ e
    have hw1 := (mem_erase.mp (mem_sigma.mp hp).2).1
    exact hw1 (congrArg Sigma.snd e).symm
  · rintro ⟨x, w⟩ hp
    obtain ⟨hx, hw⟩ := mem_sigma.mp hp
    obtain ⟨hw1, hw2⟩ := mem_erase.mp hw
    obtain ⟨hc, hv⟩ := mem_filter.mp hx
    obtain ⟨hl, hS⟩ := mem_cell.mp hc
    simp only at hw1 hw2 hl hv hS ⊢
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_cell.mpr ⟨legal_upd hl hw2, fun r hr => ?_⟩, ?_⟩,
      mem_erase.mpr ⟨?_, ?_⟩⟩
    · show upd x j w r = x₀ r
      rw [upd, Function.update_of_ne (fun e : r = j => hjS (e ▸ hr))]; exact hS r hr
    · show upd x j w A = v
      rw [upd, Function.update_of_ne hjA.symm]; exact hv
    · show x j ≠ upd x j w j
      rw [show upd x j w j = w from Function.update_self ..]; exact hw1.symm
    · show x j ∈ free G (upd x j w) j
      rw [free_upd_self]; exact self_free hl j
  · rintro ⟨x, w⟩ _
    simp [upd]

/-! ## The weight is not used up -/

theorem g_nonneg (L : Layout G) (A : R) (E : Finset R) (x : Choice R) : 0 ≤ L.g A E x :=
  div_nonneg (Nat.cast_nonneg _) UNIT_pos.le

/-- The free labels of a row carry at least the weight `flo`. -/
theorem flo_le_free (L : Layout G) {A : R} {E : Finset R} (hE : E.card < 13) {x : Choice R}
    (hx : Legal G x) :
    (flo E.card : ℝ) / UNIT ≤ ∑ a ∈ free G x A, L.g A E (upd x A a) := by
  have e : ∀ a ∈ free G x A, L.g A E (upd x A a) = L.g A E x := fun a _ => by
    unfold g; rw [state_upd_self]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  unfold g
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ UNIT_pos.le
  have hn : flo E.card ≤ (free G x A).card * wt E.card (state G x A) := by
    obtain ⟨h0, h5, h⟩ := state_cases hx univ A
    obtain ⟨f1, f2, f3, f4⟩ := flo_le _ hE _ h5 h0
    unfold state
    rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h3, h⟩ | h <;> rw [h]
    · exact f1
    · exact f2
    · exact f3 h3
    · exact f4
  exact_mod_cast hn

theorem Good.rho0_ge (h : L.Good) {A : R} {E : Finset R} (hE : E.card < 13) {x : Choice R}
    (hx : Legal G x) :
    (flo E.card : ℝ) / UNIT ≤ L.rho0 A E x := by
  unfold rho0
  set K := L.fill (A, x A) (E ∩ L.star (A, x A)) x with hK
  have hAQ : A ∉ (insert A (L.star (A, x A)))ᶜ ∪ (E ∩ L.star (A, x A)) := by
    rw [mem_union, not_or, mem_compl, not_not]
    exact ⟨mem_insert_self _ _, fun e => h.A_notMem_star A _ (mem_inter.mp e).2⟩
  have hxK : x ∈ K.filter fun y => y A = x A := mem_filter.mpr ⟨mem_cell_self hx, rfl⟩
  have hc : (0 : ℝ) < (K.filter fun y => y A = x A).card := by exact_mod_cast card_pos.mpr ⟨x, hxK⟩
  rw [le_div_iff₀ hc]
  have hin : ∀ y ∈ K.filter (fun y => y A = x A), Legal G y := fun y hy =>
    (mem_cell.mp (mem_filter.mp hy).1).1
  calc (flo E.card : ℝ) / UNIT * (K.filter fun y => y A = x A).card
      = ∑ _y ∈ K.filter (fun y => y A = x A), (flo E.card : ℝ) / UNIT := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ K.filter (fun y => y A = x A), ∑ a ∈ free G y A, L.g A E (upd y A a) :=
        sum_le_sum fun y hy => L.flo_le_free hE (hin y hy)
    _ = ∑ p ∈ (K.filter fun y => y A = x A).sigma fun y => free G y A, L.g A E (upd p.1 A p.2) := by
      rw [sum_sigma']
    _ = ∑ z ∈ ((K.filter fun y => y A = x A).sigma fun y => free G y A).image
      (fun p => upd p.1 A p.2), L.g A E z := by
        rw [sum_image]
        rintro ⟨y, a⟩ hp ⟨y', a'⟩ hp' e
        have hy := (mem_filter.mp (mem_sigma.mp (mem_coe.mp hp)).1).2
        have hy' := (mem_filter.mp (mem_sigma.mp (mem_coe.mp hp')).1).2
        simp only at e hy hy'
        have ea : a = a' := by simpa [upd] using congrFun e A
        have ey : y = y' := by
          funext r
          by_cases hr : r = A
          · rw [hr, hy, hy']
          · simpa [upd, hr] using congrFun e r
        rw [ea, ey]
    _ ≤ ∑ z ∈ K, L.g A E z := by
        refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => L.g_nonneg A E z
        obtain ⟨⟨y, a⟩, hp, rfl⟩ := mem_image.mp hz
        obtain ⟨h1, h2⟩ := mem_sigma.mp hp
        obtain ⟨h3, h4⟩ := mem_cell.mp (mem_filter.mp h1).1
        refine mem_cell.mpr ⟨legal_upd h3 h2, fun r hr => ?_⟩
        rw [upd, Function.update_of_ne (fun e : r = A => hAQ (e ▸ hr))]
        exact h4 r hr

/-- Two donors with two common neighbours in a row are equal. -/
theorem Good.donor_unique (h : L.Good) {A : R} {u u' : Vertex R} {b c : Label} (hbc : b ≠ c)
    (h1 : G.adj u (A, b)) (h2 : G.adj u (A, c))
    (h3 : G.adj u' (A, b)) (h4 : G.adj u' (A, c)) : u = u' := by
  have hu := mem_donors_of_two hbc h1 h2
  have hu' := mem_donors_of_two hbc h3 h4
  rw [h.donors_eq A] at hu hu'
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu'
  have eb : ((A, b) : Vertex R) = L.lab A ((L.σ A).symm b) := by simp [lab]
  have ec : ((A, c) : Vertex R) = L.lab A ((L.σ A).symm c) := by simp [lab]
  have hbc' : (L.σ A).symm b ≠ (L.σ A).symm c := fun e => hbc ((L.σ A).symm.injective e)
  rw [eb] at h1 h3
  rw [ec] at h2 h4
  generalize (L.σ A).symm b = b' at *
  generalize (L.σ A).symm c = c' at *
  have key : i = j := by
    by_cases q3 : qtype G A = 3
    · rw [h.d_three A q3 i hi] at h1 h2
      rw [h.d_three A q3 j hj] at h3 h4
      rw [dix, ite_eq_left q3] at hi hj
      simp only [mem_insert, mem_singleton] at hi hj
      clear eb ec hu hu'
      have hb := b'.isLt
      have hc := c'.isLt
      have b3 : b'.val ≠ 3 := fun e => h1.1 (Fin.ext e)
      have c3 : c'.val ≠ 3 := fun e => h2.1 (Fin.ext e)
      have ne : b'.val ≠ c'.val := fun e => hbc' (Fin.ext e)
      have := h1.2; have := h2.2; have := h3.2; have := h4.2
      omega
    · by_cases q2 : qtype G A = 2
      · rw [h.d_two A q2 i hi] at h1 h2
        rw [h.d_two A q2 j hj] at h3 h4
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hbc'
        · rcases h4 with h4 | h4
          · exact absurd (h1.trans h4.symm) hbc'
          · exact h2.symm.trans h4
        · rcases h3 with h3 | h3
          · exact absurd (h3.trans h2.symm) hbc'
          · exact h1.symm.trans h3
        · exact absurd (Fin.ext (h1.trans h2.symm)) hbc'
      · simp [dix, q3, q2] at hi
  rw [key]

/-- The rows from which a switch leaves one free label in `A`. -/
def givers (G : Graph R) (J : Finset R) (x : Choice R) (A : R) : Finset R :=
  J.filter fun j => ∃ w ∈ (free G x j).erase (x j), (free G x A).card ≠ 1 ∧
    (free G (upd x j w) A).card = 1

/-- At a giving switch, the new selection hits every other free label. -/
theorem hit_of_switch {x : Choice R} (hx : Legal G x) {A j : R} (hj : j ≠ A) {w : Label}
    (hw : w ∈ free G x j)
    (h1 : (free G (upd x j w) A).card = 1) {b : Label} (hb : b ∈ free G x A) (hbx : b ≠ x A) :
      G.adj (A, b) (j, w) := by
  have hl := legal_upd hx hw
  have hs : x A ∈ free G (upd x j w) A := by
    have := self_freeOn hl univ A
    rwa [upd, Function.update_of_ne hj.symm] at this
  have hn : b ∉ free G (upd x j w) A := fun e => hbx (card_le_one.mp h1.le b e (x A) hs)
  rw [free, mem_freeOn] at hn
  push Not at hn
  obtain ⟨k, _, e⟩ := hn
  by_cases hk : k = j
  · subst hk
    rwa [upd, Function.update_self] at e
  · rw [upd, Function.update_of_ne hk] at e
    exact absurd e (mem_freeOn.mp hb k (mem_univ k))

theorem givers_two {x : Choice R} (hx : Legal G x) {A : R} {J : Finset R} (hJ : A ∉ J)
    (h2 : 2 ≤ (free G x A).card) :
    (givers G J x A).card ≤ 2 := by
  obtain ⟨b, hb, hbx⟩ := exists_mem_ne h2 (x A)
  have hc : (nbrs G (A, b)).card ≤ 2 := by
    have h := G.cap (A, b)
    have e : {y | G.adj (A, b) y} = ↑(nbrs G (A, b)) := by ext; simp [nbrs]
    rwa [e, Set.ncard_coe_finset] at h
  refine (card_le_card (t := (nbrs G (A, b)).image Prod.fst) fun j hj => ?_).trans
    (card_image_le.trans hc)
  obtain ⟨hjJ, w, hw, _, h1⟩ := mem_filter.mp hj
  have := hit_of_switch hx (fun e : j = A => hJ (e ▸ hjJ)) (mem_erase.mp hw).2 h1 hb hbx
  exact mem_image.mpr ⟨(j, w), by simpa [nbrs] using this, rfl⟩

theorem Good.givers_one (h : L.Good) {x : Choice R} (hx : Legal G x) {A : R}
    {J : Finset R} (hJ : A ∉ J)
    (h3 : 3 ≤ (free G x A).card) : (givers G J x A).card ≤ 1 := by
  have h2 : 1 < ((free G x A).erase (x A)).card := by
    rw [card_erase_of_mem (self_free hx A)]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp h2
  obtain ⟨hbx, hb⟩ := mem_erase.mp hb
  obtain ⟨hcx, hc⟩ := mem_erase.mp hc
  refine card_le_one.mpr fun j hj j' hj' => ?_
  obtain ⟨hjJ, w, hw, _, h1⟩ := mem_filter.mp hj
  obtain ⟨hjJ', w', hw', _, h1'⟩ := mem_filter.mp hj'
  have n : j ≠ A := fun e : j = A => hJ (e ▸ hjJ)
  have n' : j' ≠ A := fun e : j' = A => hJ (e ▸ hjJ')
  have hw := (mem_erase.mp hw).2
  have hw' := (mem_erase.mp hw').2
  exact congrArg Prod.fst
    (h.donor_unique hbc (G.symm (hit_of_switch hx n hw h1 hb hbx))
    (G.symm (hit_of_switch hx n hw h1 hc hcx))
    (G.symm (hit_of_switch hx n' hw' h1' hb hbx)) (G.symm (hit_of_switch hx n' hw' h1' hc hcx)))

/-- The largest transfer out of the state `k`. -/
def dmax (k r : ℕ) : ℕ := (range 12).sup fun i => dlt i k r

theorem gain_ge (L : Layout G) {x : Choice R} (hx : Legal G x) (A : R) (E : Finset R) :
    -((givers G (L.T A \ E) x A).card * (dmax (state G x A) E.card / UNIT : ℝ)) ≤ L.gain x A E := by
  have hD : (0 : ℝ) ≤ dmax (state G x A) E.card / UNIT := div_nonneg (Nat.cast_nonneg _) UNIT_pos.le
  rw [gain_eq, ← nsmul_eq_mul, ← sum_const, givers, sum_filter, ← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  set W := (free G x j).erase (x j) with hW
  have hterm : ∀ w ∈ W, -(if ∃ w ∈ W, (free G x A).card ≠ 1 ∧ (free G (upd x j w) A).card = 1 then
      (dmax (state G x A) E.card / UNIT : ℝ) else 0) ≤ swTerm (G := G) A E.card x (upd x j w) := by
    intro w hw
    have hpos : (0 : ℝ) ≤ if ∃ w ∈ W, (free G x A).card ≠ 1 ∧ (free G (upd x j w) A).card = 1 then
      (dmax (state G x A) E.card / UNIT : ℝ) else 0 := by
        split_ifs <;> first | exact hD | exact le_rfl
    unfold swTerm
    by_cases h1 : (free G x A).card = 1 ∧ (free G (upd x j w) A).card ≠ 1
    · rw [ite_eq_left h1]
      exact le_trans (neg_nonpos.mpr hpos) (div_nonneg (Nat.cast_nonneg _) UNIT_pos.le)
    rw [ite_eq_right h1]
    by_cases h3 : (free G x A).card ≠ 1 ∧ (free G (upd x j w) A).card = 1
    · rw [ite_eq_left h3, ite_eq_left ⟨w, hw, h3⟩]
      refine neg_le_neg (div_le_div_of_nonneg_right ?_ UNIT_pos.le)
      rw [tr_fst]
      have hs := (state_range (legal_upd hx (mem_erase.mp hw).2) univ A).2
      exact_mod_cast le_sup (f := fun i => dlt i (state G x A) E.card) (mem_range.mpr hs)
    · rw [ite_eq_right h3]
      exact neg_nonpos.mpr hpos
  rcases W.eq_empty_or_nonempty with he | hne
  · simp [he]
  · have hc : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hne
    rw [← sum_div, le_div_iff₀ hc]
    refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
    rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Positivity of the weights.** -/
theorem Good.weight_pos (h : L.Good) {A : R} {E : Finset R} (hE : E ⊆ L.T A) {x : Choice R}
    (hx : Legal G x) :
    0 < L.rho0 A E x + L.gain x A E := by
  have hr : E.card < 13 := by have := card_le_card hE; rw [h.T_card] at this; omega
  have hJ : A ∉ L.T A \ E := fun e => h.T_not A (mem_sdiff.mp e).1
  have h1 := h.rho0_ge (A := A) hr hx
  have h2 := L.gain_ge hx A E
  have hs : state G x A < 12 := (state_range hx univ A).2
  have hT : (givers G (L.T A \ E) x A).card ≤ 12 - E.card := by
    refine (card_filter_le _ _).trans ?_
    rw [card_sdiff_of_subset hE, h.T_card]
  have key : (givers G (L.T A \ E) x A).card * dmax (state G x A) E.card < flo E.card := by
    obtain ⟨i, hi, e⟩ := exists_mem_eq_sup (range 12) ⟨0, by simp⟩ fun i =>
      dlt i (state G x A) E.card
    rw [show dmax (state G x A) E.card = dlt i (state G x A) E.card from e, mul_comm]
    obtain ⟨m0, m5, hc⟩ := state_cases hx univ A
    change 0 < (free G x A).card at m0
    change (free G x A).card < 5 at m5
    simp only [show ∀ y : Choice R, freeOn G univ y A = free G y A from fun _ => rfl,
      show stateOn G univ x A = state G x A from rfl] at hc
    rcases give_lt _ hr _ hs i (mem_range.mp hi) with h0 | ⟨hk, hlt⟩ | ⟨hk, hlt⟩
    · rw [h0, zero_mul]; exact flo_pos _ hr
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_min ?_ hT)) hlt
      exact givers_two hx hJ (by omega)
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_min ?_ hT)) hlt
      exact h.givers_one hx hJ (by omega)
  have key' : ((givers G (L.T A \ E) x A).card : ℝ) * (dmax (state G x A) E.card / UNIT) <
      (flo E.card : ℝ) / UNIT := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by exact_mod_cast key) UNIT_pos
  linarith

/-! ## The condition on the weights -/

theorem Good.sum_rho0 (h : L.Good) {A : R} {S : Finset R} {x₀ : Choice R}
    (hAS : A ∉ S) (v : Label) :
    ∑ x ∈ (cell G S x₀).filter (fun x => x A = v), L.rho0 A (S ∩ L.T A) x ≤ ∑ x ∈ cell G S x₀,
      L.g A (S ∩ L.T A) x := by
  set E := S ∩ L.T A with hE
  set Q := (insert A (L.star (A, v)))ᶜ ∪ (E ∩ L.star (A, v)) with hQ
  have hSQ : S ⊆ Q := by
    intro s hs
    rw [hQ, mem_union]
    by_cases hst : s ∈ L.star (A, v)
    · exact Or.inr (mem_inter.mpr ⟨mem_inter.mpr ⟨hs, h.star_T A v hst⟩, hst⟩)
    · refine Or.inl (mem_compl.mpr fun e => ?_)
      rcases mem_insert.mp e with e | e
      · exact hAS (e ▸ hs)
      · exact hst e
  have hsub : cell G S x₀ ⊆ legal G := fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_cell.mp hx).1⟩
  have e1 : ∑ x ∈ (cell G S x₀).filter (fun x => x A = v), L.rho0 A E x =
      ∑ x ∈ legal G, if x ∈ cell G S x₀ ∧ x A = v then L.rho0 A E x else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨hsub hx.1, hx⟩, fun hx => hx.2⟩
  have e2 : ∑ x ∈ cell G S x₀, L.g A E x = ∑ x ∈ legal G,
      if x ∈ cell G S x₀ then L.g A E x else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨hsub hx, hx⟩, fun hx => hx.2⟩
  rw [e1, e2]
  refine sum_le_of_cells Q _ _ fun z hz => ?_
  by_cases hzS : z ∈ cell G S x₀
  · have hin : ∀ y ∈ cell G Q z, y ∈ cell G S x₀ := fun y hy => by
      obtain ⟨hl, hy⟩ := mem_cell.mp hy
      exact mem_cell.mpr ⟨hl, fun r hr => (hy r (hSQ hr)).trans ((mem_cell.mp hzS).2 r hr)⟩
    rw [sum_congr rfl fun y hy => ite_eq_left (hin y hy),
      sum_congr rfl fun y hy => if_congr (and_iff_right (hin y hy)) rfl rfl, ← sum_filter]
    have hN : 0 ≤ ∑ y ∈ cell G Q z, L.g A E y := sum_nonneg fun y _ => L.g_nonneg A E y
    have hr : ∀ y ∈ (cell G Q z).filter (fun y => y A = v), L.rho0 A E y =
        (∑ y ∈ cell G Q z, L.g A E y) / ((cell G Q z).filter fun y => y A = v).card := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      unfold rho0 fill
      simp only [hy2]
      rw [← hQ, cell_eq (mem_cell.mp hy1).2]
    rw [sum_congr rfl hr, sum_const, nsmul_eq_mul]
    by_cases hc : (((cell G Q z).filter fun y => y A = v).card : ℝ) = 0
    · rw [hc, zero_mul]; exact hN
    · rw [mul_div_cancel₀ _ hc]
  · have hout : ∀ y ∈ cell G Q z, y ∉ cell G S x₀ := fun y hy hyS => hzS <| by
      obtain ⟨_, hy⟩ := mem_cell.mp hy
      exact mem_cell.mpr ⟨hz, fun r hr => (hy r (hSQ hr)).symm.trans ((mem_cell.mp hyS).2 r hr)⟩
    rw [sum_congr rfl fun y hy => ite_eq_right (hout y hy), sum_congr rfl fun y hy =>
      ite_eq_right fun e =>
      hout y hy e.1]

/-- **The field `weight`.** -/
theorem Good.weight (h : L.Good) : ∀ A S x₀ v, A ∉ S → Legal G x₀ →
    ∑ x ∈ (cell G S x₀).filter (fun x => x A = v), L.rho A (S ∩ L.T A) x ≤ ∑ x ∈ cell G S x₀,
      L.g A (S ∩ L.T A) x := by
  intro A S x₀ v hA _
  have e : ∀ x ∈ (cell G S x₀).filter (fun x => x A = v), L.rho A (S ∩ L.T A) x =
      L.rho0 A (S ∩ L.T A) x + L.gain x A (S ∩ L.T A) := fun x hx =>
    ite_eq_left (h.weight_pos inter_subset_right (mem_cell.mp (mem_filter.mp hx).1).1)
  rw [sum_congr rfl e, sum_add_distrib, sum_gain h v, add_zero]
  exact h.sum_rho0 hA v

end Layout
end DegreeTwo.Entropy
