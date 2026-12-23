module

public import DegreeTwo.Entropy.AtomsCell

@[expose] public section

/-!
# The atoms

`Layout.Good.atom`: the field `atom` of `Layout.Checks`.
-/

noncomputable section
open Classical Finset DegreeTwo.Cover
namespace DegreeTwo.Entropy

theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact iff_of_eq Nat.ble_eq

theorem atomGo_eq (t n e W C k mv cap : ℕ) : ∀ m, atomGo t n e W C k mv cap m =
    ∑ r ∈ range m, if e ≤ r ∧ r - e ≤ 13 - n then ((rankProb r * (13 - n).choose (r - e) : ℕ) : ℤ) *
      rankVal t W C k mv cap r else 0
  | 0 => rfl
  | m+1 => by
    rw [atomGo, atomGo_eq t n e W C k mv cap m, sum_range_succ, binom_eq_choose, ble_dec, ble_dec]
    congr 1
    by_cases h1 : e ≤ m <;> by_cases h2 : m - e ≤ 13 - n <;>
      simp [h1, h2]

/-- An atom as a sum over the number of further earlier rows. -/
theorem atomVal_eq {t n e W k mv cap : ℕ} (h : e + (13 - n) < 13) : atomVal t n e W k mv cap =
    ∑ q ∈ range (13 - n + 1), ((rankProb (e + q) * (13 - n).choose q : ℕ) : ℤ) *
      rankVal t (W % Nat.pow 256 11) (W / Nat.pow 256 11) k mv cap (e + q) := by
  unfold atomVal
  rw [Cover.force_eq, Cover.force_eq, atomGo_eq, ← sum_filter]
  symm
  refine sum_bij' (fun q _ => e + q) (fun r _ => r - e) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have := mem_range.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
  · intro r hr
    have := (mem_filter.mp hr).2
    exact mem_range.mpr (by omega)
  · intro q _; simp
  · intro r hr
    have := (mem_filter.mp hr).2
    omega
  · intro q _
    rw [Nat.add_sub_cancel_left]

namespace Layout
variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G}

/-- The transfers through all later rows, for a set `U` of exterior rows that contains all with a
transfer. -/
theorem Good.flux_total (h : L.Good) {x : Choice R} (hx : Legal G x) {A : R} {U E : Finset R}
    (hU : U ⊆ L.T A \ L.star (A, x A)) (hM : (L.T A \ L.star (A, x A)).filter (L.Mov x A) ⊆ U)
      (f k : ℕ → ℕ → ℝ) :
    ∑ j ∈ L.T A \ E, L.flux x A j f k = ∑ s ∈ range 12,
      (((∑ j ∈ L.star (A, x A) \ (E ∩ L.star (A, x A)), L.nv x A j s : ℕ) : ℝ) / 6 +
        ((∑ j ∈ U \ E, L.nv x A j s : ℕ) : ℝ) / 6) *
        (if (free G x A).card = 1 then f (state G x A) s else k s (state G x A)) := by
  set St := L.star (A, x A) with hSt
  have hST : St ⊆ L.T A := h.star_T A _
  have hsub : (St \ (E ∩ St)) ∪ (U \ E) ⊆ L.T A \ E := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨a, b⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨hST a, fun e => b (mem_inter.mpr ⟨e, a⟩)⟩
    · obtain ⟨a, b⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hU a)).1, b⟩
  have hd : Disjoint (St \ (E ∩ St)) (U \ E) := disjoint_left.mpr fun j hj hj' =>
    (mem_sdiff.mp (hU (mem_sdiff.mp hj').1)).2 (mem_sdiff.mp hj).1
  rw [← sum_subset hsub, sum_union hd]
  · simp only [flux_eq hx]
    rw [sum_comm, sum_comm (s := U \ E), ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, ← sum_mul, ← add_mul, ← sum_div, ← sum_div, Nat.cast_sum, Nat.cast_sum]
  · intro j hj hj'
    have hj := mem_sdiff.mp hj
    have hno : ¬ L.Mov x A j := by
      intro hm
      apply hj'
      by_cases hs : j ∈ St
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs, fun e => hj.2 (mem_inter.mp e).1⟩)
      · exact mem_union_right _
          (mem_sdiff.mpr ⟨hM (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj.1, hs⟩, hm⟩), hj.2⟩)
    have h0 := nv_sum (L := L) hx A j
    rw [ite_eq_right hno, Nat.le_zero, sum_eq_zero_iff] at h0
    rw [flux_eq hx]
    exact sum_eq_zero fun s hs => by rw [h0 s hs]; simp

/-- The volume of a set of rows is at most the number of those with a transfer. -/
theorem vol_le {x : Choice R} (hx : Legal G x) (A : R) (J : Finset R) :
    ∑ s ∈ range 12, ((∑ j ∈ J, L.nv x A j s : ℕ) : ℝ) / 6 ≤ (J.filter (L.Mov x A)).card := by
  have h1 : ∑ s ∈ range 12, ∑ j ∈ J, L.nv x A j s ≤ 6 * (J.filter (L.Mov x A)).card := by
    rw [sum_comm]
    refine (sum_le_sum fun j _ => nv_sum hx A j).trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← sum_div, div_le_iff₀ (by norm_num), mul_comm]
  exact_mod_cast h1

/-- The states with one free label are those that receive. -/
theorem state_one {x : Choice R} (hx : Legal G x) (A : R) :
    ((free G x A).card = 1 → ∀ e ∈ TRANSFERS, e.2.1 ≠ state G x A) ∧
      ((free G x A).card ≠ 1 → ∀ e ∈ TRANSFERS, e.1 ≠ state G x A ∨ state G x A = 11) := by
  obtain ⟨m0, m5, hc⟩ := state_cases hx univ A
  change 0 < (free G x A).card at m0
  change (free G x A).card < 5 at m5
  change (qtype G A = 0 ∧ state G x A = (free G x A).card) ∨
    (qtype G A ≠ 0 ∧ _ ∧ state G x A = 4 + (free G x A).card) ∨
    ((free G x A).card < 3 ∧ state G x A = 8 + (free G x A).card) ∨ state G x A = 11 at hc
  constructor
  · intro h1 e he
    have := (get_states e he).2
    omega
  · intro h1 e he
    have := (get_states e he).1
    omega

/-- With two selected donors one label is free. -/
theorem Good.state_eleven (h : L.Good) {x : Choice R} (hx : Legal G x) {A : R}
    (hk : state G x A = 11) : (free G x A).card = 1 := by
  obtain ⟨m0, m5, _⟩ := state_cases hx univ A
  change 0 < (free G x A).card at m0
  change (free G x A).card < 5 at m5
  have hq : qtype G A ≠ 0 := by
    intro h0
    unfold state stateOn stateOf at hk
    rw [ite_eq_left h0] at hk
    change (free G x A).card = 11 at hk
    omega
  have hh : 1 < hitsOn G univ x A := by
    by_contra hc
    unfold state stateOn stateOf at hk
    rw [ite_eq_right hq] at hk
    split_ifs at hk with a b
    · change 4 + (free G x A).card = 11 at hk; omega
    · -- a selected donor leaves at most two labels
      obtain ⟨u, hu⟩ := card_pos.mp (show 0 < hitsOn G univ x A by omega)
      obtain ⟨hd, _, hs⟩ := mem_filter.mp hu
      have eu : (u.1, x u.1) = u := Prod.ext rfl hs
      have h2 := mem_donors.mp hd
      have hdj : Disjoint (free G x A) (hits G A u) := disjoint_left.mpr fun a ha hb =>
        mem_freeOn.mp ha u.1 (mem_univ _) (eu.symm ▸ G.symm (mem_hits.mp hb))
      have := card_le_univ (free G x A ∪ hits G A u)
      rw [card_union_of_disjoint hdj, Fintype.card_fin] at this
      change 8 + (free G x A).card = 11 at hk
      omega
    · omega
  obtain ⟨u, hu, u', hu', hne⟩ := one_lt_card.mp hh
  obtain ⟨hd, _, hs⟩ := mem_filter.mp hu
  obtain ⟨hd', _, hs'⟩ := mem_filter.mp hu'
  have eu : (u.1, x u.1) = u := Prod.ext rfl hs
  have eu' : (u'.1, x u'.1) = u' := Prod.ext rfl hs'
  have c1 := mem_donors.mp hd
  have c2 := mem_donors.mp hd'
  have hdj : Disjoint (free G x A) (hits G A u ∪ hits G A u') := disjoint_left.mpr fun a ha hb => by
    rcases mem_union.mp hb with hb | hb
    · exact mem_freeOn.mp ha u.1 (mem_univ _) (eu.symm ▸ G.symm (mem_hits.mp hb))
    · exact mem_freeOn.mp ha u'.1 (mem_univ _) (eu'.symm ▸ G.symm (mem_hits.mp hb))
  have h3 : 3 ≤ (hits G A u ∪ hits G A u').card := by
    by_contra hc
    have e1 : hits G A u = hits G A u ∪ hits G A u' :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have e2 : hits G A u' = hits G A u ∪ hits G A u' :=
      eq_of_subset_of_card_le subset_union_right (by omega)
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_two_of_mem_donors hd
    have hp' : p ∈ hits G A u' := by rw [e2, ← e1]; exact mem_hits.mpr hp
    have hq' : q ∈ hits G A u' := by rw [e2, ← e1]; exact mem_hits.mpr hq
    exact hne (Good.donor_unique h hpq hp hq (mem_hits.mp hp') (mem_hits.mp hq'))
  have := card_le_univ (free G x A ∪ (hits G A u ∪ hits G A u'))
  rw [card_union_of_disjoint hdj, Fintype.card_fin] at this
  omega

/-- The gifts at the caps are less than the weight. -/
theorem gifts {x : Choice R} (hx : Legal G x) {A : R} (_h1 : (free G x A).card ≠ 1) {r n : ℕ}
    (hr : r < 13) (hn : n ≤ 12 - r)
    (hc : n ≤ if 3 ≤ (free G x A).card then 1 else 2) : n * dmax (state G x A) r < flo r := by
  obtain ⟨i, hi, e⟩ := exists_mem_eq_sup (range 12) ⟨0, by simp⟩ fun i => dlt i (state G x A) r
  rw [show dmax (state G x A) r = dlt i (state G x A) r from e, mul_comm]
  have hs : state G x A < 12 := (state_range hx univ A).2
  have h2 : n ≤ 2 := by split_ifs at hc <;> omega
  rcases give_lt _ hr _ hs i (mem_range.mp hi) with h0 | ⟨hk, hlt⟩ | ⟨hk, hlt⟩
  · rw [h0, zero_mul]; exact flo_pos _ hr
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_min h2 hn)) hlt
  · obtain ⟨_, m5, hcs⟩ := state_cases hx univ A
    change (free G x A).card < 5 at m5
    change (qtype G A = 0 ∧ state G x A = (free G x A).card) ∨
      (qtype G A ≠ 0 ∧ _ ∧ state G x A = 4 + (free G x A).card) ∨
      ((free G x A).card < 3 ∧ state G x A = 8 + (free G x A).card) ∨ state G x A = 11 at hcs
    have h3 : 3 ≤ (free G x A).card := by omega
    rw [ite_eq_left h3] at hc
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_min hc hn)) hlt

section
attribute [local irreducible] TRANSFERS WEIGHT rankVal dot logLo UNIT cellOf massOf

/-- **One set of earlier rows.** -/
theorem Good.rank_le (h : L.Good) {x : Choice R} (hx : Legal G x) {A : R} {U E : Finset R}
    (hU : U ⊆ L.T A \ L.star (A, x A)) (hM : (L.T A \ L.star (A, x A)).filter (L.Mov x A) ⊆ U)
    (hu : U.card = L.expoOf (A, x A) x) (hE : E ⊆ L.T A) :
    ((rankVal TERMS (L.cellOf (A, x A) (E ∩ L.star (A, x A)) x % Nat.pow 256 11)
      (L.cellOf (A, x A) (E ∩ L.star (A, x A)) x / Nat.pow 256 11)
      (state G x A) (∑ j ∈ L.star (A, x A) \ (E ∩ L.star (A, x A)), L.massOf x A j) (U \ E).card
        E.card : ℤ) : ℝ) ≤
      UNIT * (Real.log (L.rho A E x / 2) + 1 - L.g A E x - L.tax x A E) := by
  set St := L.star (A, x A) with hSt
  set P := E ∩ St with hP
  have hr : E.card < 13 := by have := card_le_card hE; rw [h.T_card] at this; omega
  obtain ⟨c1, c2⟩ := h.cell_val x A P hr
  set W := L.cellOf (A, x A) P x with hW
  set K := L.fill (A, x A) P x with hK
  have hxK : x ∈ K.filter fun y => y A = x A := mem_filter.mpr ⟨mem_cell_self hx, rfl⟩
  have hC : 0 < W / Nat.pow 256 11 := by rw [c1]; exact card_pos.mpr ⟨x, hxK⟩
  have hC' : (0 : ℝ) < ((W / Nat.pow 256 11 : ℕ) : ℝ) := by exact_mod_cast hC
  -- the weight before the transfers
  have hrho : L.rho0 A E x = (dot (WEIGHT.getD E.card []) (W % Nat.pow 256 11) : ℝ) /
      (UNIT * ((W / Nat.pow 256 11 : ℕ) : ℝ)) := by
    rw [c2, c1]
    unfold rho0 g
    rw [← sum_div, div_div, Nat.cast_sum]
  have hflo := h.rho0_ge (A := A) hr hx
  rw [hrho, div_le_div_iff₀ UNIT_pos (mul_pos UNIT_pos hC')] at hflo
  have hflo' : (flo E.card : ℝ) * ((W / Nat.pow 256 11 : ℕ) : ℝ) ≤
      dot (WEIGHT.getD E.card []) (W % Nat.pow 256 11) :=
    le_of_mul_le_mul_right ((le_of_eq (by ring)).trans hflo) UNIT_pos
  have hD : 0 < dot (WEIGHT.getD E.card []) (W % Nat.pow 256 11) := by
    have h0 : (0 : ℝ) < flo E.card := by exact_mod_cast flo_pos _ hr
    have : (0 : ℝ) < dot (WEIGHT.getD E.card []) (W % Nat.pow 256 11) :=
      lt_of_lt_of_le (mul_pos h0 hC') hflo'
    exact_mod_cast this
  have hpos := h.weight_pos (A := A) hE hx
  have erho : L.rho A E x = L.rho0 A E x + L.gain x A E := ite_eq_left hpos
  -- the volumes
  let V : ℕ → ℕ := fun s => ∑ j ∈ St \ P, L.nv x A j s
  let v : ℕ → ℝ := fun s => ((∑ j ∈ U \ E, L.nv x A j s : ℕ) : ℝ) / 6
  have hSt3 : (St \ P).card ≤ 3 := (card_le_card sdiff_subset).trans (h.star_le _).1
  have hV64 : ∀ s, (if s < 12 then V s else 0) < 64 := by
    intro s
    split_ifs with hs
    · calc V s ≤ ∑ _j ∈ St \ P, 6 := sum_le_sum fun j _ => nv_le hx A j hs
        _ = (St \ P).card * 6 := by rw [sum_const, smul_eq_mul]
        _ < 64 := by omega
    · norm_num
  have hmass : ∑ j ∈ St \ P, L.massOf x A j = ∑ s ∈ range 12,
      (if s < 12 then V s else 0) * 64 ^ s := by
    simp only [massOf_eq hx]
    rw [sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [ite_eq_left (mem_range.mp hs), ← sum_mul]
  have hdig : ∀ s < 12, dig (∑ j ∈ St \ P, L.massOf x A j) 6 s = V s := fun s hs => by
    rw [hmass, dig_eq hV64 hs, ite_eq_left hs]
  have hv0 : ∀ s ∈ range 12, 0 ≤ v s := fun s _ => by positivity
  have hvs : ∑ s ∈ range 12, v s ≤ ((U \ E).card : ℕ) :=
    (vol_le hx A (U \ E)).trans (by exact_mod_cast card_filter_le _ _)
  have hgain :=
    h.flux_total hx (E := E) hU hM (fun i k => (tr i k E.card).1 / UNIT)
    (fun i k => -((tr i k E.card).1 / UNIT))
  have htax := h.flux_total hx (E := E) hU hM (fun i k => (tr i k E.card).2.1 / UNIT)
      (fun i k => -((tr i k E.card).2.2 / UNIT))
  change L.gain x A E = _ at hgain
  change L.tax x A E = _ at htax
  by_cases h1 : (free G x A).card = 1
  · have key := (rank_get (t := TERMS) hC ((state_one hx A).1 h1) hD hdig hv0 hvs).2
    simp only [ite_eq_left h1] at hgain htax
    rw [erho, hrho, hgain, htax]
    exact key
  · have hk11 : state G x A ≠ 11 := fun e => h1 (h.state_eleven hx e)
    have hcount : ((St \ P).filter (L.Mov x A)).card + (U \ E).card ≤ 12 - E.card ∧
        ((St \ P).filter (L.Mov x A)).card + (U \ E).card ≤ if 3 ≤
          (free G x A).card then 1 else 2 := by
      constructor
      · have hd : Disjoint ((St \ P).filter (L.Mov x A)) (U \ E) :=
          disjoint_left.mpr fun j hj hj' =>
          (mem_sdiff.mp (hU (mem_sdiff.mp hj').1)).2 (mem_sdiff.mp (mem_filter.mp hj).1).1
        rw [← card_union_of_disjoint hd, ← h.T_card A, ← card_sdiff_of_subset hE]
        refine card_le_card fun j hj => ?_
        rcases mem_union.mp hj with hj | hj
        · obtain ⟨a, b⟩ := mem_sdiff.mp (mem_filter.mp hj).1
          exact mem_sdiff.mpr ⟨h.star_T A _ a, fun e => b (mem_inter.mpr ⟨e, a⟩)⟩
        · obtain ⟨a, b⟩ := mem_sdiff.mp hj
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hU a)).1, b⟩
      · refine le_trans
          (add_le_add (card_le_card (filter_subset_filter _ sdiff_subset))
          (card_le_card sdiff_subset)) ?_
        rw [hu]
        exact (h.exterior hx A).2.2 h1
    have hgift := gifts hx h1 hr hcount.1 hcount.2
    have hΔ : ∀ s ∈ range 12, ((trL TRANSFERS s (state G x A) E.card).1 : ℝ) ≤
        (dmax (state G x A) E.card : ℕ) := by
      intro s hs
      have : (trL TRANSFERS s (state G x A) E.card).1 = dlt s (state G x A) E.card := tr_fst s _ _
      rw [this]
      exact_mod_cast le_sup (f := fun i => dlt i (state G x A) E.card) hs
    have hVs : (∑ s ∈ range 12, (V s : ℝ)) / 6 ≤ ((St \ P).filter (L.Mov x A)).card := by
      rw [sum_div]; exact vol_le hx A (St \ P)
    have hbig : ((∑ s ∈ range 12, (V s : ℝ)) / 6 + ((U \ E).card : ℕ)) *
        (dmax (state G x A) E.card : ℕ) * ((W / Nat.pow 256 11 : ℕ) : ℝ) <
        dot (WEIGHT.getD E.card []) (W % Nat.pow 256 11) := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hC') hflo'
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_left hVs _) (Nat.cast_nonneg _))
        ?_
      exact_mod_cast hgift
    have key :=
      (rank_give (t := TERMS) hC
      (fun e he => ((state_one hx A).2 h1 e he).resolve_right hk11) hdig hv0 hvs
      (Nat.cast_nonneg _) hΔ hbig).2
    simp only [ite_eq_right h1, mul_neg, sum_neg_distrib] at hgain htax
    rw [erho, hrho, hgain, htax, sub_neg_eq_add, ← sub_eq_add_neg]
    exact key

end

/-- **The atoms.** -/
theorem Good.atom (h : L.Good) : ∀ x, Legal G x → ∀ A, (L.atomSum (A, x A) x : ℝ) ≤
    RR * UNIT * avg (L.T A) fun E => Real.log (L.rho A E x / 2) + 1 - L.g A E x - L.tax x A E := by
  intro x hx A
  set St := L.star (A, x A) with hSt
  obtain ⟨e1, e2, _⟩ := h.exterior hx A
  have hST : St ⊆ L.T A := h.star_T A _
  have hSc : St.card ≤ 3 := (h.star_le _).1
  have hTS : (L.T A \ St).card = 12 - St.card := by rw [card_sdiff_of_subset hST, h.T_card]
  obtain ⟨U, hMU, hU, hu⟩ :=
    exists_subsuperset_card_eq (filter_subset (L.Mov x A) (L.T A \ St)) e1 (by omega)
  set u := L.expoOf (A, x A) x with hudef
  -- the integer term of a set of earlier rows
  let Ψ : Finset R → ℕ → ℕ → ℝ := fun P l r =>
    ((rankVal TERMS (L.cellOf (A, x A) P x % Nat.pow 256 11)
    (L.cellOf (A, x A) P x / Nat.pow 256 11) (state G x A) (∑ j ∈ St \ P, L.massOf x A j) l r : ℤ) :
      ℝ)
  have hN : ((L.T A \ St) \ U).card = 12 - St.card - u := by rw [card_sdiff_of_subset hU, hTS, hu]
  -- the right side dominates the sum of these terms
  have hright : ∑ E ∈ (L.T A).powerset, (rankProb E.card : ℝ) * Ψ (E ∩ St) (U \ E).card E.card ≤
      RR * UNIT * avg (L.T A) fun E => Real.log (L.rho A E x / 2) + 1 - L.g A E x -
        L.tax x A E := by
    unfold avg
    rw [mul_sum, h.T_card]
    refine sum_le_sum fun E hE => ?_
    have hE := mem_powerset.mp hE
    have hc : E.card ≤ 12 := h.T_card A ▸ card_le_card hE
    have hk := h.rank_le hx hU hMU hu hE
    rw [← RR_ow hc]
    have h0 : (0 : ℝ) ≤ RR * ow 12 E.card := by rw [RR_ow hc]; positivity
    calc (RR : ℝ) * ow 12 E.card * Ψ (E ∩ St) (U \ E).card E.card ≤
      RR * ow 12 E.card * (UNIT * _) := mul_le_mul_of_nonneg_left hk h0
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) hright
  -- the sum over the sets of earlier rows, split along the star, the padded rows and the rest
  rw [sum_split hST]
  unfold atomSum
  rw [← hSt, ← hudef, Int.cast_sum]
  refine sum_congr rfl fun P hP => ?_
  have hP := mem_powerset.mp hP
  have hPc := card_le_card hP
  rw [sum_split hU]
  have inner : ∀ V ∈ U.powerset, ∑ Q ∈ ((L.T A \ St) \ U).powerset,
      (rankProb (P ∪ (V ∪ Q)).card : ℝ) * Ψ ((P ∪ (V ∪ Q)) ∩ St) (U \ (P ∪ (V ∪ Q))).card
        (P ∪ (V ∪ Q)).card =
      ∑ q ∈ range (13 - (St.card + 1 + u) + 1), ((13 - (St.card + 1 + u)).choose q : ℝ) *
        ((rankProb (P.card + V.card + q) : ℝ) * Ψ P (u - V.card) (P.card + V.card + q)) := by
    intro V hV
    have hV := mem_powerset.mp hV
    rw [show 13 - (St.card + 1 + u) = ((L.T A \ St) \ U).card by omega,
      ← sum_by_card ((L.T A \ St) \ U) fun q =>
        (rankProb (P.card + V.card + q) : ℝ) * Ψ P (u - V.card) (P.card + V.card + q)]
    refine sum_congr rfl fun Q hQ => ?_
    have hQ := mem_powerset.mp hQ
    have q1 : ∀ j ∈ Q, j ∉ U ∧ j ∉ St := fun j hj =>
      ⟨(mem_sdiff.mp (hQ hj)).2, (mem_sdiff.mp (mem_sdiff.mp (hQ hj)).1).2⟩
    have v1 : ∀ j ∈ V, j ∉ St := fun j hj => (mem_sdiff.mp (hU (hV hj))).2
    have d1 : Disjoint V Q := disjoint_left.mpr fun j hj hj' => (q1 j hj').1 (hV hj)
    have d2 : Disjoint P (V ∪ Q) := disjoint_left.mpr fun j hj hj' =>
      (mem_union.mp hj').elim (fun e => v1 j e (hP hj)) fun e => (q1 j e).2 (hP hj)
    have a1 : (P ∪ (V ∪ Q)).card = P.card + V.card + Q.card := by
      rw [card_union_of_disjoint d2, card_union_of_disjoint d1, Nat.add_assoc]
    have a2 : (P ∪ (V ∪ Q)) ∩ St = P := by
      ext j
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨e | e | e, hj⟩
        · exact e
        · exact absurd hj (v1 j e)
        · exact absurd hj (q1 j e).2
      · exact fun e => ⟨.inl e, hP e⟩
    have a3 : (U \ (P ∪ (V ∪ Q))).card = u - V.card := by
      have : U \ (P ∪ (V ∪ Q)) = U \ V := by
        ext j
        simp only [mem_sdiff, mem_union, not_or]
        exact ⟨fun e => ⟨e.1, e.2.2.1⟩, fun e =>
          ⟨e.1, fun c => (mem_sdiff.mp (hU e.1)).2 (hP c), e.2, fun c => (q1 j c).1 e.1⟩⟩
      rw [this, card_sdiff_of_subset hV, hu]
    rw [a1, a2, a3]
  rw [sum_congr rfl inner, sum_by_card U fun w => ∑ q ∈ range (13 - (St.card + 1 + u) + 1),
    ((13 - (St.card + 1 + u)).choose q : ℝ) *
        ((rankProb (P.card + w + q) : ℝ) * Ψ P (u - w) (P.card + w + q)), hu,
          ← sum_range_reflect, Int.cast_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.mp hl
  rw [show u + 1 - 1 - l = u - l by omega, Nat.choose_symm (by omega : l ≤ u),
    show P.card + u - (u - l) = P.card + l by omega,
    atomVal_eq (by omega), Int.cast_mul, Int.cast_natCast]
  congr 1
  rw [Int.cast_sum]
  refine sum_congr rfl fun q _ => ?_
  push_cast
  ring

end Layout
end DegreeTwo.Entropy
