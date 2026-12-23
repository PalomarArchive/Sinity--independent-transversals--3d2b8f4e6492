module

public import DegreeTwo.Entropy.RowBase
public import DegreeTwo.Entropy.RowCheck
public import DegreeTwo.Entropy.Weights

@[expose] public section

/-!
# The row inequality

`Layout.Good.row`: the field `row` of `Layout.Checks`.
-/

noncomputable section
open Classical Finset DegreeTwo.Cover
namespace DegreeTwo.Entropy

theorem sumN_eq (f : ℕ → ℤ) : ∀ n, sumN f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n+1 => by rw [sumN, sumN_eq f n, sum_range_succ]

/-! ## Masks -/

theorem cond_num (b : Bool) : (cond b 1 0 : ℕ) = if b = true then 1 else 0 := by cases b <;> rfl

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, by rintro rfl; exact Nat.beq_refl a⟩

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (beq_iff.mp hh) h

theorem fr_eq {m : ℕ} {P : Label → Prop} (h' : ∀ a : Label, m.testBit a = true ↔ P a) :
    fr m = (univ.filter fun a => ¬ P a).card := by
  have h : ∀ a : Label, m.testBit a = decide (P a) := fun a => by
    rw [Bool.eq_iff_iff, h' a]; exact decide_eq_true_iff.symm
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [card_filter, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    at h0 h1 h2 h3
  unfold fr
  rw [h0, h1, h2, h3]
  by_cases p0 : P 0 <;> by_cases p1 : P 1 <;> by_cases p2 : P 2 <;> by_cases p3 : P 3
    <;> simp [p0, p1, p2, p3]

/-- The mask of a set of labels. -/
def msk (p : Label → Prop) : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) + (if p 3 then 8 else 0)

theorem msk_test (p : Label → Prop) (a : Label) : (msk p).testBit a = decide (p a) := by
  by_cases p0 : p 0 <;> by_cases p1 : p 1 <;> by_cases p2 : p 2 <;> by_cases p3 : p 3 <;>
    fin_cases a <;> simp only [msk, p0, p1, p2, p3, ite_true, ite_false]
      <;> simp [p0, p1, p2, p3] <;> decide

/-- `acc`, `u`, `e` describe the set `S` of contacts with the masks `μ`. -/
def Rep {R : Type} (μ : R → ℕ) (S : Finset R) (acc u e : ℕ) : Prop :=
  (∀ a : Label, acc.testBit a = decide (∃ j ∈ S, (μ j).testBit a = true)) ∧
    u = (S.filter fun j => two (μ j) = true).card ∧ e = S.card

theorem Rep.insert {R : Type} {μ : R → ℕ} {S : Finset R} {acc u e : ℕ} (h : Rep μ S acc u e) {j : R}
    (hj : j ∉ S) :
    Rep μ (insert j S) (acc ||| μ j) (u + cond (two (μ j)) 1 0) (e + 1) := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [Nat.testBit_or, h.1 a]
    by_cases h1 : (μ j).testBit a = true <;> simp [h1]
  · rw [filter_insert, h.2.1, cond_num]
    split_ifs with h1
    · rw [card_insert_of_notMem fun hm => hj (mem_filter.mp hm).1]
    · rfl
  · rw [card_insert_of_notMem hj, h.2.2]

theorem tree_le {R : Type} (μ : R → ℕ) (N : Finset R) {φ : ℕ → ℕ → ℕ → ℤ} {Φ : Finset R → ℝ}
    (hφ : ∀ S acc u e, S ⊆ N → Rep μ S acc u e → (φ acc u e : ℝ) ≤ Φ S) :
    ∀ (l : List R) (E : Finset R) (acc u e : ℕ), l.Nodup → (∀ j ∈ l, j ∈ N ∧ j ∉ E) → E ⊆ N →
      Rep μ E acc u e →
      ((tree φ (l.map μ) acc u e : ℤ) : ℝ) ≤ ∑ S ∈ l.toFinset.powerset, Φ (E ∪ S)
  | [], E, acc, u, e, _, _, hE, hr => by
    simpa [tree] using hφ E acc u e hE hr
  | j :: l, E, acc, u, e, hd, hl, hE, hr => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    have hj := hl j List.mem_cons_self
    rw [List.toFinset_cons, sum_powerset_insert (by simpa using h1), List.map_cons, tree]
    simp only [Cover.force_eq]
    push_cast
    refine add_le_add
      (tree_le μ N hφ l E acc u e h2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hE hr) ?_
    refine (tree_le μ N hφ l (insert j E) _ _ _ h2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, ?_⟩)
      (insert_subset hj.1 hE) (hr.insert hj.2)).trans (le_of_eq ?_)
    · rw [mem_insert]
      rintro (rfl | hi')
      · exact h1 hi
      · exact (hl i (List.mem_cons_of_mem _ hi)).2 hi'
    · exact sum_congr rfl fun S _ => by rw [insert_union, union_insert]

theorem rep_list {R : Type} (μ : R → ℕ) : ∀ l : List R, l.Nodup →
    Rep μ l.toFinset (accOf (l.map μ)) (hitOf (l.map μ)) l.length ∧
      ∀ a, cntOf a (l.map μ) = (l.toFinset.filter fun j => (μ j).testBit a = true).card
  | [], _ => by simp [Rep, accOf, hitOf, cntOf]
  | j :: l, hd => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    obtain ⟨hr, hc⟩ := rep_list μ l h2
    have hj : j ∉ l.toFinset := by simpa using h1
    have := hr.insert hj
    rw [List.toFinset_cons]
    refine ⟨?_, fun a => ?_⟩
    · rw [List.map_cons, accOf, hitOf, List.length_cons, show Nat.lor (μ j) (accOf (l.map μ)) =
        accOf (l.map μ) ||| μ j from
        by
        apply Nat.eq_of_testBit_eq; intro i; change (μ j ||| _).testBit i =
          _; rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm], Nat.add_comm (cond _ 1 0)]
      exact this
    · rw [List.map_cons, cntOf, hc a, filter_insert, cond_num]
      split_ifs with h3
      · rw [card_insert_of_notMem fun hm => hj (mem_filter.mp hm).1, Nat.add_comm]
      · rw [Nat.zero_add]

theorem allL_spec {R : Type} (μ : R → ℕ) : ∀ (W : List (ℕ × ℕ)) (N : Finset R) (p : List ℕ → Bool),
    (W.map Prod.fst).Nodup → (∀ j ∈ N, ∃ w ∈ W, μ j = w.1) →
      (∀ w ∈ W, (N.filter fun j => μ j = w.1).card ≤ w.2) →
      allL W p = true → ∃ l : List R, l.Nodup ∧ l.toFinset = N ∧ p (l.map μ) = true
  | [], N, p, _, hN, _, h => by
    refine ⟨[], List.nodup_nil, ?_, by simpa [allL] using h⟩
    symm
    rw [List.toFinset_nil, eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨w, hw, _⟩ := hN j hj
    simp at hw
  | (w, b) :: W, N, p, hd, hN, hb, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    have hne : ∀ v ∈ W, v.1 ≠ w := fun v hv e => hd.1 (List.mem_map.mpr ⟨v, hv, e⟩)
    set N1 := N.filter fun j => μ j = w with hN1
    set N2 := N.filter fun j => ¬ μ j = w with hN2
    rw [allL, List.all_eq_true] at h
    have h1 := h N1.card (List.mem_range.mpr (Nat.lt_succ_of_le (hb (w, b) List.mem_cons_self)))
    obtain ⟨l, l1, l2, l3⟩ := allL_spec μ W N2 _ hd.2 (by
        intro j hj
        obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
        obtain ⟨v, hv, e⟩ := hN j hj1
        rcases List.mem_cons.mp hv with rfl | hv
        · exact absurd e hj2
        · exact ⟨v, hv, e⟩) (by
        intro v hv
        refine le_trans (card_le_card ?_) (hb v (List.mem_cons_of_mem _ hv))
        exact filter_subset_filter _ (filter_subset _ _)) h1
    refine ⟨N1.toList ++ l, ?_, ?_, ?_⟩
    · refine List.nodup_append'.mpr ⟨N1.nodup_toList, l1, ?_⟩
      intro j hj hj'
      have a1 := (mem_filter.mp (mem_toList.mp hj)).2
      have a2 : j ∈ N2 := l2 ▸ List.mem_toFinset.mpr hj'
      exact (mem_filter.mp a2).2 a1
    · rw [List.toFinset_append, toList_toFinset, l2]
      exact filter_union_filter_not_eq _ _
    · have : N1.toList.map μ = List.replicate N1.card w := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun b hb => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        exact (mem_filter.mp (mem_toList.mp hj)).2
      rw [List.map_append, this]
      exact l3

/-! ## The terms -/

theorem past_ok {r k : ℕ} (hr : r ≤ 12) (hk : k < 11) :
    (pastLog.getD r []).getD k 0 ≤ logLo 19 ((PAST.getD r []).getD k 0) UNIT ∧
      0 < (PAST.getD r []).getD k 0 := by
  have h := List.all_eq_true.mp pastLog_ok r (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, by simpa [Nat.blt_eq] using h.2⟩

theorem pastTerm_le {k h r : ℕ} (hr : r ≤ 12) (h1 : 1 ≤ h) (h2 : h ≤ 11) :
    (pastTerm k h r : ℝ) ≤
      UNIT * (Real.log (pt r h / UNIT) - wt r k / UNIT * (pt r h / UNIT - 1)) := by
  obtain ⟨p1, p2⟩ := past_ok hr (show h - 1 < 11 by omega)
  have e : pt r h = (PAST.getD r []).getD (h-1) 0 := by unfold pt; rw [min_eq_left hr]
  rw [← e] at p1 p2
  have q1 : ((pastLog.getD r []).getD (h-1) 0 : ℝ) ≤ UNIT * Real.log (pt r h / UNIT) :=
    le_trans (by exact_mod_cast p1) (logLo_le 19 p2 (by unfold UNIT; norm_num))
  unfold pastTerm
  rw [← e]
  change (((pastLog.getD r []).getD (h-1) 0 -
    (((wt r k : ℕ) : ℤ) * (((pt r h : ℕ) : ℤ) - ((UNIT : ℕ) : ℤ)) + ((UNIT : ℕ) : ℤ) - 1) /
    ((UNIT : ℕ) : ℤ) : ℤ) : ℝ) ≤ _
  set a : ℤ := (wt r k : ℤ) * ((pt r h : ℤ) - (UNIT : ℤ)) with ha
  have z1 := Int.emod_add_mul_ediv (a + UNIT - 1) UNIT
  have z2 := Int.emod_lt_of_pos (a + UNIT - 1) UNIT_posZ
  have z3 : a ≤ UNIT * ((a + UNIT - 1) / UNIT) := by omega
  have z4 : (a : ℝ) ≤ UNIT * (((a + UNIT - 1) / UNIT : ℤ) : ℝ) := by exact_mod_cast z3
  have z5 : (UNIT : ℝ) * (wt r k / UNIT * (pt r h / UNIT - 1)) = a / UNIT := by
    rw [ha]; push_cast; field_simp [UNIT_pos.ne']
  have z6 : (a : ℝ) / UNIT ≤ (((a + UNIT - 1) / UNIT : ℤ) : ℝ) := by
    rw [div_le_iff₀ UNIT_pos]; linarith
  rw [mul_sub, z5, Int.cast_sub]
  linarith

namespace Layout
variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G}

/-- The mask of the labels of `A` blocked by the row `j`, in local coordinates. -/
def mu (L : Layout G) (x : Choice R) (A j : R) : ℕ := msk fun a => G.adj (L.lab A a) (j, x j)

/-- The rows that block labels of `A`. -/
def act (_ : Layout G) (x : Choice R) (A : R) : Finset R := univ.filter fun j =>
  ∃ a, G.adj (A, a) (j, x j)

omit [Fintype R] in
theorem mu_test (x : Choice R) (A j : R) (a : Label) :
    (L.mu x A j).testBit a = decide (G.adj (L.lab A a) (j, x j)) :=
  msk_test _ a

theorem mem_act {x : Choice R} {A j : R} : j ∈ L.act x A ↔ ∃ a, G.adj (L.lab A a) (j, x j) := by
  simp only [act, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨b, e⟩ := L.exists_lab A a
    exact ⟨b, e ▸ h⟩
  · rintro ⟨a, h⟩
    exact ⟨_, h⟩

theorem two_mu (x : Choice R) (A j : R) : two (L.mu x A j) = true ↔ (j, x j) ∈ donors G A := by
  unfold two
  rw [beq_iff, fr_eq (P := fun a => G.adj (L.lab A a) (j, x j)) fun a => by
    rw [mu_test]; exact decide_eq_true_iff, mem_donors]
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset Label)) fun a =>
    G.adj (L.lab A a) (j, x j)
  have h2 : (univ.filter fun a => G.adj (L.lab A a) (j, x j)).card = (hits G A (j, x j)).card :=
    card_equiv (L.σ A) fun a => by
      simp only [hits, mem_filter, mem_univ, true_and]
      exact ⟨G.symm, G.symm⟩
  rw [card_univ, Fintype.card_fin] at h1
  omega

theorem card_freeOn (S : Finset R) (x : Choice R) (A : R) :
    (freeOn G S x A).card = (univ.filter fun a => ¬ ∃ j ∈ S, G.adj (L.lab A a) (j, x j)).card := by
  symm
  refine card_equiv (L.σ A) fun a => ?_
  simp only [freeOn, mem_filter, mem_univ, true_and, not_exists, not_and]
  rfl

theorem hitsOn_eq (S : Finset R) (x : Choice R) (A : R) :
    hitsOn G S x A = (S.filter fun j => (j, x j) ∈ donors G A).card := by
  unfold hitsOn
  refine card_bij' (fun u _ => u.1) (fun j _ => (j, x j)) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter] at hu ⊢
    refine ⟨hu.2.1, ?_⟩
    have : (u.1, x u.1) = u := Prod.ext rfl hu.2.2
    rw [this]; exact hu.1
  · intro j hj
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.2, hj.1, rfl⟩
  · intro u hu
    exact Prod.ext rfl (mem_filter.mp hu).2.2
  · intro j _
    rfl

/-- Rows that block nothing do not matter. -/
theorem stateOn_union {S Q : Finset R} {x : Choice R} {A : R} (hQ : ∀ j ∈ Q, j ∉ L.act x A) :
    stateOn G (S ∪ Q) x A = stateOn G S x A := by
  have hq : ∀ j ∈ Q, ∀ a, ¬ G.adj (A, a) (j, x j) := fun j hj a h =>
    hQ j hj (by simp only [act, mem_filter, mem_univ, true_and]; exact ⟨a, h⟩)
  have h1 : freeOn G (S ∪ Q) x A = freeOn G S x A := by
    refine filter_congr fun a _ => ⟨fun h j hj => h j (mem_union_left _ hj), fun h j hj => ?_⟩
    rcases mem_union.mp hj with hj | hj
    · exact h j hj
    · exact hq j hj a
  have h2 : hitsOn G (S ∪ Q) x A = hitsOn G S x A := by
    have e : (Q.filter fun j => (j, x j) ∈ donors G A) = ∅ := by
      refine filter_eq_empty_iff.mpr fun j hj hd => ?_
      obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors hd
      exact hq j hj p (G.symm hp)
    rw [hitsOn_eq, hitsOn_eq, filter_union, e, union_empty]
  unfold stateOn
  rw [h1, h2]

theorem Good.act_T (h : L.Good) (x : Choice R) (A : R) : L.act x A ⊆ L.T A := by
  intro j hj
  obtain ⟨a, ha⟩ := (mem_filter.mp hj).2
  exact h.adj_T ha

/-- The value of a set of earlier contacts. -/
def part (L : Layout G) (x : Choice R) (A : R) (S : Finset R) : ℝ :=
  ∑ i ∈ range (13 - (L.act x A).card),
    ((12 - (L.act x A).card).choose i : ℝ) * (ow 12 (S.card + i) *
    (Real.log (pt (S.card + i) (stateOn G S x A) / UNIT) -
      wt (S.card + i) (state G x A) / UNIT * (pt (S.card + i) (stateOn G S x A) / UNIT - 1)))

theorem Good.avg_row (h : L.Good) (x : Choice R) (A : R) :
    avg (L.T A) (fun E => Real.log (L.c A E x) - L.g A E x * (L.c A E x - 1)) =
      ∑ S ∈ (L.act x A).powerset, L.part x A S := by
  have hs := h.act_T x A
  have hc : (L.T A \ L.act x A).card = 12 - (L.act x A).card := by
    rw [card_sdiff_of_subset hs, h.T_card]
  have hle : (L.act x A).card ≤ 12 := h.T_card A ▸ card_le_card hs
  unfold avg
  rw [h.T_card, sum_split hs]
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.mp hS
  unfold part
  rw [show 13 - (L.act x A).card = (L.T A \ L.act x A).card + 1 by omega, ← hc,
    ← sum_by_card (L.T A \ L.act x A) fun i => ow 12 (S.card + i) *
      (Real.log (pt (S.card + i) (stateOn G S x A) / UNIT) -
      wt (S.card + i) (state G x A) / UNIT * (pt (S.card + i) (stateOn G S x A) / UNIT - 1))]
  refine sum_congr rfl fun Q hQ => ?_
  have hQ' : ∀ j ∈ Q, j ∉ L.act x A := fun j hj => (mem_sdiff.mp (mem_powerset.mp hQ hj)).2
  have hd : Disjoint S Q := disjoint_left.mpr fun j hj hj' => hQ' j hj' (hS' hj)
  unfold c g
  dsimp only
  rw [stateOn_union hQ', card_union_of_disjoint hd]

theorem stateOf_eq (q m u : ℕ) (b : Bool) (hb : b = true ↔ q ≠ 0) : stateOf q m u = ix b m u := by
  unfold stateOf ix
  by_cases h : q = 0
  · have : b = false := by by_contra hc; exact (hb.mp (by simpa using hc)) h
    simp [h, this]
  · rw [hb.mpr h, ite_eq_right h]
    by_cases h0 : u = 0
    · simp [h0]
    · by_cases h1 : u = 1
      · subst h1; rfl
      · have e0 : Nat.beq u 0 = false := beq_false h0
        have e1 : Nat.beq u 1 = false := beq_false h1
        simp [h0, h1, e0, e1]

theorem Rep.state {S : Finset R} {x : Choice R} {A : R} {acc u e : ℕ}
    (hr : Rep (L.mu x A) S acc u e) {b : Bool}
    (hb : b = true ↔ qtype G A ≠ 0) :
    fr acc = (freeOn G S x A).card ∧ u = hitsOn G S x A ∧ stateOn G S x A = ix b (fr acc) u := by
  have h1 : fr acc = (freeOn G S x A).card := by
    rw [card_freeOn (L := L), fr_eq (P := fun a => ∃ j ∈ S, (L.mu x A j).testBit a = true) fun a =>
      by
      rw [hr.1 a]; exact decide_eq_true_iff]
    simp only [mu_test, decide_eq_true_eq]
  have h2 : u = hitsOn G S x A := by
    rw [hr.2.1, hitsOn_eq]
    simp only [two_mu]
  exact ⟨h1, h2, by unfold stateOn; rw [← h1, ← h2, stateOf_eq _ _ _ b hb]⟩

theorem free_pos {x : Choice R} (hx : Legal G x) (S : Finset R) (A : R) :
    0 < (freeOn G S x A).card :=
  card_pos.mpr ⟨x A, mem_filter.mpr ⟨mem_univ _, fun j _ => hx A j⟩⟩

theorem free_le_two {S : Finset R} {x : Choice R} {A : R} (h : hitsOn G S x A ≠ 0) :
    (freeOn G S x A).card ≤ 2 := by
  rw [hitsOn_eq] at h
  obtain ⟨j, hj⟩ := card_ne_zero.mp h
  obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
  have h2 := mem_donors.mp hj2
  have hd : Disjoint (freeOn G S x A) (hits G A (j, x j)) := by
    rw [disjoint_left]
    intro a ha hb
    exact (mem_filter.mp ha).2 j hj1 (G.symm (mem_hits.mp hb))
  have := card_le_univ (freeOn G S x A ∪ hits G A (j, x j))
  rw [card_union_of_disjoint hd, Fintype.card_fin] at this
  omega

theorem Good.leaf_le (h : L.Good) {x : Choice R} (hx : Legal G x) (A : R) {b : Bool}
    (hb : b = true ↔ qtype G A ≠ 0)
    {S : Finset R} {acc u e : ℕ} (hS : S ⊆ L.act x A) (hr : Rep (L.mu x A) S acc u e) :
    ((leaf b (state G x A) (L.act x A).card acc u e : ℤ) : ℝ) ≤ RR * UNIT * L.part x A S := by
  have hle : (L.act x A).card ≤ 12 := h.T_card A ▸ card_le_card (h.act_T x A)
  have hSle := card_le_card hS
  obtain ⟨_, _, h3⟩ := Rep.state hr hb
  obtain ⟨s1, s2⟩ := state_range hx S A
  unfold leaf part
  rw [Cover.force_eq, sumN_eq, ← h3, hr.2.2]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hr12 : S.card + i ≤ 12 := by omega
  have t := pastTerm_le (k := state G x A) hr12 s1 (Nat.le_of_lt_succ s2)
  rw [pasc_eq _ (by omega) _ (by omega), binom_eq_choose]
  have e1 := RR_ow hr12
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans (le_of_eq ?_)
  rw [← e1]; ring

/-! ## The masks that occur -/

omit [Fintype R] in
theorem mu_eq {x : Choice R} {A j : R} {p : Label → Prop}
    (h : ∀ a, G.adj (L.lab A a) (j, x j) ↔ p a) :
    L.mu x A j = msk p := by
  unfold mu
  congr 1
  exact funext fun a => propext (h a)

/-- The rows with a contact at the label `a` and masks as given number at most two. -/
theorem card_at_le (x : Choice R) (A : R) (a : Label) :
    ((L.act x A).filter fun j => G.adj (L.lab A a) (j, x j)).card ≤ 2 := by
  refine le_trans ?_ (nbrs_card (G := G) (L.lab A a))
  refine card_le_card_of_injOn (fun j => (j, x j)) (fun j hj => ?_) fun i _ j _ e =>
    congrArg Prod.fst e
  exact mem_coe.mpr (mem_nbrs.mpr (mem_filter.mp (mem_coe.mp hj)).2)

theorem msk_single (a : Label) : msk (fun b => b = a) = 2 ^ a.val := by
  fin_cases a <;> simp [msk]

theorem test_pow (a : Label) : (2 ^ a.val).testBit a = true := by simp

omit [Fintype R] in
theorem adj_of_mu {x : Choice R} {A j : R} {a : Label} {w : ℕ} (h : L.mu x A j = w)
    (hw : w.testBit a = true) :
    G.adj (L.lab A a) (j, x j) := by
  rw [← h, mu_test] at hw
  exact of_decide_eq_true hw

/-- A contact that is not a donor blocks one label. -/
theorem mu_single {x : Choice R} {A j : R} (hj : j ∈ L.act x A) (hd : (j, x j) ∉ donors G A) :
    ∃ a : Label, L.mu x A j = 2 ^ a.val := by
  obtain ⟨a, ha⟩ := mem_act.mp hj
  refine ⟨a, ?_⟩
  rw [← msk_single]
  refine mu_eq fun b => ⟨fun hb => ?_, fun e => e ▸ ha⟩
  by_contra hne
  exact hd (donor_of_adj (fun e => hne ((L.σ A).injective e)) (G.symm hb) (G.symm ha)).1

theorem Good.mu_two (h : L.Good) {A : R} (h2 : qtype G A = 2) {x : Choice R} {j : R} {i : ℕ}
    (hi : i ∈ L.dix A)
    (e : L.d A i = (j, x j)) : L.mu x A j = 1 + 2 ^ i := by
  rw [mu_eq (p := fun a => a = 0 ∨ a.val = i) fun a => by
    rw [← h.d_two A h2 i hi a, e]; exact ⟨G.symm, G.symm⟩]
  rcases mem_dix.mp hi with ⟨h3, _⟩ | ⟨_, rfl | rfl⟩
  · omega
  · simp [msk]
  · simp [msk]

theorem Good.mu_three (h : L.Good) {A : R} (h3 : qtype G A = 3) {x : Choice R} {j : R} {i : ℕ}
    (hi : i ∈ L.dix A)
    (e : L.d A i = (j, x j)) : L.mu x A j = 7 - 2 ^ (i - 1) := by
  rw [mu_eq (p := fun a => a ≠ 3 ∧ a.val + 1 ≠ i) fun a => by
    rw [← h.d_three A h3 i hi a, e]; exact ⟨G.symm, G.symm⟩]
  rcases mem_dix.mp hi with ⟨_, rfl | rfl | rfl⟩ | ⟨h2, _⟩
  · simp [msk]
  · simp [msk]
  · simp [msk]
  · omega

/-- Two rows with the same donor index are equal. -/
theorem card_donor_le (x : Choice R) (A : R) (i w : ℕ) (hw : ∀ j ∈ L.act x A, L.mu x A j = w →
    L.d A i = (j, x j)) :
    ((L.act x A).filter fun j => L.mu x A j = w).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  have e1 := hw a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have e2 := hw b (mem_filter.mp hb).1 (mem_filter.mp hb).2
  exact congrArg Prod.fst (e1.symm.trans e2)

theorem card_mask_le (x : Choice R) (A : R) (a : Label) (w : ℕ) (hw : w.testBit a = true) :
    ((L.act x A).filter fun j => L.mu x A j = w).card ≤ 2 := by
  refine le_trans (card_le_card fun j hj => ?_) (card_at_le (L := L) x A a)
  have := mem_filter.mp hj
  exact mem_filter.mpr ⟨this.1, adj_of_mu this.2 hw⟩

theorem Good.slots_zero (_h : L.Good) (x : Choice R) {A : R} (h0 : qtype G A = 0) :
    (∀ j ∈ L.act x A, ∃ w ∈ slotsOf 0, L.mu x A j = w.1) ∧
      ∀ w ∈ slotsOf 0, ((L.act x A).filter fun j => L.mu x A j = w.1).card ≤ w.2 := by
  have hd : donors G A = ∅ := card_eq_zero.mp h0
  constructor
  · intro j hj
    obtain ⟨a, ha⟩ := mu_single hj (by rw [hd]; exact notMem_empty _)
    refine ⟨(2 ^ a.val, 2), ?_, ha⟩
    fin_cases a <;> simp [slotsOf]
  · intro w hw
    simp only [slotsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact card_mask_le x A 0 _ (by decide)
    · exact card_mask_le x A 1 _ (by decide)
    · exact card_mask_le x A 2 _ (by decide)
    · exact card_mask_le x A 3 _ (by decide)

theorem Good.slots_two (h : L.Good) (x : Choice R) {A : R} (h2 : qtype G A = 2) :
    (∀ j ∈ L.act x A, ∃ w ∈ slotsOf 2, L.mu x A j = w.1) ∧
      ∀ w ∈ slotsOf 2, ((L.act x A).filter fun j => L.mu x A j = w.1).card ≤ w.2 := by
  have m1 : 1 ∈ L.dix A := mem_dix.mpr (.inr ⟨h2, by simp⟩)
  have m2 : 2 ∈ L.dix A := mem_dix.mpr (.inr ⟨h2, by simp⟩)
  have a1 : G.adj (L.lab A 0) (L.d A 1) := G.symm ((h.d_two A h2 1 m1 0).mpr (.inl rfl))
  have a2 : G.adj (L.lab A 0) (L.d A 2) := G.symm ((h.d_two A h2 2 m2 0).mpr (.inl rfl))
  have b1 : G.adj (L.lab A 1) (L.d A 1) := G.symm ((h.d_two A h2 1 m1 1).mpr (.inr rfl))
  have b2 : G.adj (L.lab A 2) (L.d A 2) := G.symm ((h.d_two A h2 2 m2 2).mpr (.inr rfl))
  have hne := h.d_ne m1 m2 (by decide)
  -- the donor is recognized by its mask
  have hdon : ∀ j ∈ L.act x A, ∀ i w, i ∈ L.dix A → w = 1 + 2 ^ i → L.mu x A j = w →
      L.d A i = (j, x j) := by
    intro j hj i w hi hw e
    have hdj : (j, x j) ∈ donors G A := by
      by_contra hc
      obtain ⟨a, ha⟩ := mu_single hj hc
      rcases mem_dix.mp hi with ⟨h3, _⟩ | ⟨_, rfl | rfl⟩
      · omega
      all_goals subst hw; rw [e] at ha; revert ha; fin_cases a <;> decide
    obtain ⟨i', hi', e'⟩ := (h.mem_donors_iff).mp hdj
    have := h.mu_two h2 hi' e'
    have hii : i = i' := by
      rw [e, hw] at this
      exact Nat.pow_right_injective (le_refl 2) (Nat.add_left_cancel this)
    rw [hii]; exact e'
  -- a wing has one contact besides its donor
  have hwing : ∀ (a : Label) (i w : ℕ), i ∈ L.dix A → G.adj (L.lab A a) (L.d A i) →
      w.testBit a = true → w ≠ 1 + 2 ^ i →
      ((L.act x A).filter fun j => L.mu x A j = w).card ≤ 1 := by
    intro a i w hi hadj hw hwi
    refine card_le_one.mpr fun j hj k hk => ?_
    obtain ⟨_, ej⟩ := mem_filter.mp hj
    obtain ⟨_, ek⟩ := mem_filter.mp hk
    have nj : L.d A i ≠ (j, x j) := fun e => hwi (ej ▸ h.mu_two h2 hi e)
    have nk : L.d A i ≠ (k, x k) := fun e => hwi (ek ▸ h.mu_two h2 hi e)
    rcases nbr_cases G hadj (adj_of_mu ej hw) nj (adj_of_mu ek hw) with e | e
    · exact absurd e.symm nk
    · exact (congrArg Prod.fst e).symm
  constructor
  · intro j hj
    by_cases hdj : (j, x j) ∈ donors G A
    · obtain ⟨i, hi, e⟩ := (h.mem_donors_iff).mp hdj
      have := h.mu_two h2 hi e
      rcases mem_dix.mp hi with ⟨h3, _⟩ | ⟨_, rfl | rfl⟩
      · omega
      · exact ⟨(3, 1), by simp [slotsOf], this⟩
      · exact ⟨(5, 1), by simp [slotsOf], this⟩
    · obtain ⟨a, ha⟩ := mu_single hj hdj
      have ha0 : a ≠ 0 := by
        rintro rfl
        rcases nbr_cases G a1 a2 hne (adj_of_mu ha (test_pow 0)) with e | e
        · exact hdj ((h.mem_donors_iff).mpr ⟨1, m1, e.symm⟩)
        · exact hdj ((h.mem_donors_iff).mpr ⟨2, m2, e.symm⟩)
      fin_cases a
      · exact absurd rfl ha0
      · exact ⟨(2, 1), by simp [slotsOf], ha⟩
      · exact ⟨(4, 1), by simp [slotsOf], ha⟩
      · exact ⟨(8, 2), by simp [slotsOf], ha⟩
  · intro w hw
    simp only [slotsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact card_donor_le x A 1 _ fun j hj e => hdon j hj 1 _ m1 rfl e
    · exact card_donor_le x A 2 _ fun j hj e => hdon j hj 2 _ m2 rfl e
    · exact hwing 1 1 _ m1 b1 (by decide) (by decide)
    · exact hwing 2 2 _ m2 b2 (by decide) (by decide)
    · exact card_mask_le x A 3 _ (by decide)

theorem Good.slots_three (h : L.Good) (x : Choice R) {A : R} (h3 : qtype G A = 3) :
    (∀ j ∈ L.act x A, ∃ w ∈ slotsOf 3, L.mu x A j = w.1) ∧
      ∀ w ∈ slotsOf 3, ((L.act x A).filter fun j => L.mu x A j = w.1).card ≤ w.2 := by
  have m : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 → i ∈ L.dix A := fun i hi => mem_dix.mpr (.inl ⟨h3, hi⟩)
  have m1 := m 1 (by simp)
  have m2 := m 2 (by simp)
  have m3 := m 3 (by simp)
  have hdon : ∀ j ∈ L.act x A, ∀ i w, i ∈ L.dix A → w = 7 - 2 ^ (i - 1) → L.mu x A j = w →
      L.d A i = (j, x j) := by
    intro j hj i w hi hw e
    have hdj : (j, x j) ∈ donors G A := by
      by_contra hc
      obtain ⟨a, ha⟩ := mu_single hj hc
      rcases mem_dix.mp hi with ⟨_, rfl | rfl | rfl⟩ | ⟨h2, _⟩
      · subst hw; rw [e] at ha; revert ha; fin_cases a <;> decide
      · subst hw; rw [e] at ha; revert ha; fin_cases a <;> decide
      · subst hw; rw [e] at ha; revert ha; fin_cases a <;> decide
      · omega
    obtain ⟨i', hi', e'⟩ := (h.mem_donors_iff).mp hdj
    have := h.mu_three h3 hi' e'
    have hii : i = i' := by
      rw [e, hw] at this
      rcases mem_dix.mp hi with ⟨_, rfl | rfl | rfl⟩ | ⟨h2, _⟩ <;>
      rcases mem_dix.mp hi' with ⟨_, rfl | rfl | rfl⟩ | ⟨h2, _⟩
        <;> first | rfl | omega
    rw [hii]; exact e'
  -- a core label has only donors as contacts
  have hcore : ∀ (a : Label) (i k : ℕ), i ∈ L.dix A → k ∈ L.dix A → i ≠ k →
      G.adj (L.d A i) (L.lab A a) → G.adj (L.d A k) (L.lab A a) →
      ∀ v, G.adj (L.lab A a) v → v ∈ donors G A := by
    intro a i k hi hk hik h1 h2 v hv
    rcases nbr_cases G (G.symm h1) (G.symm h2) (h.d_ne hi hk hik) hv with e | e
    · exact (h.mem_donors_iff).mpr ⟨i, hi, e.symm⟩
    · exact (h.mem_donors_iff).mpr ⟨k, hk, e.symm⟩
  constructor
  · intro j hj
    by_cases hdj : (j, x j) ∈ donors G A
    · obtain ⟨i, hi, e⟩ := (h.mem_donors_iff).mp hdj
      have := h.mu_three h3 hi e
      rcases mem_dix.mp hi with ⟨_, rfl | rfl | rfl⟩ | ⟨h2, _⟩
      · exact ⟨(6, 1), by simp [slotsOf], this⟩
      · exact ⟨(5, 1), by simp [slotsOf], this⟩
      · exact ⟨(3, 1), by simp [slotsOf], this⟩
      · omega
    · obtain ⟨a, ha⟩ := mu_single hj hdj
      have hadj := adj_of_mu ha (test_pow a)
      fin_cases a
      · exact absurd (hcore 0 2 3 m2 m3 (by decide) ((h.d_three A h3 2 m2 0).mpr (by decide))
          ((h.d_three A h3 3 m3 0).mpr (by decide)) _ hadj) hdj
      · exact absurd (hcore 1 1 3 m1 m3 (by decide) ((h.d_three A h3 1 m1 1).mpr (by decide))
          ((h.d_three A h3 3 m3 1).mpr (by decide)) _ hadj) hdj
      · exact absurd (hcore 2 1 2 m1 m2 (by decide) ((h.d_three A h3 1 m1 2).mpr (by decide))
          ((h.d_three A h3 2 m2 2).mpr (by decide)) _ hadj) hdj
      · exact ⟨(8, 2), by simp [slotsOf], ha⟩
  · intro w hw
    simp only [slotsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact card_donor_le x A 3 _ fun j hj e => hdon j hj 3 _ m3 rfl e
    · exact card_donor_le x A 2 _ fun j hj e => hdon j hj 2 _ m2 rfl e
    · exact card_donor_le x A 1 _ fun j hj e => hdon j hj 1 _ m1 rfl e
    · exact card_mask_le x A 3 _ (by decide)

/-! ## The charges -/

theorem card_blocked (x : Choice R) (A : R) (a : Label) :
    ((nbrs G (L.lab A a)).filter (Sel x)).card =
      ((L.act x A).filter fun j => (L.mu x A j).testBit a = true).card := by
  refine card_bij' (fun u _ => u.1) (fun j _ => (j, x j)) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.mp hu
    have e : (u.1, x u.1) = u := Prod.ext rfl h2
    have h3 : G.adj (L.lab A a) (u.1, x u.1) := by rw [e]; exact mem_nbrs.mp h1
    exact mem_filter.mpr ⟨mem_act.mpr ⟨a, h3⟩, by rw [mu_test]; exact decide_eq_true h3⟩
  · intro j hj
    have := (mem_filter.mp hj).2
    rw [mu_test] at this
    exact mem_filter.mpr ⟨mem_nbrs.mpr (of_decide_eq_true this), rfl⟩
  · intro u hu
    exact Prod.ext rfl (mem_filter.mp hu).2
  · intro j _
    rfl

theorem beq_num (n : ℕ) : (cond (Nat.beq n 2) 1 0 : ℕ) = if n = 2 then 1 else 0 := by
  by_cases h : n = 2
  · simp [h]
  · have : Nat.beq n 2 = false := beq_false h
    simp [h, this]

theorem twices_eq (x : Choice R) (A : R) {l : List R} (hd : l.Nodup) (hl : l.toFinset = L.act x A) :
    twices (l.map (L.mu x A)) =
      (univ.filter fun a => ((nbrs G (A, a)).filter (Sel x)).card = 2).card := by
  have hc := (rep_list (L.mu x A) l hd).2
  rw [hl] at hc
  have h1 : (univ.filter fun a => ((nbrs G (A, a)).filter (Sel x)).card = 2).card =
      (univ.filter fun a => ((nbrs G (L.lab A a)).filter (Sel x)).card = 2).card :=
    (card_equiv (L.σ A) fun a => by simp only [mem_filter, mem_univ, true_and]; rfl).symm
  rw [h1, card_filter, Fin.sum_univ_four]
  simp only [card_blocked]
  unfold twices
  simp only [hc, beq_num]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    Nat.add_assoc]

/-- **The row inequality.** -/
theorem Good.row (h : L.Good) : ∀ x, Legal G x → ∀ A, -(RR * 10000 : ℝ) ≤
    RR * UNIT * avg (L.T A) (fun E => Real.log (L.c A E x) - L.g A E x * (L.c A E x - 1)) +
      RR * (L.rowBias x A : ℝ) := by
  intro x hx A
  obtain ⟨b, hb, l, hd, hl, hok⟩ : ∃ b : Bool, (b = true ↔ qtype G A ≠ 0) ∧ ∃ l : List R, l.Nodup ∧
    l.toFinset = L.act x A ∧
      rowOK b (l.map (L.mu x A)) = true := by
    rcases h.qtype_cases A with h0 | h2 | h3
    · obtain ⟨s1, s2⟩ := h.slots_zero x h0
      exact ⟨false, by simp [h0], allL_spec _ _ _ _ (by decide) s1 s2 rows0⟩
    · obtain ⟨s1, s2⟩ := h.slots_two x h2
      exact ⟨true, by simp [h2], allL_spec _ _ _ _ (by decide) s1 s2 rows2⟩
    · obtain ⟨s1, s2⟩ := h.slots_three x h3
      exact ⟨true, by simp [h3], allL_spec _ _ _ _ (by decide) s1 s2 rows3⟩
  have hrep := (rep_list (L.mu x A) l hd).1
  rw [hl] at hrep
  obtain ⟨e1, e2, e3⟩ := Rep.state hrep hb
  -- the full state: only the contacts matter
  have hun : (univ : Finset R) = L.act x A ∪ (univ \ L.act x A) := by simp
  have est : state G x A = stateOn G (L.act x A) x A := by
    unfold state
    conv_lhs => rw [hun]
    exact stateOn_union fun j hj => (mem_sdiff.mp hj).2
  have efr : (free G x A).card = (freeOn G (L.act x A) x A).card := by
    unfold free
    rw [card_freeOn (L := L), card_freeOn (L := L)]
    congr 1
    refine filter_congr fun a _ => not_congr ⟨?_, ?_⟩
    · rintro ⟨j, _, hj⟩; exact ⟨j, mem_act.mpr ⟨a, hj⟩, hj⟩
    · rintro ⟨j, _, hj⟩; exact ⟨j, mem_univ _, hj⟩
  have ehit : hitsOn G univ x A = hitsOn G (L.act x A) x A := by
    rw [hitsOn_eq, hitsOn_eq]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hj => ⟨?_, hj⟩, fun hj => hj.2⟩
    obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors hj
    exact mem_filter.mpr ⟨mem_univ _, p, G.symm hp⟩
  have hlen : l.length = (L.act x A).card := by rw [← hl, List.toFinset_card_of_nodup hd]
  have hpos := free_pos hx (L.act x A) A
  unfold rowOK at hok
  simp only [Cover.force_eq, Bool.or_eq_true, decide_eq_true_eq] at hok
  rw [← e3, ← est, List.length_map, hlen] at hok
  have hok' := hok.resolve_left fun h0 => by
    have := Nat.eq_of_beq_eq_true h0
    omega
  have hbias : biasOf b (fr (accOf (l.map (L.mu x A)))) (hitOf (l.map (L.mu x A)))
      (twices (l.map (L.mu x A))) = L.rowBias x A := by
    rw [twices_eq x A hd hl, e1, e2, ← efr, ← ehit]
    unfold biasOf rowBias
    by_cases h0 : qtype G A = 0
    · have : b = false := by by_contra hc; exact (hb.mp (by simpa using hc)) h0
      rw [this, ite_eq_left h0]
      rfl
    · rw [hb.mpr h0, ite_eq_right h0]
      rfl
  rw [hbias] at hok'
  have ht := tree_le (L.mu x A) (L.act x A) (φ := leaf b (state G x A) (L.act x A).card)
    (Φ := fun S => RR * UNIT * L.part x A S) (fun S acc u e hS hr =>
      h.leaf_le hx A hb hS hr) l ∅ 0 0 0 hd
    (fun j hj => ⟨hl ▸ List.mem_toFinset.mpr hj, notMem_empty _⟩) (empty_subset _)
      ⟨by simp, by simp, by simp⟩
  simp only [hl, empty_union, ← mul_sum] at ht
  rw [← h.avg_row x A] at ht
  have hokR : (-(RR * 10000) : ℝ) ≤
      ((tree (leaf b (state G x A) (L.act x A).card) (l.map (L.mu x A)) 0 0 0 : ℤ) : ℝ) +
      RR * (L.rowBias x A : ℝ) := by exact_mod_cast hok'
  linarith

end Layout
end DegreeTwo.Entropy
