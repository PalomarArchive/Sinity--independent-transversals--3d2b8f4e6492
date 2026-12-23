module

public import DegreeTwo.Entropy.Restore

@[expose] public section

/-!
# The charges cancel

At every legal assignment the charges at the roots and at the hubs add up to the row terms `rowBias`
plus the charges for missing contacts, which are nonnegative.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Cover DegreeTwo.Nine
variable {R : Type} [Fintype R] {G : Graph R}

/-- Statuses in a row with `m` free labels. -/
theorem sum_stat {x : Choice R} (hx : Legal G x) (A : R) (φ : ℕ → ℤ) :
    ∑ a : Label, φ (stat G x (A, a)) =
      (4 - (free G x A).card) * φ 0 + ((free G x A).card - 1) * φ 1 + φ 2 := by
  have hs := self_free hx A
  have e : ∀ a : Label, φ (stat G x (A, a)) =
      φ 0 + (if a ∈ free G x A then φ 1 - φ 0 else 0) + (if x A = a then φ 2 - φ 1 else 0) := by
    intro a
    unfold stat Sel
    by_cases h1 : x A = a
    · have : a ∈ free G x A := h1 ▸ hs
      simp [h1, this]
    · by_cases h2 : a ∈ free G x A <;> simp [h1, h2]
  rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    sum_ite_mem, univ_inter,
    sum_const, sum_ite_eq, ite_eq_left (mem_univ _)]
  simp only [Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem sum_antisymm (φ : Vertex R → Vertex R → ℤ) (h : ∀ v w, G.adj v w → φ v w = -φ w v) :
    ∑ v, ∑ w ∈ nbrs G v, φ v w = 0 := by
  have e : ∑ v, ∑ w ∈ nbrs G v, φ v w = ∑ v, ∑ w, if G.adj v w then φ v w else 0 := by
    simp only [nbrs, sum_filter]
  have e2 : ∑ v, ∑ w, (if G.adj v w then φ v w else 0) = -∑ v, ∑ w,
      if G.adj v w then φ v w else 0 := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases c : G.adj v w
    · rw [ite_eq_left c, ite_eq_left (G.symm c), h w v (G.symm c)]
    · rw [ite_eq_right c, ite_eq_right (fun c' => c (G.symm c')), neg_zero]
  rw [e]
  omega

theorem edge_antisymm (t a b : ℕ) : edge t a b = -edge t b a := by
  unfold edge
  rw [Nat.add_comm (b % 2)]
  cases Nat.beq (a % 2 + b % 2) 0 <;> simp

theorem dummy_table : ∀ a < 150, ∀ b < 75, 0 ≤ edge 0 a (2 * b) := by decide +kernel

namespace Layout
variable {L : Layout G}

/-! ## Rows -/

theorem row_eq (L : Layout G) {x : Choice R} (hx : Legal G x) (A : R) :
    ∑ a, (L.baseCh x (A, a) + L.twiceCh x (A, a)) +
      (if qtype G A = 0 then 0 else pRow ((free G x A).card + 4) (hitsOn G univ x A) -
        pTot (free G x A).card) =
    L.rowBias x A := by
  have ht : ∑ a, L.twiceCh x (A, a) =
      ((univ.filter fun a => ((nbrs G (A, a)).filter (Sel x)).card = 2).card : ℤ) *
      pTwice ((free G x A).card + if qtype G A = 0 then 0 else 4) := by
    unfold twiceCh
    rw [← sum_filter]
    exact (sum_const (pTwice ((free G x A).card + if qtype G A = 0 then 0 else 4))).trans
      (nsmul_eq_mul _ _)
  have hb : ∀ a, L.baseCh x (A, a) = (fun s => base (decide (qtype G A ≠ 0)) (free G x A).card s)
      (stat G x (A, a)) :=
    fun a => rfl
  rw [sum_add_distrib, ht, sum_congr rfl fun a _ => hb a, sum_stat hx A]
  unfold rowBias base
  by_cases hq : qtype G A = 0
  · simp only [hq, ne_eq, not_true_eq_false, decide_false, Bool.cond_false, ite_true,
      Int.ofNat_eq_natCast, add_zero]
    ring
  · simp only [hq, ne_eq, not_false_eq_true, decide_true, Bool.cond_true, ite_false,
      Int.ofNat_eq_natCast]
    ring

/-! ## Edges and triangles -/

theorem InTri.adj {v w : Vertex R} (h : L.InTri v) (e : G.adj v w) :
    L.InTri w ∧
      insert v.1 ((nbrs G v).image Prod.fst) = insert w.1 ((nbrs G w).image Prod.fst) := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have hab : a ≠ b := fun c => G.cross h3 (congrArg Prod.fst c)
  have nb : ∀ {p q r : Vertex R}, G.adj p q → G.adj p r → q ≠ r → nbrs G p = {q, r} := by
    intro p q r k1 k2 k3
    ext z
    simp only [nbrs, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨nbr_cases G k1 k2 k3, by rintro (rfl | rfl) <;> assumption⟩
  have hva : v ≠ a := fun c => G.cross h1 (congrArg Prod.fst c)
  have hvb : v ≠ b := fun c => G.cross h2 (congrArg Prod.fst c)
  rcases nbr_cases G h1 h2 hab e with rfl | rfl
  · refine ⟨⟨v, b, G.symm h1, h3, h2⟩, ?_⟩
    rw [nb h1 h2 hab, nb (G.symm h1) h3 hvb]
    simp only [image_insert, image_singleton]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨⟨v, a, G.symm h2, G.symm h3, h1⟩, ?_⟩
    rw [nb h1 h2 hab, nb (G.symm h2) (G.symm h3) hva]
    simp only [image_insert, image_singleton]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto

theorem Good.quiet_adj (h : L.Good) {v w : Vertex R} (hv : L.Quiet v) (e : G.adj v w) :
    L.Quiet w := by
  obtain ⟨A, hA, h3⟩ := hv
  refine ⟨A, (h.hub_iff w A).mpr ?_, h3⟩
  have hr := (h.hub_iff v A).mp hA
  unfold roots at hr ⊢
  rw [← h.donors_eq A, ite_eq_left h3, mem_union] at hr ⊢
  have dj : ∀ {j : ℕ}, j = 1 ∨ j = 2 ∨ j = 3 → j ∈ L.dix A := by
    intro j hj
    simp only [dix, h3, ite_true, mem_insert, mem_singleton]
    exact hj
  have dm : ∀ {j : ℕ}, j ∈ L.dix A → L.d A j ∈ donors G A := fun hj => by
    rw [h.donors_eq A]; exact mem_image_of_mem _ hj
  rcases hr with hr | hr
  · right
    have two : ∀ {i j : ℕ}, i ∈ L.dix A → j ∈ L.dix A → i ≠ j → G.adj (L.d A i) v →
        G.adj (L.d A j) v → w ∈ donors G A := by
      intro i j hi hj hij e1 e2
      rcases nbr_cases G (G.symm e1) (G.symm e2)
        (fun c => hij (h.d_row A i hi j hj (congrArg Prod.fst c))) e with rfl | rfl
      · exact dm hi
      · exact dm hj
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact two (dj (.inr (.inl rfl))) (dj (.inr (.inr rfl))) (by norm_num)
        ((h.d_three A h3 2 (dj (by simp)) 0).mpr (by decide))
          ((h.d_three A h3 3 (dj (by simp)) 0).mpr (by decide))
    · exact two (dj (.inl rfl)) (dj (.inr (.inr rfl))) (by norm_num)
        ((h.d_three A h3 1 (dj (by simp)) 1).mpr (by decide))
          ((h.d_three A h3 3 (dj (by simp)) 1).mpr (by decide))
    · exact two (dj (.inl rfl)) (dj (.inr (.inl rfl))) (by norm_num)
        ((h.d_three A h3 1 (dj (by simp)) 2).mpr (by decide))
          ((h.d_three A h3 2 (dj (by simp)) 2).mpr (by decide))
  · left
    -- the neighbours of a donor are core labels
    have hw1 : w.1 = A := by
      obtain ⟨a, a', ha, e1, e2⟩ := exists_two_of_mem_donors hr
      rcases nbr_cases G e1 e2 (by simpa using ha) e with rfl | rfl <;> rfl
    obtain ⟨c, hc⟩ : ∃ c, w = L.lab A c := ⟨(L.σ A).symm w.2, by
      unfold lab
      rw [Equiv.apply_symm_apply, ← hw1]⟩
    rw [h.donors_eq A] at hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    rw [hc] at e
    have h3' := ((h.d_three A h3 j hj c).mp e).1
    have key : ∀ c : Label, c ≠ 3 → c = 0 ∨ c = 1 ∨ c = 2 := by decide
    have := key c h3'
    rw [hc]
    rcases this with rfl | rfl | rfl <;> simp

theorem Good.sum_edge (h : L.Good) (x : Choice R) : ∑ v, L.edgeCh x v = 0 := by
  have e : ∀ v, L.edgeCh x v = ∑ w ∈ nbrs G v, if L.Quiet v then 0 else
      edge (if L.InTri v then 1 else 0) (L.code x v.1 w.1 (some v.2))
        (L.code x w.1 v.1 (some w.2)) := by
    intro v
    unfold edgeCh
    split_ifs <;> first | rfl | simp
  simp only [e]
  refine sum_antisymm (G := G) _ fun v w hvw => ?_
  have hq : L.Quiet v ↔ L.Quiet w :=
    ⟨fun c => h.quiet_adj c hvw, fun c => h.quiet_adj c (G.symm hvw)⟩
  have ht : L.InTri v ↔ L.InTri w := ⟨fun c => (c.adj hvw).1, fun c => (c.adj (G.symm hvw)).1⟩
  by_cases c : L.Quiet w
  · rw [ite_eq_left (hq.mpr c), ite_eq_left c, neg_zero]
  · rw [ite_eq_right (fun k => c (hq.mp k)), ite_eq_right c, if_congr ht rfl rfl]
    exact edge_antisymm _ _ _

theorem Good.sum_tri (_ : L.Good) (x : Choice R) : ∑ v, L.triCh x v = 0 := by
  set f : Finset R → R → ℤ := fun S i =>
    pTri (triCh.sort3sum S (L.reportOf x S)) (L.reportOf x S i) with hf
  set S : Vertex R → Finset R := fun v => insert v.1 ((nbrs G v).image Prod.fst) with hS
  have e : ∀ v, L.triCh x v = ∑ w ∈ nbrs G v, if L.InTri v then f (S v) v.1 -
      f (S v) w.1 else 0 := by
    intro v
    by_cases hv : L.InTri v
    · obtain ⟨a, b, h1, h2, h3⟩ := id hv
      have hab : a ≠ b := fun c => G.cross h3 (congrArg Prod.fst c)
      have nb : nbrs G v = {a, b} := by
        ext z
        simp only [nbrs, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨nbr_cases G h1 h2 hab, by rintro (rfl | rfl) <;> assumption⟩
      have hSv : S v = {v.1, a.1, b.1} := by simp [hS, nb]
      simp only [ite_eq_left hv]
      rw [nb, sum_pair hab]
      show (if L.InTri v then 3 * f (S v) v.1 - ∑ i ∈ S v, f (S v) i else 0) = _
      rw [ite_eq_left hv]
      have hsum : ∑ i ∈ S v, f (S v) i = f (S v) v.1 + (f (S v) a.1 + f (S v) b.1) := by
        conv_lhs => rw [hSv]
        rw [sum_insert (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨G.cross h1, G.cross h2⟩), sum_pair (G.cross h3), ← hSv]
      rw [hsum]
      ring
    · simp only [ite_eq_right hv, sum_const_zero]
      exact ite_eq_right hv
  simp only [e]
  refine sum_antisymm (G := G) _ fun v w hvw => ?_
  by_cases c : L.InTri v
  · obtain ⟨c1, c2⟩ := c.adj hvw
    have c2' : S v = S w := c2
    rw [ite_eq_left c, ite_eq_left c1, c2']
    ring
  · rw [ite_eq_right c, ite_eq_right fun k => c (k.adj (G.symm hvw)).1, neg_zero]

theorem code_lt (x : Choice R) (r j : R) (v : Option Label) : L.code x r j v < 150 := by
  have h1 := free_card_le (G := G) x r
  have h2 : (freeOn G ({r, j} : Finset R)ᶜ x r).card ≤ 4 := le_trans (card_le_univ _) (by simp)
  have h3 : ∀ a, stat G x (r, a) ≤ 2 := fun a => by unfold stat; split_ifs <;> omega
  unfold code
  cases v with
  | none => simp only [Option.elim]; omega
  | some a =>
    have := h3 a
    simp only [Option.elim]
    split_ifs <;> omega

theorem dummy_nonneg (x : Choice R) (v : Vertex R) : 0 ≤ L.dummyCh x v := by
  refine sum_nonneg fun j _ => ?_
  have hb : ∃ b < 75, L.code x j v.1 none = 2 * b := by
    have := code_lt (L := L) x j v.1 none
    refine ⟨L.code x j v.1 none / 2, by omega, ?_⟩
    unfold code
    simp only [Option.elim]
    omega
  obtain ⟨b, hb, e⟩ := hb
  rw [e]
  exact dummy_table _ (code_lt x _ _ _) b hb

/-! ## The donor in a row of type 0 -/

theorem Good.sum_own (_h : L.Good) {x : Choice R} (hx : Legal G x) (A : R) :
    ∑ a, L.ownCh x (A, a) = 0 := by
  by_cases hq : qtype G A = 0
  · set D : Finset Label := univ.filter fun a => ∃ B, (A, a) ∈ donors G B with hD
    have e : ∀ a, L.ownCh x (A, a) = ∑ w ∈ D,
        if w = a then -(3 * pOnly (free G x A).card (stat G x (A, a)))
        else donorCh (free G x A).card (stat G x (A, a)) (stat G x (A, w)) := fun a =>
          ite_eq_left hq
    simp only [e]
    rw [sum_comm]
    refine sum_eq_zero fun w _ => ?_
    set m := (free G x A).card
    set d := stat G x (A, w) with hd
    have e2 : ∀ a,
        (if w = a then -(3 * pOnly m (stat G x (A, a))) else donorCh m (stat G x (A, a)) d) =
        donorCh m (stat G x (A, a)) d + if w = a then -(3 * pOnly m d) - donorCh m d d else 0 := by
      intro a
      by_cases c : w = a
      · subst c; simp [hd]
      · simp [c]
    rw [sum_congr rfl fun a _ => e2 a, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _),
      sum_stat hx A fun s => donorCh m s d]
    have hd2 : d = 0 ∨ d = 1 ∨ d = 2 := by
      rw [hd]; unfold stat; split_ifs <;> simp
    unfold donorCh bn
    rcases hd2 with c | c | c <;> rw [c] <;> simp <;> ring
  · exact sum_eq_zero fun a _ => ite_eq_right hq

/-! ## Hubs -/

/-- The mutual wings. -/
def mutuals (L : Layout G) : Finset (R × ℕ × Label) :=
  univ.product wings |>.filter fun p => L.Mutual p.1 p.2.1

theorem mem_mutuals {p : R × ℕ × Label} : p ∈ L.mutuals ↔ p.2 ∈ wings ∧ L.Mutual p.1 p.2.1 := by
  unfold mutuals
  rw [mem_filter]
  exact and_congr_left fun _ =>
    ⟨fun c => (mem_product.mp c).2, fun c => mem_product.mpr ⟨mem_univ _, c⟩⟩

theorem wings_cases {p : ℕ × Label} (h : p ∈ wings) : p = (1, 1) ∨ p = (2, 2) := by
  simpa [wings] using h

theorem Good.sum_mut (h : L.Good) (x : Choice R) :
    ∑ p ∈ L.mutuals, L.mutAt x p.1 p.2.1 p.2.2 = 0 := by
  set f : Vertex R → ℤ := fun v => pMut (role G v.1) (free G x v.1).card (stat G x v) with hf
  have hdix : ∀ {A : R} {p : ℕ × Label}, p ∈ wings → qtype G A = 2 → p.1 ∈ L.dix A := by
    intro A p hp hq
    rcases wings_cases hp with rfl | rfl <;> simp [dix, hq]
  have e : ∀ p ∈ L.mutuals, L.mutAt x p.1 p.2.1 p.2.2 = f (L.d p.1 p.2.1) -
      f (L.lab p.1 p.2.2) := by
    intro p hp
    obtain ⟨hw, hM⟩ := mem_mutuals.mp hp
    obtain ⟨_, _, _, _, _, hr, _⟩ := h.mate p.1 p.2 hw hM
    unfold mutAt
    rw [hf]
    simp only [hr]
    rfl
  rw [sum_congr rfl e, sum_sub_distrib, sub_eq_zero]
  have i1 : Set.InjOn (fun p : R × ℕ × Label => L.d p.1 p.2.1) L.mutuals := by
    rintro ⟨A, p⟩ hp ⟨B, q⟩ hq he
    obtain ⟨wp, Mp⟩ := mem_mutuals.mp (mem_coe.mp hp)
    obtain ⟨wq, Mq⟩ := mem_mutuals.mp (mem_coe.mp hq)
    have he' : L.d A p.1 = L.d B q.1 := he
    have mem : ∀ {A : R} {p : ℕ × Label}, p ∈ wings → L.Mutual A p.1 →
        L.hub (L.d A p.1) = some A := by
      intro A p hp hM
      exact (h.hub_iff _ _).mpr (mem_union_right _ (mem_image_of_mem _ (hdix hp hM.1)))
    have hAB : A = B := Option.some.inj ((mem wp Mp).symm.trans (he' ▸ mem wq Mq))
    subst hAB
    have h1 := h.d_row A p.1 (hdix wp Mp.1) q.1 (hdix wq Mq.1) (congrArg Prod.fst he')
    rcases wings_cases wp with rfl | rfl <;> rcases wings_cases wq with rfl | rfl <;> simp_all
  have i2 : Set.InjOn (fun p : R × ℕ × Label => L.lab p.1 p.2.2) L.mutuals := by
    rintro ⟨A, p⟩ hp ⟨B, q⟩ hq he
    obtain ⟨wp, -⟩ := mem_mutuals.mp (mem_coe.mp hp)
    obtain ⟨wq, -⟩ := mem_mutuals.mp (mem_coe.mp hq)
    have hAB : A = B := congrArg Prod.fst he
    subst hAB
    have h2 : p.2 = q.2 := (L.σ A).injective (congrArg Prod.snd he)
    rcases wings_cases wp with rfl | rfl <;> rcases wings_cases wq with rfl | rfl <;> simp_all
  rw [← sum_image (f := f) i1, ← sum_image (f := f) i2]
  congr 1
  ext v
  simp only [mem_image]
  constructor
  · rintro ⟨⟨A, p⟩, hp, rfl⟩
    obtain ⟨wp, Mp⟩ := mem_mutuals.mp hp
    obtain ⟨p', wp', Mp', e1, -⟩ := h.mate A p wp Mp
    exact ⟨((L.d A p.1).1, p'), mem_mutuals.mpr ⟨wp', Mp'⟩, e1.symm⟩
  · rintro ⟨⟨A, p⟩, hp, rfl⟩
    obtain ⟨wp, Mp⟩ := mem_mutuals.mp hp
    obtain ⟨p', wp', Mp', -, e2, -⟩ := h.mate A p wp Mp
    exact ⟨((L.d A p.1).1, p'), mem_mutuals.mpr ⟨wp', Mp'⟩, e2⟩

omit [Fintype R] in
theorem sum_single_label (L : Layout G) (A : R) (c : Label) (z : ℤ) (P : Prop) [Decidable P]
    [∀ a, Decidable (P ∧ ((A, a) : Vertex R) = L.lab A c)] :
    ∑ a, (if P ∧ ((A, a) : Vertex R) = L.lab A c then z else 0) = if P then z else 0 := by
  by_cases hP : P
  · have : ∀ a, (P ∧ ((A, a) : Vertex R) = L.lab A c) ↔ a = L.σ A c := fun a => by
      unfold lab
      rw [Prod.mk.injEq]
      exact ⟨fun k => k.2.2, fun k => ⟨hP, rfl, k⟩⟩
    simp only [this, ite_eq_left hP, sum_ite_eq', mem_univ, ite_true]
  · simp [hP]

theorem Good.sum_link (h : L.Good) (x : Choice R) : ∑ v, L.linkCh x v + ∑ A ∈ hubs L, L.hubCh x A =
    ∑ A, if qtype G A = 0 then 0 else pRow ((free G x A).card + 4) (hitsOn G univ x A) -
      pTot (free G x A).card := by
  -- the spare
  have a1 : ∑ v : Vertex R, (if qtype G v.1 ≠ 0 ∧ v = L.lab v.1 3 then L.extraAt x v.1 else 0) =
      ∑ A, if qtype G A ≠ 0 then L.extraAt x A else 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun A _ => sum_single_label L A 3 (L.extraAt x A) (qtype G A ≠ 0)
  -- the nonmutual wings
  have a2 : ∑ v : Vertex R,
      (∑ p ∈ wings, if qtype G v.1 = 2 ∧ ¬ L.Mutual v.1 p.1 ∧ v = L.lab v.1 p.2 then
        L.wingAt x v.1 p.1 p.2 else 0) =
      ∑ A, ∑ p ∈ wings, if qtype G A = 2 ∧ ¬ L.Mutual A p.1 then L.wingAt x A p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp only [← and_assoc]
    exact sum_single_label L A p.2 (L.wingAt x A p.1 p.2) (qtype G A = 2 ∧ ¬ L.Mutual A p.1)
  -- the bridge
  have a3 : ∑ v, ∑ A ∈ univ.filter (fun A => qtype G A = 2 ∧ role G A = 1 ∧ L.br A = v),
      pCyc (L.cycMask x A) =
      ∑ A, if qtype G A = 2 ∧ role G A = 1 then pCyc (L.cycMask x A) else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp only [← and_assoc]
    by_cases c : qtype G A = 2 ∧ role G A = 1
    · simp [c]
    · simp only [c, false_and, ite_false, sum_const_zero]
  -- the mutual wings
  have a4 : ∑ A, ∑ p ∈ wings, (if L.Mutual A p.1 then L.mutAt x A p.1 p.2 else 0) = 0 := by
    have k := h.sum_mut x
    rw [mutuals, sum_filter] at k
    exact (sum_product univ wings fun p =>
      if L.Mutual p.1 p.2.1 then L.mutAt x p.1 p.2.1 p.2.2 else 0).symm.trans k
  have a5 : ∑ A ∈ hubs L, L.hubCh x A = ∑ A, ((if qtype G A = 0 then 0 else
        pRow ((free G x A).card + 4) (hitsOn G univ x A) - pTot (free G x A).card)
      - (if qtype G A ≠ 0 then L.extraAt x A else 0)
      + (∑ p ∈ wings, (if L.Mutual A p.1 then L.mutAt x A p.1 p.2 else 0)
        - ∑ p ∈ wings, if qtype G A = 2 ∧ ¬ L.Mutual A p.1 then L.wingAt x A p.1 p.2 else 0)
      - if qtype G A = 2 ∧ role G A = 1 then pCyc (L.cycMask x A) else 0) := by
    unfold hubs
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    unfold hubCh
    by_cases h0 : qtype G A = 0
    · have hM : ∀ j, ¬ L.Mutual A j := fun j c => by have := c.1; omega
      simp [h0, hM]
    · by_cases h2 : qtype G A = 2
      · have e : ∑ p ∈ wings,
          (if L.Mutual A p.1 then L.mutAt x A p.1 p.2 else -L.wingAt x A p.1 p.2) =
            ∑ p ∈ wings, (if L.Mutual A p.1 then L.mutAt x A p.1 p.2 else 0) -
              ∑ p ∈ wings, if ¬ L.Mutual A p.1 then L.wingAt x A p.1 p.2 else 0 := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun p _ => ?_
          by_cases c : L.Mutual A p.1 <;> simp [c]
        simp only [h2, ne_eq, ite_true, true_and, e]
        simp
      · have hM : ∀ j, ¬ L.Mutual A j := fun j c => h2 c.1
        simp [h0, h2, hM]
  unfold linkCh
  rw [sum_add_distrib, sum_add_distrib, a1, a2, a3, a5]
  simp only [sum_add_distrib, sum_sub_distrib, a4]
  ring

/-- **Cancellation.** The biases of all rows are covered by the charges of the roots and of the
hubs; the internal payments cancel. -/
theorem Good.cancel (h : L.Good) {x : Choice R} (hx : Legal G x) :
    ∑ A, L.rowBias x A ≤ ∑ v, L.rootCh x v + ∑ A ∈ hubs L, L.hubCh x A := by
  have hd : 0 ≤ ∑ v, L.dummyCh x v := sum_nonneg fun v _ => dummy_nonneg x v
  have ho : ∑ v, L.ownCh x v = 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun A _ => h.sum_own hx A
  have hr : ∑ A, L.rowBias x A = ∑ v, L.baseCh x v + ∑ v, L.twiceCh x v +
      ∑ A, if qtype G A = 0 then 0 else pRow ((free G x A).card + 4) (hitsOn G univ x A) -
        pTot (free G x A).card := by
    rw [← sum_add_distrib, Fintype.sum_prod_type, ← sum_add_distrib]
    exact sum_congr rfl fun A _ => (row_eq L hx A).symm
  have hl := h.sum_link x
  unfold rootCh
  simp only [sum_add_distrib]
  rw [hr, h.sum_edge x, h.sum_tri x, ho]
  linarith

end Layout
end DegreeTwo.Entropy
