module

public import DegreeTwo.Entropy.Good

@[expose] public section

/-!
# Rows that receive donors, from `Reduced`

Local structure needed to build a layout: donors to a row lie in distinct rows, the shapes of the
types 2 and 3, and the two cases of a three-edge link.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Cover DegreeTwo.Nine
variable {R : Type} [Fintype R] {G : Graph R}

omit [Fintype R] in
theorem link_card_nine {r s : R} (h : NineCycle G r s) : (link G r s).card ≤ 3 := by
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, -, -, -, -, -, -, hl, -⟩ := h
  rw [hl]
  exact card_le_three

/-- Two different donors to a row lie in different rows. -/
theorem donor_rows (hr : Reduced G) {A : R} {u u' : Vertex R} (hu : u ∈ donors G A)
    (hu' : u' ∈ donors G A)
    (h : u.1 = u'.1) : u = u' := by
  by_contra hne
  obtain ⟨B, b⟩ := u
  obtain ⟨B', b'⟩ := u'
  obtain rfl : B = B' := h
  have hb : b ≠ b' := fun e => hne (by rw [e])
  obtain ⟨a1, a2, ha, e1, e2⟩ := exists_two_of_mem_donors hu
  obtain ⟨c1, c2, hc, f1, f2⟩ := exists_two_of_mem_donors hu'
  have hsub : ({(b, a1), (b, a2), (b', c1), (b', c2)} : Finset (Label × Label)) ⊆ link G B A := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simpa using ‹_›
  have h4 : ({(b, a1), (b, a2), (b', c1), (b', c2)} : Finset (Label × Label)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · simpa using hc
    · simp [hb]
    · simp [hb, ha]
  have hle := card_le_card hsub
  rcases hr.sparse.links B A (fun e => G.cross e1 e) with h2 | h9
  · omega
  · have := link_card_nine h9
    omega

theorem nine_donors {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (h : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) :
    (s, b0) ∈ donors G r ∧ u ∈ donors G r ∧ (r, a0) ∈ donors G s ∧ w ∈ donors G s := by
  obtain ⟨h01, h20, h21, g01, g20, g21, hl, -, -, -, -, -, -, -, -, -, e1, e2, e3, e4, e5, e6⟩ := h
  have m1 : G.adj (r, a0) (s, b0) := mem_link.mp (show (a0, b0) ∈ link G r s by rw [hl]; simp)
  have m2 : G.adj (r, a0) (s, b1) := mem_link.mp (show (a0, b1) ∈ link G r s by rw [hl]; simp)
  have m3 : G.adj (r, a1) (s, b0) := mem_link.mp (show (a1, b0) ∈ link G r s by rw [hl]; simp)
  exact ⟨mem_donors_of_two h01 (G.symm m1) (G.symm m3), mem_donors_of_two h21.symm (G.symm e1) e2,
    mem_donors_of_two g01 m1 m2, mem_donors_of_two g21 (G.symm e5) e6⟩

theorem qtype_ne_zero {A : R} {u : Vertex R} (h : u ∈ donors G A) : qtype G A ≠ 0 :=
  (card_pos.mpr ⟨u, h⟩).ne'

/-- Both rows of a three-edge link have type 2. -/
theorem nine_types (hr : Reduced G) {r s : R} (h : NineCycle G r s) :
    qtype G r = 2 ∧ qtype G s = 2 := by
  have key : ∀ {r s : R}, NineCycle G r s → qtype G r = 2 := by
    intro r s h
    obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hN⟩ := nineCycle_iff.mp h
    obtain ⟨d1, _, d3, _⟩ := nine_donors hN
    rcases hr.receiving.types r with h0 | h2 | h3
    · exact absurd h0 (qtype_ne_zero d1)
    · exact h2
    · obtain ⟨a, _, _, e, _⟩ := exists_two_of_mem_donors d1
      exact absurd (hr.receiving.q3_nbrs r a (s, b0) h3 (G.symm e)) (qtype_ne_zero d3)
  exact ⟨key h, key (NineCycle.swap h)⟩

/-- A donor that is not on a three-edge link lies in a row of type 0. -/
theorem donor_zero (hr : Reduced G) {A : R} {u : Vertex R} (hu : u ∈ donors G A)
    (hn : ¬ NineCycle G A u.1) :
    qtype G u.1 = 0 := by
  obtain ⟨a, a', ha, e, e'⟩ := exists_two_of_mem_donors hu
  have hne : u.1 ≠ A := fun c => G.cross e c
  have h2 : (link G u.1 A).card ≤ 2 :=
    (hr.sparse.links u.1 A hne).resolve_right fun h => hn (NineCycle.swap h)
  have hsub : ({(u.2, a), (u.2, a')} : Finset (Label × Label)) ⊆ link G u.1 A := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simpa using ‹_›
  have he := eq_of_subset_of_card_le hsub (by rw [card_pair (by simpa using ha)]; exact h2)
  have := hr.sparse.senders u.1 A hne u.2 a a' ha fun x y => by
    have := Finset.ext_iff.mp he (x, y)
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, mem_link] at this
    rw [← this]
    tauto
  unfold qtype
  rw [this, card_empty]

theorem nine_partner {A B : R} (h : NineCycle G A B) : ∃ u ∈ donors G A, u.1 = B := by
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hN⟩ := nineCycle_iff.mp h
  exact ⟨_, (nine_donors hN).1, rfl⟩

/-! ## The shapes -/

theorem pairs_two : ∀ S1 ∈ powersetCard 2 (univ : Finset Label),
    ∀ S2 ∈ powersetCard 2 (univ : Finset Label),
    S1 ≠ S2 → (S1 ∪ S2).card = 3 → ∃ σ : Equiv.Perm Label, S1 = {σ 0, σ 1} ∧ S2 = {σ 0, σ 2} := by
  decide +kernel

theorem pairs_three : ∀ S1 ∈ powersetCard 2 (univ : Finset Label),
    ∀ S2 ∈ powersetCard 2 (univ : Finset Label),
    ∀ S3 ∈ powersetCard 2 (univ : Finset Label), S1 ≠ S2 → S1 ≠ S3 → S2 ≠ S3 →
      (S1 ∪ (S2 ∪ S3)).card = 3 →
    ∃ σ : Equiv.Perm Label, S1 = {σ 1, σ 2} ∧ S2 = {σ 0, σ 2} ∧ S3 = {σ 0, σ 1} := by
  decide +kernel

theorem hits_mem {A : R} {u : Vertex R} (h : u ∈ donors G A) : hits G A u ∈ powersetCard 2
    (univ : Finset Label) :=
  mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp h).2⟩

theorem allowed_of (hr : Reduced G) {A : R} (h : qtype G A ≠ 0) :
    Set.InjOn (hits G A) (donors G A) ∧ ((donors G A).biUnion (hits G A)).card = 3 := by
  rcases hr.sparse.allowed A with h0 | h1
  · exact absurd (by rw [qtype, h0, card_empty]) h
  · exact h1.2

/-- Type 2, with a donor on a three-edge link first if there is one. -/
theorem shape_two (hr : Reduced G) {A : R} (h : qtype G A = 2) :
    ∃ (σ : Equiv.Perm Label) (u1 u2 : Vertex R), donors G A = {u1, u2} ∧ u1 ≠ u2 ∧
      (∀ a, G.adj u1 (A, σ a) ↔ a = 0 ∨ a = 1) ∧ (∀ a, G.adj u2 (A, σ a) ↔ a = 0 ∨ a = 2) ∧
      (NineCycle G A u2.1 → NineCycle G A u1.1) := by
  obtain ⟨u1, u2, hne, hd⟩ := card_eq_two.mp h
  obtain ⟨hinj, h3⟩ := allowed_of hr (by omega : qtype G A ≠ 0)
  have m1 : u1 ∈ donors G A := by rw [hd]; simp
  have m2 : u2 ∈ donors G A := by rw [hd]; simp
  rw [hd, biUnion_insert, singleton_biUnion] at h3
  obtain ⟨σ, s1, s2⟩ := pairs_two _ (hits_mem m1) _ (hits_mem m2)
    (fun e => hne (hinj (mem_coe.mpr m1) (mem_coe.mpr m2) e)) h3
  have t1 : ∀ a, G.adj u1 (A, σ a) ↔ a = 0 ∨ a = 1 := fun a => by
    rw [← mem_hits, s1]; simp
  have t2 : ∀ a, G.adj u2 (A, σ a) ↔ a = 0 ∨ a = 2 := fun a => by
    rw [← mem_hits, s2]; simp
  by_cases hc : NineCycle G A u2.1 → NineCycle G A u1.1
  · exact ⟨σ, u1, u2, hd, hne, t1, t2, hc⟩
  · have hc' := (Classical.not_imp.mp hc).1
    have f : ∀ a : Label, ((Equiv.swap 1 2 a = 0 ∨ Equiv.swap 1 2 a = 2) ↔ a = 0 ∨ a = 1) ∧
        ((Equiv.swap 1 2 a = 0 ∨ Equiv.swap 1 2 a = 1) ↔ a = 0 ∨ a = 2) := by decide
    refine ⟨(Equiv.swap 1 2).trans σ, u2, u1, by rw [hd, pair_comm], hne.symm, fun a => ?_, fun a =>
      ?_, fun _ => hc'⟩
    · exact (t2 _).trans (f a).1
    · exact (t1 _).trans (f a).2

theorem shape_three (hr : Reduced G) {A : R} (h : qtype G A = 3) :
    ∃ (σ : Equiv.Perm Label) (u1 u2 u3 : Vertex R), donors G A = {u1, u2, u3} ∧ u1 ≠ u2 ∧
      u1 ≠ u3 ∧ u2 ≠ u3 ∧
      (∀ a, G.adj u1 (A, σ a) ↔ a = 1 ∨ a = 2) ∧ (∀ a, G.adj u2 (A, σ a) ↔ a = 0 ∨ a = 2) ∧
      (∀ a, G.adj u3 (A, σ a) ↔ a = 0 ∨ a = 1) := by
  obtain ⟨u1, u2, u3, h12, h13, h23, hd⟩ := card_eq_three.mp h
  obtain ⟨hinj, h3⟩ := allowed_of hr (by omega : qtype G A ≠ 0)
  have m1 : u1 ∈ donors G A := by rw [hd]; simp
  have m2 : u2 ∈ donors G A := by rw [hd]; simp
  have m3 : u3 ∈ donors G A := by rw [hd]; simp
  rw [hd, biUnion_insert, biUnion_insert, singleton_biUnion] at h3
  have inj : ∀ {x y : Vertex R}, x ∈ donors G A → y ∈ donors G A → x ≠ y →
      hits G A x ≠ hits G A y :=
    fun hx hy hxy e => hxy (hinj (mem_coe.mpr hx) (mem_coe.mpr hy) e)
  obtain ⟨σ, s1, s2, s3⟩ := pairs_three _ (hits_mem m1) _ (hits_mem m2) _ (hits_mem m3)
    (inj m1 m2 h12) (inj m1 m3 h13) (inj m2 m3 h23) h3
  refine ⟨σ, u1, u2, u3, hd, h12, h13, h23, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [← mem_hits, s1]; simp
  · rw [← mem_hits, s2]; simp
  · rw [← mem_hits, s3]; simp

/-! ## The two cases of a three-edge link -/

theorem fourth (x y z : Label) : ∃ c : Label, c ≠ x ∧ c ≠ y ∧ c ≠ z := by
  revert x y z
  decide

/-- Either all three outside labels lie in one row, joined to both rows by three-edge links, or they
lie in three rows of type 0 without further contact. -/
theorem nine_cases (hr : Reduced G) {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (h : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) :
    (u.1 = w.1 ∧ NineCycle G r u.1 ∧ NineCycle G s u.1) ∨
    ((u.1 ≠ v.1 ∧ v.1 ≠ w.1 ∧ u.1 ≠ w.1) ∧ (qtype G u.1 = 0 ∧ qtype G v.1 = 0 ∧ qtype G w.1 = 0) ∧
      OnlyAt G r s u ∧ OnlyAt G r s v ∧ OnlyAt G r s w) := by
  obtain ⟨a3, ha3⟩ := fourth a0 a1 a2
  obtain ⟨b3, hb3⟩ := fourth b0 b1 b2
  rcases hr.nine h ha3 hb3 with ht | hs
  · left
    obtain ⟨h01, h20, h21, g01, g20, g21, hl, n1, n2, n3, n4, n5, n6, huv, hvw, huw, e1, e2, e3,
      e4, e5, e6⟩ := h
    have huv1 := ht.rows.1
    have huw1 := ht.rows.1.trans ht.rows.2
    have three : ∀ {t : R} {x y : Label} {p q : Vertex R}, x ≠ y → p ≠ q → p.1 = q.1 → t ≠ p.1 →
        G.adj (t, x) p → G.adj (t, y) p → G.adj (t, y) q → NineCycle G t p.1 := by
      intro t x y p q hxy hpq hrow ht k1 k2 k3
      refine (hr.sparse.links t p.1 ht).resolve_left fun hle => ?_
      have hq : q = (p.1, q.2) := by rw [hrow]
      have hpq2 : p.2 ≠ q.2 := fun e => hpq (Prod.ext hrow e)
      rw [hq] at k3
      have hsub : ({(x, p.2), (y, p.2), (y, q.2)} : Finset (Label × Label)) ⊆ link G t p.1 := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> simpa using ‹_›
      have hc : ({(x, p.2), (y, p.2), (y, q.2)} : Finset (Label × Label)).card = 3 := by
        rw [card_insert_of_notMem, card_pair]
        · simpa using hpq2
        · simp [hxy]
      have := card_le_card hsub
      omega
    refine ⟨huw1, three h21.symm huv huv1 (Ne.symm n1) e1 (G.symm e2) e3, ?_⟩
    rw [huw1]
    exact three g21.symm hvw.symm ht.rows.2.symm (Ne.symm n6) (G.symm e6) e5 (G.symm e4)
  · right
    have z : ∀ {p : Vertex R}, donors G p.1 = ∅ → qtype G p.1 = 0 := fun e => by
      rw [qtype, e, card_empty]
    exact ⟨hs.rows, ⟨z hs.rowA.noDonor, z hs.rowB.noDonor, z hs.rowC.noDonor⟩, hs.rowA.only,
      hs.rowB.only, hs.rowC.only⟩

end DegreeTwo.Entropy
