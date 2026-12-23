module

public import DegreeTwo.ReceivingRows.Rows

@[expose] public section

/-!
# Relabeling a receiving row to normal form

`Graph.relabel π` renames the labels inside each row. Donors, types, `hitCount` and common
neighbours are carried along (`donors_relabel`, `hitCount_relabel`,
`common_relabel`), and every receiving row has a relabeling to normal form (`exists_normal`).

Consequences proved through the normal form: the shape of a receiving row (`row_shape`), and a
row of type `q_3` belongs to no nine-cycle (`not_nine_of_q3`), so all its links have at most two
conflicts.
-/

noncomputable section
open Classical
namespace DegreeTwo.ReceivingRows
open Cover

variable {R : Type} [Fintype R] {G : Graph R} {r s : R} {q : ℕ}

/-! ## Transfer along a relabeling -/

/-- The vertex map `u ↦ (u.1, π u.1 u.2)` as an equivalence. -/
private def nzPhi (π : R → Equiv.Perm Label) : Vertex R ≃ Vertex R where
  toFun u := (u.1, π u.1 u.2)
  invFun u := (u.1, (π u.1).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

omit [Fintype R] in
private theorem nz_mem_hits {G : Graph R} {r : R} {u : Vertex R} {a : Label} :
    a ∈ hits G r u ↔ G.adj u (r, a) := by
  unfold hits
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [Fintype R] in
theorem relabel_relabel (G : Graph R) (π ρ : R → Equiv.Perm Label) :
    (G.relabel π).relabel ρ = G.relabel (fun x => π x * ρ x) := by
  rfl

omit [Fintype R] in
theorem hits_relabel' (G : Graph R) (π : R → Equiv.Perm Label) (r : R) (u : Vertex R) (a : Label) :
    a ∈ hits (G.relabel π) r u ↔ π r a ∈ hits G r (u.1, π u.1 u.2) := by
  rw [nz_mem_hits, nz_mem_hits]
  exact Iff.rfl

theorem donors_relabel (G : Graph R) (π : R → Equiv.Perm Label) (r : R) (u : Vertex R) :
    u ∈ donors (G.relabel π) r ↔ (u.1, π u.1 u.2) ∈ donors G r := by
  have hc : (hits (G.relabel π) r u).card = (hits G r (u.1, π u.1 u.2)).card :=
    Finset.card_equiv (π r) (fun a => hits_relabel' G π r u a)
  unfold donors
  rw [Finset.mem_filter, Finset.mem_filter, hc]
  simp only [Finset.mem_univ, true_and]

theorem hitCount_relabel (G : Graph R) (π : R → Equiv.Perm Label) (r : R) (a : Label) :
    hitCount (G.relabel π) r a = hitCount G r (π r a) := by
  unfold hitCount
  refine Finset.card_equiv (nzPhi π) (fun u => ?_)
  rw [Finset.mem_filter, Finset.mem_filter, donors_relabel]
  exact Iff.rfl

theorem isSpare_relabel (G : Graph R) (π : R → Equiv.Perm Label) (r : R) (a : Label) :
    IsSpare (G.relabel π) r a ↔ IsSpare G r (π r a) := by
  unfold IsSpare
  rw [hitCount_relabel]

theorem isPeripheral_relabel (G : Graph R) (π : R → Equiv.Perm Label) (r : R) (a : Label) :
    IsPeripheral (G.relabel π) r a ↔ IsPeripheral G r (π r a) := by
  unfold IsPeripheral
  rw [hitCount_relabel]

omit [Fintype R] in
theorem common_relabel (G : Graph R) (π : R → Equiv.Perm Label) (r s : R) (u : Vertex R)
    (a b : Label) :
    Common (G.relabel π) r s u a b ↔ Common G r s (u.1, π u.1 u.2) (π r a) (π s b) := by
  exact Iff.rfl

omit [Fintype R] in
/-- The link of the relabeled graph is empty exactly when the link is. -/
theorem link_relabel_empty (G : Graph R) (π : R → Equiv.Perm Label) (r s : R) :
    link (G.relabel π) r s = ∅ ↔ link G r s = ∅ := by
  rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, link_relabel_card]

/-! ## The normal form -/

private theorem nz_erase {X : Finset Label} (hX : X.card = 2) {c : Label} (hc : c ∈ X) :
    ∃ p, p ≠ c ∧ X = {c, p} := by
  have h1 : (X.erase c).card = 1 := by rw [Finset.card_erase_of_mem hc, hX]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have hpm : p ∈ X.erase c := by rw [hp]; exact Finset.mem_singleton_self p
  refine ⟨p, (Finset.mem_erase.mp hpm).1, ?_⟩
  rw [← Finset.insert_erase hc, hp]

private theorem nz_share {X Y : Finset Label} (hX : X.card = 2) (hY : Y.card = 2) (hXY : X ≠ Y)
    (hU : (X ∪ Y).card ≤ 3) :
    ∃ c p1 p2 : Label, c ≠ p1 ∧ c ≠ p2 ∧ p1 ≠ p2 ∧ X = {c, p1} ∧ Y = {c, p2} := by
  have hI := Finset.card_union_add_card_inter X Y
  obtain ⟨c, hc⟩ : (X ∩ Y).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_inter] at hc
  obtain ⟨p1, h1, e1⟩ := nz_erase hX hc.1
  obtain ⟨p2, h2, e2⟩ := nz_erase hY hc.2
  refine ⟨c, p1, p2, Ne.symm h1, Ne.symm h2, ?_, e1, e2⟩
  rintro rfl
  exact hXY (e1.trans e2.symm)

private theorem nz_perm3 {c p1 p2 : Label} (h1 : c ≠ p1) (h2 : c ≠ p2) (h3 : p1 ≠ p2) :
    ∃ σ : Equiv.Perm Label, σ 0 = c ∧ σ 1 = p1 ∧ σ 2 = p2 := by
  refine ⟨Equiv.swap 0 c * Equiv.swap 1 (Equiv.swap 0 c p1) *
    Equiv.swap 2 (Equiv.swap 1 (Equiv.swap 0 c p1) (Equiv.swap 0 c p2)), ?_⟩
  revert c p1 p2
  decide

private theorem nz_two {X : Finset Label} {c p x y : Label} (hX : X = {c, p}) (hx : x ∈ X)
    (hy : y ∈ X) (hxy : x ≠ y) : x = c ∨ y = c := by
  rw [hX, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx
  · exact Or.inl hx
  · rcases hy with hy | hy
    · exact Or.inr hy
    · exact absurd (hx.trans hy.symm) hxy

/-- The pair condition of `Normal.only` from its unordered form. -/
private theorem nz_back {a b : Label} (hab : a < b) (hb : b ≠ 3)
    (h : a = 0 ∨ b = 0 ∨ q = 3) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (q = 3 ∧ a = 1 ∧ b = 2) := by
  have k1 : ∀ x y : Label, x < y → y ≠ 3 → x = 0 → (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by
    decide
  have k2 : ∀ x y : Label, x < y → y ≠ 3 →
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) := by
    decide
  have k3 : ∀ x y : Label, x < y → y ≠ 0 := by decide
  rcases h with h | h | h
  · rcases k1 a b hab hb h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · exact absurd h (k3 a b hab)
  · rcases k2 a b hab hb with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

omit [Fintype R] in
/-- The unordered form of `Normal.only`. -/
private theorem nz_unord (h : Normal G r q) {v : Vertex R} {x y : Label} (hxy : x ≠ y)
    (hx : G.adj v (r, x)) (hy : G.adj v (r, y)) : x ≠ 3 ∧ y ≠ 3 ∧ (x = 0 ∨ y = 0 ∨ q = 3) := by
  have k : ∀ a b : Label, (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (q = 3 ∧ a = 1 ∧ b = 2) →
      a ≠ 3 ∧ b ≠ 3 ∧ (a = 0 ∨ b = 0 ∨ q = 3) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq, rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl rfl⟩
    · exact ⟨by decide, by decide, Or.inl rfl⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr hq)⟩
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact k x y (h.only v x y hlt hx hy)
  · obtain ⟨h1, h2, h3⟩ := k y x (h.only v y x hlt hy hx)
    exact ⟨h2, h1, by tauto⟩

omit [Fintype R] in
/-- A vertex adjacent in `G` to `(r, π r x)`, `(r, π r y)` gives one adjacent in the relabeled
graph to `(r, x)`, `(r, y)`. -/
private theorem nz_lift (G : Graph R) (π : R → Equiv.Perm Label) (r : R) {x y : Label}
    {v : Vertex R} (hx : G.adj v (r, π r x)) (hy : G.adj v (r, π r y)) :
    ∃ u, (G.relabel π).adj u (r, x) ∧ (G.relabel π).adj u (r, y) := by
  refine ⟨(v.1, (π v.1).symm v.2), ?_, ?_⟩
  · show G.adj (v.1, π v.1 ((π v.1).symm v.2)) (r, π r x)
    rw [Equiv.apply_symm_apply]
    exact hx
  · show G.adj (v.1, π v.1 ((π v.1).symm v.2)) (r, π r y)
    rw [Equiv.apply_symm_apply]
    exact hy

/-- Every receiving row has a relabeling to normal form; only the permutation of the row itself
matters. -/
theorem exists_normal (h : AllowedDonors G r) (hq : qtype G r ≠ 0) :
    ∃ σ : Equiv.Perm Label, ∀ π : R → Equiv.Perm Label, π r = σ →
      Normal (G.relabel π) r (qtype G r) := by
  have hqd : qtype G r = (donors G r).card := rfl
  rcases h with h0 | ⟨hc, hinj, hU⟩
  · exact (hq (by rw [hqd, h0, Finset.card_empty])).elim
  have hmemD : ∀ v ∈ donors G r, (hits G r v).card = 2 := by
    intro v hv
    unfold donors at hv
    exact (Finset.mem_filter.mp hv).2
  have h2 : 1 < (donors G r).card := by omega
  obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp h2
  have hsub : ∀ v ∈ donors G r, hits G r v ⊆ (donors G r).biUnion (hits G r) :=
    fun v hv => Finset.subset_biUnion_of_mem (hits G r) hv
  have hUle : (hits G r u1 ∪ hits G r u2).card ≤ 3 := by
    rw [← hU]
    exact Finset.card_le_card (Finset.union_subset (hsub u1 hu1) (hsub u2 hu2))
  obtain ⟨c, p1, p2, hc1, hc2, h12, e1, e2⟩ := nz_share (hmemD u1 hu1) (hmemD u2 hu2)
    (fun e => hne (hinj hu1 hu2 e)) hUle
  obtain ⟨σ, s0, s1, s2⟩ := nz_perm3 hc1 hc2 h12
  have hS : (donors G r).biUnion (hits G r) = {c, p1, p2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hx' : x ∈ hits G r u1 ∪ hits G r u2 := by
        rw [e1, e2]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
        tauto
      exact Finset.union_subset (hsub u1 hu1) (hsub u2 hu2) hx'
    · rw [hU, Finset.card_eq_three.mpr ⟨c, p1, p2, hc1, hc2, h12, rfl⟩]
  have hin : ∀ v ∈ donors G r, ∀ x, G.adj v (r, x) → x = c ∨ x = p1 ∨ x = p2 := by
    intro v hv x hx
    have hm := hsub v hv (nz_mem_hits.mpr hx)
    rw [hS] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hσ3 : σ 3 ≠ c ∧ σ 3 ≠ p1 ∧ σ 3 ≠ p2 :=
    ⟨fun e => absurd (σ.injective (e.trans s0.symm)) (by decide),
      fun e => absurd (σ.injective (e.trans s1.symm)) (by decide),
      fun e => absurd (σ.injective (e.trans s2.symm)) (by decide)⟩
  have m1 : ∀ {x y : Label}, x ∈ ({x, y} : Finset Label) := Finset.mem_insert_self _ _
  have m2 : ∀ {x y : Label}, y ∈ ({x, y} : Finset Label) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨σ, fun π hπ => ⟨hc, ?_, ?_, ?_, ?_⟩⟩
  · -- d01
    refine nz_lift G π r (v := u1) ?_ ?_
    · rw [hπ, s0]; exact nz_mem_hits.mp (by rw [e1]; exact m1)
    · rw [hπ, s1]; exact nz_mem_hits.mp (by rw [e1]; exact m2)
  · -- d02
    refine nz_lift G π r (v := u2) ?_ ?_
    · rw [hπ, s0]; exact nz_mem_hits.mp (by rw [e2]; exact m1)
    · rw [hπ, s2]; exact nz_mem_hits.mp (by rw [e2]; exact m2)
  · -- d12
    intro hq3
    have hc3 : (donors G r).card = 3 := hq3
    have hlt : ({u1, u2} : Finset (Vertex R)).card < (donors G r).card := by
      rw [Finset.card_pair hne]; omega
    obtain ⟨u3, hu3, hn3⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hn31 : u3 ≠ u1 := fun e => hn3 (by rw [e]; exact Finset.mem_insert_self _ _)
    have hn32 : u3 ≠ u2 := fun e => hn3 (by
      rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hcn : c ∉ hits G r u3 := by
      intro hc3'
      obtain ⟨p, hpc, ep⟩ := nz_erase (hmemD u3 hu3) hc3'
      have hp := hin u3 hu3 p (nz_mem_hits.mp (by rw [ep]; exact m2))
      rcases hp with hp | hp | hp
      · exact hpc hp
      · exact hn31 (hinj hu3 hu1 (by rw [ep, e1, hp]))
      · exact hn32 (hinj hu3 hu2 (by rw [ep, e2, hp]))
    have hsub3 : hits G r u3 ⊆ {p1, p2} := by
      intro x hx
      rcases hin u3 hu3 x (nz_mem_hits.mp hx) with hx' | hx' | hx'
      · rw [hx'] at hx; exact absurd hx hcn
      · rw [hx']; exact m1
      · rw [hx']; exact m2
    have e3 : hits G r u3 = {p1, p2} :=
      Finset.eq_of_subset_of_card_le hsub3
        (le_of_eq (by rw [hmemD u3 hu3, Finset.card_pair h12]))
    refine nz_lift G π r (v := u3) ?_ ?_
    · rw [hπ, s1]; exact nz_mem_hits.mp (by rw [e3]; exact m1)
    · rw [hπ, s2]; exact nz_mem_hits.mp (by rw [e3]; exact m2)
  · -- only
    intro u a b hab ha hb
    have ha' : G.adj (u.1, π u.1 u.2) (r, σ a) := by rw [← hπ]; exact ha
    have hb' : G.adj (u.1, π u.1 u.2) (r, σ b) := by rw [← hπ]; exact hb
    generalize (u.1, π u.1 u.2) = v at ha' hb'
    have hab' : σ a ≠ σ b := σ.injective.ne (ne_of_lt hab)
    have hv : v ∈ donors G r := mem_donors_of_two hab' ha' hb'
    have hb3 : b ≠ 3 := by
      intro e
      subst e
      rcases hin v hv _ hb' with h' | h' | h'
      · exact hσ3.1 h'
      · exact hσ3.2.1 h'
      · exact hσ3.2.2 h'
    rcases hc with hc2 | hc3
    · have hD2 : donors G r = {u1, u2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hu1
          · exact hu2
        · exact le_of_eq (by rw [Finset.card_pair hne, hc2])
      rw [hD2, Finset.mem_insert, Finset.mem_singleton] at hv
      have h0 : a = 0 ∨ b = 0 := by
        have hpair : ∃ p, hits G r v = {c, p} := by
          rcases hv with hv | hv
          · exact ⟨p1, by rw [hv, e1]⟩
          · exact ⟨p2, by rw [hv, e2]⟩
        obtain ⟨p, hp⟩ := hpair
        rcases nz_two hp (nz_mem_hits.mpr ha') (nz_mem_hits.mpr hb') hab' with h' | h'
        · exact Or.inl (σ.injective (h'.trans s0.symm))
        · exact Or.inr (σ.injective (h'.trans s0.symm))
      rcases h0 with h0 | h0
      · exact nz_back hab hb3 (Or.inl h0)
      · exact nz_back hab hb3 (Or.inr (Or.inl h0))
    · exact nz_back hab hb3 (Or.inr (Or.inr hc3))

omit [Fintype R] in
/-- The normal form is kept by a relabeling that fixes the labels of `r` or exchanges `1`, `2`. -/
theorem Normal.swap (h : Normal G r q) (π : R → Equiv.Perm Label)
    (hπ : π r = 1 ∨ π r = Equiv.swap 1 2) : Normal (G.relabel π) r q := by
  have kz : ∀ x, π r x = 0 ↔ x = 0 := by rcases hπ with e | e <;> rw [e] <;> decide
  have k3 : ∀ x, π r x = 3 ↔ x = 3 := by rcases hπ with e | e <;> rw [e] <;> decide
  have honly : ∀ (u : Vertex R) (a b : Label), a < b → (G.relabel π).adj u (r, a) →
      (G.relabel π).adj u (r, b) →
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (q = 3 ∧ a = 1 ∧ b = 2) := by
    intro u a b hab ha hb
    have ha' : G.adj (u.1, π u.1 u.2) (r, π r a) := ha
    have hb' : G.adj (u.1, π u.1 u.2) (r, π r b) := hb
    obtain ⟨-, h2, h3⟩ := nz_unord h ((π r).injective.ne (ne_of_lt hab)) ha' hb'
    rw [Ne, k3] at h2
    rw [kz, kz] at h3
    exact nz_back hab h2 h3
  rcases hπ with e | e
  · have p0 : π r 0 = 0 := by rw [e]; rfl
    have p1 : π r 1 = 1 := by rw [e]; rfl
    have p2 : π r 2 = 2 := by rw [e]; rfl
    refine ⟨h.type, ?_, ?_, ?_, honly⟩
    · obtain ⟨v, h1, h2⟩ := h.d01
      exact nz_lift G π r (v := v) (by rw [p0]; exact h1) (by rw [p1]; exact h2)
    · obtain ⟨v, h1, h2⟩ := h.d02
      exact nz_lift G π r (v := v) (by rw [p0]; exact h1) (by rw [p2]; exact h2)
    · intro hq3
      obtain ⟨v, h1, h2⟩ := h.d12 hq3
      exact nz_lift G π r (v := v) (by rw [p1]; exact h1) (by rw [p2]; exact h2)
  · have p0 : π r 0 = 0 := by rw [e]; decide
    have p1 : π r 1 = 2 := by rw [e]; decide
    have p2 : π r 2 = 1 := by rw [e]; decide
    refine ⟨h.type, ?_, ?_, ?_, honly⟩
    · obtain ⟨v, h1, h2⟩ := h.d02
      exact nz_lift G π r (v := v) (by rw [p0]; exact h1) (by rw [p1]; exact h2)
    · obtain ⟨v, h1, h2⟩ := h.d01
      exact nz_lift G π r (v := v) (by rw [p0]; exact h1) (by rw [p2]; exact h2)
    · intro hq3
      obtain ⟨v, h1, h2⟩ := h.d12 hq3
      exact nz_lift G π r (v := v) (by rw [p1]; exact h2) (by rw [p2]; exact h1)

/-- **Shape of a receiving row.** Its labels can be named `σ 0, σ 1, σ 2, σ 3` so that `σ 3` is
the spare, and in type `q_2` the label `σ 0` is the centre and `σ 1`, `σ 2` the peripherals,
while in type `q_3` each of `σ 0`, `σ 1`, `σ 2` is hit by two donors. -/
theorem row_shape (h : BigCrit G) (hq : qtype G r ≠ 0) :
    ∃ σ : Equiv.Perm Label, ∀ a : Label,
      hitCount G r (σ a) = if a = 3 then 0 else if qtype G r = 3 ∨ a = 0 then 2 else 1 := by
  obtain ⟨σ, hσ⟩ := exists_normal (h.allowed r) hq
  have hn := hσ (relabelRow r σ) (relabelRow_self r σ)
  refine ⟨σ, fun a => ?_⟩
  rw [← hn.hitCount_eq a, hitCount_relabel, relabelRow_self]

/-- In a row of type `q_3`, a label hit by a donor is hit by two donors. -/
theorem hitCount_q3 (h : BigCrit G) (hq : qtype G r = 3) (a : Label) :
    hitCount G r a = 0 ∨ hitCount G r a = 2 := by
  obtain ⟨σ, hσ⟩ := row_shape h (by rw [hq]; decide)
  have e := hσ (σ.symm a)
  rw [Equiv.apply_symm_apply] at e
  by_cases h3 : σ.symm a = 3
  · rw [e, ite_eq_left h3]; exact Or.inl rfl
  · rw [e, ite_eq_right h3, ite_eq_left (Or.inl hq)]; exact Or.inr rfl

/-! ## Rows of type `q_3` and nine-cycles -/

private theorem nz_nine (h : BigCrit G) (hq : qtype G r = 3) : ¬ NineCycle G r s := by
  rintro ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, -, -, g01, -, -, hl, -⟩
  have hlink : ∀ x y, G.adj (r, x) (s, y) ↔
      (x = a0 ∧ y = b0) ∨ (x = a0 ∧ y = b1) ∨ (x = a1 ∧ y = b0) := by
    intro x y
    have := Finset.ext_iff.mp hl (x, y)
    simp only [mem_link, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    exact this
  have e00 : G.adj (r, a0) (s, b0) := (hlink a0 b0).mpr (Or.inl ⟨rfl, rfl⟩)
  have e01 : G.adj (r, a0) (s, b1) := (hlink a0 b1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have e10 : G.adj (r, a1) (s, b0) := (hlink a1 b0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hd0 : (s, b0) ∈ donors G r := mem_donors_of_two h01 (G.symm e00) (G.symm e10)
  have hd1 : (s, b1) ∉ donors G r := by
    intro hd
    have hc : (hits G r (s, b1)).card = 2 := by
      unfold donors at hd
      exact (Finset.mem_filter.mp hd).2
    have hsub : hits G r (s, b1) ⊆ {a0} := by
      intro x hx
      rcases (hlink x b1).mp (G.symm (nz_mem_hits.mp hx)) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
      · rw [e]; exact Finset.mem_singleton_self _
      · rw [e]; exact Finset.mem_singleton_self _
      · exact absurd e.symm g01
    have hle := Finset.card_le_card hsub
    rw [hc, Finset.card_singleton] at hle
    omega
  have hne : ((s, b0) : Vertex R) ≠ (s, b1) := by
    intro e
    exact g01 (Prod.mk.inj e).2
  have hsubF : (donors G r).filter (fun u => G.adj u (r, a0)) ⊆ {(s, b0)} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases nbr_cases G e00 e01 hne (G.symm hx.2) with e | e
    · rw [e]; exact Finset.mem_singleton_self _
    · rw [e] at hx; exact absurd hx.1 hd1
  have hle : hitCount G r a0 ≤ 1 := by
    have := Finset.card_le_card hsubF
    rw [Finset.card_singleton] at this
    exact this
  have hpos : 0 < hitCount G r a0 := by
    unfold hitCount
    exact Finset.card_pos.mpr ⟨(s, b0), Finset.mem_filter.mpr ⟨hd0, G.symm e00⟩⟩
  rcases hitCount_q3 h hq a0 with h0 | h0 <;> omega

/-- A row of type `q_3` belongs to no nine-cycle: on the link `b1 - a0 - b0 - a1` the label `b0`
is a donor of the row of `a0`, so `a0` would be hit by two donors, but its other neighbour `b1`
has only one neighbour in that row. -/
theorem not_nine_of_q3 (h : BigCrit G) (hq : qtype G r = 3) :
    ¬ NineCycle G r s ∧ ¬ NineCycle G s r :=
  ⟨nz_nine h hq, fun hn => nz_nine h hq (NineCycle.swap hn)⟩

/-- Hence every link of a row of type `q_3` has at most two conflicts. -/
theorem link_le_two_of_q3 (h : BigCrit G) (hrs : r ≠ s) (hq : qtype G r = 3 ∨ qtype G s = 3) :
    (link G r s).card ≤ 2 := by
  rcases link_cases h.toCrit hrs with hc | hn
  · exact hc
  · rcases hq with hq | hq
    · exact absurd hn (not_nine_of_q3 h hq).1
    · exact absurd hn (not_nine_of_q3 (r := s) (s := r) h hq).2

end DegreeTwo.ReceivingRows
