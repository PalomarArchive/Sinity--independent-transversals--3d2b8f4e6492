module

public import DegreeTwo.Cover.Shared

@[expose] public section

/-!
# Receiving rows and their donors

Facts about donors in a smallest counterexample that the grouped reductions share: the shape
of a row of type 2 or 3 (from the one-row restriction), the neighbours of a donor, the link
between a row and a row it donates to (from `link_cases` and `donor_two_link`), and the
behaviour of these notions under relabeling.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R}

/-- A label with two neighbours has no others. -/
theorem adj_iff_of_two {u y1 y2 : Vertex R} (h1 : G.adj u y1) (h2 : G.adj u y2) (hne : y1 ≠ y2)
    (v : Vertex R) : G.adj u v ↔ v = y1 ∨ v = y2 := by
  refine ⟨fun h => nbr_cases G h1 h2 hne h, ?_⟩
  rintro (rfl | rfl)
  · exact h1
  · exact h2

theorem donor_of_adj {r : R} {u : Vertex R} {p q : Label} (hpq : p ≠ q) (hp : G.adj u (r, p))
    (hq : G.adj u (r, q)) : u ∈ donors G r ∧ hits G r u = {p, q} :=
  ⟨mem_donors_of_two hpq hp hq, hits_eq_pair hpq hp hq⟩

theorem donor_row_ne {r : R} {u : Vertex R} (hu : u ∈ donors G r) : u.1 ≠ r := by
  obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors hu
  exact G.cross hp

/-- A donor of `r` is a donor of no other row. -/
theorem donor_unique {r s : R} {u : Vertex R} (hr : u ∈ donors G r) (hs : u ∈ donors G s) :
    r = s := by
  by_contra hrs
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_two_of_mem_donors hr
  obtain ⟨p', _, _, hp', _⟩ := exists_two_of_mem_donors hs
  rcases nbr_cases G hp hq (fun e => hpq (congrArg Prod.snd e)) hp' with e | e
  · exact hrs (congrArg Prod.fst e).symm
  · exact hrs (congrArg Prod.fst e).symm

/-- Two different pairs of labels covering at most three labels share one label. -/
theorem pair_struct {S T : Finset Label} (hS : S.card = 2) (hT : T.card = 2) (hST : S ≠ T)
    (hU : (S ∪ T).card ≤ 3) :
    ∃ p q q' : Label, p ≠ q ∧ p ≠ q' ∧ q ≠ q' ∧ S = {p, q} ∧ T = {p, q'} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hT
  by_cases hac : a = c
  · subst c
    refine ⟨a, b, d, hab, hcd, ?_, rfl, rfl⟩
    rintro rfl
    exact hST rfl
  by_cases had : a = d
  · subst d
    refine ⟨a, b, c, hab, fun e => hcd e.symm, ?_, rfl, Finset.pair_comm _ _⟩
    rintro rfl
    exact hST (Finset.pair_comm _ _)
  by_cases hbc : b = c
  · subst c
    refine ⟨b, a, d, fun e => hab e.symm, hcd, ?_, Finset.pair_comm _ _, rfl⟩
    rintro rfl
    exact hST (Finset.pair_comm _ _)
  by_cases hbd : b = d
  · subst d
    exact ⟨b, a, c, fun e => hab e.symm, fun e => hcd e.symm, hac, Finset.pair_comm _ _,
      Finset.pair_comm _ _⟩
  exfalso
  have hdis : Disjoint ({a, b} : Finset Label) {c, d} := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with hx | hx <;> rcases hx' with h | h <;> rw [hx] at h
    exacts [hac h, had h, hbc h, hbd h]
  rw [Finset.card_union_of_disjoint hdis, Finset.card_pair hab, Finset.card_pair hcd] at hU
  omega

/-- A row of type 2: the donors `x`, `c` hit `{p, q}` and `{p, q'}`. -/
theorem type2_struct {r : R} (h : AllowedDonors G r) (hq : qtype G r = 2) {x : Vertex R}
    (hx : x ∈ donors G r) :
    ∃ (p q q' : Label) (c : Vertex R), p ≠ q ∧ p ≠ q' ∧ q ≠ q' ∧ c ≠ x ∧ donors G r = {x, c} ∧
      hits G r x = {p, q} ∧ hits G r c = {p, q'} := by
  have hc2 : (donors G r).card = 2 := hq
  rcases h with h0 | ⟨_, hinj, hU⟩
  · rw [h0, Finset.card_empty] at hc2
    exact absurd hc2 (by decide)
  have he : ((donors G r).erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hc2]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp he
  have hcm : c ∈ (donors G r).erase x := by rw [hc]; exact Finset.mem_singleton_self c
  have hcx : c ≠ x := Finset.ne_of_mem_erase hcm
  have hcD : c ∈ donors G r := Finset.mem_of_mem_erase hcm
  have hD : donors G r = {x, c} := by
    calc donors G r = insert x ((donors G r).erase x) := (Finset.insert_erase hx).symm
      _ = {x, c} := by rw [hc]
  have hne : hits G r x ≠ hits G r c := fun e => hcx (hinj hcD hx e.symm)
  rw [hD, Finset.biUnion_insert, Finset.singleton_biUnion] at hU
  obtain ⟨p, q, q', h1, h2, h3, e1, e2⟩ :=
    pair_struct (mem_donors.mp hx) (mem_donors.mp hcD) hne hU.le
  exact ⟨p, q, q', c, h1, h2, h3, hcx, hD, e1, e2⟩

/-- The third pair of a triangle. -/
theorem tri_aux {p q q' e f : Label} (he : e = p ∨ e = q ∨ e = q') (hf : f = p ∨ f = q ∨ f = q')
    (hef : e ≠ f) (h1 : ({e, f} : Finset Label) ≠ {p, q}) (h2 : ({e, f} : Finset Label) ≠ {p, q'}) :
    ({e, f} : Finset Label) = {q, q'} := by
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    first
    | rfl
    | exact Finset.pair_comm _ _
    | exact absurd rfl hef
    | exact absurd rfl h1
    | exact absurd (Finset.pair_comm _ _) h1
    | exact absurd rfl h2
    | exact absurd (Finset.pair_comm _ _) h2

/-- A row of type 3: the donors `x`, `y`, `c` hit `{p, q}`, `{p, q'}`, `{q, q'}`. -/
theorem type3_struct {r : R} (h : AllowedDonors G r) (hq : qtype G r = 3) {x y : Vertex R}
    (hx : x ∈ donors G r) (hy : y ∈ donors G r) (hxy : x ≠ y) :
    ∃ (p q q' : Label) (c : Vertex R), p ≠ q ∧ p ≠ q' ∧ q ≠ q' ∧ c ≠ x ∧ c ≠ y ∧
      donors G r = {x, y, c} ∧ hits G r x = {p, q} ∧ hits G r y = {p, q'} ∧
      hits G r c = {q, q'} := by
  have hc3 : (donors G r).card = 3 := hq
  rcases h with h0 | ⟨_, hinj, hU⟩
  · rw [h0, Finset.card_empty] at hc3
    exact absurd hc3 (by decide)
  have hy' : y ∈ (donors G r).erase x := Finset.mem_erase.mpr ⟨fun e => hxy e.symm, hy⟩
  have he : (((donors G r).erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hc3]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp he
  have hcm : c ∈ ((donors G r).erase x).erase y := by rw [hc]; exact Finset.mem_singleton_self c
  have hcy : c ≠ y := Finset.ne_of_mem_erase hcm
  have hcm' : c ∈ (donors G r).erase x := Finset.mem_of_mem_erase hcm
  have hcx : c ≠ x := Finset.ne_of_mem_erase hcm'
  have hcD : c ∈ donors G r := Finset.mem_of_mem_erase hcm'
  have hD : donors G r = {x, y, c} := by
    calc donors G r = insert x ((donors G r).erase x) := (Finset.insert_erase hx).symm
      _ = insert x (insert y (((donors G r).erase x).erase y)) := by
        rw [Finset.insert_erase hy']
      _ = {x, y, c} := by rw [hc]
  have hne : hits G r x ≠ hits G r y := fun e => hxy (hinj hx hy e)
  have hne1 : hits G r c ≠ hits G r x := fun e => hcx (hinj hcD hx e)
  have hne2 : hits G r c ≠ hits G r y := fun e => hcy (hinj hcD hy e)
  rw [hD, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion] at hU
  have hsub : hits G r x ∪ hits G r y ⊆ hits G r x ∪ (hits G r y ∪ hits G r c) := by
    intro a
    simp only [Finset.mem_union]
    tauto
  obtain ⟨p, q, q', h1, h2, h3, e1, e2⟩ :=
    pair_struct (mem_donors.mp hx) (mem_donors.mp hy) hne
      (hU ▸ Finset.card_le_card hsub)
  have h3c : ({p, q, q'} : Finset Label).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  have hsub3 : ({p, q, q'} : Finset Label) ⊆ hits G r x ∪ (hits G r y ∪ hits G r c) := by
    rw [e1, e2]
    intro a
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have heq := Finset.eq_of_subset_of_card_le hsub3 (by rw [hU, h3c])
  obtain ⟨e, f, hef, ec⟩ := Finset.card_eq_two.mp (mem_donors.mp hcD)
  have hin : ∀ z, z ∈ hits G r c → z = p ∨ z = q ∨ z = q' := by
    intro z hz
    have : z ∈ ({p, q, q'} : Finset Label) := by
      rw [heq, Finset.mem_union, Finset.mem_union]
      exact Or.inr (Or.inr hz)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hc' : hits G r c = {q, q'} := by
    rw [ec] at hne1 hne2 hin ⊢
    rw [e1] at hne1
    rw [e2] at hne2
    exact tri_aux (hin e (by simp)) (hin f (by simp)) hef hne1 hne2
  exact ⟨p, q, q', c, h1, h2, h3, hcx, hcy, hD, e1, e2, hc'⟩

/-- The rows of a nine-cycle both receive a donor. -/
theorem nine_donors {r s : R} (h : NineCycle G r s) : donors G r ≠ ∅ ∧ donors G s ≠ ∅ := by
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, _, _, g01, _, _, hl, _⟩ := h
  have m : ∀ a b, (a, b) ∈ link G r s → G.adj (r, a) (s, b) := fun a b hm => mem_link.mp hm
  have e1 := m a0 b0 (by rw [hl]; simp)
  have e2 := m a0 b1 (by rw [hl]; simp)
  have e3 := m a1 b0 (by rw [hl]; simp)
  exact ⟨Finset.ne_empty_of_mem (donor_of_adj h01 (G.symm e1) (G.symm e3)).1,
    Finset.ne_empty_of_mem (donor_of_adj g01 e1 e2).1⟩

/-- A row that receives no donor has at most two conflicts with any other row. -/
theorem link_le_of_q0 (hmin : BigCrit G) {r s : R} (hrs : r ≠ s) (h0 : donors G r = ∅) :
    (link G r s).card ≤ 2 := by
  rcases link_cases hmin.toCrit hrs with h | h
  · exact h
  · exact absurd h0 (nine_donors h).1

/-- On a link of at most two conflicts, a donor's two conflicts are all of them. -/
theorem link_of_donor {r : R} {u : Vertex R} (hu : u ∈ donors G r)
    (hl : (link G u.1 r).card ≤ 2) :
    ∃ p q : Label, p ≠ q ∧ ∀ a b, G.adj (u.1, a) (r, b) ↔ a = u.2 ∧ (b = p ∨ b = q) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_two_of_mem_donors hu
  have hsub : ({(u.2, p), (u.2, q)} : Finset (Label × Label)) ⊆ link G u.1 r := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_link]
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  have hcard : ({(u.2, p), (u.2, q)} : Finset (Label × Label)).card = 2 :=
    Finset.card_pair (fun e => hpq (congrArg Prod.snd e))
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hl)
  refine ⟨p, q, hpq, fun a b => ?_⟩
  rw [show G.adj (u.1, a) (r, b) ↔ (a, b) ∈ link G u.1 r from (mem_link (p := (a, b))).symm, ← heq]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

/-- The link from a row without donors to a row it donates to is the donor's two conflicts. -/
theorem donor_only (hmin : BigCrit G) {r : R} {x : Vertex R} (hx : x ∈ donors G r)
    (h0 : donors G x.1 = ∅) (l a : Label) (h : G.adj (x.1, l) (r, a)) : l = x.2 := by
  obtain ⟨p, q, _, hl⟩ := link_of_donor hx (link_le_of_q0 hmin (donor_row_ne hx) h0)
  exact ((hl l a).mp h).1

/-- A donor on a link of at most two conflicts lies in a row that receives no donor. -/
theorem sender_q0 (hmin : BigCrit G) {r : R} {u : Vertex R} (hu : u ∈ donors G r)
    (hl : (link G u.1 r).card ≤ 2) : donors G u.1 = ∅ := by
  obtain ⟨p, q, hpq, hl'⟩ := link_of_donor hu hl
  exact donor_two_link hmin.toCrit (donor_row_ne hu) u.2 p q hpq hl'

/-- A donor into a row lies in a row without donors, or the two rows form a nine-cycle. -/
theorem sender_cases (hmin : BigCrit G) {r : R} {u : Vertex R} (hu : u ∈ donors G r) :
    donors G u.1 = ∅ ∨ NineCycle G u.1 r := by
  rcases link_cases hmin.toCrit (donor_row_ne hu) with h | h
  · exact Or.inl (sender_q0 hmin hu h)
  · exact Or.inr h

theorem mem_donors_relabel (π : R → Equiv.Perm Label) {r : R} {u : Vertex R} :
    u ∈ donors (G.relabel π) r ↔ (u.1, π u.1 u.2) ∈ donors G r := by
  obtain ⟨t, c⟩ := u
  rw [mem_donors, mem_donors, hits_relabel G π r (t, π t c), Finset.card_map]
  simp only [Equiv.symm_apply_apply]

theorem qtype_relabel (π : R → Equiv.Perm Label) (r : R) : qtype (G.relabel π) r = qtype G r := by
  unfold qtype
  apply Finset.card_nbij' (fun u => (u.1, π u.1 u.2)) (fun u => (u.1, (π u.1).symm u.2))
  · intro u hu
    rw [Finset.mem_coe] at hu ⊢
    exact (mem_donors_relabel π).mp hu
  · intro u hu
    rw [Finset.mem_coe] at hu ⊢
    rw [mem_donors_relabel]
    simp only [Equiv.apply_symm_apply, Prod.mk.eta]
    exact hu
  · intro u _
    simp only [Equiv.symm_apply_apply, Prod.mk.eta]
  · intro u _
    simp only [Equiv.apply_symm_apply, Prod.mk.eta]

theorem donors_relabel_empty (π : R → Equiv.Perm Label) (r : R) :
    donors (G.relabel π) r = ∅ ↔ donors G r = ∅ := by
  have h := qtype_relabel (G := G) π r
  unfold qtype at h
  rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, h]

end DegreeTwo
