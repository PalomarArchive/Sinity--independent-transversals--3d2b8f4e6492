module

public import DegreeTwo.Count.Struct

@[expose] public section

/-!
# Which rows are joined by three-conflict links

Under the restrictions, `NineCycle G r s` holds exactly when `r ≠ s` and the link has three
conflicts, so it is symmetric. In the separate case of a nine-cycle on `r`, `s` neither row has
another such partner; in the together case the partners of each of `r`, `s`, `C` are the other
two. Rows of nine-cycles receive donors.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- Three distinct members force card at least three. -/
private theorem three_le_card {α : Type} [DecidableEq α] {S : Finset α} {x y z : α}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ S.card := by
  have h3 : ({x, y, z} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hsub : ({x, y, z} : Finset α) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  omega

/-- If all conflicts of the link start at one label, the link has at most two elements. -/
private theorem link_le_of_fst {r t : R} {c : Label} (hc : ∀ p ∈ link G r t, p.1 = c) :
    (link G r t).card ≤ 2 := by
  refine le_trans ?_ (OneRow.card_adj_le G (r, c))
  refine Finset.card_le_card_of_injOn (fun p => ((t, p.2) : Vertex R)) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_coe.mp hp
    have e := hc p hp'
    rw [mem_link] at hp'
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← e]
    exact hp'
  · intro p hp q hq hpq
    have e1 := hc p (Finset.mem_coe.mp hp)
    have e2 := hc q (Finset.mem_coe.mp hq)
    have hpq' : ((t, p.2) : Vertex R) = (t, q.2) := hpq
    have e3 : p.2 = q.2 := (Prod.mk.inj hpq').2
    exact Prod.ext (e1.trans e2.symm) e3

/-- If all conflicts of the link end at one label, the link has at most two elements. -/
private theorem link_le_of_snd {r t : R} {c : Label} (hc : ∀ p ∈ link G r t, p.2 = c) :
    (link G r t).card ≤ 2 := by
  refine le_trans ?_ (OneRow.card_adj_le G (t, c))
  refine Finset.card_le_card_of_injOn (fun p => ((r, p.1) : Vertex R)) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_coe.mp hp
    have e := hc p hp'
    rw [mem_link] at hp'
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← e]
    exact G.symm hp'
  · intro p hp q hq hpq
    have e1 := hc p (Finset.mem_coe.mp hp)
    have e2 := hc q (Finset.mem_coe.mp hq)
    have hpq' : ((r, p.1) : Vertex R) = (r, q.1) := hpq
    have e3 : p.1 = q.1 := (Prod.mk.inj hpq').2
    exact Prod.ext e3 (e1.trans e2.symm)

/-- Only one contact with the row of `p`: the links of `r` and `s` to it are small. -/
private theorem only_small {r s t : R} {p : Vertex R} (ho : OnlyAt G r s p) (ht : t = p.1) :
    (link G r t).card ≤ 2 ∧ (link G s t).card ≤ 2 := by
  constructor
  · refine link_le_of_snd (c := p.2) ?_
    intro q hq
    rw [mem_link] at hq
    have e := ho (r, q.1) (t, q.2) (Or.inl rfl) ht hq
    exact congrArg Prod.snd e
  · refine link_le_of_snd (c := p.2) ?_
    intro q hq
    rw [mem_link] at hq
    have e := ho (s, q.1) (t, q.2) (Or.inr rfl) ht hq
    exact congrArg Prod.snd e

private theorem fin4_cover {a0 a1 a2 a3 : Label} (h01 : a0 ≠ a1) (h20 : a2 ≠ a0) (h21 : a2 ≠ a1)
    (h3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) (x : Label) : x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 := by
  obtain ⟨h30, h31, h32⟩ := h3
  rcases a0 with ⟨a0, p0⟩
  rcases a1 with ⟨a1, p1⟩
  rcases a2 with ⟨a2, p2⟩
  rcases a3 with ⟨a3, p3⟩
  rcases x with ⟨x, px⟩
  simp only [ne_eq, Fin.mk.injEq] at *
  omega

private theorem fin4_uniq {x y z c c' : Label} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc : c ≠ x ∧ c ≠ y ∧ c ≠ z) (hc' : c' ≠ x ∧ c' ≠ y ∧ c' ≠ z) : c' = c := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨g1, g2, g3⟩ := hc'
  rcases x with ⟨x, px⟩
  rcases y with ⟨y, py⟩
  rcases z with ⟨z, pz⟩
  rcases c with ⟨c, pc⟩
  rcases c' with ⟨c', pc'⟩
  simp only [ne_eq, Fin.mk.injEq] at *
  omega

theorem nineCycle_iff_three (h : Restricted G) {r s : R} :
    NineCycle G r s ↔ r ≠ s ∧ 3 ≤ (link G r s).card := by
  constructor
  · intro hn
    obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, -, -, g01, -, -, hl, -⟩ := hn
    have hm : (a0, b0) ∈ link G r s := by
      rw [hl]; simp
    rw [mem_link] at hm
    refine ⟨G.cross hm, ?_⟩
    rw [hl]
    refine three_le_card (x := (a0, b0)) (y := (a0, b1)) (z := (a1, b0)) (by simp) (by simp)
      (by simp) ?_ ?_ ?_
    · intro e; exact g01 (congrArg Prod.snd e)
    · intro e; exact h01 (congrArg Prod.fst e)
    · intro e; exact h01 (congrArg Prod.fst e)
  · rintro ⟨hrs, h3⟩
    rcases h.sparse.links r s hrs with h2 | hn
    · omega
    · exact hn

theorem nineCycle_symm (_h : Restricted G) {r s : R} (hn : NineCycle G r s) : NineCycle G s r :=
  NineCycle.swap hn

/-- The neighbourhoods in a nine-cycle. -/
private theorem nine_nbrs {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) :
    (∀ x, G.adj (r, a0) x → x = (s, b0) ∨ x = (s, b1)) ∧
    (∀ x, G.adj (r, a1) x → x = (s, b0) ∨ x = u) ∧
    (∀ x, G.adj (r, a2) x → x = u ∨ x = v) ∧
    (∀ x, G.adj (s, b0) x → x = (r, a0) ∨ x = (r, a1)) ∧
    (∀ x, G.adj (s, b1) x → x = (r, a0) ∨ x = w) ∧
    (∀ x, G.adj (s, b2) x → x = v ∨ x = w) ∧
    (∀ x, G.adj u x → x = (r, a1) ∨ x = (r, a2)) ∧
    (∀ x, G.adj v x → x = (r, a2) ∨ x = (s, b2)) ∧
    (∀ x, G.adj w x → x = (s, b2) ∨ x = (s, b1)) := by
  obtain ⟨h01, h20, h21, g01, g20, g21, hl, hu1, hu2, hv1, hv2, hw1, hw2, huv, hvw, huw,
    e1, e2, e3, e4, e5, e6⟩ := hn
  have m00 : G.adj (r, a0) (s, b0) := by
    have : (a0, b0) ∈ link G r s := by rw [hl]; simp
    exact mem_link.mp this
  have m01 : G.adj (r, a0) (s, b1) := by
    have : (a0, b1) ∈ link G r s := by rw [hl]; simp
    exact mem_link.mp this
  have m10 : G.adj (r, a1) (s, b0) := by
    have : (a1, b0) ∈ link G r s := by rw [hl]; simp
    exact mem_link.mp this
  refine ⟨fun x hx => nbr_cases G m00 m01 ?_ hx,
    fun x hx => nbr_cases G m10 e1 ?_ hx,
    fun x hx => nbr_cases G (G.symm e2) e3 huv hx,
    fun x hx => nbr_cases G (G.symm m00) (G.symm m10) ?_ hx,
    fun x hx => nbr_cases G (G.symm m01) (G.symm e6) ?_ hx,
    fun x hx => nbr_cases G (G.symm e4) e5 hvw hx,
    fun x hx => nbr_cases G (G.symm e1) e2 ?_ hx,
    fun x hx => nbr_cases G (G.symm e3) e4 ?_ hx,
    fun x hx => nbr_cases G (G.symm e5) e6 ?_ hx⟩
  · intro e; exact g01 (congrArg Prod.snd e)
  · intro e; exact hu2 (congrArg Prod.fst e).symm
  · intro e; exact h01 (congrArg Prod.snd e)
  · intro e; exact hw1 (congrArg Prod.fst e).symm
  · intro e; exact h21 (congrArg Prod.snd e).symm
  · intro e
    exact G.cross m00 (Prod.mk.inj e).1
  · intro e; exact g21 (congrArg Prod.snd e)

/-- Rows of a nine-cycle receive donors. -/
theorem nine_donors {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) : donors G r ≠ ∅ ∧ donors G s ≠ ∅ := by
  obtain ⟨h01, -, -, g01, -, -, hl, -⟩ := hn
  have m00 : G.adj (r, a0) (s, b0) := by
    have : (a0, b0) ∈ link G r s := by rw [hl]; simp
    exact mem_link.mp this
  have m01 : G.adj (r, a0) (s, b1) := by
    have : (a0, b1) ∈ link G r s := by rw [hl]; simp
    exact mem_link.mp this
  have m10 : G.adj (r, a1) (s, b0) := by
    have : (a1, b0) ∈ link G r s := by rw [hl]; simp
    exact mem_link.mp this
  exact ⟨Finset.ne_empty_of_mem (mem_donors_of_two h01 (G.symm m00) (G.symm m10)),
    Finset.ne_empty_of_mem (mem_donors_of_two g01 m00 m01)⟩

/-- A conflict from `r` to a row other than `s` ends at `u` or `v` or starts at `a3`. -/
private theorem r_side {r s : R} {a0 a1 a2 a3 b0 b1 b2 : Label} {u v w : Vertex R}
    (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2)
    {t : R} (hts : t ≠ s) (a b : Label) (hab : G.adj (r, a) (t, b)) :
    (t, b) = u ∨ (t, b) = v ∨ a = a3 := by
  obtain ⟨n0, n1, n2, -⟩ := nine_nbrs hn
  obtain ⟨h01, h20, h21, -⟩ := hn
  rcases fin4_cover h01 h20 h21 ha3 a with rfl | rfl | rfl | rfl
  · rcases n0 _ hab with e | e <;> exact absurd (congrArg Prod.fst e) hts
  · rcases n1 _ hab with e | e
    · exact absurd (congrArg Prod.fst e) hts
    · exact Or.inl e
  · rcases n2 _ hab with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr rfl)

/-- A conflict from `s` to a row other than `r` ends at `v` or `w` or starts at `b3`. -/
private theorem s_side {r s : R} {a0 a1 a2 b0 b1 b2 b3 : Label} {u v w : Vertex R}
    (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2)
    {t : R} (htr : t ≠ r) (a b : Label) (hab : G.adj (s, a) (t, b)) :
    (t, b) = v ∨ (t, b) = w ∨ a = b3 := by
  obtain ⟨-, -, -, n0, n1, n2, -⟩ := nine_nbrs hn
  obtain ⟨-, -, -, g01, g20, g21, -⟩ := hn
  rcases fin4_cover g01 g20 g21 hb3 a with rfl | rfl | rfl | rfl
  · rcases n0 _ hab with e | e <;> exact absurd (congrArg Prod.fst e) htr
  · rcases n1 _ hab with e | e
    · exact absurd (congrArg Prod.fst e) htr
    · exact Or.inr (Or.inl e)
  · rcases n2 _ hab with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr rfl)

/-- Separate case: `r` and `s` have no other partner. -/
theorem sep_partner (h : Restricted G) {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label}
    {u v w : Vertex R} (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w)
    (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2)
    (hs : NineSeparate G r s a3 b3 u v w) :
    (∀ t, NineCycle G r t → t = s) ∧ (∀ t, NineCycle G s t → t = r) := by
  constructor
  · intro t ht
    obtain ⟨-, h3⟩ := (nineCycle_iff_three h).mp ht
    by_contra hts
    by_cases hu : t = u.1
    · have := (only_small hs.rowA.only hu).1; omega
    by_cases hv : t = v.1
    · have := (only_small hs.rowB.only hv).1; omega
    have := link_le_of_fst (G := G) (r := r) (t := t) (c := a3) (by
      intro p hp
      rw [mem_link] at hp
      rcases r_side hn ha3 hts p.1 p.2 hp with e | e | e
      · exact absurd (congrArg Prod.fst e) hu
      · exact absurd (congrArg Prod.fst e) hv
      · exact e)
    omega
  · intro t ht
    obtain ⟨-, h3⟩ := (nineCycle_iff_three h).mp ht
    by_contra htr
    by_cases hv : t = v.1
    · have := (only_small hs.rowB.only hv).2; omega
    by_cases hw : t = w.1
    · have := (only_small hs.rowC.only hw).2; omega
    have := link_le_of_fst (G := G) (r := s) (t := t) (c := b3) (by
      intro p hp
      rw [mem_link] at hp
      rcases s_side hn hb3 htr p.1 p.2 hp with e | e | e
      · exact absurd (congrArg Prod.fst e) hv
      · exact absurd (congrArg Prod.fst e) hw
      · exact e)
    omega

/-- Together case: the three rows `r`, `s`, `C = u.1` are pairwise partners and have no other
partner. -/
theorem tog_partner (h : Restricted G) {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label}
    {u v w : Vertex R} (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w)
    (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2)
    (ht : NineTogether G r s a3 b3 u v w) :
    NineCycle G r u.1 ∧ NineCycle G s u.1 ∧ donors G u.1 ≠ ∅ ∧
      (∀ t, NineCycle G r t → t = s ∨ t = u.1) ∧ (∀ t, NineCycle G s t → t = r ∨ t = u.1) ∧
      (∀ t, NineCycle G u.1 t → t = r ∨ t = s) := by
  obtain ⟨huv1, hvw1⟩ := ht.rows
  have nb := nine_nbrs hn
  have hn0 := hn
  obtain ⟨h01, h20, h21, g01, g20, g21, hl, hu1, hu2, hv1, hv2, hw1, hw2, huv, hvw, huw,
    e1, e2, e3, e4, e5, e6⟩ := hn
  have huv2 : u.2 ≠ v.2 := fun e => huv (Prod.ext huv1 e)
  have hvw2 : v.2 ≠ w.2 := fun e => hvw (Prod.ext hvw1 e)
  have huw2 : u.2 ≠ w.2 := fun e => huw (Prod.ext (huv1.trans hvw1) e)
  have eu : ((u.1, u.2) : Vertex R) = u := rfl
  have ev : ((u.1, v.2) : Vertex R) = v := Prod.ext huv1 rfl
  have ew : ((u.1, w.2) : Vertex R) = w := Prod.ext (huv1.trans hvw1) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (nineCycle_iff_three h).mpr ⟨fun e => hu1 e.symm, ?_⟩
    refine three_le_card (x := (a1, u.2)) (y := (a2, u.2)) (z := (a2, v.2)) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mem_link]; exact e1
    · rw [mem_link]; exact G.symm e2
    · rw [mem_link]; show G.adj (r, a2) (u.1, v.2); rw [ev]; exact e3
    · intro e; exact h21 (congrArg Prod.fst e).symm
    · intro e; exact h21 (congrArg Prod.fst e).symm
    · intro e; exact huv2 (Prod.mk.inj e).2
  · refine (nineCycle_iff_three h).mpr ⟨fun e => hu2 e.symm, ?_⟩
    refine three_le_card (x := (b2, v.2)) (y := (b2, w.2)) (z := (b1, w.2)) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mem_link]; show G.adj (s, b2) (u.1, v.2); rw [ev]; exact G.symm e4
    · rw [mem_link]; show G.adj (s, b2) (u.1, w.2); rw [ew]; exact e5
    · rw [mem_link]; show G.adj (s, b1) (u.1, w.2); rw [ew]; exact G.symm e6
    · intro e; exact hvw2 (Prod.mk.inj e).2
    · intro e; exact g21 (congrArg Prod.fst e)
    · intro e; exact g21 (congrArg Prod.fst e)
  · intro he
    have hc := ht.hitsC
    rw [he, Finset.card_empty] at hc
    omega
  · intro t htc
    obtain ⟨-, h3⟩ := (nineCycle_iff_three h).mp htc
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hts, htu⟩ := hne
    have := link_le_of_fst (G := G) (r := r) (t := t) (c := a3) (by
      intro p hp
      rw [mem_link] at hp
      rcases r_side hn0 ha3 hts p.1 p.2 hp with e | e | e
      · exact absurd (congrArg Prod.fst e) htu
      · exact absurd ((congrArg Prod.fst e).trans huv1.symm) htu
      · exact e)
    omega
  · intro t htc
    obtain ⟨-, h3⟩ := (nineCycle_iff_three h).mp htc
    by_contra hne
    rw [not_or] at hne
    obtain ⟨htr, htu⟩ := hne
    have := link_le_of_fst (G := G) (r := s) (t := t) (c := b3) (by
      intro p hp
      rw [mem_link] at hp
      rcases s_side hn0 hb3 htr p.1 p.2 hp with e | e | e
      · exact absurd ((congrArg Prod.fst e).trans huv1.symm) htu
      · exact absurd ((congrArg Prod.fst e).trans (huv1.trans hvw1).symm) htu
      · exact e)
    omega
  · intro t htc
    obtain ⟨-, h3⟩ := (nineCycle_iff_three h).mp htc
    by_contra hne
    rw [not_or] at hne
    obtain ⟨htr, hts⟩ := hne
    obtain ⟨-, -, -, -, -, -, nu, nv, nw⟩ := nb
    -- labels of `C` met from `t` avoid `u.2`, `v.2`, `w.2`
    have avoid : ∀ p ∈ link G u.1 t, p.1 ≠ u.2 ∧ p.1 ≠ v.2 ∧ p.1 ≠ w.2 := by
      intro p hp
      rw [mem_link] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro e
        rw [e, eu] at hp
        rcases nu _ hp with e' | e' <;> exact htr (congrArg Prod.fst e')
      · intro e
        rw [e, ev] at hp
        rcases nv _ hp with e' | e'
        · exact htr (congrArg Prod.fst e')
        · exact hts (congrArg Prod.fst e')
      · intro e
        rw [e, ew] at hp
        rcases nw _ hp with e' | e' <;> exact hts (congrArg Prod.fst e')
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (show 0 < (link G u.1 t).card by omega)
    have := link_le_of_fst (G := G) (r := u.1) (t := t) (c := p0.1) (fun p hp =>
      fin4_uniq huv2 huw2 hvw2 (avoid p0 hp0) (avoid p hp))
    omega

end DegreeTwo.Count
