module

public import DegreeTwo.GroupedDeletion.Rows
public import DegreeTwo.GroupedDeletion.Linked

@[expose] public section

/-!
# A row cannot donate to two rows of type 2

The proposition of `dtc/linked/README.md` for a smallest counterexample. One clause of the
nine-cycle proposition (`nine/README.md`) is taken as the hypothesis
`NineTogetherHyp`. -/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover DegreeTwo.GroupedDeletion

variable {R : Type} [Fintype R] {G : Graph R}

/-- **Hypothesis from the nine-cycle proposition** (`nine/README.md`): in a nine-cycle on the rows
`r, s` with outside labels `u, v, w` (`a, b, c` in the note), the rows of `u, v, w` are either
all equal, and then that row receives exactly two donors (case 1, "all together"), or pairwise
distinct (case 2, "all separate"). Only this consequence is used: if `u` and `w` lie in one
row, that row receives a donor. -/
def NineTogetherHyp (G : Graph R) : Prop :=
  ∀ (r s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
    NineAt G r s a0 a1 a2 b0 b1 b2 u v w → u.1 = w.1 → donors G u.1 ≠ ∅

omit [Fintype R] in
/-- The relabeled position of `u` is `(w, π w a)` exactly when `u = (w, a)`. -/
private theorem relabel_pt_eq (π : R → Equiv.Perm Label) (u : Vertex R) (w : R) (a : Label) :
    ((u.1, π u.1 u.2) : Vertex R) = (w, π w a) ↔ u = (w, a) := by
  obtain ⟨u1, u2⟩ := u
  show ((u1, π u1 u2) : Vertex R) = (w, π w a) ↔ ((u1, u2) : Vertex R) = (w, a)
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [(π u1).injective h2]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The rows `r`, `s` of type 2 both receive a donor from the row `b` of type 0: after
relabeling `r` and `s` this is `LinkedPos`. -/
theorem linkedPos_of_types (hmin : BigCrit G) (h9 : NineTogetherHyp G) {b r s : R}
    (hb : qtype G b = 0) (hr : qtype G r = 2) (hs : qtype G s = 2) (hrs : r ≠ s)
    {x y : Vertex R} (hx : x ∈ donors G r) (hy : y ∈ donors G s) (hxb : x.1 = b) (hyb : y.1 = b) :
    ∃ (π : R → Equiv.Perm Label) (c1 c2 : Vertex R),
      LinkedPos (G.relabel π) r s b x.2 y.2 c1 c2 := by
  -- 1. basic facts
  have hb' : (donors G b).card = 0 := hb
  have hb0 : donors G b = ∅ := Finset.card_eq_zero.mp hb'
  have hbr : b ≠ r := by rw [← hxb]; exact donor_row_ne hx
  have hbs : b ≠ s := by rw [← hyb]; exact donor_row_ne hy
  have hxy : x ≠ y := by
    intro e
    rw [e] at hx
    exact hrs (donor_unique hx hy)
  have hxy2 : x.2 ≠ y.2 := fun e => hxy (Prod.ext (hxb.trans hyb.symm) e)
  -- 2. the structure of the two rows of type 2
  obtain ⟨p, q, q', c1, hpq, hpq', hqq', _, hdr, hxr, hc1h⟩ := type2_struct (hmin.allowed r) hr hx
  obtain ⟨p2, t1, t2, c2, hpt1, hpt2, htt, _, hds, hys, hc2h⟩ :=
    type2_struct (hmin.allowed s) hs hy
  have hxp : G.adj x (r, p) := mem_hits.mp (by rw [hxr]; simp)
  have hxq : G.adj x (r, q) := mem_hits.mp (by rw [hxr]; simp)
  have hc1p : G.adj c1 (r, p) := mem_hits.mp (by rw [hc1h]; simp)
  have hc1q : G.adj c1 (r, q') := mem_hits.mp (by rw [hc1h]; simp)
  have hyp : G.adj y (s, p2) := mem_hits.mp (by rw [hys]; simp)
  have hyt : G.adj y (s, t1) := mem_hits.mp (by rw [hys]; simp)
  have hc2p : G.adj c2 (s, p2) := mem_hits.mp (by rw [hc2h]; simp)
  have hc2t : G.adj c2 (s, t2) := mem_hits.mp (by rw [hc2h]; simp)
  have hxadj : ∀ w, G.adj x w ↔ w = (r, p) ∨ w = (r, q) :=
    adj_iff_of_two hxp hxq (fun e => hpq (congrArg Prod.snd e))
  have hc1adj : ∀ w, G.adj c1 w ↔ w = (r, p) ∨ w = (r, q') :=
    adj_iff_of_two hc1p hc1q (fun e => hpq' (congrArg Prod.snd e))
  have hyadj : ∀ w, G.adj y w ↔ w = (s, p2) ∨ w = (s, t1) :=
    adj_iff_of_two hyp hyt (fun e => hpt1 (congrArg Prod.snd e))
  have hc2adj : ∀ w, G.adj c2 w ↔ w = (s, p2) ∨ w = (s, t2) :=
    adj_iff_of_two hc2p hc2t (fun e => hpt2 (congrArg Prod.snd e))
  have hc1d : c1 ∈ donors G r := by rw [hdr]; simp
  have hc2d : c2 ∈ donors G s := by rw [hds]; simp
  have hdonr : ∀ (u : Vertex R) (a a' : Label), a ≠ a' → G.adj u (r, a) → G.adj u (r, a') →
      u = x ∨ u = c1 := by
    intro u a a' haa h1 h2
    have hu := (donor_of_adj haa h1 h2).1
    rw [hdr] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu
  have hdons : ∀ (u : Vertex R) (a a' : Label), a ≠ a' → G.adj u (s, a) → G.adj u (s, a') →
      u = y ∨ u = c2 := by
    intro u a a' haa h1 h2
    have hu := (donor_of_adj haa h1 h2).1
    rw [hds] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu
  -- 3. row `b` meets `r` only in `x` and `s` only in `y`
  have hbr' : ∀ l a, G.adj (b, l) (r, a) → l = x.2 := by
    intro l a h
    exact donor_only hmin hx (by rw [hxb]; exact hb0) l a (by rw [hxb]; exact h)
  have hbs' : ∀ l a, G.adj (b, l) (s, a) → l = y.2 := by
    intro l a h
    exact donor_only hmin hy (by rw [hyb]; exact hb0) l a (by rw [hyb]; exact h)
  -- 4. the link between `r` and `s`
  have hl : (link G r s).card ≤ 2 := by
    rcases link_cases hmin.toCrit hrs with hl | h9c
    · exact hl
    exfalso
    obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hN⟩ := nineCycle_iff.mp h9c
    have hN' := hN
    unfold NineAt at hN'
    obtain ⟨h01, _, h21, g01, _, g21, hlk, _, hu2, _, _, hw1, _, _, _, _, e1, e2, _, _,
      e5, e6⟩ := hN'
    have k00 : G.adj (r, a0) (s, b0) := (mem_link (p := (a0, b0))).mp (by rw [hlk]; simp)
    have k01 : G.adj (r, a0) (s, b1) := (mem_link (p := (a0, b1))).mp (by rw [hlk]; simp)
    have k10 : G.adj (r, a1) (s, b0) := (mem_link (p := (a1, b0))).mp (by rw [hlk]; simp)
    have hux : u = x := by
      rcases hdonr u a1 a2 (Ne.symm h21) (G.symm e1) e2 with h | h
      · exact h
      rcases hdonr (s, b0) a0 a1 h01 (G.symm k00) (G.symm k10) with h' | h'
      · exact (hbs (by rw [← hxb, ← h'])).elim
      · exact (hu2 (by rw [h, ← h'])).elim
    have hwy : w = y := by
      rcases hdons w b1 b2 (Ne.symm g21) e6 (G.symm e5) with h | h
      · exact h
      rcases hdons (r, a0) b0 b1 g01 k00 k01 with h' | h'
      · exact (hbr (by rw [← hyb, ← h'])).elim
      · exact (hw1 (by rw [h, ← h'])).elim
    have hd := h9 r s a0 a1 a2 b0 b1 b2 u v w hN (by rw [hux, hwy, hxb, hyb])
    rw [hux, hxb] at hd
    exact hd hb0
  have hdr_ne : donors G r ≠ ∅ := Finset.ne_empty_of_mem hx
  have hds_ne : donors G s ≠ ∅ := Finset.ne_empty_of_mem hy
  have hmr : ∀ a d d', G.adj (r, a) (s, d) → G.adj (r, a) (s, d') → d = d' := by
    intro a d d' h1 h2
    by_contra hdd
    exact hdr_ne (sender_q0 hmin (donor_of_adj hdd h1 h2).1 hl)
  have hms : ∀ d a a', G.adj (r, a) (s, d) → G.adj (r, a') (s, d) → a = a' := by
    intro d a a' h1 h2
    by_contra haa
    exact hds_ne (sender_q0 hmin (donor_of_adj haa (G.symm h1) (G.symm h2)).1
      (by rw [link_swap_card]; exact hl))
  have hc1r : c1.1 ≠ r := donor_row_ne hc1d
  have hc2s : c2.1 ≠ s := donor_row_ne hc2d
  have hc1s : c1.1 ≠ s := by
    intro e
    have h1 : G.adj (r, p) (s, c1.2) := by rw [← e]; exact G.symm hc1p
    have h2 : G.adj (r, q') (s, c1.2) := by rw [← e]; exact G.symm hc1q
    exact hpq' (hms _ _ _ h1 h2)
  have hc2r : c2.1 ≠ r := by
    intro e
    have h1 : G.adj (r, c2.2) (s, p2) := by rw [← e]; exact hc2p
    have h2 : G.adj (r, c2.2) (s, t2) := by rw [← e]; exact hc2t
    exact hpt2 (hmr _ _ _ h1 h2)
  -- 6. relabel
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three hpq hpq' hqq'
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := exists_perm_three hpt1 hpt2 htt
  obtain ⟨π, hπr, hπs, hπo⟩ : ∃ π : R → Equiv.Perm Label,
      π r = σ ∧ π s = τ ∧ ∀ t, t ≠ r → t ≠ s → π t = 1 :=
    ⟨Function.update (Function.update (fun _ => 1) r σ) s τ,
      by rw [Function.update_of_ne hrs, Function.update_self],
      by rw [Function.update_self],
      fun t htr hts => by rw [Function.update_of_ne hts, Function.update_of_ne htr]⟩
  subst hσ0
  subst hσ1
  subst hσ2
  subst hτ0
  subst hτ1
  subst hτ2
  subst hπr
  subst hπs
  have hπb : π b = 1 := hπo b hbr hbs
  have hxe : x = (b, π b x.2) := by rw [hπb, Equiv.Perm.one_apply, ← hxb]
  have hye : y = (b, π b y.2) := by rw [hπb, Equiv.Perm.one_apply, ← hyb]
  have hc1e : c1 = (c1.1, π c1.1 ((π c1.1).symm c1.2)) := by rw [Equiv.apply_symm_apply]
  have hc2e : c2 = (c2.1, π c2.1 ((π c2.1).symm c2.2)) := by rw [Equiv.apply_symm_apply]
  refine ⟨π, (c1.1, (π c1.1).symm c1.2), (c2.1, (π c2.1).symm c2.2), ?_⟩
  exact
  { hrs := hrs
    hbr := hbr
    hbs := hbs
    hαδ := hxy2
    c1r := hc1r
    c1s := hc1s
    c2r := hc2r
    c2s := hc2s
    α_adj := by
      intro v
      show G.adj (b, π b x.2) (v.1, π v.1 v.2) ↔ _
      rw [← hxe, hxadj, relabel_pt_eq π v r 0, relabel_pt_eq π v r 1]
    c1_adj := by
      intro v
      show G.adj (c1.1, π c1.1 ((π c1.1).symm c1.2)) (v.1, π v.1 v.2) ↔ _
      rw [← hc1e, hc1adj, relabel_pt_eq π v r 0, relabel_pt_eq π v r 2]
    δ_adj := by
      intro v
      show G.adj (b, π b y.2) (v.1, π v.1 v.2) ↔ _
      rw [← hye, hyadj, relabel_pt_eq π v s 0, relabel_pt_eq π v s 1]
    c2_adj := by
      intro v
      show G.adj (c2.1, π c2.1 ((π c2.1).symm c2.2)) (v.1, π v.1 v.2) ↔ _
      rw [← hc2e, hc2adj, relabel_pt_eq π v s 0, relabel_pt_eq π v s 2]
    don_r := by
      intro u _ _ a a' haa h1 h2
      rcases hdonr (u.1, π u.1 u.2) (π r a) (π r a') (fun e => haa ((π r).injective e)) h1 h2
        with e | e
      · left
        rw [hxe] at e
        exact (relabel_pt_eq π u b x.2).mp e
      · right
        rw [hc1e] at e
        exact (relabel_pt_eq π u c1.1 _).mp e
    don_s := by
      intro u _ _ a a' haa h1 h2
      rcases hdons (u.1, π u.1 u.2) (π s a) (π s a') (fun e => haa ((π s).injective e)) h1 h2
        with e | e
      · left
        rw [hye] at e
        exact (relabel_pt_eq π u b y.2).mp e
      · right
        rw [hc2e] at e
        exact (relabel_pt_eq π u c2.1 _).mp e
    b_r := by
      intro l a h
      have := hbr' (π b l) (π r a) h
      rw [hπb, Equiv.Perm.one_apply] at this
      exact this
    b_s := by
      intro l a h
      have := hbs' (π b l) (π s a) h
      rw [hπb, Equiv.Perm.one_apply] at this
      exact this
    link_le := by rw [link_relabel_card]; exact hl
    match_r := fun a d d' h1 h2 => (π s).injective (hmr (π r a) (π s d) (π s d') h1 h2)
    match_s := fun d a a' h1 h2 => (π r).injective (hms (π s d) (π r a) (π r a') h1 h2) }

/-- **Proposition of `dtc/linked/README.md`.** In a smallest counterexample, a row of type 0
does not send donors to two different rows of type 2. -/
theorem two_type2 (hmin : BigCrit G) (h9 : NineTogetherHyp G) {b r s : R}
    (hb : qtype G b = 0) (hr : qtype G r = 2) (hs : qtype G s = 2) (hrs : r ≠ s)
    {x y : Vertex R} (hx : x ∈ donors G r) (hy : y ∈ donors G s) (hxb : x.1 = b) (hyb : y.1 = b) :
    False := by
  obtain ⟨π, c1, c2, h⟩ := linkedPos_of_types hmin h9 hb hr hs hrs hx hy hxb hyb
  exact GroupedDeletion.linked_canon (hmin.relabel π) h

end DegreeTwo
