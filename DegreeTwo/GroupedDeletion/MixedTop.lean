module

public import DegreeTwo.GroupedDeletion.LinkedTop
public import DegreeTwo.GroupedDeletion.TwoRow
public import DegreeTwo.GroupedDeletion.ThreeRow

@[expose] public section

/-!
# Each row of type 0 sends at most one donor

The proposition of `dtc/linked/mixed.md` for a smallest counterexample. Results of the
nine-cycle analysis and of `nine/more` are taken as the hypotheses `NineTogetherHyp`,
`NineSeparateHyp`, `OneQ3`, `Q3Nbrs`; `DegreeTwo.Reductions` proves them.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover DegreeTwo.GroupedDeletion

variable {R : Type} [Fintype R] {G : Graph R}

/-- **Hypothesis from the nine-cycle proposition** (`nine/README.md`, case 2 "all separate"): in a
nine-cycle on the rows `r, s` whose outside label `u` (`a` in the note) lies in a row that
receives no donor (so that case 1, where that row receives two donors, is excluded), the row of
`u` has no further contact with `r, s`. Only this consequence is used: it has no conflict
with `s`. -/
def NineSeparateHyp (G : Graph R) : Prop :=
  ∀ (r s : R) (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
    NineAt G r s a0 a1 a2 b0 b1 b2 u v w → donors G u.1 = ∅ → ∀ l m, ¬ G.adj (u.1, l) (s, m)

/-- **Hypothesis from the receiving rows** (`nine/more/README.md`, first bullet): at most
one row has type 3. -/
def OneQ3 (G : Graph R) : Prop := ∀ r s, qtype G r = 3 → qtype G s = 3 → r = s

/-- **Hypothesis from the receiving rows** (`nine/more/README.md`, first bullet): the
neighbours of a row of type 3 lie in rows of type 0. -/
def Q3Nbrs (G : Graph R) : Prop :=
  ∀ r, qtype G r = 3 → ∀ (a : Label) (v : Vertex R), G.adj (r, a) v → qtype G v.1 = 0

/-! ## Small facts -/

omit [Fintype R] in
private theorem mt_lne {w : R} {a a' : Label} (h : a ≠ a') : ((w, a) : Vertex R) ≠ (w, a') :=
  fun e => h (congrArg Prod.snd e)

omit [Fintype R] in
private theorem mt_fst {w : R} {l : Label} {v : Vertex R} (h : ((w, l) : Vertex R) = v) :
    w = v.1 := congrArg Prod.fst h

private theorem mt_fourth (x y z : Label) : ∃ c : Label, c ≠ x ∧ c ≠ y ∧ c ≠ z := by
  revert x y z; decide

private theorem mt_three (a : Label) (h : a ≠ 2 ∧ a ≠ 0 ∧ a ≠ 1) : a = 3 := by
  revert a; decide

omit [Fintype R] in
private theorem mt_two_others {S : Finset (Vertex R)} (hS : S.card = 3) {y : Vertex R}
    (hy : y ∈ S) : ∃ e1 ∈ S, ∃ e2 ∈ S, e1 ≠ y ∧ e2 ≠ y ∧ e1 ≠ e2 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨b, by simp, c, by simp, hab.symm, hac.symm, hbc⟩
  · exact ⟨a, by simp, c, by simp, hab, hbc.symm, hac⟩
  · exact ⟨a, by simp, b, by simp, hac, hbc, hab⟩

/-! ## Relabeling the two deleted rows -/

/-- Relabel `r` by `σ` and `s` by `τ`. -/
def piRS (r s : R) (σ τ : Equiv.Perm Label) : R → Equiv.Perm Label :=
  Function.update (Function.update (fun _ => 1) r σ) s τ

variable {r s : R} {σ τ : Equiv.Perm Label}

omit [Fintype R] in
private theorem piRS_r (hrs : r ≠ s) : piRS r s σ τ r = σ := by
  unfold piRS; rw [Function.update_of_ne hrs, Function.update_self]

omit [Fintype R] in
private theorem piRS_s : piRS r s σ τ s = τ := by
  unfold piRS; rw [Function.update_self]

omit [Fintype R] in
private theorem piRS_o {w : R} (hr : w ≠ r) (hs : w ≠ s) : piRS r s σ τ w = 1 := by
  unfold piRS; rw [Function.update_of_ne hs, Function.update_of_ne hr]

omit [Fintype R] in
private theorem mt_pt_eq (π : R → Equiv.Perm Label) (u : Vertex R) (w : R) (a : Label) :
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

omit [Fintype R] in
private theorem img_r (hrs : r ≠ s) {v : Vertex R} {a : Label} :
    ((v.1, piRS r s σ τ v.1 v.2) : Vertex R) = (r, σ a) ↔ v = (r, a) := by
  have := mt_pt_eq (piRS r s σ τ) v r a
  rwa [piRS_r hrs] at this

omit [Fintype R] in
private theorem img_o {v w : Vertex R} (hr : w.1 ≠ r) (hs : w.1 ≠ s) :
    ((v.1, piRS r s σ τ v.1 v.2) : Vertex R) = w ↔ v = w := by
  have := mt_pt_eq (piRS r s σ τ) v w.1 w.2
  rw [piRS_o hr hs] at this
  exact this

omit [Fintype R] in
private theorem adj_outV (G : Graph R) {u : Vertex R} (hr : u.1 ≠ r) (hs : u.1 ≠ s)
    (v : Vertex R) :
    (G.relabel (piRS r s σ τ)).adj u v ↔ G.adj u (v.1, piRS r s σ τ v.1 v.2) := by
  have e : piRS r s σ τ u.1 = 1 := piRS_o hr hs
  show G.adj (u.1, piRS r s σ τ u.1 u.2) _ ↔ _
  rw [e]
  exact Iff.rfl

omit [Fintype R] in
private theorem adj_out_r (G : Graph R) (hrs : r ≠ s) {w : R} (hr : w ≠ r) (hs : w ≠ s)
    (l a : Label) : (G.relabel (piRS r s σ τ)).adj (w, l) (r, a) ↔ G.adj (w, l) (r, σ a) := by
  rw [adj_outV G (u := (w, l)) hr hs]
  show G.adj (w, l) (r, piRS r s σ τ r a) ↔ _
  rw [piRS_r hrs]

omit [Fintype R] in
private theorem adj_out_s (G : Graph R) {w : R} (hr : w ≠ r) (hs : w ≠ s)
    (l a : Label) : (G.relabel (piRS r s σ τ)).adj (w, l) (s, a) ↔ G.adj (w, l) (s, τ a) := by
  rw [adj_outV G (u := (w, l)) hr hs]
  show G.adj (w, l) (s, piRS r s σ τ s a) ↔ _
  rw [piRS_s]

omit [Fintype R] in
private theorem adj_out_out (G : Graph R) {u v : Vertex R} (hu1 : u.1 ≠ r) (hu2 : u.1 ≠ s)
    (hv1 : v.1 ≠ r) (hv2 : v.1 ≠ s) : (G.relabel (piRS r s σ τ)).adj u v ↔ G.adj u v := by
  rw [adj_outV G hu1 hu2]
  have e : piRS r s σ τ v.1 = 1 := piRS_o hv1 hv2
  rw [e]
  exact Iff.rfl

/-- `MixedPos` after relabeling `r` by `σ` and `s` by `τ`, from the facts in `G`. -/
private theorem mixedPos_mk (hrs : r ≠ s) {b : R} (hbr : b ≠ r) (hbs : b ≠ s) {αl δl : Label}
    (hαδ : αl ≠ δl) {c1 d1 d2 : Vertex R} (c1r : c1.1 ≠ r) (c1s : c1.1 ≠ s) (d1r : d1.1 ≠ r)
    (d1s : d1.1 ≠ s) (d2r : d2.1 ≠ r) (d2s : d2.1 ≠ s)
    (hα : ∀ v, G.adj (b, αl) v ↔ v = (r, σ 0) ∨ v = (r, σ 1))
    (hc1 : ∀ v, G.adj c1 v ↔ v = (r, σ 0) ∨ v = (r, σ 2))
    (hδ : ∀ v, G.adj (b, δl) v ↔ v = (s, τ 0) ∨ v = (s, τ 1))
    (hd1 : ∀ v, G.adj d1 v ↔ v = (s, τ 0) ∨ v = (s, τ 2))
    (hd2 : ∀ v, G.adj d2 v ↔ v = (s, τ 1) ∨ v = (s, τ 2))
    (don_r : ∀ u : Vertex R, u.1 ≠ r → u.1 ≠ s → ∀ a a' : Label, a ≠ a' → G.adj u (r, a) →
      G.adj u (r, a') → u = (b, αl) ∨ u = c1)
    (don_s : ∀ u : Vertex R, u.1 ≠ r → u.1 ≠ s → ∀ a a' : Label, a ≠ a' → G.adj u (s, a) →
      G.adj u (s, a') → u = (b, δl) ∨ u = d1 ∨ u = d2)
    (b_r : ∀ l a, G.adj (b, l) (r, a) → l = αl) (b_s : ∀ l a, G.adj (b, l) (s, a) → l = δl)
    (no_rs : ∀ a d, ¬ G.adj (r, a) (s, d)) (b0 : donors G b = ∅) :
    MixedPos (G.relabel (piRS r s σ τ)) r s b αl δl c1 d1 d2 where
  hrs := hrs
  hbr := hbr
  hbs := hbs
  hαδ := hαδ
  c1r := c1r
  c1s := c1s
  d1r := d1r
  d1s := d1s
  d2r := d2r
  d2s := d2s
  α_adj := fun v => by
    rw [adj_outV G (u := (b, αl)) hbr hbs, hα, img_r hrs, img_r hrs]
  c1_adj := fun v => by
    rw [adj_outV G c1r c1s, hc1, img_r hrs, img_r hrs]
  δ_adj := fun v => by
    rw [adj_outV G (u := (b, δl)) hbr hbs, hδ]
    have h1 := mt_pt_eq (piRS r s σ τ) v s 0
    have h2 := mt_pt_eq (piRS r s σ τ) v s 1
    rw [piRS_s] at h1 h2
    rw [h1, h2]
  d1_adj := fun v => by
    rw [adj_outV G d1r d1s, hd1]
    have h1 := mt_pt_eq (piRS r s σ τ) v s 0
    have h2 := mt_pt_eq (piRS r s σ τ) v s 2
    rw [piRS_s] at h1 h2
    rw [h1, h2]
  d2_adj := fun v => by
    rw [adj_outV G d2r d2s, hd2]
    have h1 := mt_pt_eq (piRS r s σ τ) v s 1
    have h2 := mt_pt_eq (piRS r s σ τ) v s 2
    rw [piRS_s] at h1 h2
    rw [h1, h2]
  don_r := fun u hur hus a a' ha h1 h2 =>
    don_r u hur hus _ _ (σ.injective.ne ha) ((adj_out_r G hrs hur hus u.2 a).mp h1)
      ((adj_out_r G hrs hur hus u.2 a').mp h2)
  don_s := fun u hur hus a a' ha h1 h2 =>
    don_s u hur hus _ _ (τ.injective.ne ha) ((adj_out_s G hur hus u.2 a).mp h1)
      ((adj_out_s G hur hus u.2 a').mp h2)
  b_r := fun l a h => b_r l _ ((adj_out_r G hrs hbr hbs l a).mp h)
  b_s := fun l a h => b_s l _ ((adj_out_s G hbr hbs l a).mp h)
  no_rs := fun a d h => by
    have h' : G.adj (r, piRS r s σ τ r a) (s, piRS r s σ τ s d) := h
    rw [piRS_r hrs, piRS_s] at h'
    exact no_rs _ _ h'
  b0 := (donors_relabel_empty _ b).mpr b0

/-! ## Indices of the frame `mixedB` -/

section frame

variable {b : R} {αl δl : Label} {c1 d1 d2 : Vertex R}

/-- An index carries a named label (`i < 5`) or a not named neighbour of the deleted label
`(i - 5) / 2`. -/
private theorem mt_idx (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ}
    {u : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} (hu : mixedF G r s b αl δl c1 d1 d2 i = some u) :
    (i < 5 ∧ includeV u = mixedNm b αl δl c1 d1 d2 i) ∨
      (5 ≤ i ∧ i < 21 ∧ G.adj (includeV u) (lab (rows2 r s) ((i - 5) / 2)) ∧
        ∀ j < 5, mixedNm b αl δl c1 d1 d2 j ≠ includeV u) := by
  by_cases hi : i < 5
  · obtain ⟨u', hu', he⟩ := mixed_at h hi
    rw [hu] at hu'
    obtain rfl := Option.some.inj hu'
    exact Or.inl ⟨hi, he⟩
  · obtain ⟨h1, h2, h3⟩ := frameF_single hu (by omega)
    exact Or.inr ⟨by omega, by omega, h2, h3⟩

omit [Fintype R] in
private theorem nm_row {i : ℕ} (hi : i < 5) {ρ : R}
    (hrow : (mixedNm b αl δl c1 d1 d2 i).1 = ρ) (hb : b ≠ ρ) :
    (i = 1 ∧ c1.1 = ρ) ∨ (i = 3 ∧ d1.1 = ρ) ∨ (i = 4 ∧ d2.1 = ρ) := by
  interval_cases i
  · exact absurd hrow hb
  · exact Or.inl ⟨rfl, hrow⟩
  · exact absurd hrow hb
  · exact Or.inr (Or.inl ⟨rfl, hrow⟩)
  · exact Or.inr (Or.inr ⟨rfl, hrow⟩)

/-- The indices carrying labels of a row `ρ` whose labels meet the deleted labels only as named
labels or at the deleted label `a`. -/
private theorem hidx_main (h : MixedPos G r s b αl δl c1 d1 d2) {ρ : R} {a : ℕ}
    (hext : ∀ (l : Label) (n : ℕ), n < 8 → G.adj (ρ, l) (lab (rows2 r s) n) →
      (∃ j < 5, mixedNm b αl δl c1 d1 d2 j = (ρ, l)) ∨ n = a)
    (i : ℕ) (u : Vertex ↥((Dset 2 (rows2 r s))ᶜ))
    (hu : mixedF G r s b αl δl c1 d1 d2 i = some u) (hρ : u.1.1 = ρ) :
    (i < 5 ∧ (mixedNm b αl δl c1 d1 d2 i).1 = ρ) ∨
      (5 ≤ i ∧ i < 21 ∧ (i - 5) / 2 = a ∧ G.adj (includeV u) (lab (rows2 r s) a)) := by
  have hiv : includeV u = (ρ, u.2) := by
    show (u.1.1, u.2) = (ρ, u.2)
    rw [hρ]
  rcases mt_idx h hu with ⟨hi, he⟩ | ⟨h5, h21, hadj, hnn⟩
  · left
    refine ⟨hi, ?_⟩
    rw [← he]
    exact hρ
  · right
    rw [hiv] at hadj hnn
    rcases hext u.2 ((i - 5) / 2) (by omega) hadj with ⟨j, hj, ej⟩ | e
    · exact absurd ej (hnn j hj)
    · refine ⟨h5, h21, e, ?_⟩
      rw [hiv, ← e]
      exact hadj

/-- Two indices of one deleted label do not both carry labels of a row receiving no donor. -/
private theorem pair_unique (h : MixedPos G r s b αl δl c1 d1 d2) {ρ : R} (hD : donors G ρ = ∅)
    {a : ℕ} (ha : a < 8) {u1 u2 : Vertex ↥((Dset 2 (rows2 r s))ᶜ)}
    (h1 : mixedF G r s b αl δl c1 d1 d2 (5 + 2 * a) = some u1)
    (h2 : mixedF G r s b αl δl c1 d1 d2 (5 + 2 * a + 1) = some u2)
    (hr1 : u1.1.1 = ρ) (hr2 : u2.1.1 = ρ) : False := by
  have hadj : ∀ {i : ℕ} {u : Vertex ↥((Dset 2 (rows2 r s))ᶜ)},
      mixedF G r s b αl δl c1 d1 d2 i = some u → 5 ≤ i →
        G.adj (includeV u) (lab (rows2 r s) ((i - 5) / 2)) := by
    intro i u hu hi
    rcases mt_idx h hu with ⟨hi', _⟩ | ⟨_, _, ha', _⟩
    · omega
    · exact ha'
  have a1 := hadj h1 (by omega)
  have a2 := hadj h2 (by omega)
  rw [show (5 + 2 * a - 5) / 2 = a by omega] at a1
  rw [show (5 + 2 * a + 1 - 5) / 2 = a by omega] at a2
  by_cases hu : u1 = u2
  · subst hu
    rcases (mixed_realizes h).f_co _ _ _ h1 h2 with e | e
    · omega
    · revert e
      interval_cases a <;> decide
  · have hl : u1.2 ≠ u2.2 := fun e => hu (Prod.ext (Subtype.ext (hr1.trans hr2.symm)) e)
    have p1 : G.adj (lab (rows2 r s) a) (ρ, u1.2) := by rw [← hr1]; exact G.symm a1
    have p2 : G.adj (lab (rows2 r s) a) (ρ, u2.2) := by rw [← hr2]; exact G.symm a2
    have := (donor_of_adj hl p1 p2).1
    rw [hD] at this
    simp at this

/-- A row `ρ` with one label `(ρ, l0)` at the deleted label `a` (not named): exactly one of the
two indices of `a` carries a label of `ρ`, and the other indices of `ρ` are `z`. -/
private theorem spare_index (h : MixedPos G r s b αl δl c1 d1 d2) {ρ : R} (hρr : ρ ≠ r)
    (hρs : ρ ≠ s) (hD : donors G ρ = ∅) {z a : ℕ} (ha : a < 8)
    (hnamed : ∀ i < 5, (mixedNm b αl δl c1 d1 d2 i).1 = ρ → i = z)
    (hext : ∀ (l : Label) (n : ℕ), n < 8 → G.adj (ρ, l) (lab (rows2 r s) n) →
      (∃ j < 5, mixedNm b αl δl c1 d1 d2 j = (ρ, l)) ∨ n = a)
    {l0 : Label} (hw : G.adj (ρ, l0) (lab (rows2 r s) a))
    (hnn : ∀ j < 5, mixedNm b αl δl c1 d1 d2 j ≠ (ρ, l0)) :
    ∃ x, (x = 5 + 2 * a ∨ x = 5 + 2 * a + 1) ∧
      (∃ u, mixedF G r s b αl δl c1 d1 d2 x = some u ∧ u.1.1 = ρ) ∧
      ∀ i u, mixedF G r s b αl δl c1 d1 d2 i = some u → u.1.1 = ρ → i = z ∨ i = x := by
  have key : ∀ i u, mixedF G r s b αl δl c1 d1 d2 i = some u → u.1.1 = ρ →
      i = z ∨ (5 ≤ i ∧ (i - 5) / 2 = a) := by
    intro i u hu hρ
    rcases hidx_main h hext i u hu hρ with ⟨hi, hrow⟩ | ⟨h5, _, hia, _⟩
    · exact Or.inl (hnamed i hi hrow)
    · exact Or.inr ⟨h5, hia⟩
  let w : Vertex ↥((Dset 2 (rows2 r s))ᶜ) := (oRow r s ρ hρr hρs, l0)
  have hc := frameF_cover (rowsInj2 h.hrs) (mixed_named h) (show a < 4 * 2 by omega) (u := w) hw
    (fun j hj => hnn j hj)
  change mixedF G r s b αl δl c1 d1 d2 (5 + 2 * a) = some w ∨
    mixedF G r s b αl δl c1 d1 d2 (5 + 2 * a + 1) = some w at hc
  rcases hc with hc | hc
  · refine ⟨_, Or.inl rfl, ⟨w, hc, rfl⟩, ?_⟩
    intro i u hu hρ
    rcases key i u hu hρ with e | ⟨h5, hia⟩
    · exact Or.inl e
    · right
      by_contra hne
      have : i = 5 + 2 * a + 1 := by omega
      subst this
      exact pair_unique h hD ha hc hu rfl hρ
  · refine ⟨_, Or.inr rfl, ⟨w, hc, rfl⟩, ?_⟩
    intro i u hu hρ
    rcases key i u hu hρ with e | ⟨h5, hia⟩
    · exact Or.inl e
    · right
      by_contra hne
      have : i = 5 + 2 * a := by omega
      subst this
      exact pair_unique h hD ha hu hc hρ rfl

/-- The neighbours of the labels `0, 1, 2` of `s`. -/
private theorem s_nbrs (h : MixedPos G r s b αl δl c1 d1 d2) (v : Vertex R) (a : Label)
    (hv : G.adj v (s, a)) : a = 3 ∨ v = (b, δl) ∨ v = d1 ∨ v = d2 := by
  have e0 : G.adj (s, 0) (b, δl) := G.symm ((h.δ_adj _).mpr (Or.inl rfl))
  have e1 : G.adj (s, 1) (b, δl) := G.symm ((h.δ_adj _).mpr (Or.inr rfl))
  have f0 : G.adj (s, 0) d1 := G.symm ((h.d1_adj _).mpr (Or.inl rfl))
  have f2 : G.adj (s, 2) d1 := G.symm ((h.d1_adj _).mpr (Or.inr rfl))
  have g1 : G.adj (s, 1) d2 := G.symm ((h.d2_adj _).mpr (Or.inl rfl))
  have g2 : G.adj (s, 2) d2 := G.symm ((h.d2_adj _).mpr (Or.inr rfl))
  have n1 : (b, δl) ≠ d1 := by
    intro e
    rw [← e] at f2
    rcases (h.δ_adj _).mp (G.symm f2) with x | x
    · exact absurd (show (2 : Label) = 0 from congrArg Prod.snd x) (by decide)
    · exact absurd (show (2 : Label) = 1 from congrArg Prod.snd x) (by decide)
  have n2 : (b, δl) ≠ d2 := by
    intro e
    rw [← e] at g2
    rcases (h.δ_adj _).mp (G.symm g2) with x | x
    · exact absurd (show (2 : Label) = 0 from congrArg Prod.snd x) (by decide)
    · exact absurd (show (2 : Label) = 1 from congrArg Prod.snd x) (by decide)
  have n3 : d1 ≠ d2 := by
    intro e
    rw [← e] at g1
    rcases (h.d1_adj _).mp (G.symm g1) with x | x
    · exact absurd (show (1 : Label) = 0 from congrArg Prod.snd x) (by decide)
    · exact absurd (show (1 : Label) = 2 from congrArg Prod.snd x) (by decide)
  have hv' := G.symm hv
  rcases (by decide : ∀ x : Label, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) a with rfl | rfl | rfl | rfl
  · rcases nbr_cases G e0 f0 n1 hv' with x | x
    · exact Or.inr (Or.inl x)
    · exact Or.inr (Or.inr (Or.inl x))
  · rcases nbr_cases G e1 g1 n2 hv' with x | x
    · exact Or.inr (Or.inl x)
    · exact Or.inr (Or.inr (Or.inr x))
  · rcases nbr_cases G f2 g2 n3 hv' with x | x
    · exact Or.inr (Or.inr (Or.inl x))
    · exact Or.inr (Or.inr (Or.inr x))
  · exact Or.inl rfl

end frame

/-! ## The common part of `q2_q3` -/

/-- The common setting of `q2_q3` in `G`, with `x = (b, αl)`, `y = (b, δl)` and the other donor
`c1` of `r`. -/
private structure Ctx (G : Graph R) (r s b : R) (αl δl : Label) (c1 : Vertex R) : Prop where
  hmin : BigCrit G
  h3 : Q3Nbrs G
  hb0 : donors G b = ∅
  hr : qtype G r = 2
  hs : qtype G s = 3
  hrs : r ≠ s
  hbr : b ≠ r
  hbs : b ≠ s
  hαδ : αl ≠ δl
  hx : (b, αl) ∈ donors G r
  hy : (b, δl) ∈ donors G s
  hc1d : c1 ∈ donors G r
  hdr : donors G r = {(b, αl), c1}
  no_rs : ∀ a d, ¬ G.adj (r, a) (s, d)
  hCr : c1.1 ≠ r
  hCs : c1.1 ≠ s
  hCb : c1.1 ≠ b

variable {b : R} {αl δl : Label} {c1 : Vertex R}

private theorem row_ne_r (K : Ctx G r s b αl δl c1) {u : Vertex R} {a : Label}
    (h : G.adj u (s, a)) : u.1 ≠ r := by
  intro e
  have := K.h3 s K.hs a u (G.symm h)
  rw [e, K.hr] at this
  exact absurd this (by decide)

private theorem don_s_q0 (K : Ctx G r s b αl δl c1) {e : Vertex R} (he : e ∈ donors G s) :
    donors G e.1 = ∅ := by
  obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors he
  have : (donors G e.1).card = 0 := K.h3 s K.hs p e (G.symm hp)
  exact Finset.card_eq_zero.mp this

private theorem don_s_rows (K : Ctx G r s b αl δl c1) {e e' : Vertex R} (he : e ∈ donors G s)
    (he' : e' ∈ donors G s) (hne : e ≠ e') : e.1 ≠ e'.1 := by
  intro hrow
  obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors he'
  have := donor_only K.hmin he (don_s_q0 K he) e'.2 p (by rw [hrow]; exact hp)
  exact hne (Prod.ext hrow this.symm)

private theorem don_s_out (K : Ctx G r s b αl δl c1) {e : Vertex R} (he : e ∈ donors G s) :
    e.1 ≠ r ∧ e.1 ≠ s := by
  obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors he
  exact ⟨row_ne_r K hp, donor_row_ne he⟩

/-- Relabel `r` by `σ` and `s` so that the donor `e` of `s` is `d1`. -/
private theorem setup (K : Ctx G r s b αl δl c1) (σ : Equiv.Perm Label)
    (hσx : ∀ v, G.adj (b, αl) v ↔ v = (r, σ 0) ∨ v = (r, σ 1))
    (hσc : ∀ v, G.adj c1 v ↔ v = (r, σ 0) ∨ v = (r, σ 2))
    {e : Vertex R} (he : e ∈ donors G s) (hey : e ≠ (b, δl)) :
    ∃ (τ : Equiv.Perm Label) (d2 : Vertex R), d2 ∈ donors G s ∧ d2 ≠ e ∧ d2 ≠ (b, δl) ∧
      MixedPos (G.relabel (piRS r s σ τ)) r s b αl δl c1 e d2 := by
  obtain ⟨p, t, t', c, hpt, hpt', htt, hcy, hce, hds, hyh, heh, hch⟩ :=
    type3_struct (K.hmin.allowed s) K.hs K.hy he hey.symm
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := exists_perm_three hpt hpt' htt
  have hcd : c ∈ donors G s := by rw [hds]; simp
  have hyp : G.adj (b, δl) (s, p) := mem_hits.mp (by rw [hyh]; simp)
  have hyt : G.adj (b, δl) (s, t) := mem_hits.mp (by rw [hyh]; simp)
  have hep : G.adj e (s, p) := mem_hits.mp (by rw [heh]; simp)
  have het : G.adj e (s, t') := mem_hits.mp (by rw [heh]; simp)
  have hct : G.adj c (s, t) := mem_hits.mp (by rw [hch]; simp)
  have hct' : G.adj c (s, t') := mem_hits.mp (by rw [hch]; simp)
  refine ⟨τ, c, hcd, hce, hcy, ?_⟩
  refine mixedPos_mk K.hrs K.hbr K.hbs K.hαδ K.hCr K.hCs (row_ne_r K hep) (donor_row_ne he)
    (row_ne_r K hct) (donor_row_ne hcd) hσx hσc ?_ ?_ ?_ ?_ ?_ ?_ ?_ K.no_rs K.hb0
  · rw [hτ0, hτ1]; exact adj_iff_of_two hyp hyt (mt_lne hpt)
  · rw [hτ0, hτ2]; exact adj_iff_of_two hep het (mt_lne hpt')
  · rw [hτ1, hτ2]; exact adj_iff_of_two hct hct' (mt_lne htt)
  · intro u hur hus a a' ha h1 h2
    have := (donor_of_adj ha h1 h2).1
    rw [K.hdr] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  · intro u hur hus a a' ha h1 h2
    have := (donor_of_adj ha h1 h2).1
    rw [hds] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  · intro l a h
    exact donor_only K.hmin K.hx K.hb0 l a h
  · intro l a h
    exact donor_only K.hmin K.hy K.hb0 l a h

/-! ## Case 2 of the note: the row `C` of `c1` receives no donor -/

private theorem case_q0 (K : Ctx G r s b αl δl c1) (hC0 : donors G c1.1 = ∅)
    (σ : Equiv.Perm Label)
    (hσx : ∀ v, G.adj (b, αl) v ↔ v = (r, σ 0) ∨ v = (r, σ 1))
    (hσc : ∀ v, G.adj c1 v ↔ v = (r, σ 0) ∨ v = (r, σ 2)) : False := by
  have hlink : ∀ π : R → Equiv.Perm Label, (link (G.relabel π) b c1.1).card ≤ 2 := fun π =>
    (link_relabel_card G π b c1.1).le.trans (link_le_of_q0 K.hmin (Ne.symm K.hCb) K.hb0)
  have hCr' : ∀ l a', G.adj (c1.1, l) (r, a') → l = c1.2 := fun l a' h =>
    donor_only K.hmin K.hc1d hC0 l a' h
  by_cases hD : ∃ e ∈ donors G s, e ≠ (b, δl) ∧ e.1 = c1.1
  · -- a donor `e` of `s` lies in `C`: `X = [3]`
    obtain ⟨e, he, hey, heC⟩ := hD
    obtain ⟨τ, d2, hd2, hd2e, _, h⟩ := setup K σ hσx hσc he hey
    have he0 : donors G e.1 = ∅ := by rw [heC]; exact hC0
    have hd2C : d2.1 ≠ c1.1 := by rw [← heC]; exact don_s_rows K hd2 he hd2e
    have hext : ∀ (l : Label) (n : ℕ), n < 8 →
        (G.relabel (piRS r s σ τ)).adj (c1.1, l) (lab (rows2 r s) n) →
        (∃ j < 5, mixedNm b αl δl c1 e d2 j = (c1.1, l)) ∨ n = 100 := by
      intro l n hn hadj
      left
      by_cases h4 : n < 4
      · rw [lab_rows2_lt4 r s h4, adj_out_r G K.hrs K.hCr K.hCs] at hadj
        have := hCr' l _ hadj
        exact ⟨1, by norm_num, by subst this; rfl⟩
      · rw [lab_rows2_ge4 r s (by omega) hn, adj_out_s G K.hCr K.hCs] at hadj
        rw [← heC] at hadj
        have := donor_only K.hmin he he0 l _ hadj
        exact ⟨3, by norm_num, by show e = (c1.1, l); exact Prod.ext heC this.symm⟩
    have hidx : ∀ i u, mixedF (G.relabel (piRS r s σ τ)) r s b αl δl c1 e d2 i = some u →
        u.1.1 = c1.1 → i = 1 ∨ i ∈ [3] := by
      intro i u hu hρ
      rcases hidx_main h hext i u hu hρ with ⟨hi, hrow⟩ | ⟨_, h21, h100, _⟩
      · rcases nm_row hi hrow (Ne.symm K.hCb) with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h4⟩
        · exact Or.inl rfl
        · exact Or.inr (List.mem_singleton.mpr rfl)
        · exact absurd h4 hd2C
      · omega
    have hX' : ∀ x ∈ [3], ∃ u, mixedF (G.relabel (piRS r s σ τ)) r s b αl δl c1 e d2 x = some u ∧
        u.1.1 = c1.1 := by
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨u, hu, hiu⟩ := mixed_at h (show 3 < 5 by norm_num)
      refine ⟨u, hu, ?_⟩
      show (includeV u).1 = c1.1
      rw [hiu]
      exact heC
    exact mixed_two (K.hmin.relabel _) h mixed_donor (Or.inl rfl) (by decide) (by decide)
      (ρ := c1.1) rfl K.hCb (hlink _) hidx hX'
  · -- no donor of `s` in `C`
    push Not at hD
    obtain ⟨e1, he1, _, _, h1y, _, _⟩ := mt_two_others K.hs K.hy
    obtain ⟨τ, d2, hd2, _, hd2y, h⟩ := setup K σ hσx hσc he1 h1y
    have hd1C : e1.1 ≠ c1.1 := hD e1 he1 h1y
    have hd2C : d2.1 ≠ c1.1 := hD d2 hd2 hd2y
    have hext : ∀ (l : Label) (n : ℕ), n < 8 →
        (G.relabel (piRS r s σ τ)).adj (c1.1, l) (lab (rows2 r s) n) →
        (∃ j < 5, mixedNm b αl δl c1 e1 d2 j = (c1.1, l)) ∨ n = 7 := by
      intro l n hn hadj
      by_cases h4 : n < 4
      · left
        rw [lab_rows2_lt4 r s h4, adj_out_r G K.hrs K.hCr K.hCs] at hadj
        have := hCr' l _ hadj
        exact ⟨1, by norm_num, by subst this; rfl⟩
      · rw [lab_rows2_ge4 r s (by omega) hn] at hadj
        rcases s_nbrs h _ _ hadj with e | e | e | e
        · right
          have : n - 4 = 3 := congrArg Fin.val e
          omega
        · exact absurd (congrArg Prod.fst e) K.hCb
        · exact absurd (congrArg Prod.fst e) hd1C.symm
        · exact absurd (congrArg Prod.fst e) hd2C.symm
    have hnamed : ∀ i < 5, (mixedNm b αl δl c1 e1 d2 i).1 = c1.1 → i = 1 := by
      intro i hi hrow
      rcases nm_row hi hrow (Ne.symm K.hCb) with ⟨rfl, _⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
      · rfl
      · exact absurd h3 hd1C
      · exact absurd h4 hd2C
    by_cases hsp : ∃ l, (G.relabel (piRS r s σ τ)).adj (c1.1, l) (s, 3)
    · -- one label of `C` at the spare `(s, 3)`: `X = [19]` or `[20]`
      obtain ⟨l0, hl0⟩ := hsp
      have hw : (G.relabel (piRS r s σ τ)).adj (c1.1, l0) (lab (rows2 r s) 7) := by
        rw [lab_rows2_ge4 r s (by norm_num) (by norm_num)]
        exact hl0
      have hnn : ∀ j < 5, mixedNm b αl δl c1 e1 d2 j ≠ (c1.1, l0) := by
        intro j hj ej
        have hj1 := hnamed j hj (by rw [ej])
        subst hj1
        have ec : c1 = (c1.1, l0) := ej
        have hc1s : (G.relabel (piRS r s σ τ)).adj c1 (s, 3) := by rw [ec]; exact hl0
        rcases (h.c1_adj _).mp hc1s with x | x <;> exact K.hrs (congrArg Prod.fst x).symm
      obtain ⟨x, hx, hXu, hidx⟩ := spare_index h K.hCr K.hCs
        ((donors_relabel_empty _ _).mpr hC0) (by norm_num : 7 < 8) hnamed hext hw hnn
      norm_num at hx
      rcases hx with rfl | rfl
      · exact mixed_two (K.hmin.relabel _) h mixed_spare0 (Or.inl rfl) (by decide) (by decide)
          (ρ := c1.1) rfl K.hCb (hlink _)
          (fun i u hu hρ => (hidx i u hu hρ).imp_right List.mem_singleton.mpr)
          (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hXu)
      · exact mixed_two (K.hmin.relabel _) h mixed_spare1 (Or.inl rfl) (by decide) (by decide)
          (ρ := c1.1) rfl K.hCb (hlink _)
          (fun i u hu hρ => (hidx i u hu hρ).imp_right List.mem_singleton.mpr)
          (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hXu)
    · -- no further label: `X = []`
      have hidx : ∀ i u, mixedF (G.relabel (piRS r s σ τ)) r s b αl δl c1 e1 d2 i = some u →
          u.1.1 = c1.1 → i = 1 ∨ i ∈ ([] : List ℕ) := by
        intro i u hu hρ
        rcases hidx_main h hext i u hu hρ with ⟨hi, hrow⟩ | ⟨_, _, _, hadj⟩
        · exact Or.inl (hnamed i hi hrow)
        · exfalso
          apply hsp
          refine ⟨u.2, ?_⟩
          have e : includeV u = (c1.1, u.2) := by
            show (u.1.1, u.2) = (c1.1, u.2)
            rw [hρ]
          rw [e, lab_rows2_ge4 r s (by norm_num) (by norm_num)] at hadj
          exact hadj
      exact mixed_two (K.hmin.relabel _) h mixed_none (Or.inl rfl) (by decide) (by decide)
        (ρ := c1.1) rfl K.hCb (hlink _) hidx (by intro x hx; cases hx)

/-! ## Case 3 of the note: `r` and `C` form a nine-cycle -/

private theorem case_nine (K : Ctx G r s b αl δl c1) (h9 : NineSeparateHyp G)
    (hC9 : NineCycle G c1.1 r) : False := by
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hN⟩ := nineCycle_iff.mp hC9.swap
  have hN' := hN
  unfold NineAt at hN'
  obtain ⟨ha01, ha20, ha21, hb01, hb20, hb21, hlk, hur, huC, hvr, hvC, hwr, hwC, _, hvw, _,
    hu1, hu2, hv1, hv2, hw1, hw2⟩ := hN'
  have hCne : donors G c1.1 ≠ ∅ := (nine_donors hC9).1
  have hlk' : ∀ a m, G.adj (r, a) (c1.1, m) ↔
      (a = a0 ∧ m = b0) ∨ (a = a0 ∧ m = b1) ∨ (a = a1 ∧ m = b0) := by
    intro a m
    have e : G.adj (r, a) (c1.1, m) ↔ (a, m) ∈ link G r c1.1 := (mem_link (p := (a, m))).symm
    rw [e, hlk]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hA00 : G.adj (r, a0) (c1.1, b0) := (hlk' _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have hA01 : G.adj (r, a0) (c1.1, b1) := (hlk' _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hA10 : G.adj (r, a1) (c1.1, b0) := (hlk' _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  -- `c1 = (C, b0)` and `u = x`
  have hc1e : c1 = (c1.1, b0) := by
    have := (donor_of_adj ha01 (G.symm hA00) (G.symm hA10)).1
    rw [K.hdr] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact absurd (congrArg Prod.fst e) K.hCb
    · exact e.symm
  have hc12 : c1.2 = b0 := congrArg Prod.snd hc1e
  have hux : u = (b, αl) := by
    have := (donor_of_adj (Ne.symm ha21) (G.symm hu1) hu2).1
    rw [K.hdr] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact e
    · exact absurd (congrArg Prod.fst e) huC
  have hbC : ∀ l m, ¬ G.adj (b, l) (c1.1, m) := by
    intro l m
    have := h9 r c1.1 a0 a1 a2 b0 b1 b2 u v w hN (by rw [hux]; exact K.hb0) l m
    rw [hux] at this
    exact this
  have hxa1 : G.adj (b, αl) (r, a1) := by rw [← hux]; exact G.symm hu1
  have hxa2 : G.adj (b, αl) (r, a2) := by rw [← hux]; exact hu2
  have hc1a1 : G.adj c1 (r, a1) := by rw [hc1e]; exact G.symm hA10
  have hc1a0 : G.adj c1 (r, a0) := by rw [hc1e]; exact G.symm hA00
  have hva2 : G.adj v (r, a2) := G.symm hv1
  -- the rows of `v` (`β`) and `w` (`γ`)
  have hvs : v.1 ≠ s := by
    intro e; apply K.no_rs a2 v.2; rw [← e]; exact hv1
  have hvb : v.1 ≠ b := by
    intro e; apply hbC v.2 b2; rw [← e]; exact hv2
  have hws : w.1 ≠ s := by
    intro e
    have : (donors G c1.1).card = 0 := K.h3 s K.hs w.2 (c1.1, b1) (by rw [← e]; exact hw2)
    exact hCne (Finset.card_eq_zero.mp this)
  have hwb : w.1 ≠ b := by
    intro e; apply hbC w.2 b1; rw [← e]; exact hw2
  -- relabel `r`: `0 ↦ a1, 1 ↦ a2, 2 ↦ a0`
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three (Ne.symm ha21) (Ne.symm ha01) ha20
  have hσx : ∀ v', G.adj (b, αl) v' ↔ v' = (r, σ 0) ∨ v' = (r, σ 1) := by
    rw [hσ0, hσ1]; exact adj_iff_of_two hxa1 hxa2 (mt_lne (Ne.symm ha21))
  have hσc : ∀ v', G.adj c1 v' ↔ v' = (r, σ 0) ∨ v' = (r, σ 2) := by
    rw [hσ0, hσ2]; exact adj_iff_of_two hc1a1 hc1a0 (mt_lne (Ne.symm ha01))
  -- the row `L` of a donor `e` of `s`, not the row of `β`
  obtain ⟨e1, he1, e2, he2, h1y, h2y, h12⟩ := mt_two_others K.hs K.hy
  obtain ⟨e, he, hey, hev⟩ : ∃ e ∈ donors G s, e ≠ (b, δl) ∧ e.1 ≠ v.1 := by
    by_cases hv : e1.1 = v.1
    · exact ⟨e2, he2, h2y, fun x => don_s_rows K he1 he2 h12 (hv.trans x.symm)⟩
    · exact ⟨e1, he1, h1y, hv⟩
  obtain ⟨τ, d2, hd2, hd2e, _, h⟩ := setup K σ hσx hσc he hey
  have hL0 : donors G e.1 = ∅ := don_s_q0 K he
  obtain ⟨her, hes⟩ := don_s_out K he
  have heb : e.1 ≠ b := don_s_rows K he K.hy hey
  have heC : e.1 ≠ c1.1 := fun x => hCne (by rw [← x]; exact hL0)
  have hd2L : d2.1 ≠ e.1 := don_s_rows K hd2 he hd2e
  -- the labels of `C`
  obtain ⟨c7, h70, h71, h72⟩ := mt_fourth b0 b1 b2
  have hC5G : ∀ v', G.adj (c1.1, b1) v' ↔ v' = (r, a0) ∨ v' = w :=
    adj_iff_of_two (G.symm hA01) (G.symm hw2) (fun x => hwr (congrArg Prod.fst x).symm)
  have hC6G : ∀ v', G.adj (c1.1, b2) v' ↔ v' = v ∨ v' = w :=
    adj_iff_of_two (G.symm hv2) hw1 hvw
  have hC7G : ∀ v', G.adj (c1.1, c7) v' → v'.1 ≠ r ∧ v'.1 ≠ s := by
    intro v' hadj
    constructor
    · intro x
      have : G.adj (r, v'.2) (c1.1, c7) := by rw [← x]; exact G.symm hadj
      rcases (hlk' _ _).mp this with ⟨_, y⟩ | ⟨_, y⟩ | ⟨_, y⟩
      · exact h70 y
      · exact h71 y
      · exact h70 y
    · intro x
      have : (donors G c1.1).card = 0 :=
        K.h3 s K.hs v'.2 (c1.1, c7) (by rw [← x]; exact G.symm hadj)
      exact hCne (Finset.card_eq_zero.mp this)
  -- the labels of `L` meet `r` only at its spare
  have hLr_G : ∀ l a', G.adj (e.1, l) (r, a') → a' ≠ a0 ∧ a' ≠ a1 ∧ a' ≠ a2 := by
    intro l a' hadj
    refine ⟨fun ea => ?_, fun ea => ?_, fun ea => ?_⟩ <;> rw [ea] at hadj
    · have hne0 : c1 ≠ (c1.1, b1) := fun x => hb01 (by rw [← hc12]; exact congrArg Prod.snd x)
      rcases nbr_cases G (G.symm hc1a0) hA01 hne0 (G.symm hadj) with x | x
      · exact (have hf := mt_fst x; heC hf)
      · exact (have hf := mt_fst x; heC hf)
    · have hne1 : ((b, αl) : Vertex R) ≠ c1 := fun x => K.hCb (congrArg Prod.fst x).symm
      rcases nbr_cases G (G.symm hxa1) (G.symm hc1a1) hne1 (G.symm hadj) with x | x
      · exact (have hf := mt_fst x; heb hf)
      · exact (have hf := mt_fst x; heC hf)
    · have hne2 : ((b, αl) : Vertex R) ≠ v := fun x => hvb (congrArg Prod.fst x).symm
      rcases nbr_cases G (G.symm hxa2) hv1 hne2 (G.symm hadj) with x | x
      · exact (have hf := mt_fst x; heb hf)
      · exact (have hf := mt_fst x; hev hf)
  have hLr' : ∀ l a, (G.relabel (piRS r s σ τ)).adj (e.1, l) (r, a) → a = 3 := by
    intro l a hadj
    obtain ⟨n0, n1, n2⟩ := hLr_G l _ ((adj_out_r G K.hrs her hes l a).mp hadj)
    rw [← hσ2] at n0
    rw [← hσ0] at n1
    rw [← hσ1] at n2
    exact mt_three a ⟨fun x => n0 (by rw [x]), fun x => n1 (by rw [x]), fun x => n2 (by rw [x])⟩
  have hLs : ∀ l a, (G.relabel (piRS r s σ τ)).adj (e.1, l) (s, a) → l = e.2 := fun l a hadj =>
    donor_only K.hmin he hL0 l _ ((adj_out_s G her hes l a).mp hadj)
  by_cases hsp : ∃ l, (G.relabel (piRS r s σ τ)).adj (e.1, l) (r, 3)
  · -- one label of `L` at the spare `(r, 3)`: two-row grouping with `z = 3`
    obtain ⟨l0, hl0⟩ := hsp
    have hext : ∀ (l : Label) (n : ℕ), n < 8 →
        (G.relabel (piRS r s σ τ)).adj (e.1, l) (lab (rows2 r s) n) →
        (∃ j < 5, mixedNm b αl δl c1 e d2 j = (e.1, l)) ∨ n = 3 := by
      intro l n hn hadj
      by_cases h4 : n < 4
      · right
        rw [lab_rows2_lt4 r s h4] at hadj
        exact congrArg Fin.val (hLr' l _ hadj)
      · left
        rw [lab_rows2_ge4 r s (by omega) hn] at hadj
        have := hLs l _ hadj
        exact ⟨3, by norm_num, by subst this; rfl⟩
    have hnamed : ∀ i < 5, (mixedNm b αl δl c1 e d2 i).1 = e.1 → i = 3 := by
      intro i hi hrow
      rcases nm_row hi hrow (Ne.symm heb) with ⟨_, h1⟩ | ⟨rfl, _⟩ | ⟨_, h4⟩
      · exact absurd h1.symm heC
      · rfl
      · exact absurd h4 hd2L
    have hnn : ∀ j < 5, mixedNm b αl δl c1 e d2 j ≠ (e.1, l0) := by
      intro j hj ej
      have hj3 := hnamed j hj (by rw [ej])
      subst hj3
      have ee : e = (e.1, l0) := ej
      have hr3 : (G.relabel (piRS r s σ τ)).adj e (r, 3) := by rw [ee]; exact hl0
      rcases (h.d1_adj _).mp hr3 with x | x <;> exact K.hrs (congrArg Prod.fst x)
    have hw : (G.relabel (piRS r s σ τ)).adj (e.1, l0) (lab (rows2 r s) 3) := by
      rw [lab_rows2_lt4 r s (by norm_num)]
      exact hl0
    have hlinkL : (link (G.relabel (piRS r s σ τ)) b e.1).card ≤ 2 :=
      (link_relabel_card G _ b e.1).le.trans (link_le_of_q0 K.hmin (Ne.symm heb) K.hb0)
    obtain ⟨x, hx, hXu, hidx⟩ := spare_index h her hes ((donors_relabel_empty _ _).mpr hL0)
      (by norm_num : 3 < 8) hnamed hext hw hnn
    norm_num at hx
    rcases hx with rfl | rfl
    · exact mixed_two (K.hmin.relabel _) h mixed_lspare0 (Or.inr rfl) (by decide) (by decide)
        (ρ := e.1) rfl heb hlinkL
        (fun i u hu hρ => (hidx i u hu hρ).imp_right List.mem_singleton.mpr)
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hXu)
    · exact mixed_two (K.hmin.relabel _) h mixed_lspare1 (Or.inr rfl) (by decide) (by decide)
        (ρ := e.1) rfl heb hlinkL
        (fun i u hu hρ => (hidx i u hu hρ).imp_right List.mem_singleton.mpr)
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hXu)
  · -- `L` meets `r`, `s` only in `e`: the three-row grouping
    have hc12' : c1.2 = b0 := hc12
    have hC : c1.2 ≠ b1 ∧ c1.2 ≠ b2 ∧ c1.2 ≠ c7 ∧ b1 ≠ b2 ∧ b1 ≠ c7 ∧ b2 ≠ c7 := by
      rw [hc12']
      exact ⟨hb01, Ne.symm hb20, Ne.symm h70, Ne.symm hb21, Ne.symm h71, Ne.symm h72⟩
    have hc5 : ∀ v', (G.relabel (piRS r s σ τ)).adj (c1.1, b1) v' ↔ v' = (r, 2) ∨ v' = w := by
      intro v'
      rw [adj_outV G (u := (c1.1, b1)) K.hCr K.hCs, hC5G, ← hσ2, img_r K.hrs, img_o hwr hws]
    have hc6 : ∀ v', (G.relabel (piRS r s σ τ)).adj (c1.1, b2) v' ↔ v' = v ∨ v' = w := by
      intro v'
      rw [adj_outV G (u := (c1.1, b2)) K.hCr K.hCs, hC6G, img_o hvr hvs, img_o hwr hws]
    have hβ : (G.relabel (piRS r s σ τ)).adj v (r, 1) :=
      (adj_out_r G K.hrs hvr hvs v.2 1).mpr (by rw [hσ1]; exact hva2)
    have hc7 : ∀ v', (G.relabel (piRS r s σ τ)).adj (c1.1, c7) v' → v'.1 ≠ r ∧ v'.1 ≠ s :=
      fun v' hadj =>
        hC7G (v'.1, piRS r s σ τ v'.1 v'.2) ((adj_outV G (u := (c1.1, c7)) K.hCr K.hCs v').mp hadj)
    have hbC' : ∀ l m, ¬ (G.relabel (piRS r s σ τ)).adj (b, l) (c1.1, m) := fun l m hadj =>
      hbC l m ((adj_out_out G (u := (b, l)) (v := (c1.1, m)) K.hbr K.hbs K.hCr K.hCs).mp hadj)
    have hLr : ∀ l a, ¬ (G.relabel (piRS r s σ τ)).adj (e.1, l) (r, a) := by
      intro l a hadj
      have e3 := hLr' l a hadj
      subst e3
      exact hsp ⟨l, hadj⟩
    exact mixed_three_rows (K.hmin.relabel _) h hC hc5 hc6 hβ
      ⟨hvr, hvs, hvb, hvC, fun x => hev x.symm⟩ ⟨hwr, hws, hwb, hwC⟩ hc7 hbC' K.hCb heb heC
      hLr hLs

/-- **`dtc/linked/mixed.md`, the remaining case.** In a smallest counterexample, a row of type 0
does not send donors to a row of type 2 and to a row of type 3. -/
theorem q2_q3 (hmin : BigCrit G) (h9 : NineSeparateHyp G) (h3 : Q3Nbrs G) {b r s : R}
    (hb : qtype G b = 0) (hr : qtype G r = 2) (hs : qtype G s = 3)
    {x y : Vertex R} (hx : x ∈ donors G r) (hy : y ∈ donors G s) (hxb : x.1 = b) (hyb : y.1 = b) :
    False := by
  rcases x with ⟨xb, αl⟩
  rcases y with ⟨yb, δl⟩
  simp only at hxb hyb
  subst xb
  subst yb
  have hb0 : donors G b = ∅ := Finset.card_eq_zero.mp hb
  have hbr : b ≠ r := donor_row_ne hx
  have hbs : b ≠ s := donor_row_ne hy
  have hrs : r ≠ s := by
    intro e
    rw [e, hs] at hr
    exact absurd hr (by decide)
  have hαδ : αl ≠ δl := by
    intro e
    rw [e] at hx
    exact hrs (donor_unique hx hy)
  have no_rs : ∀ a d, ¬ G.adj (r, a) (s, d) := by
    intro a d h
    have : qtype G r = 0 := h3 s hs d (r, a) (G.symm h)
    rw [hr] at this
    exact absurd this (by decide)
  obtain ⟨p, q, q', c1, hpq, hpq', hqq', hc1x, hdr, hxr, hc1h⟩ :=
    type2_struct (hmin.allowed r) hr hx
  have hc1d : c1 ∈ donors G r := by rw [hdr]; simp
  have hxp : G.adj (b, αl) (r, p) := mem_hits.mp (by rw [hxr]; simp)
  have hxq : G.adj (b, αl) (r, q) := mem_hits.mp (by rw [hxr]; simp)
  have hc1p : G.adj c1 (r, p) := mem_hits.mp (by rw [hc1h]; simp)
  have hc1q : G.adj c1 (r, q') := mem_hits.mp (by rw [hc1h]; simp)
  have hCr : c1.1 ≠ r := donor_row_ne hc1d
  have hCs : c1.1 ≠ s := by
    intro e; apply no_rs p c1.2; rw [← e]; exact G.symm hc1p
  have hCb : c1.1 ≠ b := by
    intro e
    apply hc1x
    have := donor_only hmin hx hb0 c1.2 p (by show G.adj (b, c1.2) (r, p); rw [← e]; exact hc1p)
    exact Prod.ext e this
  have K : Ctx G r s b αl δl c1 :=
    ⟨hmin, h3, hb0, hr, hs, hrs, hbr, hbs, hαδ, hx, hy, hc1d, hdr, no_rs, hCr, hCs, hCb⟩
  rcases sender_cases hmin hc1d with hC0 | hC9
  · obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three hpq hpq' hqq'
    have hσx : ∀ v, G.adj (b, αl) v ↔ v = (r, σ 0) ∨ v = (r, σ 1) := by
      rw [hσ0, hσ1]; exact adj_iff_of_two hxp hxq (mt_lne hpq)
    have hσc : ∀ v, G.adj c1 v ↔ v = (r, σ 0) ∨ v = (r, σ 2) := by
      rw [hσ0, hσ2]; exact adj_iff_of_two hc1p hc1q (mt_lne hpq')
    exact case_q0 K hC0 σ hσx hσc
  · exact case_nine K h9 hC9

/-- **Proposition of `dtc/linked/mixed.md`.** In a smallest counterexample, a row of type 0
sends at most one donor in total: two donors lying in such a row are equal. -/
theorem q0_one_donor (hmin : BigCrit G) (h9t : NineTogetherHyp G) (h9s : NineSeparateHyp G)
    (h31 : OneQ3 G) (h3 : Q3Nbrs G) {b r s : R} (hb : qtype G b = 0) {x y : Vertex R}
    (hx : x ∈ donors G r) (hy : y ∈ donors G s) (hxb : x.1 = b) (hyb : y.1 = b) : x = y := by
  have hb0 : donors G b = ∅ := Finset.card_eq_zero.mp hb
  by_cases hrs : r = s
  · subst hrs
    obtain ⟨p, _, _, hp, _⟩ := exists_two_of_mem_donors hy
    have := donor_only hmin hx (by rw [hxb]; exact hb0) y.2 p
      (by show G.adj (x.1, y.2) (r, p); rw [hxb, ← hyb]; exact hp)
    exact Prod.ext (hxb.trans hyb.symm) this.symm
  · exfalso
    have hq : ∀ {t : R} {u : Vertex R}, u ∈ donors G t → qtype G t = 2 ∨ qtype G t = 3 := by
      intro t u hu
      rcases hmin.allowed t with h0 | ⟨hc, _, _⟩
      · rw [h0] at hu; simp at hu
      · exact hc
    rcases hq hx with hr | hr <;> rcases hq hy with hs | hs
    · exact two_type2 hmin h9t hb hr hs hrs hx hy hxb hyb
    · exact q2_q3 hmin h9s h3 hb hr hs hx hy hxb hyb
    · exact q2_q3 hmin h9s h3 hb hs hr hy hx hyb hxb
    · exact hrs (h31 r s hr hs)

end DegreeTwo
