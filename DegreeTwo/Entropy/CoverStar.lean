module

public import DegreeTwo.Entropy.CoverRootEq
public import DegreeTwo.Entropy.LayoutRows
public import DegreeTwo.Entropy.FeesCyc

@[expose] public section

/-!
# Graph facts read off a residual star

Lemmas shared by the groups with one root (`CoverSingle`) and by the hubs (`CoverHubs`): the
conflicts, dead labels and degrees of a star with `Realizes`, the place of donors relative to a
star, and the charges of the own donor of a row of type 0.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G}

/-- A root outside the hubs is no donor. -/
theorem Layout.Good.single_not_donor (hL : L.Good) {v : Vertex R} (hv : L.hub v = none) (A : R) :
    v ∉ donors G A := by
  intro h
  have : L.hub v = some A :=
    (hL.hub_iff v A).mpr (mem_union_right _ (by rw [← hL.donors_eq A]; exact h))
  rw [hv] at this
  exact Option.some_ne_none _ this.symm

/-- Such a root has at most one neighbour in each row. -/
theorem Layout.Good.single_one (hL : L.Good) {v : Vertex R} (hv : L.hub v = none) {w1 w2 : Vertex R}
    (h1 : G.adj v w1) (h2 : G.adj v w2) (e : w1.1 = w2.1) : w1 = w2 := by
  obtain ⟨r, a⟩ := w1
  obtain ⟨s, b⟩ := w2
  obtain rfl : r = s := e
  by_contra hne
  exact hL.single_not_donor hv r (mem_donors_of_two (fun c => hne (by rw [c])) h1 h2)

theorem not_quiet {v : Vertex R} (hv : L.hub v = none) : ¬ L.Quiet v := fun ⟨A, h, _⟩ => by
  rw [hv] at h; exact Option.some_ne_none _ h.symm

section Star
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-- A label hit from outside the star is blocked at every filling. -/
theorem Realizes.stat_dead (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) {a : Label}
    (ha : tb S.P (4 * i + a.val) = false) {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    stat G (glue D x y) (row i, lab i a) = 0 := by
  have h1 : ¬ ∀ r : ↥(Dᶜ), ¬ G.adj (row i, lab i a) (r.1, x r) := fun c => by
    rw [(h.alive i hi a).mpr c] at ha; exact Bool.noConfusion ha
  push Not at h1
  obtain ⟨r, hr⟩ := h1
  have e : glue D x y r.1 = x r := by rw [glue, dite_eq_right (mem_compl.mp r.2)]
  have hf : lab i a ∉ free G (glue D x y) (row i) := fun c => by
    refine (mem_filter.mp c).2 r.1 (mem_univ _) ?_
    rw [e]; exact hr
  have hs : ¬ Sel (glue D x y) (row i, lab i a) := fun c => by
    have c' : glue D x y (row i) = lab i a := c
    exact (mem_fiber.mp hy) (row i) r.1 (by rw [c', e]; exact hr)
  unfold stat
  rw [ite_eq_right hs, ite_eq_right hf]

/-- The own donor `w` in the row of the root, as a place in the star. -/
theorem Realizes.donorNet_eq (h : Realizes G D x S row lab) (hx : OutLegal G D x) (h0 : 0 < S.n)
    (a b : Label) (w : ℕ)
    (hw : w = b.val ∨ w = 16 ∧ tb S.P b.val = false) :
    donorNet S.fills a.val w = RR * ∑ y ∈ fiber G D x,
      donorCh (free G (glue D x y) (row 0)).card (stat G (glue D x y) (row 0, lab 0 a))
        (stat G (glue D x y) (row 0, lab 0 b)) := by
  unfold donorNet
  congr 1
  symm
  refine h.sum_fiber_eq_sumF hx
    (fun z => donorCh (free G z (row 0)).card (stat G z (row 0, lab 0 a))
    (stat G z (row 0, lab 0 b))) _ fun y hy => ?_
  have ea := h.st_eq_stat hy h0 a
  have eb := h.st_eq_stat hy h0 b
  simp only [mul_zero, zero_add] at ea eb
  rw [h.pop4_freeMask hy h0, ea]
  rcases hw with rfl | ⟨rfl, hd⟩
  · rw [eb]
  · rw [h.st_16 y, h.stat_dead h0 (a := b) (by simpa using hd) hy]

/-- In a row of type 0 no label of the star has two neighbours. -/
theorem Realizes.clear_of_zero (h : Realizes G D x S row lab) (hn : S.n = 3) {i : ℕ} (hi : i < 3)
    (hq : qtype G (row i) = 0) : clear S i = true := by
  unfold clear
  rw [all12_iff]
  intro u hu
  refine Nat.ble_eq_true_of_le ?_
  rw [pop4_nib_eq, card_le_one]
  intro b hb c hc
  by_contra hne
  have hb' := (mem_filter.mp hb).2
  have hc' := (mem_filter.mp hc).2
  have hbl := b.isLt
  have hcl := c.isLt
  let l : Label := ⟨u % 4, Nat.mod_lt _ (by norm_num)⟩
  have hu' : u = 4 * (u / 4) + l.val := by simp only [l]; omega
  obtain ⟨p1, p2, -⟩ := h.G_wf u (by omega) (4 * i + b.val) (by omega) hb'
  obtain ⟨-, p3, -⟩ := h.G_wf u (by omega) (4 * i + c.val) (by omega) hc'
  rw [hu'] at hb' hc' p1
  have e1 := (h.adj (u / 4) (by omega) i (by omega) l b p1 p2).mp hb'
  have e2 := (h.adj (u / 4) (by omega) i (by omega) l c p1 p3).mp hc'
  exact qtype_ne_zero (mem_donors_of_two (fun e => hne ((lab i).injective e)) e1 e2) hq

end Star

/-- The donor in the row of a root of type 0 has no neighbour in the star of the root. -/
theorem Layout.Good.own_apart (hL : L.Good) {v : Vertex R} (hv : L.hub v = none)
    (hq : qtype G v.1 = 0) {b : Label} {A : R}
    (hb : (v.1, b) ∈ donors G A) {w : Vertex R} (hw : w.1 ∈ insert v.1 (L.star v)) :
      ¬ G.adj (v.1, b) w := by
  intro e
  obtain ⟨c, c', hcc, e1, e2⟩ := exists_two_of_mem_donors hb
  have hwA : w.1 = A := by
    rcases nbr_cases G e1 e2 (fun c => hcc (congrArg Prod.snd c)) e with h | h <;> rw [h]
  have hne : v.1 ≠ A := G.cross e1
  have hAs : A ∈ L.star v := by
    rw [hwA, mem_insert] at hw
    exact hw.resolve_left hne.symm
  have hs : L.star v = (nbrs G v).image Prod.fst ∪ L.pad v := by simp only [Layout.star, hv]
  rw [hs, mem_union] at hAs
  rcases hAs with hAs | hAs
  · obtain ⟨u, hu, huA⟩ := mem_image.mp hAs
    have hu' := mem_nbrs.mp hu
    have hbv : b ≠ v.2 := fun c => hL.single_not_donor hv A (by rw [c] at hb; exact hb)
    have h3 : ({(b, c), (b, c'), (v.2, u.2)} : Finset (Label × Label)) ⊆ link G v.1 A := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rw [mem_link]
      rcases hp with rfl | rfl | rfl
      · exact e1
      · exact e2
      · rw [← huA]; exact hu'
    have hc3 : ({(b, c), (b, c'), (v.2, u.2)} : Finset (Label × Label)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, fun e => hcc (congrArg Prod.snd e), fun e =>
        hbv (congrArg Prod.fst e),
        fun e => hbv (congrArg Prod.fst e), rfl⟩
    have hle := card_le_card h3
    rcases hL.red.sparse.links v.1 A hne with h | h
    · omega
    · rw [(nine_types hL.red h).1] at hq; exact absurd hq (by norm_num)
  · exact (hL.pad_apart v A hAs).2 b c e1

/-- The charges of the own donor of a root of type 0: none, or those of the only donor in the
row. -/
theorem Layout.Good.ownCh_cases (hL : L.Good) {v : Vertex R} (hv : L.hub v = none)
    (hq : qtype G v.1 = 0) :
    (∀ z, L.ownCh z v = 0) ∨ ∃ (b : Label) (A : R), (v.1, b) ∈ donors G A ∧ b ≠ v.2 ∧
      ∀ z, L.ownCh z v = donorCh (free G z v.1).card (stat G z v) (stat G z (v.1, b)) := by
  by_cases h : ∃ b A, (v.1, b) ∈ donors G A
  · obtain ⟨b, A, hb⟩ := h
    have hbv : b ≠ v.2 := fun c => hL.single_not_donor hv A (by rw [c] at hb; exact hb)
    refine .inr ⟨b, A, hb, hbv, fun z => ?_⟩
    have e : (univ.filter fun a => ∃ A, (v.1, a) ∈ donors G A) = {b} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨B, hB⟩
        exact congrArg Prod.snd (hL.red.one_donor hq hB hb rfl rfl)
      · rintro rfl; exact ⟨A, hb⟩
    unfold Layout.ownCh
    rw [ite_eq_left hq, e, sum_singleton, ite_eq_right hbv]
  · refine .inl fun z => ?_
    push Not at h
    have e : (univ.filter fun a => ∃ A, (v.1, a) ∈ donors G A) = ∅ :=
      filter_eq_empty_iff.mpr fun a _ ⟨A, hA⟩ => h a A hA
    unfold Layout.ownCh
    rw [ite_eq_left hq, e, sum_empty]

/-! ## Roots in a row that receives donors -/

/-- The row of a donor to `A` has no contact with a label of `A` that the donor misses. -/
theorem Layout.Good.donor_only (hL : L.Good) {A : R} {u : Vertex R}
    (hu : u ∈ donors G A) {a b : Label}
    (ha : ¬ G.adj u (A, a)) : ¬ G.adj (A, a) (u.1, b) := by
  intro e
  obtain ⟨c, c', hcc, e1, e2⟩ := exists_two_of_mem_donors hu
  have hac : a ≠ c := fun h => ha (h ▸ e1)
  have hac' : a ≠ c' := fun h => ha (h ▸ e2)
  have h3 : ({c, c', a} : Finset Label) ⊆ (link G A u.1).image Prod.fst := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact mem_image.mpr ⟨(l, u.2), mem_link.mpr (G.symm e1), rfl⟩
    · exact mem_image.mpr ⟨(l, u.2), mem_link.mpr (G.symm e2), rfl⟩
    · exact mem_image.mpr ⟨(l, b), mem_link.mpr e, rfl⟩
  have hc3 : ({c, c', a} : Finset Label).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, hcc, hac.symm, hac'.symm, rfl⟩
  have hle := card_le_card h3
  rcases hL.red.sparse.links A u.1 (G.cross e) with h | h
  · have := (card_image_le (s := link G A u.1) (f := Prod.fst)); omega
  · obtain ⟨a0, a1, a2, b0, b1, b2, _, _, _, -, -, -, -, -, -, hl, -⟩ := h
    have : (link G A u.1).image Prod.fst ⊆ {a0, a1} := by
      rw [hl]; intro l hl; simp only [mem_image, mem_insert, mem_singleton] at hl ⊢
      obtain ⟨p, rfl | rfl | rfl, rfl⟩ := hl <;> simp
    have h1 := card_le_card this
    have h2 := card_le_two (a := a0) (b := a1)
    omega

/-- The row of a donor that misses the root is not in the star of the root. -/
theorem Layout.Good.donor_not_star (hL : L.Good) {v : Vertex R} (hv : L.hub v = none) {u : Vertex R}
    (hu : u ∈ donors G v.1)
    (hm : ¬ G.adj u v) : u.1 ∉ L.star v := by
  intro hs
  have e : L.star v = (nbrs G v).image Prod.fst ∪ L.pad v := by simp only [Layout.star, hv]
  rw [e, mem_union] at hs
  rcases hs with hs | hs
  · obtain ⟨w, hw, hwu⟩ := mem_image.mp hs
    refine hL.donor_only hu (a := v.2) (b := w.2) hm ?_
    rw [← hwu]; exact mem_nbrs.mp hw
  · obtain ⟨c, _, _, e1, _⟩ := exists_two_of_mem_donors hu
    exact (hL.pad_apart v u.1 hs).2 c u.2 (G.symm e1)

section Star
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-- The conflicts of the star are those of the graph between surviving labels. -/
theorem Realizes.tb_nb_iff (h : Realizes G D x S row lab) {i j : ℕ} (hi : i < S.n) (hj : j < S.n)
    (a b : Label) :
    tb (S.nb (4 * i + a.val)) (4 * j + b.val) = true ↔ tb S.P (4 * i + a.val) = true ∧
      tb S.P (4 * j + b.val) = true ∧
      G.adj (row i, lab i a) (row j, lab j b) := by
  have hn := h.n_le
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro e
    obtain ⟨p1, p2, -⟩ := h.G_wf _ (by omega) _ (by omega) e
    exact ⟨p1, p2, (h.adj i hi j hj a b p1 p2).mp e⟩
  · rintro ⟨p1, p2, e⟩
    exact (h.adj i hi j hj a b p1 p2).mpr e

/-- Every neighbour of a label in the star is a label of one of its rows. -/
theorem Realizes.nb_decode (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) (a : Label)
    {u : ℕ} (hu : u < 16)
    (e : tb (S.nb (4 * i + a.val)) u = true) : ∃ j < S.n, ∃ b : Label, u = 4 * j + b.val ∧
      tb S.P (4 * i + a.val) = true ∧ tb S.P u = true ∧
        G.adj (row i, lab i a) (row j, lab j b) := by
  have hn := h.n_le
  have ha := a.isLt
  obtain ⟨p1, p2, -⟩ := h.G_wf _ (by omega) u hu e
  have hj := h.tb_P_div_lt p2
  have hu' : u = 4 * (u / 4) + (⟨u % 4, Nat.mod_lt _ (by norm_num)⟩ : Label).val := by
    simp only; omega
  refine ⟨u / 4, hj, ⟨u % 4, Nat.mod_lt _ (by norm_num)⟩, hu', p1, p2, ?_⟩
  rw [hu'] at e
  exact ((h.tb_nb_iff hi hj a _).mp e).2.2

/-- The number of neighbours of a surviving label in the star, at most the number of its neighbours
in the rows of `D`. -/
theorem Realizes.pop_nb_le (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) (a : Label) {k : ℕ}
    (hk : ((nbrs G (row i, lab i a)).filter fun w => w.1 ∈ D).card ≤ k) :
      pop (S.nb (4 * i + a.val)) ≤ k := by
  rw [pop_eq_card]
  refine le_trans
    (card_le_card_of_injOn (fun u => (row (u / 4), lab (u / 4) ⟨u % 4, Nat.mod_lt _ (by norm_num)⟩))
    ?_ ?_) hk
  · intro u hu
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨j, hj, b, rfl, -, -, e⟩ := h.nb_decode hi a (mem_range.mp hu1) hu2
    have hb := b.isLt
    have e1 : (4 * j + b.val) / 4 = j := by omega
    have e2 : (⟨(4 * j + b.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Label) = b :=
      Fin.ext (by simp only; omega)
    simp only [e1, e2]
    exact mem_filter.mpr ⟨mem_nbrs.mpr e, h.row_mem j hj⟩
  · intro u hu w hw e
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    obtain ⟨j, hj, b, rfl, -⟩ := h.nb_decode hi a (mem_range.mp hu1) hu2
    obtain ⟨k, hk', c, rfl, -⟩ := h.nb_decode hi a (mem_range.mp hw1) hw2
    have hb := b.isLt
    have hc := c.isLt
    have e1 : (4 * j + b.val) / 4 = j := by omega
    have e2 : (⟨(4 * j + b.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Label) = b :=
      Fin.ext (by simp only; omega)
    have e3 : (4 * k + c.val) / 4 = k := by omega
    have e4 : (⟨(4 * k + c.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Label) = c :=
      Fin.ext (by simp only; omega)
    simp only [e1, e2, e3, e4, Prod.mk.injEq] at e
    obtain rfl := h.row_inj j hj k hk' e.1
    rw [(lab j).injective e.2]

/-- If all donors in the rows of `D` to the row `i` are equal to `u`, every other label has at most
one neighbour there. -/
theorem Realizes.pop_row_le (h : Realizes G D x S row lab) {i j : ℕ} (hi : i < S.n)
    (hj : j < S.n) (a : Label)
    (hd : (row j, lab j a) ∉ donors G (row i)) : pop4 (nib (S.nb (4 * j + a.val)) i) ≤ 1 := by
  rw [pop4_nib_eq, card_le_one]
  intro b hb c hc
  by_contra hne
  exact hd (mem_donors_of_two (fun e => hne ((lab i).injective e))
    ((h.tb_nb_iff hj hi a b).mp (mem_filter.mp hb).2).2.2
      ((h.tb_nb_iff hj hi a c).mp (mem_filter.mp hc).2).2.2)

end Star


section Star
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-- The number of selected donors is constant on the fiber if their rows lie outside `D`. -/
theorem hits_const {A : R} (hd : ∀ u ∈ donors G A, u.1 ∉ D) (y y' : Choice ↥D) :
    hitsOn G univ (glue D x y) A = hitsOn G univ (glue D x y') A := by
  unfold hitsOn
  congr 1
  refine filter_congr fun u hu => and_congr_right fun _ => ?_
  unfold Sel
  rw [glue, glue, dite_eq_right (hd u hu), dite_eq_right (hd u hu)]

/-- A dead label has no neighbours in the star. -/
theorem Realizes.nb_dead (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) {a : Label}
    (ha : tb S.P (4 * i + a.val) = false) : S.nb (4 * i + a.val) = 0 := by
  rw [mask_eq_zero_iff (nb_lt S _)]
  intro u hu
  cases e : tb (S.nb (4 * i + a.val)) u
  · rfl
  · obtain ⟨_, _, _, _, p, _⟩ := h.nb_decode hi a hu e
    rw [ha] at p; exact Bool.noConfusion p

end Star

end DegreeTwo.Entropy
