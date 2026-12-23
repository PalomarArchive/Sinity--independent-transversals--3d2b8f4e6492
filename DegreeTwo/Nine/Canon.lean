module

public import DegreeTwo.Nine.Basic
public import DegreeTwo.Nine.Transfer

@[expose] public section

/-!
# The nine-cycle exception with canonical labels: the hand arguments

Throughout `h : NineAt G r s 0 1 2 0 1 2 u v w`: the rows are `A = r` with labels `0, 1, 2, 3`
and `B = s` with labels `4, 5, 6, 7 = (s, 0), (s, 1), (s, 2), (s, 3)`, the link is `04 05 14`
and the cycle is `0 - 4 - 1 - a - 2 - b - 6 - c - 5 - 0` with `a, b, c = u, v, w`.

This file has the facts that need no search: the neighbours of the labels on the cycle, the
double hits received by `A` and `B`, and the arguments of the note that call `link_cases`,
`donor_two_link` or the one-row restriction on other pairs of rows.
-/

noncomputable section
open Classical
namespace DegreeTwo.Nine
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R} {r s : R} {u v w : Vertex R}

/-! ## Small helpers -/

private theorem label_cases (a : Label) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a; decide

private theorem nb_of_two {x y1 y2 : Vertex R} (h1 : G.adj x y1) (h2 : G.adj x y2) (hne : y1 ≠ y2)
    (y : Vertex R) : G.adj x y ↔ y = y1 ∨ y = y2 :=
  ⟨nbr_cases G h1 h2 hne, by rintro (rfl | rfl) <;> assumption⟩

omit [Fintype R] in
/-- A vertex whose neighbours are `p` (outside row `t`) and `q` hits at most one label of `t`. -/
private theorem only_one {y p q : Vertex R} {t : R}
    (hy : ∀ z, G.adj y z → z = p ∨ z = q) (hp : p.1 ≠ t) {a a' : Label}
    (ha : G.adj y (t, a)) (ha' : G.adj y (t, a')) : a = a' := by
  have key : ∀ b, G.adj y (t, b) → b = q.2 := by
    intro b hb
    rcases hy _ hb with e | e
    · exact absurd (congrArg Prod.fst e).symm hp
    · exact congrArg Prod.snd e
  rw [key a ha, key a' ha']

private theorem inE_mono {E E' : List (ℕ × ℕ)} (hs : ∀ e ∈ E, e ∈ E') {a b : ℕ}
    (h : inE E a b = true) : inE E' a b = true := by
  unfold inE at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨e, he, hp⟩ := h
  exact ⟨e, hs e he, hp⟩

private theorem inE_comm' (E : List (ℕ × ℕ)) (a b : ℕ) : inE E a b = inE E b a := by
  unfold inE
  congr 1
  funext e
  exact Bool.or_comm _ _

private theorem fst_mem_of_link {a0 a1 b0 b1 : Label} {p : Label × Label}
    (hp : p ∈ ({(a0, b0), (a0, b1), (a1, b0)} : Finset (Label × Label))) : p.1 = a0 ∨ p.1 = a1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype R] in
private theorem link_three {t : R} {p q x : Label × Label} (hpq : p ≠ q) (hpx : p ≠ x)
    (hqx : q ≠ x) (hp : p ∈ link G r t) (hq : q ∈ link G r t) (hx : x ∈ link G r t) :
    ¬ (link G r t).card ≤ 2 := by
  intro hc
  have hsub : ({p, q, x} : Finset (Label × Label)) ⊆ link G r t := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have h3 : ({p, q, x} : Finset (Label × Label)).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, x, hpq, hpx, hqx, rfl⟩
  have := Finset.card_le_card hsub
  omega

private theorem three_not_two {a0 a1 : Label} (h1 : (1 : Label) = a0 ∨ (1 : Label) = a1)
    (h2 : (2 : Label) = a0 ∨ (2 : Label) = a1) (h3 : (3 : Label) = a0 ∨
      (3 : Label) = a1) : False := by
  revert h1 h2 h3
  revert a0 a1
  decide

private theorem fin4_cover (a a' x y z : Label) (hne : a ≠ a') (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : a = x ∨ a = y ∨ a = z ∨ a' = x ∨ a' = y ∨ a' = z := by
  have := a.isLt; have := a'.isLt; have := x.isLt; have := y.isLt; have := z.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

/-! ## The cycle -/

omit [Fintype R] in
theorem canon_rs (h : NineAt G r s 0 1 2 0 1 2 u v w) : r ≠ s := by
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := id h
  have hm : ((0 : Label), (0 : Label)) ∈ link G r s := by
    rw [hl]; simp
  rw [mem_link] at hm
  exact G.cross hm

omit [Fintype R] in
theorem canon_swap (h : NineAt G r s 0 1 2 0 1 2 u v w) : NineAt G s r 0 1 2 0 1 2 w v u :=
  NineAt.swap h

omit [Fintype R] in
/-- Conflicts between the two rows. -/
theorem canon_link (h : NineAt G r s 0 1 2 0 1 2 u v w) (a b : Label) :
    G.adj (r, a) (s, b) ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := id h
  have := Finset.ext_iff.mp hl (a, b)
  rw [mem_link] at this
  rw [this]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

omit [Fintype R] in
theorem canon_describes (h : NineAt G r s 0 1 2 0 1 2 u v w) :
    Describes G 2 (rows2 r s) path3 := by
  have key : ∀ a b : Label, G.adj (r, a) (s, b) ↔ inE path3 a.val (b.val + 4) = true := by
    intro a b
    rw [canon_link h]
    rcases label_cases a with rfl | rfl | rfl | rfl <;>
      rcases label_cases b with rfl | rfl | rfl | rfl <;> decide
  intro a b ha hb
  by_cases ha4 : a < 4 <;> by_cases hb4 : b < 4
  · rw [lab_rows2_lt4 r s ha4, lab_rows2_lt4 r s hb4]
    have : inE path3 a b = false := by
      interval_cases a <;> interval_cases b <;> rfl
    rw [this]
    exact ⟨fun e => absurd e Bool.false_ne_true, fun hadj => (G.cross hadj rfl).elim⟩
  · rw [lab_rows2_lt4 r s ha4, lab_rows2_ge4 r s (by omega) hb, key]
    show inE path3 a b = true ↔ inE path3 a (b - 4 + 4) = true
    rw [Nat.sub_add_cancel (by omega)]
  · rw [lab_rows2_ge4 r s (by omega) ha, lab_rows2_lt4 r s hb4, inE_comm']
    constructor
    · intro e
      exact G.symm ((key _ _).2 (by
        show inE path3 b (a - 4 + 4) = true
        rw [Nat.sub_add_cancel (by omega)]; exact e))
    · intro hadj
      have e := (key _ _).1 (G.symm hadj)
      change inE path3 b (a - 4 + 4) = true at e
      rwa [Nat.sub_add_cancel (by omega)] at e
  · rw [lab_rows2_ge4 r s (by omega) ha, lab_rows2_ge4 r s (by omega) hb]
    have : inE path3 a b = false := by
      have ha' : 4 ≤ a := by omega
      have hb' : 4 ≤ b := by omega
      interval_cases a <;> interval_cases b <;> rfl
    rw [this]
    exact ⟨fun e => absurd e Bool.false_ne_true, fun hadj => (G.cross hadj rfl).elim⟩

omit [Fintype R] in
private theorem ne_snd {t : R} {a b : Label} (hab : a ≠ b) : ((t, a) : Vertex R) ≠ (t, b) :=
  fun e => hab (congrArg Prod.snd e)

/-- The neighbours of the labels on the cycle. -/
theorem nb_r0 (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj (r, 0) y ↔ y = (s, 0) ∨ y = (s, 1) :=
  nb_of_two ((canon_link h 0 0).2 (Or.inl ⟨rfl, rfl⟩))
    ((canon_link h 0 1).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (ne_snd (by decide)) y
theorem nb_r1 (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj (r, 1) y ↔ y = (s, 0) ∨ y = u := by
  obtain ⟨-, -, -, -, -, -, -, -, hus, -, -, -, -, -, -, -, h1u, -⟩ := id h
  exact nb_of_two ((canon_link h 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))) h1u
    (fun e => hus (congrArg Prod.fst e).symm) y
theorem nb_r2 (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj (r, 2) y ↔ y = u ∨ y = v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, huv, -, -, -, hu2, h2v, -⟩ := id h
  exact nb_of_two (G.symm hu2) h2v huv y
theorem nb_s0 (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj (s, 0) y ↔ y = (r, 0) ∨ y = (r, 1) :=
  nb_of_two (G.symm ((canon_link h 0 0).2 (Or.inl ⟨rfl, rfl⟩)))
    (G.symm ((canon_link h 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (ne_snd (by decide)) y
theorem nb_s1 (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj (s, 1) y ↔ y = (r, 0) ∨ y = w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwr, -, -, -, -, -, -, -, -, -, hw5⟩ := id h
  exact nb_of_two (G.symm ((canon_link h 0 1).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (G.symm hw5)
    (fun e => hwr (congrArg Prod.fst e).symm) y
theorem nb_s2 (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj (s, 2) y ↔ y = v ∨ y = w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hvw, -, -, -, -, hv6, h6w, -⟩ := id h
  exact nb_of_two (G.symm hv6) h6w hvw y
theorem nb_u (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj u y ↔ y = (r, 1) ∨ y = (r, 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1u, hu2, -⟩ := id h
  exact nb_of_two (G.symm h1u) hu2 (ne_snd (by decide)) y
theorem nb_v (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj v y ↔ y = (r, 2) ∨ y = (s, 2) := by
  have hrs := canon_rs h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2v, hv6, -⟩ := id h
  exact nb_of_two (G.symm h2v) hv6 (fun e => hrs (congrArg Prod.fst e)) y
theorem nb_w (h : NineAt G r s 0 1 2 0 1 2 u v w) (y : Vertex R) :
    G.adj w y ↔ y = (s, 2) ∨ y = (s, 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h6w, hw5⟩ := id h
  exact nb_of_two (G.symm h6w) hw5 (ne_snd (by decide)) y

omit [Fintype R] in
/-- A neighbour of the label `3` lies outside both rows. -/
theorem nb_r3_out (h : NineAt G r s 0 1 2 0 1 2 u v w) {y : Vertex R} (hy : G.adj (r, 3) y) :
    y.1 ≠ r ∧ y.1 ≠ s := by
  refine ⟨fun e => G.cross hy e.symm, fun e => ?_⟩
  obtain ⟨y1, y2⟩ := y
  change y1 = s at e
  subst e
  rcases (canon_link h 3 y2).1 hy with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ <;> exact absurd h3 (by decide)

omit [Fintype R] in
/-- A neighbour of the label `7` lies outside both rows. -/
theorem nb_s3_out (h : NineAt G r s 0 1 2 0 1 2 u v w) {y : Vertex R} (hy : G.adj (s, 3) y) :
    y.1 ≠ r ∧ y.1 ≠ s := by
  refine ⟨fun e => ?_, fun e => G.cross hy e.symm⟩
  obtain ⟨y1, y2⟩ := y
  change y1 = r at e
  subst e
  rcases (canon_link h y2 3).1 (G.symm hy) with ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨-, h3⟩ <;>
    exact absurd h3 (by decide)

omit [Fintype R] in
/-- With a third row `t`: the conflicts inside the first two rows are those of `must`, if `must`
contains the path `04 05 14`. -/
theorem canon_low (h : NineAt G r s 0 1 2 0 1 2 u v w) (t : R) {must : List (ℕ × ℕ)}
    (hsub : ∀ e ∈ path3, e ∈ must) :
    ∀ a b, a < 8 → b < 8 → G.adj (lab (rows3 r s t) a) (lab (rows3 r s t) b) →
      inE must a b = true := by
  intro a b ha hb hadj
  rw [lab_rows3_lt8 r s t ha, lab_rows3_lt8 r s t hb] at hadj
  exact inE_mono hsub ((canon_describes h a b ha hb).2 hadj)

/-! ## Double hits received by `A` and `B` -/

theorem donorsA (h : NineAt G r s 0 1 2 0 1 2 u v w) : donors G r = {(s, 0), u} := by
  have hrs := canon_rs h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwr, -, -, -, -, h1u, hu2, -⟩ := id h
  ext y
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨a, a', hne, ha, ha'⟩ := exists_two_of_mem_donors hy
    have key : ∀ c : Label, c ≠ 3 → G.adj y (r, c) → y = (s, 0) ∨ y = (s, 1) ∨ y = u ∨ y = v := by
      intro c hc hyc
      have hy' := G.symm hyc
      rcases label_cases c with rfl | rfl | rfl | rfl
      · rcases (nb_r0 h y).1 hy' with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · rcases (nb_r1 h y).1 hy' with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inl e))
      · rcases (nb_r2 h y).1 hy' with e | e
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr e))
      · exact absurd rfl hc
    obtain ⟨c, hc3, hcy⟩ : ∃ c, c ≠ 3 ∧ G.adj y (r, c) := by
      by_cases h3 : a = 3
      · exact ⟨a', fun e => hne (h3.trans e.symm), ha'⟩
      · exact ⟨a, h3, ha⟩
    rcases key c hc3 hcy with e | e | e | e
    · exact Or.inl e
    · subst e
      exact absurd (only_one (p := w) (q := (r, 0)) (fun z hz => ((nb_s1 h z).1 hz).symm)
        hwr ha ha') hne
    · exact Or.inr e
    · subst e
      exact absurd (only_one (p := (s, 2)) (q := (r, 2)) (fun z hz => ((nb_v h z).1 hz).symm)
        (fun e => hrs e.symm) ha ha') hne
  · rintro (rfl | rfl)
    · exact mem_donors_of_two (a := 0) (a' := 1) (by decide)
        (G.symm ((canon_link h 0 0).2 (Or.inl ⟨rfl, rfl⟩)))
        (G.symm ((canon_link h 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact mem_donors_of_two (a := 1) (a' := 2) (by decide) (G.symm h1u) hu2

theorem donorsA_card (h : NineAt G r s 0 1 2 0 1 2 u v w) : (donors G r).card = 2 := by
  rw [donorsA h]
  obtain ⟨-, -, -, -, -, -, -, -, hus, -⟩ := id h
  exact Finset.card_pair_eq_two_iff.mpr (fun e => hus (congrArg Prod.fst e).symm)

theorem donorsB_card (h : NineAt G r s 0 1 2 0 1 2 u v w) : (donors G s).card = 2 :=
  donorsA_card (canon_swap h)

/-- In the together case the third row receives the double hits of `2` and `6` only. -/
theorem donorsC_card (h : NineAt G r s 0 1 2 0 1 2 u v w) (huv : u.1 = v.1) (hvw : v.1 = w.1) :
    (donors G u.1).card = 2 := by
  have hrs := canon_rs h
  obtain ⟨-, -, -, -, -, -, -, hur, hus, -, -, -, -, huv', hvw', huw', h1u, hu2, h2v,
    hv6, h6w, hw5⟩ :=
    id h
  have ev : ((u.1, v.2) : Vertex R) = v := Prod.ext huv rfl
  have ew : ((u.1, w.2) : Vertex R) = w := Prod.ext (huv.trans hvw) rfl
  have hD : donors G u.1 = {(r, 2), (s, 2)} := by
    ext y
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨a, a', hne, ha, ha'⟩ := exists_two_of_mem_donors hy
      have d1 : u.2 ≠ v.2 := fun e => huv' (Prod.ext huv e)
      have d2 : u.2 ≠ w.2 := fun e => huw' (Prod.ext (huv.trans hvw) e)
      have d3 : v.2 ≠ w.2 := fun e => hvw' (Prod.ext hvw e)
      have key : ∀ c : Label, (c = u.2 ∨ c = v.2 ∨ c = w.2) → G.adj y (u.1, c) →
          y = (r, 1) ∨ y = (r, 2) ∨ y = (s, 1) ∨ y = (s, 2) := by
        intro c hc hyc
        rcases hc with rfl | rfl | rfl
        · rcases (nb_u h y).1 (G.symm hyc) with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · rw [ev] at hyc
          rcases (nb_v h y).1 (G.symm hyc) with e | e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inr e))
        · rw [ew] at hyc
          rcases (nb_w h y).1 (G.symm hyc) with e | e
          · exact Or.inr (Or.inr (Or.inr e))
          · exact Or.inr (Or.inr (Or.inl e))
      have hy4 : y = (r, 1) ∨ y = (r, 2) ∨ y = (s, 1) ∨ y = (s, 2) := by
        rcases fin4_cover a a' u.2 v.2 w.2 hne d1 d2 d3 with e | e | e | e | e | e
        · exact key a (Or.inl e) ha
        · exact key a (Or.inr (Or.inl e)) ha
        · exact key a (Or.inr (Or.inr e)) ha
        · exact key a' (Or.inl e) ha'
        · exact key a' (Or.inr (Or.inl e)) ha'
        · exact key a' (Or.inr (Or.inr e)) ha'
      rcases hy4 with e | e | e | e
      · subst e
        exact absurd (only_one (p := (s, 0)) (q := u) (t := u.1) (fun z hz => (nb_r1 h z).1 hz)
          (fun e => hus e.symm) ha ha') hne
      · exact Or.inl e
      · subst e
        exact absurd (only_one (p := (r, 0)) (q := w) (t := u.1) (fun z hz => (nb_s1 h z).1 hz)
          (fun e => hur e.symm) ha ha') hne
      · exact Or.inr e
    · rintro (rfl | rfl)
      · have d1 : u.2 ≠ v.2 := fun e => huv' (Prod.ext huv e)
        refine mem_donors_of_two d1 (G.symm hu2) ?_
        rw [ev]; exact h2v
      · have d3 : v.2 ≠ w.2 := fun e => hvw' (Prod.ext hvw e)
        refine mem_donors_of_two d3 ?_ ?_
        · rw [ev]; exact G.symm hv6
        · rw [ew]; exact h6w
  rw [hD]
  exact Finset.card_pair_eq_two_iff.mpr (fun e => hrs (congrArg Prod.fst e))

/-! ## Which of the rows of `a, b, c` coincide -/

/-- If `a` and `b` share a row, the path `1 - a - 2 - b` is a three-edge link; its nine-cycle
continuation from `b` is `b - 6 - c`, so `c` lies in that row (`link_cases` for `r` and the row
of `a`). -/
theorem c_with_ab (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (huv : u.1 = v.1) :
    w.1 = v.1 := by
  obtain ⟨-, -, -, -, -, -, -, hur, hus, -, -, -, -, huv', -, -, h1u, hu2, h2v, -⟩ := id h
  have d1 : u.2 ≠ v.2 := fun e => huv' (Prod.ext huv e)
  have m1 : ((1 : Label), u.2) ∈ link G r u.1 := by rw [mem_link]; exact h1u
  have m2 : ((2 : Label), u.2) ∈ link G r u.1 := by rw [mem_link]; exact G.symm hu2
  have m3 : ((2 : Label), v.2) ∈ link G r u.1 := by
    rw [mem_link]; show G.adj (r, 2) (u.1, v.2)
    rw [show ((u.1, v.2) : Vertex R) = v from Prod.ext huv rfl]; exact h2v
  rcases link_cases hmin (Ne.symm hur) with hc | hnc
  · exact absurd hc (link_three
      (fun e => absurd (congrArg Prod.fst e : (1 : Label) = 2) (by decide))
      (fun e => absurd (congrArg Prod.fst e : (1 : Label) = 2) (by decide))
      (fun e => d1 (Prod.mk.inj e).2) m1 m2 m3)
  obtain ⟨a0, a1, a2, b0, b1, b2, u', v', w', h01, h20, h21, hb01, -, -, hl', hu'r,
    hu't, -, -, -, -,
    hu'v', -, -, h1u', hu'2, h2v', hv'6, -, -⟩ := hnc
  -- the label `1` of `r` has only one neighbour in the row of `u`
  have hnb1 : ∀ c : Label, G.adj (r, 1) (u.1, c) → c = u.2 := by
    intro c hc
    rcases (nb_r1 h _).1 hc with e | e
    · exact absurd (congrArg Prod.fst e) hus
    · exact congrArg Prod.snd e
  have ha0 : a0 ≠ 1 := by
    intro e
    have e0 : (a0, b0) ∈ link G r u.1 := by rw [hl']; simp
    have e1 : (a0, b1) ∈ link G r u.1 := by rw [hl']; simp
    rw [mem_link, e] at e0 e1
    exact hb01 ((hnb1 _ e0).trans (hnb1 _ e1).symm)
  have ha1 : a1 = 1 := by
    rw [hl'] at m1
    rcases fst_mem_of_link m1 with e | e
    · exact absurd e.symm ha0
    · exact e.symm
  subst ha1
  have hu' : u' = (s, 0) := by
    rcases (nb_r1 h u').1 h1u' with e | e
    · exact e
    · exact absurd (congrArg Prod.fst e) hu't
  subst hu'
  have ha2 : a2 = 0 := by
    rcases (nb_s0 h _).1 hu'2 with e | e
    · exact congrArg Prod.snd e
    · exact absurd (congrArg Prod.snd e) h21
  subst ha2
  have hv' : v' = (s, 1) := by
    rcases (nb_r0 h v').1 h2v' with e | e
    · exact absurd e.symm hu'v'
    · exact e
  subst hv'
  rcases (nb_s1 h _).1 hv'6 with e | e
  · exact absurd (congrArg Prod.fst e) hur
  · exact (congrArg Prod.fst e).symm.trans huv

/-- The reflection of `c_with_ab`. -/
theorem a_with_bc (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (hvw : v.1 = w.1) :
    u.1 = v.1 :=
  c_with_ab hmin (canon_swap h) hvw.symm

/-! ## Contacts excluded by `link_cases` and `donor_two_link` -/

/-- The label `3` does not meet the row of `a` when `b` is elsewhere: the link would contain
the path `1 - a - 2` and a disjoint edge. -/
theorem three_rowA (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (_huv : u.1 ≠ v.1)
    {y : Vertex R} (hy : y.1 = u.1) : ¬ G.adj (r, 3) y := by
  intro h3
  obtain ⟨-, -, -, -, -, -, -, hur, -, -, -, -, -, -, -, -, h1u, hu2, -⟩ := id h
  have m1 : ((1 : Label), u.2) ∈ link G r u.1 := by rw [mem_link]; exact h1u
  have m2 : ((2 : Label), u.2) ∈ link G r u.1 := by rw [mem_link]; exact G.symm hu2
  have m3 : ((3 : Label), y.2) ∈ link G r u.1 := by
    rw [mem_link]; show G.adj (r, 3) (u.1, y.2); rw [← hy]; exact h3
  rcases link_cases hmin (Ne.symm hur) with hc | hnc
  · exact absurd hc (link_three
      (fun e => absurd (congrArg Prod.fst e : (1 : Label) = 2) (by decide))
      (fun e => absurd (congrArg Prod.fst e : (1 : Label) = 3) (by decide))
      (fun e => absurd (congrArg Prod.fst e : (2 : Label) = 3) (by decide)) m1 m2 m3)
  obtain ⟨a0, a1, _, b0, b1, _, _, _, _, -, -, -, -, -, -, hl', -⟩ := hnc
  rw [hl'] at m1 m2 m3
  exact three_not_two (fst_mem_of_link m1) (fst_mem_of_link m2) (fst_mem_of_link m3)

/-- The label `7` has at most one conflict with the row of `a` when `b`, `c` are elsewhere:
otherwise `B` would give a double hit on a two-edge link while receiving one from `0`. -/
theorem seven_rowA (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (huv : u.1 ≠ v.1)
    (huw : u.1 ≠ w.1) {y y' : Vertex R} (hy : y.1 = u.1) (hy' : y'.1 = u.1)
    (h1 : G.adj (s, 3) y) (h2 : G.adj (s, 3) y') : y = y' := by
  by_contra hne
  obtain ⟨-, -, -, -, -, -, -, hur, hus, -⟩ := id h
  have hne2 : y.2 ≠ y'.2 := fun e => hne (Prod.ext (hy.trans hy'.symm) e)
  have hl : ∀ a b, G.adj (s, a) (u.1, b) ↔ a = 3 ∧ (b = y.2 ∨ b = y'.2) := by
    intro a b
    constructor
    · intro hab
      rcases label_cases a with rfl | rfl | rfl | rfl
      · rcases (nb_s0 h _).1 hab with e | e <;> exact absurd (congrArg Prod.fst e) hur
      · rcases (nb_s1 h _).1 hab with e | e
        · exact absurd (congrArg Prod.fst e) hur
        · exact absurd (congrArg Prod.fst e) huw
      · rcases (nb_s2 h _).1 hab with e | e
        · exact absurd (congrArg Prod.fst e) huv
        · exact absurd (congrArg Prod.fst e) huw
      · refine ⟨rfl, ?_⟩
        rcases nbr_cases G h1 h2 hne hab with e | e
        · exact Or.inl (congrArg Prod.snd e)
        · exact Or.inr (congrArg Prod.snd e)
    · rintro ⟨rfl, rfl | rfl⟩
      · rw [show ((u.1, y.2) : Vertex R) = y from Prod.ext hy.symm rfl]; exact h1
      · rw [show ((u.1, y'.2) : Vertex R) = y' from Prod.ext hy'.symm rfl]; exact h2
  have hD := donor_two_link hmin (fun e => hus e.symm) 3 y.2 y'.2 hne2 hl
  have hc := donorsB_card h
  rw [hD] at hc
  simp at hc

/-- The row of `a` receives no double hit when `b` is elsewhere, by its two-edge link with `A`. -/
theorem noDonor_rowA (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (huv : u.1 ≠ v.1) :
    donors G u.1 = ∅ := by
  obtain ⟨-, -, -, -, -, -, -, hur, hus, -, -, -, -, -, -, -, h1u, hu2, -⟩ := id h
  have hl : ∀ a b, G.adj (u.1, a) (r, b) ↔ a = u.2 ∧ (b = 1 ∨ b = 2) := by
    intro a b
    constructor
    · intro hab
      have hba := G.symm hab
      rcases label_cases b with rfl | rfl | rfl | rfl
      · rcases (nb_r0 h _).1 hba with e | e <;> exact absurd (congrArg Prod.fst e) hus
      · rcases (nb_r1 h _).1 hba with e | e
        · exact absurd (congrArg Prod.fst e) hus
        · exact ⟨congrArg Prod.snd e, Or.inl rfl⟩
      · rcases (nb_r2 h _).1 hba with e | e
        · exact ⟨congrArg Prod.snd e, Or.inr rfl⟩
        · exact absurd (congrArg Prod.fst e) huv
      · exact absurd hba (three_rowA hmin h huv (y := (u.1, a)) rfl)
    · rintro ⟨rfl, rfl | rfl⟩
      · exact G.symm h1u
      · exact hu2
  exact donor_two_link hmin hur u.2 1 2 (by decide) hl

/-- The label `3` has no second conflict with the row of a neighbour `z` when `a`, `b` are
elsewhere: `A` would give a double hit on a two-edge link while receiving one from `4`. -/
theorem three_rowZ (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) {z y : Vertex R}
    (hz : G.adj (r, 3) z) (hu : z.1 ≠ u.1) (hv : z.1 ≠ v.1) (hy : y.1 = z.1)
    (h3 : G.adj (r, 3) y) : y = z := by
  by_contra hne
  obtain ⟨hzr, hzs⟩ := nb_r3_out h hz
  have hne2 : z.2 ≠ y.2 := fun e => hne (Prod.ext hy e.symm)
  have hl : ∀ a b, G.adj (r, a) (z.1, b) ↔ a = 3 ∧ (b = z.2 ∨ b = y.2) := by
    intro a b
    constructor
    · intro hab
      rcases label_cases a with rfl | rfl | rfl | rfl
      · rcases (nb_r0 h _).1 hab with e | e <;> exact absurd (congrArg Prod.fst e) hzs
      · rcases (nb_r1 h _).1 hab with e | e
        · exact absurd (congrArg Prod.fst e) hzs
        · exact absurd (congrArg Prod.fst e) hu
      · rcases (nb_r2 h _).1 hab with e | e
        · exact absurd (congrArg Prod.fst e) hu
        · exact absurd (congrArg Prod.fst e) hv
      · refine ⟨rfl, ?_⟩
        rcases nbr_cases G hz h3 (Ne.symm hne) hab with e | e
        · exact Or.inl (congrArg Prod.snd e)
        · exact Or.inr (congrArg Prod.snd e)
    · rintro ⟨rfl, rfl | rfl⟩
      · exact hz
      · rw [show ((z.1, y.2) : Vertex R) = y from Prod.ext hy.symm rfl]; exact h3
  have hD := donor_two_link hmin (fun e => hzr e.symm) 3 z.2 y.2 hne2 hl
  have hc := donorsA_card h
  rw [hD] at hc
  simp at hc

/-- The reflection of `three_rowZ`. -/
theorem seven_rowZ (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) {z y : Vertex R}
    (hz : G.adj (s, 3) z) (hv : z.1 ≠ v.1) (hw : z.1 ≠ w.1) (hy : y.1 = z.1)
    (h7 : G.adj (s, 3) y) : y = z :=
  three_rowZ hmin (canon_swap h) hz hw hv hy h7

/-- Two common neighbours of `3` and `7` lie in different rows. -/
theorem common_apart (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) {z z' : Vertex R}
    (h1 : G.adj (r, 3) z) (h2 : G.adj (s, 3) z) (h3 : G.adj (r, 3) z') (h4 : G.adj (s, 3) z')
    (hne : z ≠ z') : z.1 ≠ z'.1 :=
  rows_ne_of_shared hmin (fun e => canon_rs h (congrArg Prod.fst e)) hne h1 h3 h2 h4

end DegreeTwo.Nine
