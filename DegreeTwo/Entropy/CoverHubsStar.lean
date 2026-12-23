module

public import DegreeTwo.Entropy.CoverHubsNet
public import DegreeTwo.Entropy.CoverHubsTab

@[expose] public section

/-!
# The stars of the hubs of type 2, roles 1 and 2

`Realizes.of_rows` builds a realization of an explicit star with three rows from its surviving
labels and its conflicts. `hub_role1` and `hub_role2` place the separate and the folded nine-cycle
in `center1Star` and `center2Star`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-- The inequality of the group of `A` over the completions of one outside choice; `d` is the number
of roots. -/
def HubFiber (L : Layout G) (A : R) (d : ℕ) (x : Choice ↥((L.hubRows A)ᶜ)) : Prop :=
  GROUP * RR * ((d * (fiber G (L.hubRows A) x).card : ℕ) : ℤ) ≤ 4 * ∑ y ∈ fiber G (L.hubRows A) x,
    L.hubScore (glue _ x y) A

/-! ## Three rows -/

/-- The rows of a star with three rows. -/
def row3 (A B C : R) : ℕ → R | 0 => A | 1 => B | _ => C

/-- The numberings of the labels in the three rows. -/
def lab3 (a b c : Equiv.Perm Label) : ℕ → Equiv.Perm Label | 0 => a | 1 => b | _ => c

/-- `w` is selected by the outside choice. -/
def Ow {D : Finset R} (x : Choice ↥(Dᶜ)) (w : Vertex R) : Prop := ∃ h : w.1 ∉ D,
    x ⟨w.1, mem_compl.mpr h⟩ = w.2

theorem alive_ow {D : Finset R} {x : Choice ↥(Dᶜ)} {v : Vertex R} :
    (∀ r : ↥(Dᶜ), ¬ G.adj v (r.1, x r)) ↔ ∀ w, G.adj v w → ¬ Ow x w := by
  constructor
  · rintro h ⟨r, a⟩ e ⟨hr, ha⟩
    refine h ⟨r, mem_compl.mpr hr⟩ ?_
    rw [ha]; exact e
  · intro h r e
    exact h _ e ⟨mem_compl.mp r.2, rfl⟩

theorem not_ow {D : Finset R} {x : Choice ↥(Dᶜ)} {w : Vertex R} (h : w.1 ∈ D) : ¬ Ow x w :=
  fun ⟨h', _⟩ => h' h

theorem sel_ow {D : Finset R} {x : Choice ↥(Dᶜ)} {y : Choice ↥D} {w : Vertex R} (h : w.1 ∉ D) :
    Sel (glue D x y) w ↔ Ow x w := by
  unfold Sel Ow
  rw [glue, dite_eq_right h]
  exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩

/-- A proposition as a number. -/
theorem bit_of (p : Prop) : ∃ a < 2, (a = 1 ↔ p) := by
  by_cases h : p
  · exact ⟨1, by norm_num, iff_of_true rfl h⟩
  · exact ⟨0, by norm_num, iff_of_false (by norm_num) h⟩

/-- The two neighbours of a label with two neighbours. -/
theorem nbr_iff {v w1 w2 : Vertex R} (e1 : G.adj v w1) (e2 : G.adj v w2) (hne : w1 ≠ w2)
    (w : Vertex R) :
    G.adj v w ↔ w = w1 ∨ w = w2 :=
  ⟨nbr_cases G e1 e2 hne, by rintro (rfl | rfl) <;> assumption⟩

theorem sat_alive {D : Finset R} (x : Choice ↥(Dᶜ)) {v w1 w2 : Vertex R} (h : ∀ w, G.adj v w ↔
    w = w1 ∨ w = w2)
    (h1 : w1.1 ∈ D) (h2 : w2.1 ∈ D) : ∀ r : ↥(Dᶜ), ¬ G.adj v (r.1, x r) :=
  alive_ow.mpr fun w e => by rcases (h w).mp e with rfl | rfl <;> exact not_ow ‹_›

theorem label_cases : ∀ a : Label, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

theorem Realizes.of_rows {A B C : R} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) {D : Finset R}
    (hD : D = {A, B, C})
    (x : Choice ↥(Dᶜ)) {S : Star} (ok : OkStar S) (e0 e1 e2 : Equiv.Perm Label)
    (al0 : ∀ a : Label, tb S.P a.val = true ↔ ∀ r : ↥(Dᶜ), ¬ G.adj (A, e0 a) (r.1, x r))
    (al1 : ∀ a : Label, tb S.P (4 + a.val) = true ↔ ∀ r : ↥(Dᶜ), ¬ G.adj (B, e1 a) (r.1, x r))
    (al2 : ∀ a : Label, tb S.P (8 + a.val) = true ↔ ∀ r : ↥(Dᶜ), ¬ G.adj (C, e2 a) (r.1, x r))
    (ad01 : ∀ a b : Label, tb S.P a.val = true → tb S.P (4 + b.val) = true →
      (tb (S.nb a.val) (4 + b.val) = true ↔ G.adj (A, e0 a) (B, e1 b)))
    (ad02 : ∀ a b : Label, tb S.P a.val = true → tb S.P (8 + b.val) = true →
      (tb (S.nb a.val) (8 + b.val) = true ↔ G.adj (A, e0 a) (C, e2 b)))
    (ad12 : ∀ a b : Label, tb S.P (4 + a.val) = true → tb S.P (8 + b.val) = true →
      (tb (S.nb (4 + a.val)) (8 + b.val) = true ↔ G.adj (B, e1 a) (C, e2 b))) :
    Realizes G D x S (row3 A B C) (lab3 e0 e1 e2) := by
  obtain ⟨hn, hP, hG⟩ := ok
  have sy : ∀ u w, G.adj u w ↔ G.adj w u := fun u w => ⟨fun h => G.symm h, fun h => G.symm h⟩
  have z0 : ∀ a : ℕ, 4 * 0 + a = a := fun a => by omega
  have z1 : ∀ a : ℕ, 4 * 1 + a = 4 + a := fun a => by omega
  have z2 : ∀ a : ℕ, 4 * 2 + a = 8 + a := fun a => by omega
  have same : ∀ i < 3, ∀ a b : Label, tb (S.nb (4 * i + a.val)) (4 * i + b.val) = true → False :=
    fun i hi a b e => by
    have ha := a.isLt; have hb := b.isLt
    have := ((hG (4 * i + a.val) (by omega) (4 * i + b.val) (by omega)).2 e).2.2
    omega
  exact
    { n_le := by omega
      P_lt := hP.trans (by norm_num)
      G_wf := fun u hu w hw e => (hG u hu w hw).2 e
      row_inj := fun i hi j hj e => by
        rw [hn] at hi hj
        interval_cases i <;> interval_cases j <;> first | rfl | exact absurd e ‹_› |
          exact absurd e.symm ‹_›
      row_mem := fun i hi => by
        rw [hn] at hi; rw [hD]
        interval_cases i <;> simp [row3]
      card_D := by rw [hD, hn]; exact card_eq_three.mpr ⟨A, B, C, hAB, hAC, hBC, rfl⟩
      P_hi := fun i h1 h2 => by
        obtain rfl : i = 3 := by omega
        refine (mask_eq_zero_iff (n := 4) (nib_lt _ _)).mpr fun v hv => ?_
        rw [tb_nib hv]
        exact tb_of_ge hP (by omega)
      alive := fun i hi a => by
        rw [hn] at hi
        interval_cases i
        · rw [z0]; exact al0 a
        · exact al1 a
        · exact al2 a
      adj := fun i hi j hj a b p1 p2 => by
        rw [hn] at hi hj
        have ha := a.isLt; have hb := b.isLt
        have hs := (hG (4 * i + a.val) (by omega) (4 * j + b.val) (by omega)).1
        interval_cases i <;> interval_cases j
        · exact ⟨fun e => (same 0 (by omega) a b e).elim, fun e => (G.cross e rfl).elim⟩
        · rw [z0] at p1 ⊢; exact ad01 a b p1 p2
        · rw [z0] at p1 ⊢; exact ad02 a b p1 p2
        · rw [hs]; rw [z0] at p2 ⊢; exact (ad01 b a p2 p1).trans (sy _ _)
        · exact ⟨fun e => (same 1 (by omega) a b e).elim, fun e => (G.cross e rfl).elim⟩
        · exact ad12 a b p1 p2
        · rw [hs]; rw [z0] at p2 ⊢; exact (ad02 b a p2 p1).trans (sy _ _)
        · rw [hs]; exact (ad12 b a p2 p1).trans (sy _ _)
        · exact ⟨fun e => (same 2 (by omega) a b e).elim, fun e => (G.cross e rfl).elim⟩ }

/-- A permutation that starts with a given list. -/
theorem exists_perm_list (l : List Label) (hl : l.Nodup) : ∃ e : Equiv.Perm Label,
    (∀ (i : ℕ) (h : i < l.length) (h4 : i < 4), e ⟨i, h4⟩ = l[i]) ∧ ∀ a, e a ∈ l ↔
      a.val < l.length := by
  let m := l ++ (univ.filter fun a => a ∉ l).toList
  have hm : m.Nodup := List.nodup_append'.mpr ⟨hl, nodup_toList _, fun a h1 h2 =>
    (mem_filter.mp (mem_toList.mp h2)).2 h1⟩
  have hall : ∀ a, a ∈ m := fun a => by
    by_cases h : a ∈ l
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hlen : m.length = 4 := by
    rw [← List.toFinset_card_of_nodup hm, show m.toFinset = univ from by ext a; simp [hall a]]
    simp
  let f : Label → Label := fun i => m[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : Function.Injective f := fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff hm).mp e)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have he : ∀ (i : ℕ) (h : i < l.length) (h4 : i < 4), e ⟨i, h4⟩ = l[i] := fun i h h4 => by
    show m[i]'_ = l[i]
    exact List.getElem_append_left h
  refine ⟨e, he, fun a =>
    ⟨fun ha => ?_, fun ha => by rw [he a.val ha a.isLt]; exact List.getElem_mem ha⟩⟩
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem ha
  have hle : l.length ≤ 4 := by rw [← hlen]; simp [m]
  have := e.injective (ek.symm.trans (he k hk (by omega)).symm)
  rw [this]; exact hk

theorem Layout.Good.hubRows_two (_ : L.Good) {A : R} (h2 : qtype G A = 2) : L.hubRows A =
    {A, (L.d A 1).1, (L.d A 2).1} := by
  unfold Layout.hubRows
  rw [L.dix_two h2, image_insert, image_singleton]

theorem dead_ite {S : Star} {u : ℕ} {p : Prop} (h : tb S.P u = true ↔ ¬ p) : dead S u =
    if p then 1 else 0 := by
  unfold dead
  refine bn_sel ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true, h, not_not]

/-- The conclusion for a group of type 2 from the check of its star. -/
theorem hubFiber_two (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R}
    {x : Choice ↥((L.hubRows A)ᶜ)} (hx : OutLegal G _ x)
    {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label} (h : Realizes G (L.hubRows A) x S row lab)
      (hn : S.n = 3)
    {s1 s2 p1 p2 : Label} (pl : Placed L A row lab s1 s2 p1 p2) (hsp : ∀ w, w.1 ∈ L.hubRows A →
      ¬ G.adj (L.lab A 3) w)
    (hcyc : role G A = 1 → ∀ y ∈ fiber G (L.hubRows A) x, bn (tb (h.enc y) (8 + p2.val)) +
      2 * dead S 2 + 4 * dead S 5 + 8 * dead S 3 +
      16 * dead S 7 = L.cycMask (glue _ x y) A)
    {m1 m2 : ℕ × ℕ} (hH1 : DonorHits h A 1 m1) (hH2 : DonorHits h A 2 m2)
    (ok : okNet 3 S.fills (centerNet atomT S S.fills (role G A) (4 + p1.val) (8 + p2.val) m1 m2) =
      true) : HubFiber L A 3 x := by
  have := okNet_iff.mp (okNet_mono (centerNet_mono hC.atoms S S.fills _ _ _ _ _) ok)
  rw [centerNet_eq hL h hx hn rfl pl hsp hcyc hH1 hH2, ← h.card_fiber_eq_length hx] at this
  exact this

theorem pop_land_zero (m : ℕ) : pop (Nat.land m 0) = 0 := by rw [land_eq, Nat.and_zero]; rfl

/-! ## Role 1 -/

theorem center1_pack (hC : KernelCerts reps rootReps) {a b c d e : ℕ} (ha : a < 2) (hb : b < 2)
    (hc : c < 2) (hd : d < 2) (he : e < 4) :
    ∃ S : Star, Spec1 S a b c d e ∧ Edges1 S ∧
      okNet 3 S.fills (centerNet atomT S S.fills 1 4 8 (1 - c, 0) (0, 0)) = true := by
  refine ⟨center1Star a b c d e, center1_spec _ ha _ hb _ hc _ hd _ he,
    center1_edges _ ha _ hb _ hc _ hd _ he, ?_⟩
  have := hC.center1_ok a ha b hb c hc d hd e (by omega)
  unfold checkCenter1Star at this
  simp only [forceP_eq] at this
  exact this

theorem center2_pack (hC : KernelCerts reps rootReps) {a b c : ℕ} (ha : a < 2) (hb : b < 2)
    (hc : c < 2) :
    ∃ S : Star, Spec2 S a b c ∧ Edges2 S ∧
      okNet 3 S.fills
      (centerNet atomT S S.fills 2 4 8 (0, Nat.shiftLeft 1 10) (0, Nat.shiftLeft 1 6)) = true := by
  refine ⟨center2Star a b c, center2_spec _ ha _ hb _ hc, center2_edges _ ha _ hb _ hc, ?_⟩
  have := hC.center2_ok a ha b hb c hc
  unfold checkCenter2Star at this
  simp only [forceP_eq] at this
  exact this

set_option maxHeartbeats 1600000 in
theorem hub_role1 (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R} (h2 : qtype G A = 2)
    (hr : role G A = 1)
    (x : Choice ↥((L.hubRows A)ᶜ)) (hne : (fiber G (L.hubRows A) x).Nonempty) :
      HubFiber L A 3 x := by
  obtain ⟨y0, hy0⟩ := hne
  have hx := outLegal_of_mem_fiber hy0
  have se := hL.sep h2 hr
  have hap := hL.apart A h2 hr
  obtain ⟨p, -, hmB, -⟩ := hL.mate A (1, 1) (by simp [Layout.wings]) ⟨h2, hr.ge⟩
  have qB : qtype G (L.d A 1).1 = 2 := hmB.1
  have hD := hL.hubRows_two h2
  generalize hB : (L.d A 1).1 = B at *
  set u := L.d A 2 with hu
  have hA : A ∈ L.hubRows A := by rw [hD]; simp
  have hBD : B ∈ L.hubRows A := by rw [hD]; simp
  have huD : u.1 ∈ L.hubRows A := by rw [hD]; simp
  have hAu : A ≠ u.1 := fun e => G.cross ((se.a2 0).mpr (.inl rfl)) e.symm
  have hBu : B ≠ u.1 := se.aB.symm
  have lk : ∀ a b, linkB a.val b.val = true → G.adj (L.lab A a) (L.lab B b) := fun a b =>
    (se.link a b).mpr
  have nA0 :=
    nbr_iff (lk 0 1 rfl) (G.symm ((se.a2 0).mpr (.inl rfl))) (fun e => hBu (congrArg Prod.fst e))
  have nA1 := nbr_iff (lk 1 1 rfl) (lk 1 0 rfl) (Layout.lab_ne' (by decide))
  have nA2 := nbr_iff (G.symm ((se.a2 2).mpr (.inr rfl))) (G.symm ((se.br _).mpr (.inl rfl)))
      (fun e => se.ab (congrArg Prod.fst e).symm)
  have nB0 :=
    nbr_iff (G.symm (lk 1 0 rfl)) (G.symm ((se.c2 0).mpr (.inl rfl)))
    (fun e => se.cA (congrArg Prod.fst e).symm)
  have nB1 := nbr_iff (G.symm (lk 0 1 rfl)) (G.symm (lk 1 1 rfl)) (Layout.lab_ne' (by decide))
  have nB2 := nbr_iff (G.symm ((se.c2 2).mpr (.inr rfl))) (G.symm ((se.br _).mpr (.inr rfl)))
      (fun e => se.bc (congrArg Prod.fst e).symm)
  have nu :=
    nbr_iff ((se.a2 0).mpr (.inl rfl)) ((se.a2 2).mpr (.inr rfl)) (Layout.lab_ne' (by decide))
  -- the two outside labels of the nine-cycle
  have hbrA : (L.br A).1 ≠ A := G.cross ((se.br _).mpr (.inl rfl))
  have hbrB : (L.br A).1 ≠ B := G.cross ((se.br _).mpr (.inr rfl))
  have hcB : (L.d B 2).1 ≠ B := G.cross ((se.c2 0).mpr (.inl rfl))
  have hbrD : (L.br A).1 ∉ L.hubRows A := by
    rw [hD]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hbrA, hbrB, se.ab⟩
  have hcD : (L.d B 2).1 ∉ L.hubRows A := by
    rw [hD]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨se.cA, hcB, se.ac.symm⟩
  -- the spares have no neighbour in the star
  have row_u : ∀ (v : Vertex R) (l : Label), v.1 = A ∨ v.1 = B → G.adj v (u.1, l) → (u.1, l) = u :=
    fun v l hv e =>
    (hap l).2 v hv (G.symm e)
  have sA : ∀ w, w.1 ∈ L.hubRows A → ¬ G.adj (L.lab A 3) w := by
    intro w hw e
    rw [hD, mem_insert, mem_insert, mem_singleton] at hw
    rcases hw with h | h | h
    · exact G.cross e h.symm
    · obtain ⟨b, rfl⟩ := L.exists_lab_of_row h
      exact Bool.false_ne_true ((linkB_three b).1.symm.trans ((se.link 3 b).mp e))
    · have hw' : w = (u.1, w.2) := Prod.ext h rfl
      rw [hw'] at e
      rw [row_u _ _ (.inl rfl) e] at e
      exact se.not_a3.1 (G.symm e)
  have sB : ∀ w, w.1 ∈ L.hubRows A → ¬ G.adj (L.lab B 3) w := by
    intro w hw e
    rw [hD, mem_insert, mem_insert, mem_singleton] at hw
    rcases hw with h | h | h
    · obtain ⟨b, rfl⟩ := L.exists_lab_of_row h
      exact Bool.false_ne_true ((linkB_three b).2.symm.trans ((se.link b 3).mp (G.symm e)))
    · exact G.cross e h.symm
    · have hw' : w = (u.1, w.2) := Prod.ext h rfl
      rw [hw'] at e
      rw [row_u _ _ (.inr rfl) e] at e
      exact se.not_a3.2 (G.symm e)
  -- the row of the other donor
  set E := aliveSet G (L.hubRows A) x u.1 with hE
  have huE : u.2 ∈ E := mem_filter.mpr ⟨mem_univ _, sat_alive x (v := u) nu hA hA⟩
  obtain ⟨π, hπ, hπE⟩ :=
    exists_perm_list (u.2 :: (E.erase u.2).toList) (List.nodup_cons.mpr ⟨by simp, nodup_toList _⟩)
  have hlen : (u.2 :: (E.erase u.2).toList).length = E.card := by
    rw [List.length_cons, length_toList, card_erase_of_mem huE]
    have := card_pos.mpr ⟨_, huE⟩; omega
  have hπ0 : π 0 = u.2 := hπ 0 (by simp) (by norm_num)
  have hπE' : ∀ a, π a ∈ E ↔ a.val < E.card := fun a => by
    rw [← hlen, ← hπE a]
    simp only [List.mem_cons, mem_toList, mem_erase]
    constructor
    · intro h; by_cases e : π a = u.2
      · exact .inl e
      · exact .inr ⟨e, h⟩
    · rintro (h | h)
      · rw [h]; exact huE
      · exact h.2
  have hE4 : E.card ≤ 4 := (card_le_univ E).trans (by simp)
  have hE1 : 0 < E.card := card_pos.mpr ⟨_, huE⟩
  -- the parameters
  let Al : Vertex R → Prop := fun v => ∀ r : ↥((L.hubRows A)ᶜ), ¬ G.adj v (r.1, x r)
  have alA2 : Al (L.lab A 2) ↔ ¬ Ow x (L.br A) := alive_ow.trans
    ⟨fun h => h _ ((nA2 _).mpr (.inr rfl)), fun h w e => by
      rcases (nA2 w).mp e with rfl | rfl
      · exact not_ow huD
      · exact h⟩
  have alB0 : Al (L.lab B 0) ↔ ¬ Ow x (L.d B 2) := alive_ow.trans
    ⟨fun h => h _ ((nB0 _).mpr (.inr rfl)), fun h w e => by
      rcases (nB0 w).mp e with rfl | rfl
      · exact not_ow hA
      · exact h⟩
  have alB2 : Al (L.lab B 2) ↔ Al (L.lab A 2) ∧ Al (L.lab B 0) := by
    rw [alA2, alB0]
    exact alive_ow.trans ⟨fun h => ⟨h _ ((nB2 _).mpr (.inr rfl)), h _ ((nB2 _).mpr (.inl rfl))⟩,
      fun h w e => by
      rcases (nB2 w).mp e with rfl | rfl
      · exact h.2
      · exact h.1⟩
  obtain ⟨a, a2, ia⟩ := bit_of (Al (L.lab A 2))
  obtain ⟨b, b2, ib⟩ := bit_of (Al (L.lab A 3))
  obtain ⟨c, c2, ic⟩ := bit_of (Al (L.lab B 0))
  obtain ⟨d, d2, id'⟩ := bit_of (Al (L.lab B 3))
  obtain ⟨S, ⟨ok, P0, P1, P2⟩, ed, hck⟩ :=
    center1_pack hC a2 b2 c2 d2 (show E.card - 1 < 4 by omega)
  have h : Realizes G (L.hubRows A) x S (row3 A B u.1)
      (lab3 (L.σ A) ((Equiv.swap 0 1).trans (L.σ B)) π) := by
    refine Realizes.of_rows se.ne hAu hBu hD x ok _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro l
      rw [P0 l]
      rcases label_cases l with rfl | rfl | rfl | rfl
      · exact iff_of_true ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
          (sat_alive x nA0 hBD huD)
      · exact iff_of_true ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
          (sat_alive x nA1 hBD hBD)
      · exact ⟨fun e => ia.mp (e.1 rfl), fun e =>
          ⟨fun _ => ia.mpr e, fun e => absurd e (by decide)⟩⟩
      · exact ⟨fun e => ib.mp (e.2 rfl), fun e =>
          ⟨fun e => absurd e (by decide), fun _ => ib.mpr e⟩⟩
    · intro l
      rw [P1 l]
      rcases label_cases l with rfl | rfl | rfl | rfl
      · exact iff_of_true ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun e =>
          absurd e (by decide)⟩
          (sat_alive x nB1 hA hA)
      · exact ⟨fun e => ic.mp (e.1 rfl), fun e =>
          ⟨fun _ => ic.mpr e, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩
      · exact ⟨fun e => alB2.mpr ⟨ia.mp (e.2.1 rfl).1, ic.mp (e.2.1 rfl).2⟩, fun e =>
          ⟨fun e => absurd e (by decide), fun _ => ⟨ia.mpr (alB2.mp e).1, ic.mpr (alB2.mp e).2⟩,
            fun e => absurd e (by decide)⟩⟩
      · exact ⟨fun e => id'.mp (e.2.2 rfl), fun e =>
          ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun _ => id'.mpr e⟩⟩
    · intro l
      rw [P2 l, show E.card - 1 + 1 = E.card by omega, ← hπE' l]
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · intro l k p1 p2
      rw [(ed l k).1 p1 p2]
      exact (se.link l _).symm
    · intro l k p1 p2
      rw [(ed l k).2.1 p1 p2]
      constructor
      · rintro ⟨rfl, hl⟩
        rw [hπ0]
        exact G.symm ((se.a2 l).mpr hl)
      · intro e
        have e' := row_u (L.lab A l) _ (.inl rfl) e
        rw [e'] at e
        refine ⟨π.injective ?_, (se.a2 l).mp (G.symm e)⟩
        rw [hπ0]; exact congrArg Prod.snd e'
    · intro l k _ _
      rw [(ed l k).2.2]
      refine iff_of_false Bool.false_ne_true fun e => ?_
      have e' := row_u (B, _) _ (.inr rfl) e
      rw [e'] at e
      rcases (nu _).mp (G.symm e) with c | c <;> exact se.ne (congrArg Prod.fst c).symm
  have hn : S.n = 3 := ok.1
  have pl : Placed L A (row3 A B u.1) (lab3 (L.σ A) ((Equiv.swap 0 1).trans (L.σ B)) π) 1 2 0 0 :=
    { two := h2, order := .inl ⟨rfl, rfl⟩, r0 := rfl, l0 := rfl, l1 := rfl, l2 := rfl, l3 := rfl
      d1 := by
        show (B, L.σ B (Equiv.swap (0 : Label) 1 0)) = L.d A 1
        rw [Equiv.swap_apply_left]; exact se.dA.symm
      d2 := Prod.ext rfl hπ0 }
  have t5 : tb S.P 5 = true ↔ ¬ Ow x (L.d B 2) := by
    rw [← alB0]
    refine (P1 1).trans ⟨fun e => ic.mp (e.1 rfl), fun e =>
      ⟨fun _ => ic.mpr e, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩
  have t2 : tb S.P 2 = true ↔ ¬ Ow x (L.br A) := by
    rw [← alA2]
    exact (P0 2).trans ⟨fun e => ia.mp (e.1 rfl), fun e =>
      ⟨fun _ => ia.mpr e, fun e => absurd e (by decide)⟩⟩
  have hc1 : 1 - c = if Ow x (L.d B 2) then 1 else 0 := by
    by_cases hc : Ow x (L.d B 2)
    · have : c ≠ 1 := fun h => alB0.mp (ic.mp h) hc
      rw [ite_eq_left hc]; omega
    · have := ic.mpr (alB0.mpr hc)
      rw [ite_eq_right hc, this]
  refine hubFiber_two hC hL hx h hn pl sA (fun _ y hy => ?_) (m1 := (1 - c, 0)) (m2 := (0, 0))
    (fun _ => ⟨?_, fun y hy => ?_⟩)
    (fun h => by omega) (by rw [hr]; exact hck)
  · have b2 := bn_sel (h.tb_enc_iff y (i := 2) (by omega) 0)
    rw [pl.d2] at b2
    have d3 := h.dead_eq (i := 0) (by omega) 3 sA hy
    have d7 := h.dead_eq (i := 1) (by omega) 3 sB hy
    have e1 : bn (tb (h.enc y) (8 + (0 : Label).val)) = _ := b2
    have e3 : dead S 3 = _ := d3
    have e7 : dead S 7 = _ := d7
    rw [e1, e3, e7, dead_ite t5, dead_ite t2, if_congr (sel_ow (y := y) hbrD).symm rfl rfl,
      if_congr (sel_ow (y := y) hcD).symm rfl rfl]
    unfold Layout.cycMask
    rw [hB]
    rfl
  · show qtype G B ≠ 0
    omega
  · show min 2 (hitsOn G univ (glue _ x y) B) = _
    have b1 := bn_sel (h.tb_enc_iff y (i := 0) (by omega) 1)
    have e1 : bn (tb (h.enc y) 1) = if Sel (glue _ x y) (L.lab A 1) then 1 else 0 := b1
    rw [hL.hits_two qB, se.dB, pop_land_lor (by norm_num) (tb_zero _), pop_land_zero, e1, hc1,
      if_congr (sel_ow (y := y) hcD) rfl rfl]
    congr 1
    omega

/-! ## Role 2 -/

/-- `p`, `p'` are the two wings in some order. -/
def Wings (p p' : Label) : Prop := (p = 1 ∧ p' = 2) ∨ (p = 2 ∧ p' = 1)

theorem Wings.symm {p p' : Label} (h : Wings p p') : Wings p' p :=
  h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩

theorem wing_of {p : ℕ × Label} (hp : p ∈ Layout.wings) : p.1 = p.2.val ∧ ∃ p', Wings p.2 p' := by
  simp only [Layout.wings, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨rfl, 2, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, 1, .inr ⟨rfl, rfl⟩⟩

theorem Wings.mem {p p' : Label} (h : Wings p p') : (p.val, p) ∈ Layout.wings := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-- The mate of a wing in a row of role 2. -/
theorem Layout.Good.mate2 (hL : L.Good) {A : R} (h2 : qtype G A = 2) (hr : role G A = 2)
    {s s' : Label} (hs : Wings s s') :
    ∃ p p', Wings p p' ∧ qtype G (L.d A s.val).1 = 2 ∧ role G (L.d A s.val).1 = 2 ∧
      L.d A s.val = L.lab (L.d A s.val).1 p ∧
      L.d (L.d A s.val).1 p.val = L.lab A s := by
  have hle : s.val ≤ 2 := by rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨p, hp, hm, e1, e2, e3, -⟩ := hL.mate A (s.val, s) hs.mem ⟨h2, by rw [hr]; exact hle⟩
  obtain ⟨hv, p', hp'⟩ := wing_of hp
  exact ⟨p.2, p', hp', hm.1, e3.trans hr, e1, by rw [← hv]; exact e2⟩

theorem Layout.Good.d_wing (hL : L.Good) {A : R} (h2 : qtype G A = 2) {s s' : Label}
    (hs : Wings s s') (a : Label) :
    G.adj (L.d A s.val) (L.lab A a) ↔ a = 0 ∨ a = s := by
  rw [hL.d_two A h2 s.val (by rw [L.dix_two h2]; rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)]
  exact or_congr_right ⟨fun e => Fin.ext e, fun e => by rw [e]⟩

theorem Wings.ne {p p' : Label} (h : Wings p p') : p ≠ p' ∧ p ≠ 0 ∧ p' ≠ 0 ∧ p ≠ 3 ∧ p' ≠ 3 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The numbering of a mate: its mutual wing `p`, the centre, the other wing, the spare. -/
theorem Wings.perm {p p' : Label} (h : Wings p p') : ∃ e : Equiv.Perm Label, e 0 = p ∧ e 1 = 0 ∧
    e 2 = p' ∧ e 3 = 3 := by
  obtain ⟨e, he, -⟩ :=
    exists_perm_list [p, 0, p', 3] (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  exact ⟨e, he 0 (by simp) (by norm_num), he 1 (by simp) (by norm_num),
    he 2 (by simp) (by norm_num), he 3 (by simp) (by norm_num)⟩

theorem Layout.Good.hits_wings (hL : L.Good) {A : R} (h2 : qtype G A = 2) {s s' : Label}
    (hs : Wings s s') (z : Choice R) :
    hitsOn G univ z A = (if Sel z (L.d A s.val) then 1 else 0) +
      if Sel z (L.d A s'.val) then 1 else 0 := by
  rw [hL.hits_two h2]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

set_option maxHeartbeats 1600000 in
theorem hub_role2 (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R} (h2 : qtype G A = 2)
    (hr : role G A = 2)
    (x : Choice ↥((L.hubRows A)ᶜ)) (hne : (fiber G (L.hubRows A) x).Nonempty) :
      HubFiber L A 3 x := by
  obtain ⟨y0, hy0⟩ := hne
  have hx := outLegal_of_mem_fiber hy0
  have w12 : Wings 1 2 := .inl ⟨rfl, rfl⟩
  have hD := hL.hubRows_two h2
  have hfold := hL.folded A h2 hr
  have m1 : (1 : ℕ) ∈ L.dix A := by simp [L.dix_two h2]
  have m2 : (2 : ℕ) ∈ L.dix A := by simp [L.dix_two h2]
  have hAB : A ≠ (L.d A 1).1 := (hL.d_ne_row m1).symm
  have hAC : A ≠ (L.d A 2).1 := (hL.d_ne_row m2).symm
  have hBC : (L.d A 1).1 ≠ (L.d A 2).1 := fun e => absurd (hL.d_row A 1 m1 2 m2 e) (by norm_num)
  have d3B : ∀ b, ¬ G.adj (L.lab A 3) ((L.d A 1).1, b) := fun b =>
    hL.donor_only (hL.d_mem m1) (a := L.σ A 3) (b := b)
      (by
        have := hL.d_wing h2 w12 3; rw [show ((1 : Label).val) = 1 from rfl] at this
        exact fun e => absurd (this.mp e) (by decide))
  have d3C : ∀ b, ¬ G.adj (L.lab A 3) ((L.d A 2).1, b) := fun b =>
    hL.donor_only (hL.d_mem m2) (a := L.σ A 3) (b := b)
      (by
        have := hL.d_wing h2 w12.symm 3; rw [show ((2 : Label).val) = 2 from rfl] at this
        exact fun e => absurd (this.mp e) (by decide))
  obtain ⟨p, p', wp, qB, rB, eB, eB'⟩ := hL.mate2 h2 hr w12
  obtain ⟨q, q0, wq0, qC, rC, eC, eC'⟩ := hL.mate2 h2 hr w12.symm
  simp only [show ((1 : Label).val) = 1 from rfl, show ((2 : Label).val) = 2 from rfl]
    at eB eB' eC eC' qB rB qC rC
  have hdA1 := hL.d_wing h2 w12
  have hdA2 := hL.d_wing h2 w12.symm
  simp only [show ((1 : Label).val) = 1 from rfl, show ((2 : Label).val) = 2 from rfl] at hdA1 hdA2
  generalize hB : (L.d A 1).1 = B at *
  generalize hC' : (L.d A 2).1 = C at *
  rw [eB] at hdA1
  rw [eC] at hdA2
  -- the other donor of `B` lies in `C`
  obtain ⟨r, r', wr, -, -, eD, eD'⟩ := hL.mate2 qB rB wp.symm
  have hrow : (L.d B p'.val).1 = C := by
    obtain ⟨u, hu, hu1⟩ := nine_partner hfold
    have hu' : u = L.d B p.val ∨ u = L.d B p'.val := by
      rcases wp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hL.donors_two qB).mp hu
      · exact ((hL.donors_two qB).mp hu).symm
    rcases hu' with e | e
    · rw [e, eB'] at hu1; exact absurd hu1 hAC
    · rw [← e]; exact hu1
  rw [hrow] at eD eD'
  have hrq : r ≠ q := fun e => by
    rw [e, eC'] at eD'
    exact hAB (congrArg Prod.fst eD')
  have wq : Wings q r := by
    rcases wq0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases wr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hrq
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hrq
  have kA1 := hL.d_wing qB wp
  have kC := hL.d_wing qB wp.symm
  have kA2 := hL.d_wing qC wq
  have kB := hL.d_wing qC wq.symm
  rw [eB'] at kA1
  rw [eD] at kC
  rw [eC'] at kA2
  rw [eD'] at kB
  have hA : A ∈ L.hubRows A := by rw [hD]; simp
  have hBD : B ∈ L.hubRows A := by rw [hD]; simp
  have hCD : C ∈ L.hubRows A := by rw [hD]; simp
  have lne : ∀ {E F : R} (a b : Label), E ≠ F → L.lab E a ≠ L.lab F b := fun a b h e =>
    h (congrArg Prod.fst e)
  -- the neighbours of the nine labels of the cycle
  have nA0 :=
    nbr_iff (G.symm ((hdA1 0).mpr (.inl rfl))) (G.symm ((hdA2 0).mpr (.inl rfl))) (lne _ _ hBC)
  have nA1 :=
    nbr_iff ((kA1 0).mpr (.inl rfl)) ((kA1 p).mpr (.inr rfl)) (Layout.lab_ne' wp.ne.2.1.symm)
  have nA2 :=
    nbr_iff ((kA2 0).mpr (.inl rfl)) ((kA2 q).mpr (.inr rfl)) (Layout.lab_ne' wq.ne.2.1.symm)
  have nBp :=
    nbr_iff ((hdA1 0).mpr (.inl rfl)) ((hdA1 1).mpr (.inr rfl)) (Layout.lab_ne' (by decide))
  have nB0 :=
    nbr_iff (G.symm ((kA1 0).mpr (.inl rfl))) (G.symm ((kC 0).mpr (.inl rfl))) (lne _ _ hAC)
  have nB' :=
    nbr_iff ((kB 0).mpr (.inl rfl)) ((kB r).mpr (.inr rfl)) (Layout.lab_ne' wq.ne.2.2.1.symm)
  have nCq :=
    nbr_iff ((hdA2 0).mpr (.inl rfl)) ((hdA2 2).mpr (.inr rfl)) (Layout.lab_ne' (by decide))
  have nC0 :=
    nbr_iff (G.symm ((kA2 0).mpr (.inl rfl))) (G.symm ((kB 0).mpr (.inl rfl))) (lne _ _ hAB)
  have nC' :=
    nbr_iff ((kC 0).mpr (.inl rfl)) ((kC p').mpr (.inr rfl)) (Layout.lab_ne' wp.ne.2.2.1.symm)
  have d3BC : ∀ b, ¬ G.adj (L.lab B 3) (C, b) := fun b => by
    have hm : L.d B p'.val ∈ donors G B :=
      hL.d_mem (by rw [L.dix_two qB]; rcases wp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide)
    have := hL.donor_only hm (a := L.σ B 3) (b := b) (by
      rw [eD]
      exact fun e => ((kC 3).mp e).elim (by decide) fun e => wp.ne.2.2.2.2 e.symm)
    rw [hrow] at this; exact this
  obtain ⟨e1, i0, i1, i2, i3⟩ := wp.perm
  obtain ⟨e2, j0, j1, j2, j3⟩ := wq.perm
  have leq : ∀ (E : R) (a b : Label), L.lab E a = L.lab E b ↔ a = b := fun E a b =>
    ⟨L.lab_cancel, fun e => by rw [e]⟩
  have k0 : ∀ k, e1 k = p ↔ k = 0 := fun k => by rw [← i0]; exact e1.injective.eq_iff
  have k1 : ∀ k, e1 k = 0 ↔ k = 1 := fun k => by rw [← i1]; exact e1.injective.eq_iff
  have n0 : ∀ k, e2 k = q ↔ k = 0 := fun k => by rw [← j0]; exact e2.injective.eq_iff
  have n1 : ∀ k, e2 k = 0 ↔ k = 1 := fun k => by rw [← j1]; exact e2.injective.eq_iff
  have n2 : ∀ k, e2 k = r ↔ k = 2 := fun k => by rw [← j2]; exact e2.injective.eq_iff
  let Al : Vertex R → Prop := fun v => ∀ r : ↥((L.hubRows A)ᶜ), ¬ G.adj v (r.1, x r)
  obtain ⟨s0, a2, i3A⟩ := bit_of (Al (L.lab A 3))
  obtain ⟨s1, b2, i3B⟩ := bit_of (Al (L.lab B 3))
  obtain ⟨s2, c2, i3C⟩ := bit_of (Al (L.lab C 3))
  obtain ⟨S, ⟨ok, P0, P1, P2⟩, ed, hck⟩ := center2_pack hC a2 b2 c2
  have sat : ∀ {l : Label} {s : ℕ} {v w1 w2 : Vertex R}, l ≠ 3 →
      (∀ w, G.adj v w ↔ w = w1 ∨ w = w2) → w1.1 ∈ L.hubRows A →
      w2.1 ∈ L.hubRows A → ((l = 3 → s = 1) ↔ ∀ r : ↥((L.hubRows A)ᶜ), ¬ G.adj v (r.1, x r)) :=
        fun hl n h1 h2 =>
    iff_of_true (fun e => absurd e hl) (sat_alive x n h1 h2)
  have spare : ∀ {s : ℕ} {p : Prop}, (s = 1 ↔ p) → (((3 : Label) = 3 → s = 1) ↔ p) := fun h =>
    ⟨fun e => h.mp (e rfl), fun e _ => h.mpr e⟩
  have h : Realizes G (L.hubRows A) x S (row3 A B C)
      (lab3 (L.σ A) (e1.trans (L.σ B)) (e2.trans (L.σ C))) := by
    refine Realizes.of_rows hAB hAC hBC hD x ok _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro l
      rw [P0 l]
      rcases label_cases l with rfl | rfl | rfl | rfl
      · exact sat (by decide) nA0 hBD hCD
      · exact sat (by decide) nA1 hBD hBD
      · exact sat (by decide) nA2 hCD hCD
      · exact spare i3A
    · intro l
      rw [P1 l, Equiv.trans_apply]
      rcases label_cases l with rfl | rfl | rfl | rfl
      · rw [i0]; exact sat (by decide) nBp hA hA
      · rw [i1]; exact sat (by decide) nB0 hA hCD
      · rw [i2]; exact sat (by decide) nB' hCD hCD
      · rw [i3]; exact spare i3B
    · intro l
      rw [P2 l, Equiv.trans_apply]
      rcases label_cases l with rfl | rfl | rfl | rfl
      · rw [j0]; exact sat (by decide) nCq hA hA
      · rw [j1]; exact sat (by decide) nC0 hA hBD
      · rw [j2]; exact sat (by decide) nC' hBD hBD
      · rw [j3]; exact spare i3C
    · intro l k _ _
      rw [(ed l k).1]
      show _ ↔ G.adj (L.lab A l) (L.lab B (e1 k))
      rcases label_cases l with rfl | rfl | rfl | rfl
      · rw [nA0, leq, or_iff_left (lne _ _ hBC), k0]; simp
      · rw [nA1, leq, leq, k0, k1]; simp
      · rw [nA2, or_iff_left (lne _ _ hBC), eq_false (lne _ _ hBC)]; simp
      · exact iff_of_false (by simp) (d3B _)
    · intro l k _ _
      rw [(ed l k).2.1]
      show _ ↔ G.adj (L.lab A l) (L.lab C (e2 k))
      rcases label_cases l with rfl | rfl | rfl | rfl
      · rw [nA0, leq, or_iff_right (lne _ _ hBC.symm), n0]; simp
      · rw [nA1, or_iff_left (lne _ _ hBC.symm), eq_false (lne _ _ hBC.symm)]; simp
      · rw [nA2, leq, leq, n0, n1]; simp
      · exact iff_of_false (by simp) (d3C _)
    · intro l k _ _
      rw [(ed l k).2.2]
      show _ ↔ G.adj (L.lab B (e1 l)) (L.lab C (e2 k))
      rcases label_cases l with rfl | rfl | rfl | rfl
      · rw [i0, nBp, or_iff_left (lne _ _ hAC.symm), eq_false (lne _ _ hAC.symm)]; simp
      · rw [i1, nB0, or_iff_right (lne _ _ hAC.symm), leq, n2]; simp
      · rw [i2, nB', leq, leq, n1, n2]; simp
      · rw [i3]; exact iff_of_false (by simp) (d3BC _)
  have hn : S.n = 3 := ok.1
  have pl : Placed L A (row3 A B C) (lab3 (L.σ A) (e1.trans (L.σ B)) (e2.trans (L.σ C))) 1 2 0 0 :=
    { two := h2, order := .inl ⟨rfl, rfl⟩, r0 := rfl, l0 := rfl, l1 := rfl, l2 := rfl, l3 := rfl
      d1 := by show (B, L.σ B (e1 0)) = L.d A 1; rw [i0]; exact eB.symm
      d2 := by show (C, L.σ C (e2 0)) = L.d A 2; rw [j0]; exact eC.symm }
  have sA : ∀ w, w.1 ∈ L.hubRows A → ¬ G.adj (L.lab A 3) w := by
    rintro ⟨r, b⟩ hw e
    rw [hD, mem_insert, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact G.cross e rfl
    · exact d3B _ e
    · exact d3C _ e
  refine hubFiber_two hC hL hx h hn pl sA (fun h => by omega) (m1 := (0, Nat.shiftLeft 1 10))
    (m2 := (0, Nat.shiftLeft 1 6))
    (fun _ => ⟨?_, fun y _ => ?_⟩) (fun _ => ⟨?_, fun y _ => ?_⟩) (by rw [hr]; exact hck)
  · show qtype G B ≠ 0
    omega
  · show min 2 (hitsOn G univ (glue _ x y) B) = _
    have b1 : bn (tb (h.enc y) 1) = if Sel (glue _ x y) (L.lab A 1) then 1 else 0 :=
      bn_sel (h.tb_enc_iff y (i := 0) (by omega) 1)
    have b2 : bn (tb (h.enc y) 10) = if Sel (glue _ x y) (C, L.σ C (e2 2)) then 1 else 0 :=
      bn_sel (h.tb_enc_iff y (i := 2) (by omega) 2)
    rw [j2] at b2
    rw [hL.hits_wings qB wp, eB', eD, zero_add, pop_land_lor (by norm_num) (by decide),
      pop_land_one (by norm_num), b1, b2]
    rfl
  · show qtype G C ≠ 0
    omega
  · show min 2 (hitsOn G univ (glue _ x y) C) = _
    have b1 : bn (tb (h.enc y) 2) = if Sel (glue _ x y) (L.lab A 2) then 1 else 0 :=
      bn_sel (h.tb_enc_iff y (i := 0) (by omega) 2)
    have b2 : bn (tb (h.enc y) 6) = if Sel (glue _ x y) (B, L.σ B (e1 2)) then 1 else 0 :=
      bn_sel (h.tb_enc_iff y (i := 1) (by omega) 2)
    rw [i2] at b2
    rw [hL.hits_wings qC wq, eC', eD', zero_add, pop_land_lor (by norm_num) (by decide),
      pop_land_one (by norm_num), b1, b2]
    rfl

end DegreeTwo.Entropy
