module

public import DegreeTwo.Entropy.CoverHubsStar

@[expose] public section

/-!
# The star of a hub of type 2 without mutual wings

The two donors lie in rows of type 0. Their other surviving labels are joined by a matching of at
most two edges (`matching_perms`), and the row with more of them is taken first.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-- In a row of type 0 only the donor itself has contact with the row that receives it. -/
theorem Layout.Good.donor_alone (hL : L.Good) {A : R} {u : Vertex R} (hu : u ∈ donors G A)
    (hq : qtype G u.1 = 0) {a b : Label}
    (e : G.adj (A, a) (u.1, b)) : b = u.2 := by
  obtain ⟨c, c', hcc, e1, e2⟩ := exists_two_of_mem_donors hu
  by_contra hne
  have h3 : ({(c, u.2), (c', u.2), (a, b)} : Finset (Label × Label)) ⊆ link G A u.1 := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rw [mem_link]
    rcases hp with rfl | rfl | rfl
    · exact G.symm e1
    · exact G.symm e2
    · exact e
  have hc3 : ({(c, u.2), (c', u.2), (a, b)} : Finset (Label × Label)).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, fun e => hcc (congrArg Prod.fst e), fun e =>
      hne (congrArg Prod.snd e).symm,
      fun e => hne (congrArg Prod.snd e).symm, rfl⟩
  have hle := card_le_card h3
  rcases hL.red.sparse.links A u.1 (G.cross e) with h | h
  · omega
  · rw [(nine_types hL.red h).2] at hq; exact absurd hq (by norm_num)

theorem matching_side {E : Finset Label} {u : Label} (hu : u ∉ E) (M : Finset (Label × Label))
    (g : Label × Label → Label)
    (hg : ∀ m ∈ M, ∀ m' ∈ M, g m = g m' → m = m') (hE : ∀ m ∈ M, g m ∈ E) : ∃ e : Equiv.Perm Label,
      (∀ a, e a ∈ insert u E ↔ a.val < E.card + 1) ∧ (∀ a, e a = u ↔ a.val = E.card) ∧
        M.card ≤ E.card ∧
      ∀ (i : ℕ) (h : i < M.toList.length) (h4 : i < 4), e ⟨i, h4⟩ = g (M.toList[i]) := by
  have hsub : M.image g ⊆ E := fun a ha => by obtain ⟨m, hm, rfl⟩ := mem_image.mp ha; exact hE m hm
  have hcard : (M.image g).card = M.card := card_image_of_injOn fun a ha b hb e => hg a ha b hb e
  have hle : M.card ≤ E.card := hcard ▸ card_le_card hsub
  let l1 := M.toList.map g
  let l2 := (E \ M.image g).toList
  have n1 : l1.Nodup := (nodup_toList M).map_on fun a ha b hb e =>
    hg a (mem_toList.mp ha) b (mem_toList.mp hb) e
  have m1 : ∀ a, a ∈ l1 ↔ a ∈ M.image g := fun a => by simp [l1]
  have m2 : ∀ a, a ∈ l2 ↔ a ∈ E \ M.image g := fun a => mem_toList
  have len12 : (l1 ++ l2).length = E.card := by
    simp only [l1, l2, List.length_append, List.length_map, length_toList]
    rw [card_sdiff_of_subset hsub, hcard]; omega
  have n12 : (l1 ++ l2).Nodup := List.nodup_append'.mpr ⟨n1, nodup_toList _, fun a h h' =>
    (mem_sdiff.mp ((m2 a).mp h')).2 ((m1 a).mp h)⟩
  have m12 : ∀ a, a ∈ l1 ++ l2 ↔ a ∈ E := fun a => by
    rw [List.mem_append, m1, m2, mem_sdiff]
    exact ⟨fun h => h.elim (fun h => hsub h) fun h => h.1, fun h => by
      by_cases c : a ∈ M.image g <;> simp [c, h]⟩
  have n : ((l1 ++ l2) ++ [u]).Nodup :=
    List.nodup_append'.mpr ⟨n12, List.nodup_singleton _, fun a h h' => by
    rw [List.mem_singleton.mp h'] at h; exact hu ((m12 u).mp h)⟩
  have len : ((l1 ++ l2) ++ [u]).length = E.card + 1 := by rw [List.length_append, len12]; rfl
  have h4 : E.card + 1 ≤ 4 := by
    rw [← card_insert_of_notMem hu]; exact (card_le_univ _).trans (by simp)
  obtain ⟨e, he, hm⟩ := exists_perm_list _ n
  have hlast : e ⟨E.card, by omega⟩ = u := by
    rw [he E.card (by omega) (by omega), List.getElem_append_right (by omega)]
    simp [len12]
  refine ⟨e, fun a => ?_, fun a => ?_, hle, fun i h h4 => ?_⟩
  · rw [← len, ← hm a, List.mem_append, m12, List.mem_singleton, mem_insert, or_comm]
  · constructor
    · intro h; exact congrArg Fin.val (e.injective (h.trans hlast.symm))
    · intro h; rw [show a = ⟨E.card, by omega⟩ from Fin.ext h]; exact hlast
  · have hl1 : i < l1.length := by simpa [l1] using h
    rw [he i (by simp only [List.length_append]; omega) h4,
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left hl1]
    simp [l1]

/-- Two rows with a matching between them: matched labels first, in the same order, then the others,
then the donors. -/
theorem matching_perms {E1 E2 : Finset Label} {u1 u2 : Label} (h1 : u1 ∉ E1) (h2 : u2 ∉ E2)
    (M : Finset (Label × Label))
    (hE : ∀ m ∈ M, m.1 ∈ E1 ∧ m.2 ∈ E2) (i1 : ∀ m ∈ M, ∀ m' ∈ M, m.1 = m'.1 → m = m')
      (i2 : ∀ m ∈ M, ∀ m' ∈ M, m.2 = m'.2 → m = m') :
    ∃ e1 e2 : Equiv.Perm Label, (∀ a, e1 a ∈ insert u1 E1 ↔ a.val < E1.card + 1) ∧
      (∀ a, e1 a = u1 ↔ a.val = E1.card) ∧
      (∀ a, e2 a ∈ insert u2 E2 ↔ a.val < E2.card + 1) ∧ (∀ a, e2 a = u2 ↔ a.val = E2.card) ∧
        M.card ≤ E2.card ∧
      ∀ a b, (e1 a, e2 b) ∈ M ↔ a = b ∧ a.val < M.card := by
  obtain ⟨e1, a1, a2, -, a4⟩ := matching_side h1 M Prod.fst i1 fun m hm => (hE m hm).1
  obtain ⟨e2, b1, b2, b3, b4⟩ := matching_side h2 M Prod.snd i2 fun m hm => (hE m hm).2
  refine ⟨e1, e2, a1, a2, b1, b2, b3, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem_toList.mpr h)
    have hi' : i < M.card := by rwa [length_toList] at hi
    have h4 : i < 4 := by
      have := card_le_univ (insert u2 E2); rw [card_insert_of_notMem h2] at this;
          simp at this; omega
    have x1 := a4 i hi h4
    have x2 := b4 i hi h4
    rw [e] at x1 x2
    have y1 := e1.injective x1
    have y2 := e2.injective x2
    rw [← y1, ← y2]
    exact ⟨rfl, hi'⟩
  · rintro ⟨rfl, h⟩
    have hi : a.val < M.toList.length := by rwa [length_toList]
    have x1 := a4 a.val hi a.isLt
    have x2 := b4 a.val hi a.isLt
    simp only [Fin.eta] at x1 x2
    rw [x1, x2]
    exact mem_toList.mp (List.getElem_mem hi)

/-! ## Role 0 -/

theorem center0_pack (hC : KernelCerts reps rootReps) {w1 w2 z b c t : ℕ} (h1 : w1 < 2)
    (h2 : w2 < 2) (hz : z < 2) (hb : b < 4) (ht : t < 3) (hcb : c ≤ b) (htc : t ≤ c) :
    ∃ S : Star, Spec0 S w1 w2 z b c ∧ Edges0 S b c t ∧
      okNet 3 S.fills (centerNet atomT S S.fills 0 (4 + b) (8 + c) (0, 0) (0, 0)) = true := by
  refine ⟨center0Star w1 w2 z b c t, center0_spec _ h1 _ h2 _ hz _ hb _ (by omega) _ ht hcb htc,
    center0_edges _ h1 _ h2 _ hz _ hb _ (by omega) _ ht hcb htc, ?_⟩
  have := hC.center0_ok w1 h1 w2 h2 z hz b (by omega) c hcb t (by omega)
  unfold checkCenter0Star at this
  simp only [forceP_eq] at this
  exact this

/-- The other surviving labels in the row of the donor `u`. -/
def others (G : Graph R) {D : Finset R} (x : Choice ↥(Dᶜ)) (u : Vertex R) : Finset Label :=
  (aliveSet G D x u.1).erase u.2

theorem notMem_others {D : Finset R} (x : Choice ↥(Dᶜ)) (u : Vertex R) : u.2 ∉ others G x u :=
  notMem_erase _ _

set_option maxHeartbeats 1600000 in
theorem role0_aux (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R} (h2 : qtype G A = 2)
    (hr : role G A = 0)
    (x : Choice ↥((L.hubRows A)ᶜ)) (hx : OutLegal G _ x) {s1 s2 : Label} (hs : Wings s1 s2)
    (hle : (others G x (L.d A s2.val)).card ≤ (others G x (L.d A s1.val)).card) :
      HubFiber L A 3 x := by
  have hD : L.hubRows A = {A, (L.d A s1.val).1, (L.d A s2.val).1} := by
    rw [hL.hubRows_two h2]
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact congrArg (insert A) (pair_comm _ _)
  have mem : ∀ s s' : Label, Wings s s' → s.val ∈ L.dix A := fun s s' h => by
    rw [L.dix_two h2]; rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have m1 := mem s1 s2 hs
  have m2 := mem s2 s1 hs.symm
  have q0 : ∀ s s' : Label, Wings s s' → qtype G (L.d A s.val).1 = 0 := fun s s' h =>
    hL.nonmutual A h2 (s.val, s) h.mem fun c => by
      have := c.2; rw [hr] at this
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd this (by decide)
  have w1 := hL.d_wing h2 hs
  have w2 := hL.d_wing h2 hs.symm
  have hd1 := hL.d_mem m1
  have hd2 := hL.d_mem m2
  have qB := q0 s1 s2 hs
  have qC := q0 s2 s1 hs.symm
  have hAB := (hL.d_ne_row m1).symm
  have hAC := (hL.d_ne_row m2).symm
  have hBC : (L.d A s1.val).1 ≠ (L.d A s2.val).1 := fun e =>
    hs.ne.1 (Fin.ext (hL.d_row A _ m1 _ m2 e))
  set u1 := L.d A s1.val with hu1
  set u2 := L.d A s2.val with hu2
  have hA : A ∈ L.hubRows A := by rw [hD]; simp
  have hBD : u1.1 ∈ L.hubRows A := by rw [hD]; simp
  have hCD : u2.1 ∈ L.hubRows A := by rw [hD]; simp
  have nu1 :=
    nbr_iff ((w1 0).mpr (.inl rfl)) ((w1 s1).mpr (.inr rfl)) (Layout.lab_ne' hs.ne.2.1.symm)
  have nu2 :=
    nbr_iff ((w2 0).mpr (.inl rfl)) ((w2 s2).mpr (.inr rfl)) (Layout.lab_ne' hs.ne.2.2.1.symm)
  have nA0 := nbr_iff (G.symm ((w1 0).mpr (.inl rfl))) (G.symm ((w2 0).mpr (.inl rfl)))
      (fun e => hBC (congrArg Prod.fst e))
  have al1 : u1.2 ∈ aliveSet G (L.hubRows A) x u1.1 :=
    mem_filter.mpr ⟨mem_univ _, sat_alive x (v := u1) nu1 hA hA⟩
  have al2 : u2.2 ∈ aliveSet G (L.hubRows A) x u2.1 :=
    mem_filter.mpr ⟨mem_univ _, sat_alive x (v := u2) nu2 hA hA⟩
  -- contacts between `A` and the donor rows
  have cB : ∀ a k, G.adj (L.lab A a) (u1.1, k) ↔ k = u1.2 ∧ (a = 0 ∨ a = s1) := fun a k => by
    constructor
    · intro e
      have hk := hL.donor_alone hd1 qB e
      refine ⟨hk, (w1 a).mp ?_⟩
      rw [hk] at e; exact G.symm e
    · rintro ⟨rfl, h⟩; exact G.symm ((w1 a).mpr h)
  have cC : ∀ a k, G.adj (L.lab A a) (u2.1, k) ↔ k = u2.2 ∧ (a = 0 ∨ a = s2) := fun a k => by
    constructor
    · intro e
      have hk := hL.donor_alone hd2 qC e
      refine ⟨hk, (w2 a).mp ?_⟩
      rw [hk] at e; exact G.symm e
    · rintro ⟨rfl, h⟩; exact G.symm ((w2 a).mpr h)
  -- the matching
  let M : Finset (Label × Label) := (link G u1.1 u2.1).filter fun m => m.1 ∈ others G x u1 ∧
    m.2 ∈ others G x u2
  have hM : ∀ m, m ∈ M ↔ G.adj (u1.1, m.1) (u2.1, m.2) ∧ m.1 ∈ others G x u1 ∧
      m.2 ∈ others G x u2 := fun m => by
    simp only [M, mem_filter, mem_link]
  have hMc : M.card ≤ 2 := by
    refine (card_filter_le _ _).trans ?_
    rcases hL.red.sparse.links u1.1 u2.1 hBC with h | h
    · exact h
    · rw [(nine_types hL.red h).1] at qB; exact absurd qB (by norm_num)
  obtain ⟨e1, e2, a1, a2, b1, b2, hMle, hmat⟩ :=
    matching_perms (u1 := u1.2) (u2 := u2.2) (E1 := others G x u1) (E2 := others G x u2)
    (notMem_others _ _) (notMem_others _ _) M (fun m hm => ((hM m).mp hm).2)
    (fun m hm m' hm' e => by
      refine Prod.ext e (by_contra fun hne => ?_)
      have h1 := ((hM m).mp hm).1
      have h2 := ((hM m').mp hm').1
      rw [← e] at h2
      exact qtype_ne_zero (mem_donors_of_two hne h1 h2) qC)
    (fun m hm m' hm' e => by
      refine Prod.ext (by_contra fun hne => ?_) e
      have h1 := G.symm ((hM m).mp hm).1
      have h2 := G.symm ((hM m').mp hm').1
      rw [← e] at h2
      exact qtype_ne_zero (mem_donors_of_two hne h1 h2) qB)
  rw [show insert u1.2 (others G x u1) = aliveSet G (L.hubRows A) x u1.1
    from insert_erase al1] at a1
  rw [show insert u2.2 (others G x u2) = aliveSet G (L.hubRows A) x u2.1
    from insert_erase al2] at b1
  have hb3 : (others G x u1).card < 4 := by
    have := card_le_univ (insert u1.2 (others G x u1))
    rw [card_insert_of_notMem (notMem_others _ _)] at this; simp at this; omega
  obtain ⟨τ, hτ, -⟩ :=
    exists_perm_list [0, s1, s2, 3] (by rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have t0 : τ 0 = 0 := hτ 0 (by simp) (by norm_num)
  have t1 : τ 1 = s1 := hτ 1 (by simp) (by norm_num)
  have t2 : τ 2 = s2 := hτ 2 (by simp) (by norm_num)
  have t3 : τ 3 = 3 := hτ 3 (by simp) (by norm_num)
  have ht : ∀ l k s, τ k = s → (τ l = s ↔ l = k) := fun l k s h => by
    rw [← h]; exact τ.injective.eq_iff
  let Al : Vertex R → Prop := fun v => ∀ r : ↥((L.hubRows A)ᶜ), ¬ G.adj v (r.1, x r)
  obtain ⟨y1, y12, i1⟩ := bit_of (Al (L.lab A s1))
  obtain ⟨y2, y22, i2⟩ := bit_of (Al (L.lab A s2))
  obtain ⟨z, z2, i3⟩ := bit_of (Al (L.lab A 3))
  set b := (others G x u1).card with hb
  set c := (others G x u2).card with hc
  obtain ⟨S, ⟨ok, P0, P1, P2⟩, ed, hck⟩ :=
    center0_pack hC y12 y22 z2 hb3 (show M.card < 3 by omega) hle hMle
  have h : Realizes G (L.hubRows A) x S (row3 A u1.1 u2.1) (lab3 (τ.trans (L.σ A)) e1 e2) := by
    refine Realizes.of_rows hAB hAC hBC hD x ok _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro l
      rw [P0 l, Equiv.trans_apply]
      rcases label_cases l with rfl | rfl | rfl | rfl
      · rw [t0]
        exact iff_of_true ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun e =>
          absurd e (by decide)⟩
          (sat_alive x nA0 hBD hCD)
      · rw [t1]
        exact ⟨fun e => i1.mp (e.1 rfl), fun e =>
          ⟨fun _ => i1.mpr e, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩
      · rw [t2]
        exact ⟨fun e => i2.mp (e.2.1 rfl), fun e =>
          ⟨fun e => absurd e (by decide), fun _ => i2.mpr e, fun e => absurd e (by decide)⟩⟩
      · rw [t3]
        exact ⟨fun e => i3.mp (e.2.2 rfl), fun e =>
          ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun _ => i3.mpr e⟩⟩
    · intro l
      rw [P1 l, ← a1 l]
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · intro l
      rw [P2 l, ← b1 l]
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · intro l k p1 _
      rw [(ed l k).1 p1, ← a2 k]
      refine Iff.trans (and_congr_right fun _ => ?_) (cB (τ l) (e1 k)).symm
      rw [ht l 0 0 t0, ht l 1 _ t1]
    · intro l k p1 _
      rw [(ed l k).2.1 p1, ← b2 k]
      refine Iff.trans (and_congr_right fun _ => ?_) (cC (τ l) (e2 k)).symm
      rw [ht l 0 0 t0, ht l 2 _ t2]
    · intro l k p1 p2
      rw [(ed l k).2.2, ← hmat l k, hM]
      refine ⟨fun h => h.1, fun e =>
        ⟨e, mem_erase.mpr ⟨fun hc => ?_, (a1 l).mpr ((P1 l).mp p1)⟩,
        mem_erase.mpr ⟨fun hc => ?_, (b1 k).mpr ((P2 k).mp p2)⟩⟩⟩
      · have e' : G.adj u1 (u2.1, e2 k) := by
          have : u1 = (u1.1, e1 l) := Prod.ext rfl hc.symm
          rw [this]; exact e
        rcases (nu1 _).mp e' with c | c <;> exact hAC (congrArg Prod.fst c).symm
      · have e' : G.adj u2 (u1.1, e1 l) := by
          have : u2 = (u2.1, e2 k) := Prod.ext rfl hc.symm
          rw [this]; exact G.symm e
        rcases (nu2 _).mp e' with c | c <;> exact hAB (congrArg Prod.fst c).symm
  have hn : S.n = 3 := ok.1
  have pl : Placed L A (row3 A u1.1 u2.1) (lab3 (τ.trans (L.σ A)) e1 e2) s1 s2 ⟨b, hb3⟩
      ⟨c, by omega⟩ :=
    { two := h2
      order := by
        rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact .inl ⟨h, h'⟩
        · exact .inr ⟨hr, h, h'⟩
      r0 := rfl
      l0 := congrArg (L.σ A) t0, l1 := congrArg (L.σ A) t1, l2 := congrArg (L.σ A) t2, l3 :=
        congrArg (L.σ A) t3
      d1 := Prod.ext rfl ((a2 _).mpr rfl)
      d2 := Prod.ext rfl ((b2 _).mpr rfl) }
  have sA : ∀ w, w.1 ∈ L.hubRows A → ¬ G.adj (L.lab A 3) w := by
    rintro ⟨r, k⟩ hw e
    rw [hD, mem_insert, mem_insert, mem_singleton] at hw
    simp only at hw
    rcases hw with h | h | h
    · exact G.cross e h.symm
    · rw [h] at e
      exact ((cB 3 k).mp e).2.elim (by decide) fun h => hs.ne.2.2.2.1 h.symm
    · rw [h] at e
      exact ((cC 3 k).mp e).2.elim (by decide) fun h => hs.ne.2.2.2.2 h.symm
  exact hubFiber_two hC hL hx h hn pl sA (fun h => by omega) (m1 := (0, 0)) (m2 := (0, 0))
    (fun h => by omega) (fun h => by omega)
    (by rw [hr]; exact hck)

theorem hub_role0 (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R} (h2 : qtype G A = 2)
    (hr : role G A = 0)
    (x : Choice ↥((L.hubRows A)ᶜ)) (hne : (fiber G (L.hubRows A) x).Nonempty) :
      HubFiber L A 3 x := by
  obtain ⟨y0, hy0⟩ := hne
  have hx := outLegal_of_mem_fiber hy0
  rcases le_total (others G x (L.d A (2 : Label).val)).card
    (others G x (L.d A (1 : Label).val)).card with h | h
  · exact role0_aux hC hL h2 hr x hx (s1 := 1) (s2 := 2) (.inl ⟨rfl, rfl⟩) h
  · exact role0_aux hC hL h2 hr x hx (s1 := 2) (s2 := 1) (.inr ⟨rfl, rfl⟩) h

end DegreeTwo.Entropy
