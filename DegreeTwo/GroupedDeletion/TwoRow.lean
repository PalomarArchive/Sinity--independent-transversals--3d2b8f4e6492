module

public import DegreeTwo.GroupedDeletion.Mixed
public import DegreeTwo.GroupedDeletion.Rows

@[expose] public section

/-!
# `mixed`: grouping over `B` and a second row of type 0

The section "Grouping two outside rows" of `dtc/linked/mixed.md`: the second row `ρ` holds the
donor at the named index `z` (index 1: the other donor of the type 2 row; index 3: a donor of
the type 3 row) and at most one further label at a boundary index, listed in `X`.
-/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R} {r s b : R} {αl δl : Label} {c1 d1 d2 : Vertex R}

/-! ## Finite facts about labels and statuses -/

private theorem univ_four : ∀ a b c d : Label, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (Finset.univ : Finset Label) = {a, b, c, d} := by decide

private theorem sum_four (t : Label → ℤ) {a b c d : Label} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ m, t m = t a + t b + t c + t d := by
  rw [univ_four a b c d hab hac had hbc hbd hcd, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
  ring

private theorem two_more : ∀ a b : Label, a ≠ b →
    ∃ c d : Label, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide

private theorem one_more : ∀ a : Label, ∃ b : Label, b ≠ a := by decide

private theorem stOK_of {u a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2)
    (h0 : a = 2 ∨ b = 2 ∨ c = 2 → 1 ≤ u) (h3 : ¬ (a = 2 ∧ b = 2 ∧ c = 2)) :
    stOK u a b c = true := by
  unfold stOK
  by_cases hu : u = 0
  · subst hu
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all
  · have hu' : (u == 0) = false := by simpa using hu
    rw [hu']
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

private theorem gst_one (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (i0 i6 T u : ℕ) :
    gst k W opts mm i0 i6 1 T u = gz k W opts mm i0 i6 T u := by
  simp [gst]

/-! ## Rows `b` and `ρ` -/

omit [Fintype R] in
private theorem three_le_link {ρ : R} {l1 l2 l3 m1 m2 m3 : Label} (h12 : m1 ≠ m2)
    (h13 : m1 ≠ m3) (h23 : m2 ≠ m3) (a1 : G.adj (b, l1) (ρ, m1)) (a2 : G.adj (b, l2) (ρ, m2))
    (a3 : G.adj (b, l3) (ρ, m3)) : 3 ≤ (link G b ρ).card := by
  have hsub : ({(l1, m1), (l2, m2), (l3, m3)} : Finset (Label × Label)) ⊆ link G b ρ := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_link]
    rcases hp with rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
  have hc : ({(l1, m1), (l2, m2), (l3, m3)} : Finset (Label × Label)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, fun e => h12 (congrArg Prod.snd e),
      fun e => h13 (congrArg Prod.snd e), fun e => h23 (congrArg Prod.snd e), rfl⟩
  rw [← hc]
  exact Finset.card_le_card hsub

/-- A label is adjacent to at most one label of a row receiving no donor. -/
private theorem adj_unique (hb0 : donors G b = ∅) (w : Vertex R) {l1 l2 : Label}
    (h1 : G.adj (b, l1) w) (h2 : G.adj (b, l2) w) : l1 = l2 := by
  by_contra hne
  have := (donor_of_adj hne (G.symm h1) (G.symm h2)).1
  rw [hb0] at this
  exact Finset.notMem_empty _ this

private theorem nmz_adj (h : MixedPos G r s b αl δl c1 d1 d2) {z : ℕ} (hz : z = 1 ∨ z = 3)
    (v : Vertex R) (hv : G.adj (mixedNm b αl δl c1 d1 d2 z) v) : v.1 = r ∨ v.1 = s := by
  rcases hz with rfl | rfl
  · rcases (h.c1_adj v).1 hv with rfl | rfl <;> exact Or.inl rfl
  · rcases (h.d1_adj v).1 hv with rfl | rfl <;> exact Or.inr rfl

private theorem out_ne (j : ↥((Dset 2 (rows2 r s))ᶜ)) : j.1 ≠ r ∧ j.1 ≠ s := by
  obtain ⟨v, hv⟩ := j
  rw [Finset.mem_compl, Dset_rows2, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  exact hv

/-- **The term of one label `m` of the second row.** With `ψ` the sum over row `b'`, the value at
`update x ρ' m` is a status term over `S + (indices of (ρ', m))`; status `2` needs a free label
of `b'` adjacent to `(ρ', m)`, and a free label with no neighbour in `b'` has status `1`. -/
private theorem term_eq {D : Finset R} {f : ℕ → Option (Vertex ↥(Dᶜ))} {b' ρ' : ↥(Dᶜ)}
    (hb0 : donors G b'.1 = ∅) (hne : ρ' ≠ b') {k W : ℕ} {opts : List ℕ}
    {mm : List (ℕ × List ℕ)} {ψ : Choice ↥(Dᶜ) → ℤ}
    (hψ : ∀ y, ψ y = if LegalOff G D {b'} y then
        gz k W opts mm 0 2 (selMask (SelOff f {b'} y) 21) (uFree G D {b'} y b' αl δl) else 0)
    (x : Choice ↥(Dᶜ)) (hL : LegalOff G D (insert ρ' {b'}) x) (m : Label) :
    ∃ st, st ≤ 2 ∧
      ψ (Function.update x ρ' m) = gst k W opts mm 0 2 st
          (selMask (SelOff f (insert ρ' {b'}) x) 21 + selMask (fun i => f i = some (ρ', m)) 21)
          (uFree G D (insert ρ' {b'}) x b' αl δl) ∧
      (st = 2 → 1 ≤ uFree G D (insert ρ' {b'}) x b' αl δl ∧ ∃ l, G.adj (b'.1, l) (ρ'.1, m)) ∧
      (FreeAt G D (insert ρ' {b'}) x (ρ', m) → (∀ l, ¬ G.adj (b'.1, l) (ρ'.1, m)) → st = 1) := by
  have hnot : ρ' ∉ ({b'} : Finset ↥(Dᶜ)) := by
    rw [Finset.mem_singleton]
    exact hne
  have hU : uFree G D {b'} (Function.update x ρ' m) b' αl δl =
      ((Finset.univ.filter fun l : Label =>
          l ≠ αl ∧ l ≠ δl ∧ FreeAt G D (insert ρ' {b'}) x (b', l)).filter
        fun l => ¬ G.adj (b'.1, l) (ρ'.1, m)).card := by
    unfold uFree
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro l _
    rw [freeAt_update hnot]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hu : uFree G D (insert ρ' {b'}) x b' αl δl =
      (Finset.univ.filter fun l : Label =>
          l ≠ αl ∧ l ≠ δl ∧ FreeAt G D (insert ρ' {b'}) x (b', l)).card := rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun l : Label =>
          l ≠ αl ∧ l ≠ δl ∧ FreeAt G D (insert ρ' {b'}) x (b', l))
    (fun l => G.adj (b'.1, l) (ρ'.1, m))
  have hK : ((Finset.univ.filter fun l : Label =>
          l ≠ αl ∧ l ≠ δl ∧ FreeAt G D (insert ρ' {b'}) x (b', l)).filter
        fun l => G.adj (b'.1, l) (ρ'.1, m)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro l1 h1 l2 h2
    rw [Finset.mem_filter] at h1 h2
    exact adj_unique hb0 _ h1.2 h2.2
  by_cases hF : FreeAt G D (insert ρ' {b'}) x (ρ', m)
  · have hL' : LegalOff G D {b'} (Function.update x ρ' m) := (legalOff_update hnot x m).2 ⟨hL, hF⟩
    rw [hψ, ite_eq_left hL', selMask_update hnot]
    by_cases hA : ∃ l, l ≠ αl ∧ l ≠ δl ∧ FreeAt G D (insert ρ' {b'}) x (b', l) ∧
        G.adj (b'.1, l) (ρ'.1, m)
    · obtain ⟨l0, h1, h2, h3, h4⟩ := hA
      have hK1 : 1 ≤ ((Finset.univ.filter fun l : Label =>
          l ≠ αl ∧ l ≠ δl ∧ FreeAt G D (insert ρ' {b'}) x (b', l)).filter
            fun l => G.adj (b'.1, l) (ρ'.1, m)).card :=
        Finset.card_pos.mpr ⟨l0, by
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, h1, h2, h3⟩, h4⟩⟩
      refine ⟨2, le_refl 2, ?_, fun _ => ⟨by omega, l0, h4⟩, fun _ hn => absurd h4 (hn l0)⟩
      unfold gst
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      congr 1
      omega
    · have hK0 : ((Finset.univ.filter fun l : Label =>
          l ≠ αl ∧ l ≠ δl ∧ FreeAt G D (insert ρ' {b'}) x (b', l)).filter
            fun l => G.adj (b'.1, l) (ρ'.1, m)).card = 0 := by
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro l hl
        rw [Finset.mem_filter, Finset.mem_filter] at hl
        exact hA ⟨l, hl.1.2.1, hl.1.2.2.1, hl.1.2.2.2, hl.2⟩
      refine ⟨1, by norm_num, ?_, fun e => absurd e (by norm_num), fun _ _ => rfl⟩
      rw [gst_one]
      congr 1
      omega
  · have hL' : ¬ LegalOff G D {b'} (Function.update x ρ' m) :=
      fun h' => hF ((legalOff_update hnot x m).1 h').2
    refine ⟨0, by norm_num, ?_, fun e => absurd e (by norm_num), fun h' => absurd h' hF⟩
    rw [hψ, ite_eq_right hL']
    simp [gst]

/-- **The two-row grouping.** `ρ` is the row of the named label at `z`; the indices carrying
labels of `ρ` are `z` and those of `X`; rows `b` and `ρ` span at most two conflicts. With a
certificate for `z`, `X` this contradicts minimality. -/
theorem mixed_two (hmin : BigCrit G) (h : MixedPos G r s b αl δl c1 d1 d2) {c : MCase} {z : ℕ}
    {X : List ℕ} (hc : c.OK2 z X) (hz : z = 1 ∨ z = 3) (hX : X.length ≤ 1) (hzX : z ∉ X) {ρ : R}
    (hρ : (mixedNm b αl δl c1 d1 d2 z).1 = ρ) (hρb : ρ ≠ b) (hlink : (link G b ρ).card ≤ 2)
    (hidx : ∀ i u, mixedF G r s b αl δl c1 d1 d2 i = some u → u.1.1 = ρ → i = z ∨ i ∈ X)
    (hX' : ∀ x ∈ X, ∃ u, mixedF G r s b αl δl c1 d1 d2 x = some u ∧ u.1.1 = ρ) : False := by
  have hz5 : z < 5 := by omega
  have hz21 : z < 21 := by omega
  obtain ⟨v0, hfz, hv0⟩ := mixed_at h hz5
  have hv0r : v0.1.1 = ρ := by
    rw [← hρ, ← hv0]
    rfl
  have hR := mixed_realizes h
  have hne : v0.1 ≠ oRow r s b h.hbr h.hbs := by
    intro e
    apply hρb
    rw [← hv0r, e]
    rfl
  have hnot : v0.1 ∉ ({oRow r s b h.hbr h.hbs} : Finset ↥((Dset 2 (rows2 r s))ᶜ)) := by
    rw [Finset.mem_singleton]
    exact hne
  -- the label `zl = v0.2` sits exactly at `z`
  have hcoz : ∀ j, coB mixedB.D j z = false := by
    intro j
    cases hcb : coB mixedB.D j z
    · rfl
    · obtain ⟨a, a', _, h2, _⟩ := coB_spec hcb
      rcases hz with rfl | rfl
      · have e : mixedB.D.getD 1 [] = [0, 2] := rfl
        rw [e] at h2
        simp at h2
      · have e : mixedB.D.getD 3 [] = [4, 6] := rfl
        rw [e] at h2
        simp at h2
  have huz : ∀ j, mixedF G r s b αl δl c1 d1 d2 j = some v0 → j = z := by
    intro j hj
    rcases hR.f_co j z v0 hj hfz with e | e
    · exact e
    · rw [hcoz j] at e
      exact absurd e (by decide)
  have hfz' : mixedF G r s b αl δl c1 d1 d2 z = some (v0.1, v0.2) := hfz
  have hMz : selMask (fun i => mixedF G r s b αl δl c1 d1 d2 i = some (v0.1, v0.2)) 21 = 2 ^ z :=
    selMask_single hz21 hfz' huz
  have hM0 : ∀ m, m ≠ v0.2 → (∀ x' ∈ X, mixedF G r s b αl δl c1 d1 d2 x' ≠ some (v0.1, m)) →
      selMask (fun i => mixedF G r s b αl δl c1 d1 d2 i = some (v0.1, m)) 21 = 0 := by
    intro m hm hX0
    apply selMask_none
    intro j hj
    rcases hidx j _ hj hv0r with e | hjX
    · rw [e, hfz] at hj
      exact hm (congrArg Prod.snd (Option.some.inj hj)).symm
    · exact hX0 j hjX hj
  -- the label at the extra index
  have hm1 : ∃ m1, m1 ≠ v0.2 ∧
      selMask (fun i => mixedF G r s b αl δl c1 d1 d2 i = some (v0.1, m1)) 21 =
        (X.map fun x => 2 ^ x).sum ∧
      ∀ m, m ≠ v0.2 → m ≠ m1 →
        selMask (fun i => mixedF G r s b αl δl c1 d1 d2 i = some (v0.1, m)) 21 = 0 := by
    rcases X with _ | ⟨x1, _ | ⟨x2, X⟩⟩
    · obtain ⟨m1, hm1⟩ := one_more v0.2
      exact ⟨m1, hm1, hM0 m1 hm1 (fun _ h => by simp at h),
        fun m hm _ => hM0 m hm (fun _ h => by simp at h)⟩
    · obtain ⟨u1, hfx, hu1⟩ := hX' x1 (List.mem_singleton_self _)
      have hu1e : u1.1 = v0.1 := Subtype.ext (hu1.trans hv0r.symm)
      have hx21 : x1 < 21 := hR.f_lt x1 u1 hfx
      have hfx' : mixedF G r s b αl δl c1 d1 d2 x1 = some (v0.1, u1.2) := by
        rw [hfx, ← hu1e]
      have hne1 : u1.2 ≠ v0.2 := by
        intro e
        have h1 : mixedF G r s b αl δl c1 d1 d2 x1 = some v0 := by rw [hfx', e]
        exact hzX (by rw [huz x1 h1]; exact List.mem_singleton_self _)
      have huniq : ∀ j, mixedF G r s b αl δl c1 d1 d2 j = some (v0.1, u1.2) → j = x1 := by
        intro j hj
        rcases hidx j _ hj hv0r with e | e
        · rw [e, hfz] at hj
          exact absurd (congrArg Prod.snd (Option.some.inj hj)) (Ne.symm hne1)
        · simpa using e
      refine ⟨u1.2, hne1, ?_, fun m hm hm' => hM0 m hm ?_⟩
      · rw [selMask_single hx21 hfx' huniq]
        simp
      · intro x' hx' hfx''
        rw [List.mem_singleton] at hx'
        rw [hx', hfx'] at hfx''
        exact hm' (congrArg Prod.snd (Option.some.inj hfx'')).symm
    · simp at hX
  obtain ⟨m1, hm1z, hM1, hMo⟩ := hm1
  obtain ⟨m2, m3, hz1, hz2, h12, h13, h23⟩ := two_more v0.2 m1 (Ne.symm hm1z)
  -- `zl` is free and leaves `u` unchanged
  have hnadj : ∀ l, ¬ G.adj ((oRow r s b h.hbr h.hbs).1, l) (v0.1.1, v0.2) := by
    intro l hl
    have hl' : G.adj (b, l) (includeV v0) := hl
    rw [hv0] at hl'
    rcases nmz_adj h hz _ (G.symm hl') with e | e
    · exact h.hbr e
    · exact h.hbs e
  -- the selected indices of the other rows are free indices of the certificate
  have hnd : (mixedFree ([0, 2, z] ++ X)).Nodup :=
    List.Nodup.filter _ (freeIdx_nodup 2 [] mixedNamed)
  have key : ∀ x, 0 ≤ updSum v0.1 (updSum (oRow r s b h.hbr h.hbs)
      (am G (Dset 2 (rows2 r s)) (mixedF G r s b αl δl c1 d1 d2) 21 2 c.W c.opts c.mm)) x := by
    intro x
    show 0 ≤ ∑ m, updSum (oRow r s b h.hbr h.hbs)
      (am G (Dset 2 (rows2 r s)) (mixedF G r s b αl δl c1 d1 d2) 21 2 c.W c.opts c.mm)
      (Function.update x v0.1 m)
    by_cases hL : LegalOff G (Dset 2 (rows2 r s)) (insert v0.1 {oRow r s b h.hbr h.hbs}) x
    · choose st hst using term_eq (αl := αl) (δl := δl) (b' := oRow r s b h.hbr h.hbs)
        (f := mixedF G r s b αl δl c1 d1 d2) h.b0 hne (mixed_updSum_b h c) x hL
      have hFz : FreeAt G (Dset 2 (rows2 r s)) (insert v0.1 {oRow r s b h.hbr h.hbs}) x
          (v0.1, v0.2) := by
        intro j _ hadj
        have hadj' : G.adj (includeV v0) (includeV (j, x j)) := hadj
        rw [hv0] at hadj'
        rcases nmz_adj h hz _ hadj' with e | e
        · exact (out_ne j).1 e
        · exact (out_ne j).2 e
      have hst0 : st v0.2 = 1 := (hst v0.2).2.2.2 hFz hnadj
      have hsel : ∀ i < 21, SelOff (mixedF G r s b αl δl c1 d1 d2)
          (insert v0.1 {oRow r s b h.hbr h.hbs}) x i → i ∈ mixedFree ([0, 2, z] ++ X) := by
        rintro i _ ⟨u, hu, huQ, _⟩
        unfold mixedFree
        rw [List.mem_filter]
        refine ⟨mixed_free h hu, ?_⟩
        have hni : i ∉ [0, 2, z] ++ X := by
          intro hi
          apply huQ
          have hrow : u.1 = oRow r s b h.hbr h.hbs ∨ u.1 = v0.1 := by
            rw [List.mem_append, List.mem_cons, List.mem_cons, List.mem_singleton] at hi
            rcases hi with (e | e | e) | hiX
            · rw [e] at hu
              obtain ⟨w, hw, hw'⟩ := mixed_at h (show (0 : ℕ) < 5 by norm_num)
              have e' : w = u := Option.some.inj (hw.symm.trans hu)
              subst e'
              exact Or.inl (Subtype.ext (congrArg Prod.fst hw'))
            · rw [e] at hu
              obtain ⟨w, hw, hw'⟩ := mixed_at h (show (2 : ℕ) < 5 by norm_num)
              have e' : w = u := Option.some.inj (hw.symm.trans hu)
              subst e'
              exact Or.inl (Subtype.ext (congrArg Prod.fst hw'))
            · rw [e] at hu
              have e' : v0 = u := Option.some.inj (hfz.symm.trans hu)
              subst e'
              exact Or.inr rfl
            · obtain ⟨w, hw, hw'⟩ := hX' i hiX
              have e' : w = u := Option.some.inj (hw.symm.trans hu)
              subst e'
              exact Or.inr (Subtype.ext (hw'.trans hv0r.symm))
          rcases hrow with e | e <;> rw [e]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert_self _ _
        simpa using hni
      have hT := allSub_selMask hc.all hnd _ 21 hsel
      have hu2 : uFree G (Dset 2 (rows2 r s)) (insert v0.1 {oRow r s b h.hbr h.hbs}) x
          (oRow r s b h.hbr h.hbs) αl δl ≤ 2 := uFree_le h.hαδ
      have hok :=
        stOK_of (u := uFree G (Dset 2 (rows2 r s)) (insert v0.1 {oRow r s b h.hbr h.hbs}) x
          (oRow r s b h.hbr h.hbs) αl δl) (hst m1).1 (hst m2).1 (hst m3).1
        (fun e => by
          rcases e with e | e | e
          · exact ((hst m1).2.2.1 e).1
          · exact ((hst m2).2.2.1 e).1
          · exact ((hst m3).2.2.1 e).1)
        (fun ⟨e1, e2, e3⟩ => by
          obtain ⟨l1, a1⟩ := ((hst m1).2.2.1 e1).2
          obtain ⟨l2, a2⟩ := ((hst m2).2.2.1 e2).2
          obtain ⟨l3, a3⟩ := ((hst m3).2.2.1 e3).2
          have h3 := three_le_link (b := b) (ρ := v0.1.1) h12 h13 h23 a1 a2 a3
          rw [hv0r] at h3
          omega)
      have hspec := twoRowAt_spec hT hu2 (hst m1).1 (hst m2).1 (hst m3).1 hok
      rw [sum_four _ (Ne.symm hm1z) hz1 hz2 h12 h13 h23, (hst v0.2).2.1, (hst m1).2.1, (hst m2).2.1,
        (hst m3).2.1, hMz, hM1, hMo m2 (Ne.symm hz1) (Ne.symm h12),
        hMo m3 (Ne.symm hz2) (Ne.symm h13), add_zero, hst0, gst_one]
      exact hspec
    · have h0 : ∀ m, updSum (oRow r s b h.hbr h.hbs)
          (am G (Dset 2 (rows2 r s)) (mixedF G r s b αl δl c1 d1 d2) 21 2 c.W c.opts c.mm)
          (Function.update x v0.1 m) = 0 := by
        intro m
        rw [mixed_updSum_b h c, ite_eq_right]
        intro hL'
        exact hL ((legalOff_update hnot x m).1 hL').1
      simp only [h0, Finset.sum_const_zero, le_refl]
  apply mixed_bound hmin h hc.pre
  have h1 := sum_nonneg_of_updSum v0.1 _ key
  have h2 := sum_updSum (oRow r s b h.hbr h.hbs)
    (am G (Dset 2 (rows2 r s)) (mixedF G r s b αl δl c1 d1 d2) 21 2 c.W c.opts c.mm)
  linarith

end DegreeTwo.GroupedDeletion
