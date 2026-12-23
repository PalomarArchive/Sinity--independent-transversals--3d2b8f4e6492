module

public import DegreeTwo.GroupedDeletion.Frame
public import DegreeTwo.GroupedDeletion.Sum
public import DegreeTwo.GroupedDeletion.Tables

@[expose] public section

/-!
# Two rows of type 2 with donors from one row: the deletion

`LinkedPos` is the configuration of `dtc/linked/README.md` in fixed labels; `linked_canon`
deletes the two receiving rows and applies the grouped certificate of the actual link.
-/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R]

/-- The rows `r ≠ s` receive the donors `(b, αl)`, `c1` (hitting the labels `0, 1` and `0, 2`
of `r`) and `(b, δl)`, `c2` (hitting `0, 1` and `0, 2` of `s`) and no others from outside the
two rows; row `b` has no further conflict with `r`, `s`; the conflicts between `r` and `s` form
a matching of at most two. -/
structure LinkedPos (G : Graph R) (r s b : R) (αl δl : Label) (c1 c2 : Vertex R) : Prop where
  hrs : r ≠ s
  hbr : b ≠ r
  hbs : b ≠ s
  hαδ : αl ≠ δl
  c1r : c1.1 ≠ r
  c1s : c1.1 ≠ s
  c2r : c2.1 ≠ r
  c2s : c2.1 ≠ s
  α_adj : ∀ v, G.adj (b, αl) v ↔ v = (r, 0) ∨ v = (r, 1)
  c1_adj : ∀ v, G.adj c1 v ↔ v = (r, 0) ∨ v = (r, 2)
  δ_adj : ∀ v, G.adj (b, δl) v ↔ v = (s, 0) ∨ v = (s, 1)
  c2_adj : ∀ v, G.adj c2 v ↔ v = (s, 0) ∨ v = (s, 2)
  don_r : ∀ u : Vertex R, u.1 ≠ r → u.1 ≠ s → ∀ a a' : Label, a ≠ a' → G.adj u (r, a) →
    G.adj u (r, a') → u = (b, αl) ∨ u = c1
  don_s : ∀ u : Vertex R, u.1 ≠ r → u.1 ≠ s → ∀ a a' : Label, a ≠ a' → G.adj u (s, a) →
    G.adj u (s, a') → u = (b, δl) ∨ u = c2
  b_r : ∀ l a, G.adj (b, l) (r, a) → l = αl
  b_s : ∀ l a, G.adj (b, l) (s, a) → l = δl
  link_le : (link G r s).card ≤ 2
  match_r : ∀ a d d', G.adj (r, a) (s, d) → G.adj (r, a) (s, d') → d = d'
  match_s : ∀ d a a', G.adj (r, a) (s, d) → G.adj (r, a') (s, d) → a = a'

/-- The named labels of the frame `linkedNamed`. -/
def linkedNm (b : R) (αl δl : Label) (c1 c2 : Vertex R) : ℕ → Vertex R
  | 0 => (b, αl)
  | 1 => c1
  | 2 => (b, δl)
  | _ => c2

variable {G : Graph R} {r s b : R} {αl δl : Label} {c1 c2 : Vertex R}

omit [Fintype R] in
private theorem ne_of_not_mem_D {w : R} (hw : w ∉ Dset 2 (rows2 r s)) : w ≠ r ∧ w ≠ s := by
  rw [Dset_rows2] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact hw

private theorem compl_ne (v : ↥((Dset 2 (rows2 r s))ᶜ)) : v.val ≠ r ∧ v.val ≠ s :=
  ne_of_not_mem_D (Finset.mem_compl.mp v.2)

omit [Fintype R] in
private theorem not_mem_D {v : R} (h : v ∈ Dset 2 (rows2 r s)) : v = r ∨ v = s := by
  rw [Dset_rows2] at h
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

omit [Fintype R] in
private theorem lab_r {a : ℕ} (ha : a < 4) :
    lab (rows2 r s) a = (r, (lab (rows2 r s) a).2) :=
  Prod.ext (by rw [lab_rows2_lt4 r s ha]) rfl

omit [Fintype R] in
private theorem lab_s {a : ℕ} (h4 : 4 ≤ a) (h8 : a < 8) :
    lab (rows2 r s) a = (s, (lab (rows2 r s) a).2) :=
  Prod.ext (by rw [lab_rows2_ge4 r s h4 h8]) rfl

omit [Fintype R] in
private theorem lab_val (a : ℕ) : ((lab (rows2 r s) a).2 : ℕ) = a % 4 := rfl

omit [Fintype R] in
private theorem mem_actualE2 {e : ℕ × ℕ} (he : e ∈ actualE G 2 (rows2 r s)) :
    e.1 < 4 ∧ 4 ≤ e.2 ∧ e.2 < 8 ∧ G.adj (lab (rows2 r s) e.1) (lab (rows2 r s) e.2) := by
  unfold actualE at he
  rw [List.mem_filter, mem_allPairs, decide_eq_true_eq] at he
  obtain ⟨⟨h1, h2, h3, h4⟩, hadj⟩ := he
  exact ⟨by omega, by omega, by omega, hadj⟩

private theorem countP_le_one {α : Type} {p : α → Bool} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) → l.countP p ≤ 1
  | [], _, _ => by simp
  | x :: xs, hnd, h => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases hx : p x = true
    · have h0 : xs.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hpy
        have := h x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hx hpy
        exact hnd'.1 (this ▸ hy)
      rw [List.countP_cons_of_pos hx, h0]
    · rw [List.countP_cons_of_neg hx]
      exact countP_le_one hnd'.2
        (fun x' hx' y hy => h x' (List.mem_cons_of_mem _ hx') y (List.mem_cons_of_mem _ hy))

omit [Fintype R] in
theorem linked_named (h : LinkedPos G r s b αl δl c1 c2) :
    Named G 2 (rows2 r s) linkedNamed (linkedNm b αl δl c1 c2) where
  out := by
    intro i hi
    have hi4 : i < 4 := hi
    intro hD
    interval_cases i
    · rcases not_mem_D hD with e | e
      · exact h.hbr e
      · exact h.hbs e
    · rcases not_mem_D hD with e | e
      · exact h.c1r e
      · exact h.c1s e
    · rcases not_mem_D hD with e | e
      · exact h.hbr e
      · exact h.hbs e
    · rcases not_mem_D hD with e | e
      · exact h.c2r e
      · exact h.c2s e
  adj := by
    intro i hi a ha
    have hinj := rowsInj2 h.hrs
    have e : ∀ c < 8, (lab (rows2 r s) a = lab (rows2 r s) c ↔ a = c) :=
      fun c hc => ⟨lab_inj hinj (by omega) (by omega), fun h => h ▸ rfl⟩
    have l0 : ((r, 0) : Vertex R) = lab (rows2 r s) 0 := rfl
    have l1 : ((r, 1) : Vertex R) = lab (rows2 r s) 1 := rfl
    have l2 : ((r, 2) : Vertex R) = lab (rows2 r s) 2 := rfl
    have l4 : ((s, 0) : Vertex R) = lab (rows2 r s) 4 := rfl
    have l5 : ((s, 1) : Vertex R) = lab (rows2 r s) 5 := rfl
    have l6 : ((s, 2) : Vertex R) = lab (rows2 r s) 6 := rfl
    have hi4 : i < 4 := hi
    interval_cases i
    · show G.adj (b, αl) _ ↔ a ∈ [0, 1]
      rw [h.α_adj, l0, l1, e 0 (by norm_num), e 1 (by norm_num)]
      simp
    · show G.adj c1 _ ↔ a ∈ [0, 2]
      rw [h.c1_adj, l0, l2, e 0 (by norm_num), e 2 (by norm_num)]
      simp
    · show G.adj (b, δl) _ ↔ a ∈ [4, 5]
      rw [h.δ_adj, l4, l5, e 4 (by norm_num), e 5 (by norm_num)]
      simp
    · show G.adj c2 _ ↔ a ∈ [4, 6]
      rw [h.c2_adj, l4, l6, e 4 (by norm_num), e 6 (by norm_num)]
      simp
  inj := by
    intro i hi j hj hij
    have key : ∀ v, G.adj (linkedNm b αl δl c1 c2 i) v ↔ G.adj (linkedNm b αl δl c1 c2 j) v :=
      fun v => by rw [hij]
    have k0 := key (r, 0)
    have k1 := key (r, 1)
    have k2 := key (s, 1)
    have hi4 : i < 4 := hi
    have hj4 : j < 4 := hj
    have hsr := h.hrs.symm
    interval_cases i <;> interval_cases j <;>
      first
      | rfl
      | (exfalso
         simp only [linkedNm, h.α_adj, h.c1_adj, h.δ_adj, h.c2_adj] at k0 k1 k2
         simp [Prod.ext_iff, h.hrs] at k0 k1 k2)
  don := by
    intro u hu a ha a' ha' hne hdiv hadj hadj'
    have hur : u.1 ≠ r := fun e => hu (by rw [Dset_rows2, e]; simp)
    have hus : u.1 ≠ s := fun e => hu (by rw [Dset_rows2, e]; simp)
    by_cases h4 : a < 4
    · have h4' : a' < 4 := by omega
      rw [lab_rows2_lt4 r s h4] at hadj
      rw [lab_rows2_lt4 r s h4'] at hadj'
      rcases h.don_r u hur hus ⟨a, h4⟩ ⟨a', h4'⟩ (fun e => hne (congrArg Fin.val e)) hadj hadj'
        with e | e
      · exact ⟨0, by decide, e.symm⟩
      · exact ⟨1, by decide, e.symm⟩
    · have h4' : 4 ≤ a' := by omega
      rw [lab_rows2_ge4 r s (by omega) (by omega)] at hadj
      rw [lab_rows2_ge4 r s h4' (by omega)] at hadj'
      rcases h.don_s u hur hus ⟨a - 4, by omega⟩ ⟨a' - 4, by omega⟩
        (fun e => hne (by have := congrArg Fin.val e; simp only at this; omega)) hadj hadj'
        with e | e
      · exact ⟨2, by decide, e.symm⟩
      · exact ⟨3, by decide, e.symm⟩

omit [Fintype R] in
/-- The conflicts between the two rows, as a list, form an admissible link. -/
theorem okE_actualE (h : LinkedPos G r s b αl δl c1 c2) :
    okE (actualE G 2 (rows2 r s)) = true := by
  have hnd := actualE_nodup G 2 (rows2 r s)
  unfold okE
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, fun a _ => ?_⟩
  · rw [← List.toFinset_card_of_nodup hnd]
    refine le_trans (Finset.card_le_card_of_injOn
      (fun e : ℕ × ℕ => ((lab (rows2 r s) e.1).2, (lab (rows2 r s) e.2).2)) ?_ ?_) h.link_le
    · intro e he
      rw [Finset.mem_coe, List.mem_toFinset] at he
      obtain ⟨a1, a2, a3, hadj⟩ := mem_actualE2 he
      rw [lab_r a1, lab_s a2 a3] at hadj
      rw [Finset.mem_coe, mem_link]
      exact hadj
    · intro e he e' he' hee
      rw [Finset.mem_coe, List.mem_toFinset] at he he'
      obtain ⟨a1, a2, a3, -⟩ := mem_actualE2 he
      obtain ⟨b1, b2, b3, -⟩ := mem_actualE2 he'
      have q1 := congrArg (fun p : Label × Label => (p.1 : ℕ)) hee
      have q2 := congrArg (fun p : Label × Label => (p.2 : ℕ)) hee
      simp only [lab_val] at q1 q2
      exact Prod.ext (by omega) (by omega)
  · rw [decide_eq_true_eq]
    apply countP_le_one hnd
    intro e he e' he' ht ht'
    obtain ⟨a1, a2, a3, hadj⟩ := mem_actualE2 he
    obtain ⟨b1, b2, b3, hadj'⟩ := mem_actualE2 he'
    simp only [touch, Bool.or_eq_true, beq_iff_eq] at ht ht'
    rw [lab_r a1, lab_s a2 a3] at hadj
    rw [lab_r b1, lab_s b2 b3] at hadj'
    by_cases ha4 : a < 4
    · have q1 : e.1 = e'.1 := by omega
      have hl : (lab (rows2 r s) e.1).2 = (lab (rows2 r s) e'.1).2 := by rw [q1]
      rw [hl] at hadj
      have := congrArg Fin.val (h.match_r _ _ _ hadj hadj')
      simp only [lab_val] at this
      exact Prod.ext q1 (by omega)
    · have q2 : e.2 = e'.2 := by omega
      have hl : (lab (rows2 r s) e.2).2 = (lab (rows2 r s) e'.2).2 := by rw [q2]
      rw [hl] at hadj
      have := congrArg Fin.val (h.match_s _ _ _ hadj hadj')
      simp only [lab_val] at this
      exact Prod.ext (by omega) q2

/-- The actual link is one of the listed cases. -/
theorem linked_case (h : LinkedPos G r s b αl δl c1 c2) :
    ∃ c ∈ linkedCases, c.E = actualE G 2 (rows2 r s) ∧ c.OK := by
  have hinj := rowsInj2 h.hrs
  have hN := linked_named h
  have hαc1 : ((b, αl) : Vertex R) ≠ c1 := fun e => by
    have := hN.inj 0 (by decide) 1 (by decide) e
    omega
  have hδc2 : ((b, δl) : Vertex R) ≠ c2 := fun e => by
    have := hN.inj 2 (by decide) 3 (by decide) e
    omega
  have hv := extEnum_visit (leafE := fun E => !okE E || linkedCases.any fun c => c.E == E)
    (st := stLinked) (fun e : ℕ × ℕ => G.adj (lab (rows2 r s) e.1) (lab (rows2 r s) e.2))
    (allPairs 2) linked_ok.ext ?_ ?_ (fun a => actualE_deg (G := G) hinj a)
  · change (!okE (actualE G 2 (rows2 r s)) ||
      linkedCases.any fun c => c.E == actualE G 2 (rows2 r s)) = true at hv
    rw [okE_actualE h] at hv
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hv
    obtain ⟨c, hc, hcE⟩ := hv
    exact ⟨c, hc, hcE, AllL.mem linked_ok.all hc⟩
  · intro e _ hst
    exfalso
    unfold stLinked at hst
    split_ifs at hst; omega
  · intro e he hst hA
    have hA' : G.adj (lab (rows2 r s) e.1) (lab (rows2 r s) e.2) := hA
    rw [mem_allPairs] at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    unfold stLinked at hst
    split_ifs at hst with hc
    · simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with hc | hc
      · rw [lab_r (show e.1 < 4 by omega), lab_s (show 4 ≤ e.2 by omega) (by omega)] at hA'
        have hz : (lab (rows2 r s) e.1).2 = 0 := Fin.ext (by show e.1 % 4 = 0; omega)
        rw [hz] at hA'
        have y1 : G.adj (r, 0) (b, αl) := G.symm ((h.α_adj _).mpr (Or.inl rfl))
        have y2 : G.adj (r, 0) c1 := G.symm ((h.c1_adj _).mpr (Or.inl rfl))
        rcases nbr_cases G y1 y2 hαc1 hA' with q | q
        · exact h.hbs (congrArg Prod.fst q).symm
        · exact h.c1s (congrArg Prod.fst q).symm
      · rw [lab_r (show e.1 < 4 by omega), lab_s (show 4 ≤ e.2 by omega) (by omega)] at hA'
        have hz : (lab (rows2 r s) e.2).2 = 0 := Fin.ext (by show e.2 % 4 = 0; omega)
        rw [hz] at hA'
        have y1 : G.adj (s, 0) (b, δl) := G.symm ((h.δ_adj _).mpr (Or.inl rfl))
        have y2 : G.adj (s, 0) c2 := G.symm ((h.c2_adj _).mpr (Or.inl rfl))
        rcases nbr_cases G y1 y2 hδc2 (G.symm hA') with q | q
        · exact h.hbr (congrArg Prod.fst q).symm
        · exact h.c2r (congrArg Prod.fst q).symm

omit [Fintype R] in
private theorem c1_fst (h : LinkedPos G r s b αl δl c1 c2) : c1.1 ≠ b := by
  intro hc
  have hadj : G.adj (b, c1.2) (r, 0) := by
    have := (h.c1_adj (r, 0)).mpr (Or.inl rfl)
    rw [← hc]
    exact this
  have hl := h.b_r _ _ hadj
  have e : ((b, αl) : Vertex R) = c1 := Prod.ext hc.symm hl.symm
  have := (linked_named h).inj 0 (by decide) 1 (by decide) e
  omega

omit [Fintype R] in
private theorem c2_fst (h : LinkedPos G r s b αl δl c1 c2) : c2.1 ≠ b := by
  intro hc
  have hadj : G.adj (b, c2.2) (s, 0) := by
    have := (h.c2_adj (s, 0)).mpr (Or.inl rfl)
    rw [← hc]
    exact this
  have hl := h.b_s _ _ hadj
  have e : ((b, δl) : Vertex R) = c2 := Prod.ext hc.symm hl.symm
  have := (linked_named h).inj 2 (by decide) 3 (by decide) e
  omega

/-- The margins of all outside choices have a nonnegative sum. -/
private theorem linked_sum (h : LinkedPos G r s b αl δl c1 c2) {c : LCase}
    (hcE : c.E = actualE G 2 (rows2 r s)) (hc : c.OK) :
    0 ≤ ∑ x : Choice ↥((Dset 2 (rows2 r s))ᶜ),
      am G (Dset 2 (rows2 r s)) (frameF G 2 (rows2 r s) (linkedNm b αl δl c1 c2) linkedNamed.length)
        (frameB 2 (actualE G 2 (rows2 r s)) linkedNamed).D.length 2 c.W c.opts c.mm x := by
  have hinj := rowsInj2 h.hrs
  have hN := linked_named h
  have hc1 := c1_fst h
  have hc2 := c2_fst h
  have hbD : b ∈ (Dset 2 (rows2 r s))ᶜ := by
    rw [Finset.mem_compl]
    intro hb
    rcases not_mem_D hb with e | e
    · exact h.hbr e
    · exact h.hbs e
  obtain ⟨b', rfl⟩ : ∃ b' : ↥((Dset 2 (rows2 r s))ᶜ), b'.val = b := ⟨⟨b, hbD⟩, rfl⟩
  have hn : (frameB 2 (actualE G 2 (rows2 r s)) linkedNamed).D.length = 20 := rfl
  have hl4 : linkedNamed.length = 4 := rfl
  have hα :
      frameF G 2 (rows2 r s) (linkedNm b'.val αl δl c1 c2) linkedNamed.length 0 = some (b', αl) :=
    (frameF_named (G := G) (k := 2) (rows := rows2 r s) (nm := linkedNm b'.val αl δl c1 c2)
      (show 0 < linkedNamed.length by decide)).trans (outV_includeV (b', αl))
  have hδ :
      frameF G 2 (rows2 r s) (linkedNm b'.val αl δl c1 c2) linkedNamed.length 2 = some (b', δl) :=
    (frameF_named (G := G) (k := 2) (rows := rows2 r s) (nm := linkedNm b'.val αl δl c1 c2)
      (show 2 < linkedNamed.length by decide)).trans (outV_includeV (b', δl))
  have honly : ∀ i u, frameF G 2 (rows2 r s) (linkedNm b'.val αl δl c1 c2) linkedNamed.length i =
      some u → u.1 = b' → i = 0 ∨ i = 2 := by
    intro i u hfu hub
    have hub' : (includeV u).1 = b'.val := congrArg Subtype.val hub
    have hu : includeV u = (b'.val, u.2) := Prod.ext hub' rfl
    by_cases hi : i < linkedNamed.length
    · rw [frameF_named hi] at hfu
      have e := outV_some hfu
      have hi4 : i < 4 := hi
      interval_cases i
      · exact Or.inl rfl
      · exfalso
        apply hc1
        rw [← hub']
        exact congrArg Prod.fst e.symm
      · exact Or.inr rfl
      · exfalso
        apply hc2
        rw [← hub']
        exact congrArg Prod.fst e.symm
    · exfalso
      rw [not_lt] at hi
      obtain ⟨hlt, hadj, hnn⟩ := frameF_single hfu hi
      rw [hl4] at hlt hadj hi hnn
      rw [hu] at hadj hnn
      by_cases ha : (i - 4) / 2 < 4
      · rw [lab_r ha] at hadj
        have := h.b_r _ _ hadj
        exact hnn 0 (by norm_num) (by rw [this]; rfl)
      · rw [lab_s (by omega) (by omega)] at hadj
        have := h.b_s _ _ hadj
        exact hnn 2 (by norm_num) (by rw [this]; rfl)
  have hαf : ∀ v : Vertex ↥((Dset 2 (rows2 r s))ᶜ), ¬ G.adj (includeV (b', αl)) (includeV v) := by
    intro v hv
    rcases (h.α_adj _).mp hv with e | e
    · exact (compl_ne v.1).1 (congrArg Prod.fst e)
    · exact (compl_ne v.1).1 (congrArg Prod.fst e)
  have hδf : ∀ v : Vertex ↥((Dset 2 (rows2 r s))ᶜ), ¬ G.adj (includeV (b', δl)) (includeV v) := by
    intro v hv
    rcases (h.δ_adj _).mp hv with e | e
    · exact (compl_ne v.1).2 (congrArg Prod.fst e)
    · exact (compl_ne v.1).2 (congrArg Prod.fst e)
  have hnd : (linkedFree c.E).Nodup := (freeIdx_nodup 2 c.E linkedNamed).filter _
  apply sum_nonneg_of_updSum b'
  intro x
  rw [updSum_donorRow h.hαδ (by rw [hn]; norm_num) (by rw [hn]; norm_num) (by norm_num) hα hδ
    honly hαf hδf]
  split_ifs
  · apply linkedAt_spec _ (uFree_le h.hαδ)
    have hQ : ∀ i < (frameB 2 (actualE G 2 (rows2 r s)) linkedNamed).D.length,
        SelOff (frameF G 2 (rows2 r s) (linkedNm b'.val αl δl c1 c2) linkedNamed.length) {b'} x i →
        i ∈ linkedFree c.E := by
      intro i _ hsel
      obtain ⟨u, hfu, hub, _⟩ := hsel
      have hu1 : u.1 ≠ b' := fun e => hub (Finset.mem_singleton.mpr e)
      rw [hcE]
      unfold linkedFree
      rw [List.mem_filter]
      refine ⟨frameF_free hinj (describes_actualE (G := G) hinj) (actualE_nodup G 2 _)
        (actualE_ord G 2 _) hN hfu, ?_⟩
      have h0 : i ≠ 0 := by
        rintro rfl
        exact hu1 (congrArg Prod.fst (Option.some.inj (hα.symm.trans hfu))).symm
      have h2 : i ≠ 2 := by
        rintro rfl
        exact hu1 (congrArg Prod.fst (Option.some.inj (hδ.symm.trans hfu))).symm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨h0, h2⟩
    exact allSub_selMask (P := c.P) hc.all hnd _ _ hQ
  · exact le_refl 0

/-- **`dtc/linked`, the deletion.** The configuration `LinkedPos` does not occur in a smallest
counterexample. -/
theorem linked_canon (hmin : BigCrit G) (h : LinkedPos G r s b αl δl c1 c2) : False := by
  have hinj := rowsInj2 h.hrs
  obtain ⟨c, -, hcE, hc⟩ := linked_case h
  have hW := frame_realizes hinj (describes_actualE (G := G) hinj) (linked_named h)
  have hp : gpre (frameB 2 (actualE G 2 (rows2 r s)) linkedNamed) c.mv c.opts c.mm c.W = true := by
    have := hc.pre
    unfold LCase.pre linkedB at this
    rw [hcE] at this
    exact this
  have hcard : (Dset 2 (rows2 r s)).card = 2 := card_Dset hinj
  have h4 := hmin.four r
  exact no_group hmin hW hp (linked_sum h hcE hc) rfl

end DegreeTwo.GroupedDeletion
