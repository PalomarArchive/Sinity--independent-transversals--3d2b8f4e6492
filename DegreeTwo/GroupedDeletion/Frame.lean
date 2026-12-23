module

public import DegreeTwo.Cover.ThreeRow
public import DegreeTwo.GroupedDeletion.Sound

@[expose] public section

/-!
# Frames: a boundary from named outside labels

Delete the rows `rows 0 … rows (k-1)`. Given the outside labels `nm 0 … nm (m-1)` with their
exact sets of deleted neighbours (`named`), such that every outside label with two neighbours in
one deleted row is among them (`Named`), the frame `frameB k E named` is realized (`WRealizes`)
by `frameF`: index `i < m` carries `nm i`, and the indices `m + 2a`, `m + 2a + 1` carry the
outside neighbours of the deleted label `a` that are not named, in an arbitrary order.
-/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R]

/-- The outside neighbours of the deleted label `a` other than `nm 0 … nm (m-1)`. -/
def rest (G : Graph R) (k : ℕ) (rows : ℕ → R) (nm : ℕ → Vertex R) (m a : ℕ) :
    List (Vertex ↥((Dset k rows)ᶜ)) :=
  (Finset.univ.filter fun u : Vertex ↥((Dset k rows)ᶜ) =>
    G.adj (includeV u) (lab rows a) ∧ ∀ i < m, nm i ≠ includeV u).toList

/-- The outside label at an index of the frame. -/
def frameF (G : Graph R) (k : ℕ) (rows : ℕ → R) (nm : ℕ → Vertex R) (m i : ℕ) :
    Option (Vertex ↥((Dset k rows)ᶜ)) :=
  if i < m then outV (Dset k rows) (nm i)
  else if i < m + 8 * k then (rest G k rows nm m ((i - m) / 2))[(i - m) % 2]? else none

/-- `nm i` is an outside label whose deleted neighbours are exactly `named[i]`; the `nm i` are
distinct; every outside label with two neighbours in one deleted row is one of them. -/
structure Named (G : Graph R) (k : ℕ) (rows : ℕ → R) (named : List (List ℕ))
    (nm : ℕ → Vertex R) : Prop where
  out : ∀ i < named.length, (nm i).1 ∉ Dset k rows
  adj : ∀ i < named.length, ∀ a < 4 * k, (G.adj (nm i) (lab rows a) ↔ a ∈ named.getD i [])
  inj : ∀ i < named.length, ∀ j < named.length, nm i = nm j → i = j
  don : ∀ u : Vertex R, u.1 ∉ Dset k rows → ∀ a < 4 * k, ∀ a' < 4 * k, a ≠ a' → a / 4 = a' / 4 →
    G.adj u (lab rows a) → G.adj u (lab rows a') → ∃ i < named.length, nm i = u

variable {G : Graph R} {k : ℕ} {rows : ℕ → R} {named : List (List ℕ)} {nm : ℕ → Vertex R}

/-! ## The list `frameD` -/

private lemma frameD_getD_lt {k i : ℕ} {named : List (List ℕ)} (hi : i < named.length) :
    (frameD k named).getD i [] = named.getD i [] := by
  rw [frameD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

private lemma frameD_getD_ge {k i : ℕ} {named : List (List ℕ)} (h1 : named.length ≤ i)
    (h2 : i < named.length + 8 * k) : (frameD k named).getD i [] = [(i - named.length) / 2] := by
  rw [frameD, List.getD_eq_getElem?_getD, List.getElem?_append_right h1, List.getElem?_map,
    List.getElem?_range (show i - named.length < 8 * k by omega)]
  rfl

private lemma map_getD_range {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ, List.getD_cons_zero,
      ih]

private lemma countP_named (named : List (List ℕ)) (a : ℕ) :
    named.countP (fun d => d.contains a) =
      ((List.range named.length).filter fun i => (named.getD i []).contains a).length := by
  conv_lhs => rw [← map_getD_range named []]
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

/-! ## Basic facts about `frameF` -/

theorem frameF_named {i : ℕ} (hi : i < named.length) :
    frameF G k rows nm named.length i = outV (Dset k rows) (nm i) := by
  unfold frameF
  rw [ite_eq_left hi]

/-- A named index carries its label. -/
theorem frameF_named_some (hN : Named G k rows named nm) {i : ℕ} (hi : i < named.length) :
    ∃ u, frameF G k rows nm named.length i = some u ∧ includeV u = nm i := by
  rw [frameF_named hi]
  unfold outV
  rw [dite_eq_right (hN.out i hi)]
  exact ⟨_, rfl, rfl⟩

private lemma frameF_get {m i : ℕ} {u : Vertex ↥((Dset k rows)ᶜ)}
    (h : frameF G k rows nm m i = some u) (hi : m ≤ i) :
    i < m + 8 * k ∧ (rest G k rows nm m ((i - m) / 2))[(i - m) % 2]? = some u := by
  unfold frameF at h
  rw [ite_eq_right (show ¬ i < m by omega)] at h
  by_cases h2 : i < m + 8 * k
  · rw [ite_eq_left h2] at h
    exact ⟨h2, h⟩
  · rw [ite_eq_right h2] at h
    cases h

/-- The label at an index beyond the named ones is an outside neighbour of the deleted label
`(i - m) / 2` and is not named. -/
theorem frameF_single {m i : ℕ} {u : Vertex ↥((Dset k rows)ᶜ)}
    (h : frameF G k rows nm m i = some u) (hi : m ≤ i) :
    i < m + 8 * k ∧ G.adj (includeV u) (lab rows ((i - m) / 2)) ∧ ∀ j < m, nm j ≠ includeV u := by
  obtain ⟨h2, hg⟩ := frameF_get h hi
  have hm := List.mem_of_getElem? hg
  unfold rest at hm
  rw [Finset.mem_toList, Finset.mem_filter] at hm
  exact ⟨h2, hm.2.1, hm.2.2⟩

/-! ## Counting the neighbours of a deleted label -/

/-- The not named outside neighbours, the named ones and the conflicts inside the deleted rows of
a deleted label number at most two. -/
private lemma rest_bound (hinj : RowsInj k rows) (hN : Named G k rows named nm) {a : ℕ}
    (ha : a < 4 * k) {E : List (ℕ × ℕ)} (hEnd : E.Nodup)
    (hEa : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 4 * k ∧ G.adj (lab rows e.1) (lab rows e.2)) :
    (rest G k rows nm named.length a).length + named.countP (fun d => d.contains a) +
      E.countP (touch a) ≤ 2 := by
  let o : ℕ × ℕ → ℕ := fun e => if e.1 = a then e.2 else e.1
  let L1 : List (Vertex R) := (rest G k rows nm named.length a).map includeV
  let I : List ℕ := (List.range named.length).filter fun i => (named.getD i []).contains a
  let L2 : List (Vertex R) := I.map nm
  let L3 : List (Vertex R) := (E.filter (touch a)).map fun e => lab rows (o e)
  have h1 :
      ∀ v ∈ L1, v.1 ∉ Dset k rows ∧ G.adj (lab rows a) v ∧ ∀ i < named.length, nm i ≠ v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hu' : u ∈ (Finset.univ.filter fun u : Vertex ↥((Dset k rows)ᶜ) =>
        G.adj (includeV u) (lab rows a) ∧ ∀ i < named.length, nm i ≠ includeV u) :=
      Finset.mem_toList.mp hu
    rw [Finset.mem_filter] at hu'
    exact ⟨Finset.mem_compl.mp u.1.2, G.symm hu'.2.1, hu'.2.2⟩
  have hI : ∀ i ∈ I, i < named.length ∧ a ∈ named.getD i [] := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := List.mem_filter.mp hi
    exact ⟨List.mem_range.mp hi1, List.contains_iff_mem.mp hi2⟩
  have h2 :
      ∀ v ∈ L2, v.1 ∉ Dset k rows ∧ G.adj (lab rows a) v ∧ ∃ i < named.length, nm i = v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    obtain ⟨him, hai⟩ := hI i hi
    exact ⟨hN.out i him, G.symm ((hN.adj i him a ha).mpr hai), i, him, rfl⟩
  have hE3 : ∀ e ∈ E.filter (touch a), o e < 4 * k ∧ G.adj (lab rows a) (lab rows (o e)) ∧
      e.1 < e.2 ∧ e.2 < 4 * k ∧ (e.1 = a ∨ e.2 = a) := by
    intro e he
    rw [List.mem_filter] at he
    obtain ⟨he, ht⟩ := he
    simp only [touch, Bool.or_eq_true, beq_iff_eq] at ht
    obtain ⟨h12, h2k, hadj⟩ := hEa e he
    refine ⟨?_, ?_, h12, h2k, ht⟩
    · simp only [o]
      split_ifs <;> omega
    · simp only [o]
      split_ifs with h
      · rw [← h]
        exact hadj
      · have h2 : e.2 = a := by tauto
        rw [← h2]
        exact G.symm hadj
  have h3 : ∀ v ∈ L3, v.1 ∈ Dset k rows ∧ G.adj (lab rows a) v := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hlt, hadj, -⟩ := hE3 e he
    exact ⟨mem_Dset_iff.mpr ⟨o e, hlt, rfl⟩, hadj⟩
  have nd1 : L1.Nodup :=
    (Finset.nodup_toList _).map_on fun x _ y _ h => OneRow.includeV_inj h
  have nd2 : L2.Nodup :=
    (List.nodup_range.filter _).map_on fun i hi j hj h =>
      hN.inj i (hI i hi).1 j (hI j hj).1 h
  have nd3 : L3.Nodup := by
    refine (hEnd.filter _).map_on fun x hx y hy h => ?_
    obtain ⟨hox, -, hx12, hx2, hxa⟩ := hE3 x hx
    obtain ⟨hoy, -, hy12, hy2, hya⟩ := hE3 y hy
    have := lab_inj hinj hox hoy h
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only [o] at this hx12 hy12 hxa hya hx2 hy2
    rw [Prod.mk.injEq]
    split_ifs at this <;> omega
  have hL : (L1 ++ L2 ++ L3).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨nd1, nd2, ?_⟩, nd3, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, he⟩ := (h2 y hy).2.2
      exact (h1 x hx).2.2 i hi (he.trans hxy.symm)
    · intro x hx y hy hxy
      have hy3 := (h3 y hy).1
      rw [← hxy] at hy3
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact (h1 x hx).1 hy3
      · exact (h2 x hx).1 hy3
  have hsub : (L1 ++ L2 ++ L3).toFinset ⊆ Finset.univ.filter fun y => G.adj (lab rows a) y := by
    intro v hv
    rw [List.mem_toFinset, List.mem_append, List.mem_append] at hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hv with (hv | hv) | hv
    · exact (h1 v hv).2.1
    · exact (h2 v hv).2.1
    · exact (h3 v hv).2
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hL, List.length_append, List.length_append] at hc
  have hc2 := OneRow.card_adj_le G (lab rows a)
  have e1 : L1.length = (rest G k rows nm named.length a).length := by
    simp only [L1, List.length_map]
  have e2 : L2.length = named.countP (fun d => d.contains a) := by
    simp only [L2, I, List.length_map]
    rw [countP_named]
  have e3 : L3.length = E.countP (touch a) := by
    simp only [L3, List.length_map]
    rw [List.countP_eq_length_filter]
  omega

/-! ## The frame is realized -/

/-- An outside neighbour of the deleted label `a` that is not named sits at one of the two
indices of `a`. -/
theorem frameF_cover (hinj : RowsInj k rows) (hN : Named G k rows named nm) {a : ℕ}
    (ha : a < 4 * k) {u : Vertex ↥((Dset k rows)ᶜ)} (hu : G.adj (includeV u) (lab rows a))
    (hnn : ∀ j < named.length, nm j ≠ includeV u) :
    frameF G k rows nm named.length (named.length + 2 * a) = some u ∨
    frameF G k rows nm named.length (named.length + 2 * a + 1) = some u := by
  have hmem : u ∈ rest G k rows nm named.length a := by
    unfold rest
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hu, hnn⟩
  have hb := rest_bound hinj hN ha (E := []) List.nodup_nil (by simp)
  rw [List.countP_nil] at hb
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hj2 : j = 0 ∨ j = 1 := by omega
  unfold frameF
  rw [ite_eq_right (show ¬ named.length + 2 * a < named.length by omega),
    ite_eq_left (show named.length + 2 * a < named.length + 8 * k by omega),
    ite_eq_right (show ¬ named.length + 2 * a + 1 < named.length by omega),
    ite_eq_left (show named.length + 2 * a + 1 < named.length + 8 * k by omega),
    show (named.length + 2 * a - named.length) / 2 = a by omega,
    show (named.length + 2 * a - named.length) % 2 = 0 by omega,
    show (named.length + 2 * a + 1 - named.length) / 2 = a by omega,
    show (named.length + 2 * a + 1 - named.length) % 2 = 1 by omega]
  rcases hj2 with rfl | rfl
  · exact Or.inl hj
  · exact Or.inr hj

/-- **The frame is realized.** The entries of `named` must be deleted labels (`hlt`, by `decide`
for a concrete frame). -/
theorem frame_realizes (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    (hN : Named G k rows named nm) (hlt : ∀ d ∈ named, ∀ a ∈ d, a < 4 * k := by decide) :
    WRealizes G (Dset k rows) (frameB k E named) rows (frameF G k rows nm named.length) where
  card := card_Dset hinj
  rows_inj := hinj
  rows_mem := by
    intro r
    show r ∈ Dset k rows ↔ ∃ i < k, rows i = r
    unfold Dset
    simp
  f_lt := by
    intro i u h
    show i < (frameD k named).length
    rw [frameD, List.length_append, List.length_map, List.length_range]
    by_cases hi : i < named.length
    · omega
    · have := (frameF_single h (by omega)).1
      omega
  f_adj := by
    intro i u h a ha
    replace ha : a ∈ (frameD k named).getD i [] := ha
    by_cases hi : i < named.length
    · rw [frameD_getD_lt hi] at ha
      rw [frameF_named hi] at h
      rw [outV_some h]
      have hmem : named.getD i [] ∈ named := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact (hN.adj i hi a (hlt _ hmem a ha)).mpr ha
    · obtain ⟨hlt', hadj, -⟩ := frameF_single h (show named.length ≤ i by omega)
      rw [frameD_getD_ge (k := k) (named := named) (i := i) (by omega) hlt',
        List.mem_singleton] at ha
      rw [ha]
      exact hadj
  f_co := by
    intro i j u hi hj
    show i = j ∨ coB (frameD k named) i j = true
    by_cases hi' : i < named.length <;> by_cases hj' : j < named.length
    · left
      rw [frameF_named hi'] at hi
      rw [frameF_named hj'] at hj
      exact hN.inj i hi' j hj' ((outV_some hi).symm.trans (outV_some hj))
    · exfalso
      rw [frameF_named hi'] at hi
      exact (frameF_single hj (by omega)).2.2 i hi' (outV_some hi).symm
    · exfalso
      rw [frameF_named hj'] at hj
      exact (frameF_single hi (by omega)).2.2 j hj' (outV_some hj).symm
    · obtain ⟨hi8, hia, hin⟩ := frameF_single hi (by omega)
      obtain ⟨hj8, hja, -⟩ := frameF_single hj (by omega)
      by_cases hq : (i - named.length) / 2 = (j - named.length) / 2
      · left
        have hgi := (frameF_get hi (by omega)).2
        have hgj := (frameF_get hj (by omega)).2
        rw [hq] at hgi
        obtain ⟨p1, e1⟩ := List.getElem?_eq_some_iff.mp hgi
        obtain ⟨p2, e2⟩ := List.getElem?_eq_some_iff.mp hgj
        have hnd : (rest G k rows nm named.length ((j - named.length) / 2)).Nodup :=
          Finset.nodup_toList _
        have := (hnd.getElem_inj_iff).mp (e1.trans e2.symm)
        omega
      · by_cases hr : (i - named.length) / 2 / 4 = (j - named.length) / 2 / 4
        · exfalso
          obtain ⟨i', hi'', he⟩ := hN.don (includeV u) (Finset.mem_compl.mp u.1.2) _
            (by omega) _ (by omega) hq hr hia hja
          exact hin i' hi'' he
        · right
          have e : coB (frameD k named) i j =
              ((i - named.length) / 2 / 4 != (j - named.length) / 2 / 4) := by
            unfold coB
            rw [frameD_getD_ge (k := k) (named := named) (i := i) (by omega) hi8,
              frameD_getD_ge (k := k) (named := named) (i := j) (by omega) hj8]
          rw [e, bne_iff_ne]
          exact hr
  cover := by
    intro u a ha hadj
    replace ha : a < 4 * k := ha
    by_cases hn : ∃ j < named.length, nm j = includeV u
    · obtain ⟨j, hj, he⟩ := hn
      refine ⟨j, ?_, ?_⟩
      · rw [frameF_named hj, he, outV_includeV]
      · show a ∈ (frameD k named).getD j []
        rw [frameD_getD_lt hj]
        refine (hN.adj j hj a ha).mp ?_
        rw [he]
        exact hadj
    · have hnn : ∀ j < named.length, nm j ≠ includeV u := fun j hj he => hn ⟨j, hj, he⟩
      rcases frameF_cover hinj hN ha hadj hnn with h | h
      · refine ⟨_, h, ?_⟩
        show a ∈ (frameD k named).getD _ []
        rw [frameD_getD_ge (k := k) (named := named) (i := named.length + 2 * a) (by omega)
          (by omega), List.mem_singleton]
        omega
      · refine ⟨_, h, ?_⟩
        show a ∈ (frameD k named).getD _ []
        rw [frameD_getD_ge (k := k) (named := named) (i := named.length + 2 * a + 1) (by omega)
          (by omega), List.mem_singleton]
        omega
  internal := by
    intro a ha a' ha' h
    exact mem_of_inE ((hE a a' ha ha').mpr h)

/-! ## Free indices -/

/-- Only free indices carry a label: a deleted label with `c` named neighbours and `d`
conflicts inside the deleted rows has at most `2 - c - d` further outside neighbours. -/
theorem frameF_free (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    (hEnd : E.Nodup) (hEord : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 4 * k) (hN : Named G k rows named nm)
    {i : ℕ} {u : Vertex ↥((Dset k rows)ᶜ)} (h : frameF G k rows nm named.length i = some u) :
    i ∈ freeIdx k E named := by
  unfold freeIdx
  by_cases hi : i < named.length
  · exact List.mem_append_left _ (List.mem_range.mpr hi)
  · obtain ⟨hlt, hg⟩ := frameF_get h (show named.length ≤ i by omega)
    have hp := (List.getElem?_eq_some_iff.mp hg).1
    have hb := rest_bound hinj hN (a := (i - named.length) / 2) (by omega) hEnd
      (fun e he => by
        have ho := hEord e he
        exact ⟨ho.1, ho.2, (hE e.1 e.2 (by omega) ho.2).mp (inE_of_mem he)⟩)
    apply List.mem_append_right
    rw [List.mem_map]
    refine ⟨i - named.length, ?_, by omega⟩
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    unfold usedAt
    exact ⟨by omega, by omega⟩

theorem freeIdx_nodup (k : ℕ) (E : List (ℕ × ℕ)) (named : List (List ℕ)) :
    (freeIdx k E named).Nodup := by
  unfold freeIdx
  rw [List.nodup_append]
  refine ⟨List.nodup_range, (List.nodup_range.filter _).map
    (fun x y h => Nat.add_right_cancel h), ?_⟩
  intro x hx y hy hxy
  rw [List.mem_range] at hx
  obtain ⟨S, -, rfl⟩ := List.mem_map.mp hy
  omega

omit [Fintype R] in
theorem actualE_nodup (G : Graph R) (k : ℕ) (rows : ℕ → R) : (actualE G k rows).Nodup :=
  (nodup_allPairs k).filter _

omit [Fintype R] in
theorem actualE_ord (G : Graph R) (k : ℕ) (rows : ℕ → R) :
    ∀ e ∈ actualE G k rows, e.1 < e.2 ∧ e.2 < 4 * k := by
  intro e he
  unfold actualE at he
  have h := mem_allPairs.mp (List.mem_filter.mp he).1
  exact ⟨h.2.2.1, h.2.1⟩

end DegreeTwo.GroupedDeletion
