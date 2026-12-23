module

public import DegreeTwo.Cover.Enum
public import DegreeTwo.Cover.GenDefs

@[expose] public section

/-!
# Meaning of the generalized jobs

`sym_bound` is the soundness of a certificate found through a symmetry of the
deleted labels (with optional forbidden pairs, justified by the caller);
`GJob.core` and `gext_core` are the analogues of `Job.core` and `ext_core`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Cover
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-! ## Helpers on the image boundary -/

private theorem getD_lt {α : Type} {l : List α} {d : α} {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, hn]

theorem mem_mapD {π d : List ℕ} {b : ℕ} : b ∈ mapD π d ↔ ∃ a ∈ d, π.getD a 0 = b := by
  unfold mapD
  rw [(perm_isort _).mem_iff, List.mem_map]

theorem symOrder_perm (π : List ℕ) {T : List (List ℕ)} (hT : T.length ≤ 32) :
    (symOrder π T).Perm (List.range T.length) := by
  unfold symOrder
  have e : ((List.range T.length).map fun i => 32 * dkey (mapD π (T.getD i [])) + i).map (· % 32) =
      List.range T.length := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (List.range T.length)]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply, id_eq]
    omega
  have h := (perm_isort ((List.range T.length).map fun i =>
    32 * dkey (mapD π (T.getD i [])) + i)).map (· % 32)
  rw [e] at h
  exact h

theorem symD_getD (π : List ℕ) (T : List (List ℕ)) {i : ℕ} (hi : i < (symOrder π T).length) :
    (symD π T).getD i [] = mapD π (T.getD ((symOrder π T).getD i 0) []) := by
  unfold symD
  rw [getD_lt (by rw [List.length_map]; exact hi), List.getElem_map, getD_lt hi]

/-- **A certificate for a symmetric image of the boundary.** Let the rows `rows 0 … rows (k-1)`
realize the boundary `⟨k, E, T, []⟩` with outside labels `f`, and let the entry `c` pass the
checker and have the image of that boundary under the symmetry `π`, with forbidden pairs
`c.B.forb`. Index `j` of `c` is the old index `(symOrder π T).getD j 0`. If the labels at the
old indices of every forbidden pair are never selected together, and the bound holds on the
remaining rows, it holds for `G`. -/
theorem sym_bound {G : Graph R} {k : ℕ} {rows : ℕ → R} (hinj : RowsInj k rows) (hk4 : k ≤ 4)
    {E : List (ℕ × ℕ)} {T : List (List ℕ)} {f : ℕ → Option (Vertex ↥((Dset k rows)ᶜ))}
    (hR : Realizes G (Dset k rows) ⟨k, E, T, []⟩ rows f) (hT : T.length ≤ 32)
    (hTa : ∀ d ∈ T, ∀ a ∈ d, a < 4 * k)
    {π : List ℕ} (hπ : validSym k π = true) {c : Entry} (hc : c.ok = true)
    (hB : eqBS c.B k (symE π E) (symD π T) c.B.forb = true)
    (hforb : ∀ e ∈ c.B.forb, ∀ x : Choice ↥((Dset k rows)ᶜ), OutLegal G (Dset k rows) x →
      ¬ (Sel f x ((symOrder π T).getD e.1 0) ∧ Sel f x ((symOrder π T).getD e.2 0)))
    (hmin : Crit G) (hk1 : 1 ≤ k) (hk : k < Fintype.card R)
    (ht : Equality.Tightened c ∨ (k = 2 ∧ Big G)) : False := by
  /- the symmetry on labels -/
  simp only [validSym, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hπ
  obtain ⟨⟨⟨_, hPlt⟩, hPinj⟩, hProw⟩ := hπ
  have hPinj' : ∀ a < 4 * k, ∀ b < 4 * k, π.getD a 0 = π.getD b 0 → a = b := by
    intro a ha b hb h
    rcases hPinj a ha b hb with h' | h'
    · exact h'
    · exact absurd h h'
  have hPsurj : ∀ b < 4 * k, ∃ a < 4 * k, π.getD a 0 = b := by
    intro b hb
    obtain ⟨a, ha, he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (4 * k))
      (t := Finset.range (4 * k)) (fun a _ => π.getD a 0)
      (fun a ha => Finset.mem_range.mpr (hPlt a (Finset.mem_range.mp ha)))
      (fun a₁ a₂ ha₁ ha₂ h => hPinj' a₁ (Finset.mem_range.mp ha₁) a₂ (Finset.mem_range.mp ha₂) h)
      le_rfl b (Finset.mem_range.mpr hb)
    exact ⟨a, Finset.mem_range.mp ha, he.symm⟩
  /- the induced map on rows -/
  have hρlt : ∀ i < k, π.getD (4 * i) 0 / 4 < k := by
    intro i hi
    have := hPlt (4 * i) (by omega)
    omega
  have hρsurj : ∀ j < k, ∃ i < k, π.getD (4 * i) 0 / 4 = j := by
    intro j hj
    obtain ⟨a, ha, he⟩ := hPsurj (4 * j) (by omega)
    refine ⟨a / 4, by omega, ?_⟩
    rw [← hProw a ha, he]
    omega
  have hρinj : ∀ i < k, ∀ i' < k, π.getD (4 * i) 0 / 4 = π.getD (4 * i') 0 / 4 → i = i' := by
    intro i hi i' hi' h
    exact Finset.inj_on_of_surj_on_of_card_le (s := Finset.range k) (t := Finset.range k)
      (fun i _ => π.getD (4 * i) 0 / 4)
      (fun i hi => Finset.mem_range.mpr (hρlt i (Finset.mem_range.mp hi)))
      (fun j hj => by
        obtain ⟨i, hi, he⟩ := hρsurj j (Finset.mem_range.mp hj)
        exact ⟨i, Finset.mem_range.mpr hi, he⟩)
      le_rfl (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hi') h
  have hσex : ∀ j, ∃ i, j < k → i < k ∧ π.getD (4 * i) 0 / 4 = j := by
    intro j
    by_cases hj : j < k
    · obtain ⟨i, hi, he⟩ := hρsurj j hj
      exact ⟨i, fun _ => ⟨hi, he⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose σ hσ using hσex
  have hσρ : ∀ i < k, σ (π.getD (4 * i) 0 / 4) = i := by
    intro i hi
    obtain ⟨h1, h2⟩ := hσ _ (hρlt i hi)
    exact hρinj _ h1 _ hi h2
  obtain ⟨rows', hrows'⟩ : ∃ rows' : ℕ → R, ∀ j, rows' j = rows (σ j) := ⟨_, fun _ => rfl⟩
  /- the relabeling inside the deleted rows -/
  have hpex : ∀ r : R, ∃ τ : Equiv.Perm Label,
      (∀ i < k, rows i = r → ∀ m l : Label, l.val = π.getD (4 * i + m.val) 0 % 4 → τ l = m) ∧
      (r ∉ Dset k rows → τ = 1) := by
    intro r
    by_cases hr : ∃ i, i < k ∧ rows i = r
    · obtain ⟨i, hi, rfl⟩ := hr
      let g : Label → Label := fun m => ⟨π.getD (4 * i + m.val) 0 % 4, Nat.mod_lt _ (by decide)⟩
      have hg : Function.Injective g := by
        intro m m' h
        have h1 : π.getD (4 * i + m.val) 0 % 4 = π.getD (4 * i + m'.val) 0 % 4 := congrArg Fin.val h
        have hm := m.isLt
        have hm' := m'.isLt
        have h2 := hProw (4 * i + m.val) (by omega)
        have h3 := hProw (4 * i + m'.val) (by omega)
        rw [show (4 * i + m.val) / 4 = i by omega] at h2
        rw [show (4 * i + m'.val) / 4 = i by omega] at h3
        have h4 := hPinj' _ (by omega) _ (by omega)
          (by omega : π.getD (4 * i + m.val) 0 = π.getD (4 * i + m'.val) 0)
        exact Fin.ext (by omega)
      refine ⟨(Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)).symm, ?_, ?_⟩
      · intro i' hi' he m l hl
        have hii : i' = i := hinj i' hi' i hi he
        have : l = g m := Fin.ext (by rw [hl, hii])
        rw [this]
        exact Equiv.ofBijective_symm_apply_apply g _ m
      · intro hn
        exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩) hn
    · refine ⟨1, ?_, fun _ => rfl⟩
      intro i hi he
      exact absurd ⟨i, hi, he⟩ hr
  choose p hp using hpex
  have hout : ∀ v : Vertex R, v.1 ∉ Dset k rows → (v.1, p v.1 v.2) = v := by
    intro v hv
    rw [(hp v.1).2 hv]
    rfl
  have hincl : ∀ u : Vertex ↥((Dset k rows)ᶜ), (includeV u).1 ∉ Dset k rows :=
    fun u => Finset.mem_compl.mp u.1.2
  have hlab : ∀ a < 4 * k, ((lab rows' (π.getD a 0)).1,
      p (lab rows' (π.getD a 0)).1 (lab rows' (π.getD a 0)).2) = lab rows a := by
    intro a ha
    have h1 : (lab rows' (π.getD a 0)).1 = rows (a / 4) := by
      show rows' (π.getD a 0 / 4) = rows (a / 4)
      rw [hrows', hProw a ha, hσρ _ (by omega)]
    rw [h1]
    refine Prod.ext rfl ?_
    exact (hp (rows (a / 4))).1 (a / 4) (by omega) rfl _ _ (by
      show π.getD a 0 % 4 = π.getD (4 * (a / 4) + a % 4) 0 % 4
      rw [Nat.div_add_mod])
  /- the boundary of the entry -/
  rw [eqBS] at hB
  simp only [Bool.and_eq_true] at hB
  obtain ⟨⟨⟨⟨hBk, hBE⟩, hBlt⟩, hBD⟩, -⟩ := hB
  rw [beq_iff_eq] at hBk hBE hBD
  have hBlt' : ∀ e ∈ c.B.E, e.2 < 64 := by
    intro e he
    have := List.all_eq_true.mp hBlt e he
    simpa using this
  have hcode1 : ∀ x y, x < 64 → y < 64 → 64 * x + y ∈ c.B.E.map ecodeP → (x, y) ∈ c.B.E := by
    intro x y hx hy h
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    have h2 := hBlt' e he
    unfold ecodeP at heq
    have : e = (x, y) := Prod.ext (by show e.1 = x; omega) (by show e.2 = y; omega)
    rw [← this]
    exact he
  have hcode : ∀ a < 4 * k, ∀ a' < 4 * k, (a, a') ∈ E →
      (π.getD a 0, π.getD a' 0) ∈ c.B.E ∨ (π.getD a' 0, π.getD a 0) ∈ c.B.E := by
    intro a ha a' ha' he
    have hm : mapPairCode π (a, a') ∈ c.B.E.map ecodeP := by
      rw [hBE, symE, (perm_isort _).mem_iff]
      exact List.mem_map.mpr ⟨_, he, rfl⟩
    rw [mapPairCode_eq] at hm
    have h1 := hPlt a ha
    have h2 := hPlt a' ha'
    dsimp only at hm
    split_ifs at hm
    · exact Or.inl (hcode1 _ _ (by omega) (by omega) hm)
    · exact Or.inr (hcode1 _ _ (by omega) (by omega) hm)
  /- the new boundary indices -/
  have hperm := symOrder_perm π hT
  have hnd : (symOrder π T).Nodup := hperm.nodup_iff.mpr List.nodup_range
  obtain ⟨f', hf'⟩ : ∃ f' : ℕ → Option (Vertex ↥((Dset k rows)ᶜ)), ∀ j,
      f' j = if j < (symOrder π T).length then f ((symOrder π T).getD j 0) else none :=
    ⟨_, fun _ => rfl⟩
  have hf'some : ∀ j u, f' j = some u →
      j < (symOrder π T).length ∧ f ((symOrder π T).getD j 0) = some u := by
    intro j u h
    rw [hf'] at h
    by_cases hj : j < (symOrder π T).length
    · rw [ite_eq_left hj] at h
      exact ⟨hj, h⟩
    · rw [ite_eq_right hj] at h
      cases h
  have hR' : Realizes (G.relabel p) (Dset k rows) c.B rows' f' := {
    card := by rw [hBk]; exact card_Dset hinj
    rows_inj := by
      intro i hi j hj h
      rw [hBk] at hi hj
      rw [hrows', hrows'] at h
      have h1 := hinj _ (hσ i hi).1 _ (hσ j hj).1 h
      have e1 := (hσ i hi).2
      have e2 := (hσ j hj).2
      rw [h1] at e1
      exact e1.symm.trans e2
    rows_mem := by
      intro r
      rw [hBk, hR.rows_mem r]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨π.getD (4 * i) 0 / 4, hρlt i hi, by rw [hrows', hσρ i hi]⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨σ j, (hσ j hj).1, (hrows' j).symm⟩
    f_inj := by
      intro i j u hi hj
      obtain ⟨hi1, hi2⟩ := hf'some i u hi
      obtain ⟨hj1, hj2⟩ := hf'some j u hj
      have h := hR.f_inj _ _ u hi2 hj2
      rw [getD_lt hi1, getD_lt hj1] at h
      exact hnd.getElem_inj_iff.mp h
    f_lt := by
      intro i u h
      rw [hBD, symD, List.length_map]
      exact (hf'some i u h).1
    f_adj := by
      intro i u h b hb
      rw [hBk] at hb
      obtain ⟨hi, hfu⟩ := hf'some i u h
      rw [hBD, symD_getD π T hi, mem_mapD]
      obtain ⟨a, ha, rfl⟩ := hPsurj b hb
      rw [relabel_adj, hout _ (hincl u), hlab a ha, ← hR.f_adj _ u hfu a ha]
      have ho : (symOrder π T).getD i 0 < T.length := by
        rw [← List.mem_range, ← hperm.mem_iff, getD_lt hi]
        exact List.getElem_mem hi
      have hTo : T.getD ((symOrder π T).getD i 0) [] ∈ T := by
        rw [getD_lt ho]
        exact List.getElem_mem ho
      constructor
      · rintro ⟨a', ha', he⟩
        rw [hPinj' a' (hTa _ hTo a' ha') a ha he] at ha'
        exact ha'
      · intro h'
        exact ⟨a, h', rfl⟩
    cover := by
      intro u b hb h
      rw [hBk] at hb
      obtain ⟨a, ha, rfl⟩ := hPsurj b hb
      rw [relabel_adj, hout _ (hincl u), hlab a ha] at h
      obtain ⟨o, ho⟩ := hR.cover u a ha h
      have hon : o ∈ symOrder π T := hperm.mem_iff.mpr (List.mem_range.mpr (hR.f_lt o u ho))
      obtain ⟨i, hi, hio⟩ := List.getElem_of_mem hon
      refine ⟨i, ?_⟩
      rw [hf', ite_eq_left hi, getD_lt hi, hio, ho]
    internal := by
      intro b hb b' hb' h
      rw [hBk] at hb hb'
      obtain ⟨a, ha, rfl⟩ := hPsurj b hb
      obtain ⟨a', ha', rfl⟩ := hPsurj b' hb'
      rw [relabel_adj, hlab a ha, hlab a' ha'] at h
      rcases hR.internal a ha a' ha' h with he | he
      · exact hcode a ha a' ha' he
      · exact (hcode a' ha' a ha he).symm
    forb := by
      intro e he x hx hsel
      have hx' : OutLegal G (Dset k rows) x := by
        intro i j h
        apply hx i j
        rw [relabel_adj, hout (includeV (i, x i)) (hincl (i, x i)),
          hout (includeV (j, x j)) (hincl (j, x j))]
        exact h
      have hsel' : ∀ i, Sel f' x i → Sel f x ((symOrder π T).getD i 0) := by
        intro i hs
        unfold Sel at hs ⊢
        obtain ⟨u, hu, hxu⟩ := hs
        exact ⟨u, (hf'some i u hu).2, hxu⟩
      exact hforb e he x hx' ⟨hsel' _ hsel.1, hsel' _ hsel.2⟩ }
  have hc' : check c.B c.mv c.opts c.mm c.W = true := hc
  rcases ht with ht | ⟨h2, hbig⟩
  · exact (hmin.relabel p).cert hR' hc' (by rw [hBk]; exact hk1) (by rw [hBk]; exact hk) ht
  · exact (hmin.relabel p).cert_pair (hbig.relabel p) hR' hc' (hBk.trans h2)

variable {sp : List (ℕ × ℕ) → List (List ℕ) → Bool} {al : List ℕ → Bool} {syms : List (List ℕ)}

/-- **Coverage by a generalized job.** In a smallest counterexample, the configuration of
`j.k` rows with internal conflicts `j.E` that satisfies the branch condition is set aside. -/
theorem GJob.core (j : GJob) (hj : j.OK sp al syms) {G : Graph R} (hmin : Crit G)
    (ht : (∀ c ∈ j.ents, Equality.Tightened c) ∨ (j.k = 2 ∧ Big G))
    (rows : ℕ → R) (hinj : RowsInj j.k rows) (hk1 : 1 ≤ j.k) (hk : j.k < Fintype.card R)
    (hE : Describes G j.k rows j.E)
    (hallow : ∀ t < 8 * j.k, al ((List.range (t + 1)).map (pairK G j.k rows)) = true) :
    sp j.E (normD j.k j.I (cfg G j.k rows)) = true := by
  have hpre := hj.pre
  simp only [GJob.pre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hI, hF⟩, hd⟩, hk4⟩, hsyms⟩ := hpre
  have hlt : ∀ t < 8 * j.k, pairK G j.k rows t < 8 * j.k := fun t ht => pairK_lt ht
  have hinv : ∀ t < 8 * j.k, pairK G j.k rows (pairK G j.k rows t) = t := fun t _ =>
    pairK_invol hinj t
  have hfree : ∀ t < 8 * j.k, pairK G j.k rows t = t ∨ (pairK G j.k rows t / 2 ≠ t / 2 ∧
      j.I.getD t 0 = 0 ∧ j.I.getD (pairK G j.k rows t) 0 = 0) := by
    intro t ht
    rw [hI]
    exact pairK_free hinj hE ht
  have hrow : ∀ t < 8 * j.k,
      rowCheck j.k j.I ((List.range (t + 1)).map (pairK G j.k rows)) = true := by
    intro t ht
    rw [rowCheck_eq, List.length_map, List.length_range]
    by_cases h8 : (t + 1) % 8 = 0
    · have hi : (t + 1) / 8 - 1 < j.k := by omega
      rw [rowPairing_prefix j.k j.I (pairK G j.k rows)
        (show 8 * ((t + 1) / 8 - 1 + 1) ≤ t + 1 by omega)
        (show 8 * ((t + 1) / 8 - 1 + 1) ≤ 8 * j.k by omega)]
      have e2 : (List.range (8 * j.k)).map (pairK G j.k rows) = cfg G j.k rows := rfl
      rw [e2, hI, rowPairing_cfg hinj hE hi, Crit.one_row hmin]
      simp
    · simp [h8]
  have htop := hj.top
  rw [GJob.top, hF] at htop
  have hp : j.pres.contains ((List.range j.d).map (pairK G j.k rows)) = true :=
    enum_visit (leaf := fun pre => j.pres.contains pre) (pairK G j.k rows) hd hlt hinv hfree
    (fun t ht => hrow t (by omega)) (fun t ht => hallow t (by omega)) j.d 0 (by omega)
    (by rw [List.range_zero, List.map_nil]; exact htop)
  have hsub := GJob.AllSub.mem hj.sub (List.contains_iff_mem.mp hp)
  rw [GJob.sub, hF] at hsub
  have hleaf := enum_visit (leaf := j.leaf sp syms) (pairK G j.k rows) le_rfl hlt hinv hfree hrow
    hallow (8 * j.k - j.d) j.d (by omega) hsub
  have e2 : (List.range (8 * j.k)).map (pairK G j.k rows) = cfg G j.k rows := rfl
  rw [e2, GJob.leaf_eq, Bool.or_eq_true] at hleaf
  rcases hleaf with h | h
  · exact h
  · exfalso
    obtain ⟨π, hπm, hcs⟩ := List.any_eq_true.mp h
    have hπ : validSym j.k π = true := List.all_eq_true.mp hsyms π hπm
    rw [certSym_eq] at hcs
    have hTlen : (normD j.k j.I (cfg G j.k rows)).length ≤ 32 := by
      rw [normD, List.length_map, (normSlots_perm hk4 _ _).length_eq]
      have := List.length_filter_le
        (fun S => !(dkey (slotD j.I (cfg G j.k rows) S) == 0)) (List.range (8 * j.k))
      rw [List.length_range] at this
      omega
    have hTa : ∀ d ∈ normD j.k j.I (cfg G j.k rows), ∀ a ∈ d, a < 4 * j.k := by
      intro d hd a ha
      rw [normD, List.mem_map] at hd
      obtain ⟨S, hS, rfl⟩ := hd
      have hS8 := ((mem_normSlots hk4).mp hS).1
      rw [hI, slotD_cfg hS8] at ha
      have hpk := pairK_lt (G := G) (rows := rows) hS8
      split_ifs at ha <;> simp at ha <;> omega
    cases hl : (j.keys.zip j.ents).lookup
        (kcode (symE π j.E) (symD π (normD j.k j.I (cfg G j.k rows)))) with
    | none =>
      rw [hl] at hcs
      exact Bool.false_ne_true hcs
    | some c =>
      rw [hl] at hcs
      have hcs' : eqBS c.B j.k (symE π j.E) (symD π (normD j.k j.I (cfg G j.k rows))) [] = true :=
        hcs
      have hc : c.ok = true := AllOK.mem hj.ents (lookup_zip_mem hl)
      have hfn : c.B.forb = [] := by
        simp only [eqBS, Bool.and_eq_true, beq_iff_eq] at hcs'
        exact hcs'.2
      have hB :
          eqBS c.B j.k (symE π j.E) (symD π (normD j.k j.I (cfg G j.k rows))) c.B.forb = true := by
        rw [hfn]
        exact hcs'
      have hcard := card_Dset hinj
      have hreal := realizes_norm (G := G) hinj hk4 hE
      rw [normB, ← hI] at hreal
      exact sym_bound hinj hk4 hreal hTlen hTa hπ hc hB
        (fun e he => by rw [hfn] at he; cases he)
        hmin hk1 hk (ht.imp (fun h => h c (lookup_zip_mem hl)) id)

/-- **Coverage by a family of generalized jobs.** -/
theorem gext_core {st : ℕ × ℕ → ℕ} {ok : List (ℕ × ℕ) → Bool} {k : ℕ} {jobs : List GJob}
    (h : GExt sp al syms st ok k jobs) {G : Graph R} (hmin : Crit G)
    (ht : (∀ j ∈ jobs, ∀ c ∈ j.ents, Equality.Tightened c) ∨ (k = 2 ∧ Big G)) (rows : ℕ → R)
    (hinj : RowsInj k rows) (hk1 : 1 ≤ k) (hk : k < Fintype.card R)
    (hmust : ∀ e ∈ allPairs k, st e = 1 → G.adj (lab rows e.1) (lab rows e.2))
    (hforb : ∀ e ∈ allPairs k, st e = 0 → ¬ G.adj (lab rows e.1) (lab rows e.2))
    (hok : ok (actualE G k rows) = true)
    (hallow : ∀ t < 8 * k, al ((List.range (t + 1)).map (pairK G k rows)) = true) :
    sp (actualE G k rows)
      (normD k (intTab k (actualE G k rows)) (cfg G k rows)) = true := by
  have hx : (!ok (actualE G k rows) || jobs.any fun j => j.E == actualE G k rows) = true :=
    extEnum_visit (fun e => G.adj (lab rows e.1) (lab rows e.2)) (allPairs k) h.ext hmust hforb
      (fun a => actualE_deg hinj a)
  rw [hok, Bool.not_true, Bool.false_or] at hx
  obtain ⟨j, hjm, hjE⟩ := List.any_eq_true.mp hx
  obtain ⟨hokj, hj⟩ := AllG.mem h.jobs hjm
  rw [beq_iff_eq] at hj hjE
  subst hj
  have hpre := hokj.pre
  simp only [GJob.pre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  have hIj : j.I = intTab j.k j.E := hpre.1.1.1.1
  have hc :=
    GJob.core j hokj hmin (ht.imp (fun h => h j hjm) id) rows hinj hk1 hk
    (by rw [hjE]; exact describes_actualE hinj) hallow
  rw [hIj, hjE] at hc
  exact hc

end DegreeTwo.Cover
