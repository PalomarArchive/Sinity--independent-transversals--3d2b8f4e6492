module

public import DegreeTwo.Cover.Dict
public import DegreeTwo.Equality.Tables.Named

@[expose] public section

/-!
# The two three-row deletions of `pivots`

Two boundaries of two rows are not excluded by deleting those rows alone.

* **Six-cycle.** The link is `04 05 14 16 25 26`, possibly with `37`, and the
  labels 3 and 7 share an outside neighbour. Delete its row as well.
* **Path and edge.** The link is `04 05 14 26` and the outside labels meet
  `13`, `26`, `37`, `57`. If the label on `26` shares a row with one of the
  others, the two-row deletion works on the subsets that avoid that pair.
  Otherwise delete its row as well.

In both cases the kernel has searched every set of internal conflicts of the
three rows and every slot configuration (`cycle6_ok`, `cycle7_ok`, `path_ok`,
`pathForb_ok` in `DegreeTwo.Cover.Tables`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Cover
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-! ## Helpers -/

lemma inE_of_mem {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) : inE E e.1 e.2 = true := by
  unfold inE
  rw [List.any_eq_true]
  exact ⟨e, he, by simp⟩

lemma mem_of_inE {E : List (ℕ × ℕ)} {a b : ℕ} (h : inE E a b = true) : (a, b) ∈ E ∨ (b, a) ∈ E := by
  unfold inE at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨x, y⟩, he, hc⟩ := h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl he
  · exact Or.inr he

/-- A pair with smaller first entry that is not listed is not a conflict of a list of
increasing pairs. -/
lemma inE_false {E : List (ℕ × ℕ)} (hs : ∀ p ∈ E, p.1 < p.2) {e : ℕ × ℕ} (he : e ∉ E)
    (hlt : e.1 < e.2) : inE E e.1 e.2 = false := by
  cases h : inE E e.1 e.2
  · rfl
  · exfalso
    rcases mem_of_inE h with h1 | h1
    · exact he h1
    · have := hs _ h1
      simp only at this
      omega

lemma stOf_one {must : List (ℕ × ℕ)} {forbid : ℕ × ℕ → Bool} {e : ℕ × ℕ}
    (h : stOf must forbid e = 1) : e ∈ must := by
  unfold stOf at h
  by_cases h1 : must.contains e = true
  · exact List.contains_iff_mem.mp h1
  · rw [ite_eq_right h1] at h
    by_cases h2 : forbid e = true
    · rw [ite_eq_left h2] at h
      omega
    · rw [ite_eq_right h2] at h
      omega

lemma stOf_zero {must : List (ℕ × ℕ)} {forbid : ℕ × ℕ → Bool} {e : ℕ × ℕ}
    (h : stOf must forbid e = 0) : e ∉ must ∧ forbid e = true := by
  unfold stOf at h
  by_cases h1 : must.contains e = true
  · rw [ite_eq_left h1] at h
    omega
  · rw [ite_eq_right h1] at h
    refine ⟨fun hm => h1 (List.contains_iff_mem.mpr hm), ?_⟩
    by_cases h2 : forbid e = true
    · exact h2
    · rw [ite_eq_right h2] at h
      omega

section Three

variable {G : Graph R} {r s t : R}

omit [Fintype R] in
lemma rows2_fst_ne (hrt : r ≠ t) (hst : s ≠ t) (a : ℕ) : (lab (rows2 r s) a).1 ≠ t := by
  show (if a / 4 = 0 then r else s) ≠ t
  split
  · exact hrt
  · exact hst

omit [Fintype R] in
lemma lab3_eight : lab (rows3 r s t) 8 = (t, 0) := by
  rw [lab_rows3_ge8 r s t le_rfl (by norm_num)]
  rfl

omit [Fintype R] in
lemma adj3_low (σ : Equiv.Perm Label) (hrt : r ≠ t) (hst : s ≠ t) {a b : ℕ} (ha : a < 8)
    (hb : b < 8) :
    (G.relabel (relabelRow t σ)).adj (lab (rows3 r s t) a) (lab (rows3 r s t) b) ↔
      G.adj (lab (rows2 r s) a) (lab (rows2 r s) b) := by
  rw [lab_rows3_lt8 r s t ha, lab_rows3_lt8 r s t hb]
  exact relabelRow_adj_of_ne G t σ (rows2_fst_ne hrt hst a) (rows2_fst_ne hrt hst b)

omit [Fintype R] in
lemma adj3_out (σ : Equiv.Perm Label) (hrt : r ≠ t) (hst : s ≠ t) {a : ℕ} (ha : a < 8)
    {v : Vertex R} (hv : v.1 ≠ t) :
    (G.relabel (relabelRow t σ)).adj (lab (rows3 r s t) a) v ↔ G.adj (lab (rows2 r s) a) v := by
  rw [lab_rows3_lt8 r s t ha]
  exact relabelRow_adj_of_ne G t σ (rows2_fst_ne hrt hst a) hv

omit [Fintype R] in
lemma adj3_high (σ : Equiv.Perm Label) (hrt : r ≠ t) (hst : s ≠ t) {a b : ℕ} (ha : a < 8)
    (h8 : 8 ≤ b) (h12 : b < 12) :
    (G.relabel (relabelRow t σ)).adj (lab (rows3 r s t) a) (lab (rows3 r s t) b) ↔
      G.adj (lab (rows2 r s) a) (t, σ ⟨b - 8, by omega⟩) := by
  rw [lab_rows3_lt8 r s t ha, lab_rows3_ge8 r s t h8 h12]
  exact relabelRow_adj_right G t σ (rows2_fst_ne hrt hst a)

omit [Fintype R] in
lemma adj3_eight (σ : Equiv.Perm Label) (hrt : r ≠ t) (hst : s ≠ t) {a : ℕ} (ha : a < 8) :
    (G.relabel (relabelRow t σ)).adj (lab (rows3 r s t) a) (lab (rows3 r s t) 8) ↔
      G.adj (lab (rows2 r s) a) (t, σ 0) := by
  rw [lab_rows3_lt8 r s t ha, lab3_eight]
  exact relabelRow_adj_right G t σ (rows2_fst_ne hrt hst a)

lemma not_mem_rs {x : R} (h : x ∈ (Dset 2 (rows2 r s))ᶜ) : x ≠ r ∧ x ≠ s := by
  rw [Finset.mem_compl, Dset_rows2, Finset.mem_insert, Finset.mem_singleton] at h
  exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩

omit [Fintype R] in
lemma not_mem_rst {x : R} (hr : x ≠ r) (hs : x ≠ s) (ht : x ≠ t) : x ∉ Dset 3 (rows3 r s t) := by
  rw [Dset_rows3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h | h)
  · exact hr h
  · exact hs h
  · exact ht h

end Three

/-! ## Slots of a label -/

section Slots

variable {G : Graph R} {k : ℕ} {rows : ℕ → R}

/-- A label with an outside neighbour `v` and a deleted neighbour `w` holds `v` in its
second slot. -/
lemma slot_second (hinj : RowsInj k rows) {a : ℕ} (ha : a < 4 * k) {v w : Vertex R}
    (hv : v.1 ∉ Dset k rows) (hw : w.1 ∈ Dset k rows) (h1 : G.adj (lab rows a) v)
    (h2 : G.adj (lab rows a) w) : N G k rows (2 * a + 1) = some v := by
  obtain ⟨S, hS, hNS⟩ := exists_slot ha h1
  obtain ⟨T, hT, hNT⟩ := exists_slot ha h2
  have hST : S ≠ T := by
    rintro rfl
    rw [hNS] at hNT
    obtain rfl := Option.some_inj.mp hNT
    exact hv hw
  by_cases hS1 : S = 2 * a + 1
  · rw [← hS1]
    exact hNS
  · exfalso
    have hS0 : S = 2 * a := by omega
    have hT1 : T = 2 * a + 1 := by omega
    rw [hT1] at hNT
    obtain ⟨w', hw', hw'D⟩ := N_first hinj hNT hw
    rw [← hS0, hNS] at hw'
    obtain rfl := Option.some_inj.mp hw'
    exact hv hw'D

/-- Two different neighbours of a label sit in its two slots. -/
lemma slot_two {a : ℕ} (ha : a < 4 * k) {v w : Vertex R} (hvw : v ≠ w)
    (h1 : G.adj (lab rows a) v) (h2 : G.adj (lab rows a) w) :
    ∃ S T, S / 2 = a ∧ T / 2 = a ∧ S ≠ T ∧ N G k rows S = some v ∧ N G k rows T = some w := by
  obtain ⟨S, hS, hNS⟩ := exists_slot ha h1
  obtain ⟨T, hT, hNT⟩ := exists_slot ha h2
  refine ⟨S, T, hS, hT, ?_, hNS, hNT⟩
  rintro rfl
  rw [hNS] at hNT
  exact hvw (Option.some_inj.mp hNT)

end Slots

/-- The six-cycle link with a common outside neighbour of labels 3 and 7 cannot occur. -/
theorem cycle_contra {G : Graph R} (hmin : Crit G) {r s : R} (hrs : r ≠ s) {E : List (ℕ × ℕ)}
    (hEc : E = cycle6 ∨ E = cycle7) (hE : Describes G 2 (rows2 r s) E)
    (hsp : (normD 2 (intTab 2 E) (cfg G 2 (rows2 r s))).contains [3, 7] = true) : False := by
  have hinj2 := rowsInj2 hrs
  have h4 := hmin.four r
  obtain ⟨⟨t, c⟩, huD, hu⟩ :=
    outside_of_pair hinj2 (by norm_num) hE (List.contains_iff_mem.mp hsp)
  rw [Dset_rows2, Finset.mem_insert, Finset.mem_singleton] at huD
  have hrt : r ≠ t := fun e => huD (Or.inl e.symm)
  have hst : s ≠ t := fun e => huD (Or.inr e.symm)
  have hE' : ∀ p ∈ E, p.1 < 8 ∧ p.2 < 8 ∧ p.1 < p.2 := by
    rcases hEc with rfl | rfl <;> decide
  obtain ⟨jobs, hok, ht⟩ : ∃ jobs, ExtOK (stCycle E) 3 0 jobs ∧
      ∀ j ∈ jobs, ∀ c ∈ j.ents, Equality.Tightened c := by
    rcases hEc with rfl | rfl
    · exact ⟨_, cycle6_ok, cycle6Jobs_tight⟩
    · exact ⟨_, cycle7_ok, cycle7Jobs_tight⟩
  have hσ : (Equiv.swap (0 : Label) c) 0 = c := Equiv.swap_apply_left _ _
  refine ext_core hok ht (hmin.relabel (relabelRow t (Equiv.swap 0 c))) (rows3 r s t)
    (rowsInj3 hrs hrt hst) (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_
  · intro e he hst1
    obtain ⟨he1, he2, -, -⟩ := mem_allPairs.mp he
    have hm := stOf_one hst1
    rw [List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨h1, h2, -⟩ := hE' e hm
      rw [adj3_low _ hrt hst h1 h2]
      exact (hE e.1 e.2 (by omega) (by omega)).mp (inE_of_mem hm)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [adj3_eight _ hrt hst (by norm_num), hσ]
        exact G.symm ((hu 3 (by norm_num)).mpr (Or.inl rfl))
      · rw [adj3_eight _ hrt hst (by norm_num), hσ]
        exact G.symm ((hu 7 (by norm_num)).mpr (Or.inr rfl))
  · intro e he hst0
    obtain ⟨he1, he2, hlt, -⟩ := mem_allPairs.mp he
    obtain ⟨hnm, hlow⟩ := stOf_zero hst0
    have h2 : e.2 < 8 := of_decide_eq_true hlow
    have hnE : e ∉ E := fun h => hnm (List.mem_append_left _ h)
    rw [adj3_low _ hrt hst (by omega) h2, ← hE e.1 e.2 (by omega) (by omega),
      inE_false (fun p hp => (hE' p hp).2.2) hnE hlt]
    exact Bool.false_ne_true
  · intro q _
    rfl

/-! ## Path and edge -/

/-- Two indices whose outside labels lie in one row are never selected together. -/
lemma realizes_forb {D : Finset R} {G : Graph R} {k : ℕ} {E : List (ℕ × ℕ)} {T : List (List ℕ)}
    {rows : ℕ → R} {f : ℕ → Option (Vertex ↥(Dᶜ))}
    (h : Realizes G D ⟨k, E, T, []⟩ rows f) {i j : ℕ} {u v : Vertex ↥(Dᶜ)}
    (hu : f i = some u) (hv : f j = some v) (hij : i ≠ j) (huv : u.1 = v.1) :
    Realizes G D ⟨k, E, T, [(i, j)]⟩ rows f where
  card := h.card
  rows_inj := h.rows_inj
  rows_mem := h.rows_mem
  f_inj := h.f_inj
  f_lt := h.f_lt
  f_adj := h.f_adj
  cover := h.cover
  internal := h.internal
  forb := by
    intro e he x _ hsel
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨⟨u', hu', hx1⟩, ⟨v', hv', hx2⟩⟩ := hsel
    have e1 : u' = u := Option.some_inj.mp (hu'.symm.trans hu)
    have e2 : v' = v := Option.some_inj.mp (hv'.symm.trans hv)
    rw [e1] at hx1
    rw [e2] at hx2
    have huv' : u = v := Prod.ext huv (by rw [← hx1, ← hx2, huv])
    exact hij (h.f_inj i j u hu (by rw [huv']; exact hv))

/-- The path-and-edge boundary with the outside labels of indices `i`, `j` in one row
(one of the three certified cases) contradicts minimality. -/
lemma forb_contra {G : Graph R} (hmin : Crit G) {r s : R} (hrs : r ≠ s)
    {f : ℕ → Option (Vertex ↥((Dset 2 (rows2 r s))ᶜ))}
    (h : Realizes G (Dset 2 (rows2 r s)) ⟨2, pathEdge, pathExt, []⟩ (rows2 r s) f)
    {i j : ℕ} (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3))
    {u v : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} (hu : f i = some u) (hv : f j = some v)
    (huv : u.1 = v.1) : False := by
  have hinj2 := rowsInj2 hrs
  have h4 := hmin.four r
  have hne : i ≠ j := by omega
  have h' := realizes_forb h hu hv hne huv
  have hmem : (⟨2, pathEdge, pathExt, [(i, j)]⟩ : Boundary) ∈ pathForb.map Entry.B := by
    rw [pathForb_B]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨c, hc, hB⟩ := List.mem_map.mp hmem
  have hok : c.ok = true := AllOK.mem pathForb_ok hc
  rw [Entry.ok, hB] at hok
  have hcard := card_Dset hinj2
  exact hmin.cert h' hok (by norm_num) (show 2 < _ by omega)
    (by rw [← hB]; exact pathForb_tight c hc)

/-- The path-and-edge link with outside labels on `13`, `26`, `37`, `57` cannot occur. -/
theorem path_contra {G : Graph R} (hmin : Crit G) {r s : R} (hrs : r ≠ s)
    (hE : Describes G 2 (rows2 r s) pathEdge)
    (hsp : normD 2 (intTab 2 pathEdge) (cfg G 2 (rows2 r s)) = pathExt) : False := by
  have hinj2 := rowsInj2 hrs
  have h4 := hmin.four r
  have hreal := realizes_norm (G := G) hinj2 (by norm_num) hE
  rw [normB, hsp] at hreal
  have hlen : ∀ j < 4,
      ((normD 2 (intTab 2 pathEdge) (cfg G 2 (rows2 r s))).getD j []).length = 2 := by
    intro j hj
    rw [hsp]
    interval_cases j <;> rfl
  obtain ⟨ua, hua⟩ := normF_pair hinj2 (by norm_num) hE (hlen 0 (by norm_num))
  obtain ⟨ub, hub⟩ := normF_pair hinj2 (by norm_num) hE (hlen 1 (by norm_num))
  obtain ⟨uc, huc⟩ := normF_pair hinj2 (by norm_num) hE (hlen 2 (by norm_num))
  obtain ⟨ud, hud⟩ := normF_pair hinj2 (by norm_num) hE (hlen 3 (by norm_num))
  generalize normF G 2 (rows2 r s) pathEdge = f at hua hub huc hud hreal
  by_cases hab : ua.1 = ub.1
  · exact forb_contra hmin hrs hreal (Or.inl ⟨rfl, rfl⟩) hua hub hab
  by_cases hbc : ub.1 = uc.1
  · exact forb_contra hmin hrs hreal (Or.inr (Or.inl ⟨rfl, rfl⟩)) hub huc hbc
  by_cases hbd : ub.1 = ud.1
  · exact forb_contra hmin hrs hreal (Or.inr (Or.inr ⟨rfl, rfl⟩)) hub hud hbd
  -- The adjacencies of the four outside labels.
  have adjF : ∀ i u, f i = some u → ∀ a, a < 8 →
      (a ∈ pathExt.getD i [] ↔ G.adj (includeV u) (lab (rows2 r s) a)) :=
    fun i u hu a ha => hreal.f_adj i u hu a ha
  obtain ⟨⟨ta, haD⟩, ca⟩ := ua
  obtain ⟨⟨t, htD⟩, cb⟩ := ub
  obtain ⟨⟨tc, hcD⟩, cc⟩ := uc
  obtain ⟨⟨td, hdD⟩, cd⟩ := ud
  have hat : ta ≠ t := fun e => hab (Subtype.ext e)
  have hct : tc ≠ t := fun e => hbc (Subtype.ext e.symm)
  have hdt : td ≠ t := fun e => hbd (Subtype.ext e.symm)
  obtain ⟨htr, hts⟩ := not_mem_rs htD
  obtain ⟨har, has⟩ := not_mem_rs haD
  obtain ⟨hcr, hcs⟩ := not_mem_rs hcD
  obtain ⟨hdr, hds⟩ := not_mem_rs hdD
  have hrt : r ≠ t := fun e => htr e.symm
  have hst : s ≠ t := fun e => hts e.symm
  have fa : ∀ a, a < 8 → (G.adj (ta, ca) (lab (rows2 r s) a) ↔ a = 1 ∨ a = 3) := by
    intro a ha
    have h := adjF 0 _ hua a ha
    change a ∈ [1, 3] ↔ G.adj (ta, ca) (lab (rows2 r s) a) at h
    rw [← h]
    simp
  have fb : ∀ a, a < 8 → (G.adj (t, cb) (lab (rows2 r s) a) ↔ a = 2 ∨ a = 6) := by
    intro a ha
    have h := adjF 1 _ hub a ha
    change a ∈ [2, 6] ↔ G.adj (t, cb) (lab (rows2 r s) a) at h
    rw [← h]
    simp
  have fc : ∀ a, a < 8 → (G.adj (tc, cc) (lab (rows2 r s) a) ↔ a = 3 ∨ a = 7) := by
    intro a ha
    have h := adjF 2 _ huc a ha
    change a ∈ [3, 7] ↔ G.adj (tc, cc) (lab (rows2 r s) a) at h
    rw [← h]
    simp
  have fd : ∀ a, a < 8 → (G.adj (td, cd) (lab (rows2 r s) a) ↔ a = 5 ∨ a = 7) := by
    intro a ha
    have h := adjF 3 _ hud a ha
    change a ∈ [5, 7] ↔ G.adj (td, cd) (lab (rows2 r s) a) at h
    rw [← h]
    simp
  -- Labels 1, 3, 5, 7 have no neighbour in row `t`.
  have noT : ∀ a, a < 8 → (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) → ∀ z : Vertex R,
      G.adj (lab (rows2 r s) a) z → z.1 ≠ t := by
    intro a ha hodd z hz hzt
    have hzD : z.1 ∈ (Dset 2 (rows2 r s))ᶜ := by
      rw [hzt]
      exact htD
    obtain ⟨i, hi⟩ := hreal.cover (⟨z.1, hzD⟩, z.2) a ha (G.symm hz)
    have hi4 : i < 4 := hreal.f_lt i _ hi
    have hmem := (adjF i _ hi a ha).mpr (G.symm hz)
    interval_cases i
    · rw [hua] at hi
      have := congrArg (fun w : Vertex ↥((Dset 2 (rows2 r s))ᶜ) => w.1.1) (Option.some_inj.mp hi)
      simp only at this
      exact hat (this.trans hzt)
    · change a ∈ [2, 6] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    · rw [huc] at hi
      have := congrArg (fun w : Vertex ↥((Dset 2 (rows2 r s))ᶜ) => w.1.1) (Option.some_inj.mp hi)
      simp only at this
      exact hct (this.trans hzt)
    · rw [hud] at hi
      have := congrArg (fun w : Vertex ↥((Dset 2 (rows2 r s))ᶜ) => w.1.1) (Option.some_inj.mp hi)
      simp only at this
      exact hdt (this.trans hzt)
  -- The third row.
  have hσ : (Equiv.swap (0 : Label) cb) 0 = cb := Equiv.swap_apply_left _ _
  have hinj3 := rowsInj3 hrs hrt hst
  have hpE : ∀ p ∈ pathEdge, p.1 < 8 ∧ p.2 < 8 ∧ p.1 < p.2 := by decide
  set G2 := G.relabel (relabelRow t (Equiv.swap 0 cb)) with hG2
  -- Slots of the relabeled graph on three rows.
  have hvaD := not_mem_rst har has hat
  have hvcD := not_mem_rst hcr hcs hct
  have hvdD := not_mem_rst hdr hds hdt
  have g_out : ∀ a, a < 8 → ∀ v : Vertex R, v.1 ≠ t →
      (G2.adj (lab (rows3 r s t) a) v ↔ G.adj (lab (rows2 r s) a) v) :=
    fun a ha v hv => adj3_out _ hrt hst ha hv
  have g_low : ∀ a b, a < 8 → b < 8 →
      (G2.adj (lab (rows3 r s t) a) (lab (rows3 r s t) b) ↔ inE pathEdge a b = true) :=
    fun a b ha hb => (adj3_low _ hrt hst ha hb).trans (hE a b (by omega) (by omega)).symm
  have hD3 : ∀ b, b < 12 → (lab (rows3 r s t) b).1 ∈ Dset 3 (rows3 r s t) :=
    fun b hb => mem_Dset_iff.mpr ⟨b, by omega, rfl⟩
  have a1 : G2.adj (lab (rows3 r s t) 1) (ta, ca) :=
    (g_out 1 (by norm_num) _ hat).mpr (G.symm ((fa 1 (by norm_num)).mpr (Or.inl rfl)))
  have a3 : G2.adj (lab (rows3 r s t) 3) (ta, ca) :=
    (g_out 3 (by norm_num) _ hat).mpr (G.symm ((fa 3 (by norm_num)).mpr (Or.inr rfl)))
  have c3 : G2.adj (lab (rows3 r s t) 3) (tc, cc) :=
    (g_out 3 (by norm_num) _ hct).mpr (G.symm ((fc 3 (by norm_num)).mpr (Or.inl rfl)))
  have c7 : G2.adj (lab (rows3 r s t) 7) (tc, cc) :=
    (g_out 7 (by norm_num) _ hct).mpr (G.symm ((fc 7 (by norm_num)).mpr (Or.inr rfl)))
  have d5 : G2.adj (lab (rows3 r s t) 5) (td, cd) :=
    (g_out 5 (by norm_num) _ hdt).mpr (G.symm ((fd 5 (by norm_num)).mpr (Or.inl rfl)))
  have d7 : G2.adj (lab (rows3 r s t) 7) (td, cd) :=
    (g_out 7 (by norm_num) _ hdt).mpr (G.symm ((fd 7 (by norm_num)).mpr (Or.inr rfl)))
  have l14 : G2.adj (lab (rows3 r s t) 1) (lab (rows3 r s t) 4) :=
    (g_low 1 4 (by norm_num) (by norm_num)).mpr (by decide)
  have l50 : G2.adj (lab (rows3 r s t) 5) (lab (rows3 r s t) 0) :=
    (g_low 5 0 (by norm_num) (by norm_num)).mpr (by decide)
  have hac : ((ta, ca) : Vertex R) ≠ (tc, cc) := by
    intro e
    have h1 := (fa 1 (by norm_num)).mpr (Or.inl rfl)
    rw [e, fc 1 (by norm_num)] at h1
    omega
  have hcd : ((tc, cc) : Vertex R) ≠ (td, cd) := by
    intro e
    have h1 := (fc 3 (by norm_num)).mpr (Or.inl rfl)
    rw [e, fd 3 (by norm_num)] at h1
    omega
  have hN3 : N G2 3 (rows3 r s t) 3 = some (ta, ca) :=
    slot_second (a := 1) hinj3 (by norm_num) hvaD (hD3 4 (by norm_num)) a1 l14
  have hN11 : N G2 3 (rows3 r s t) 11 = some (td, cd) :=
    slot_second (a := 5) hinj3 (by norm_num) hvdD (hD3 0 (by norm_num)) d5 l50
  obtain ⟨Sa, Sc, hSa, hSc, hSac, hNa, hNc⟩ := slot_two (k := 3) (a := 3) (by norm_num) hac a3 c3
  obtain ⟨Sc7, Sd7, hSc7, hSd7, -, hNc7, hNd7⟩ := slot_two (k := 3) (a := 7) (by norm_num) hcd c7 d7
  have hP3 : pairK G2 3 (rows3 r s t) 3 = Sa := pairK_shared hinj3 hvaD hN3 hNa (by omega)
  have hPa : pairK G2 3 (rows3 r s t) Sa = 3 := pairK_shared hinj3 hvaD hNa hN3 (by omega)
  have hPc : pairK G2 3 (rows3 r s t) Sc = Sc7 := pairK_shared hinj3 hvcD hNc hNc7 (by omega)
  have hP11 : pairK G2 3 (rows3 r s t) 11 = Sd7 := pairK_shared hinj3 hvdD hN11 hNd7 (by omega)
  have hP67 : ∀ x, (x = 6 ∨ x = 7) → pairK G2 3 (rows3 r s t) x = 3 ∨
      pairK G2 3 (rows3 r s t) x = 14 ∨ pairK G2 3 (rows3 r s t) x = 15 := by
    intro x hx
    have : x = Sa ∨ x = Sc := by omega
    rcases this with rfl | rfl
    · exact Or.inl hPa
    · rw [hPc]
      omega
  refine ext_core path_ok pathJobs_tight
    (hmin.relabel (relabelRow t (Equiv.swap 0 cb))) (rows3 r s t)
    hinj3 (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_
  · intro e he hst1
    obtain ⟨he1, he2, -, -⟩ := mem_allPairs.mp he
    have hm := stOf_one hst1
    rw [List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨h1, h2, -⟩ := hpE e hm
      exact (g_low e.1 e.2 h1 h2).mpr (inE_of_mem hm)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [adj3_eight _ hrt hst (by norm_num), hσ]
        exact G.symm ((fb 2 (by norm_num)).mpr (Or.inl rfl))
      · rw [adj3_eight _ hrt hst (by norm_num), hσ]
        exact G.symm ((fb 6 (by norm_num)).mpr (Or.inr rfl))
  · intro e he hst0
    obtain ⟨he1, he2, hlt, hq⟩ := mem_allPairs.mp he
    obtain ⟨hnm, hfb⟩ := stOf_zero hst0
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hfb
    by_cases h2 : e.2 < 8
    · have hnE : e ∉ pathEdge := fun h => hnm (List.mem_append_left _ h)
      rw [g_low e.1 e.2 (by omega) h2, inE_false (fun p hp => (hpE p hp).2.2) hnE hlt]
      exact Bool.false_ne_true
    · have h1 : e.1 < 8 := by omega
      rw [adj3_high _ hrt hst h1 (by omega) he2]
      intro hadj
      exact noT e.1 h1 (by omega) _ hadj rfl
  · intro q hq
    rw [allowOf_two, List.length_map, List.length_range, Nat.add_sub_cancel,
      getD_map_range _ (Nat.lt_succ_self q)]
    by_cases h3 : q = 3
    · subst h3
      rw [hP3]
      have : Sa = 6 ∨ Sa = 7 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    by_cases h67 : q = 6 ∨ q = 7
    · rcases hP67 q h67 with h | h | h <;> rcases h67 with rfl | rfl <;> rw [h] <;> decide
    by_cases h11 : q = 11
    · subst h11
      rw [hP11]
      have : Sd7 = 14 ∨ Sd7 = 15 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    simp only [beq_iff_eq, h3, h11, Bool.or_eq_true, h67, ite_false]

end DegreeTwo.Cover
