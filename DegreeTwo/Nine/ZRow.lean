module

public import DegreeTwo.Nine.Canon

@[expose] public section

/-!
# The nine-cycle exception: family `z`

`z` is a common neighbour of `3` and `7`, in the separate case. Its row is none of
`A, B, R_a, R_b, R_c` because these have no further contact with `A`, `B`. Delete `A`, `B`, `R_z`
with `z = 8`. By hand (`Canon`): neither `3` nor `7` has another conflict with `R_z`. The search
`extZ` leaves the two boundaries of `leftZ`: at most one further pair `37` and singletons. When
`z` is the only common neighbour the boundary is `leftZ[0]`, and the certificates `exZ0` (a
singleton slot of a free label of `R_z` carries no label) and `exZ1` (`a` and a neighbour of a
free label are not selected together) show that `R_z` is full and has no conflict with `R_a`;
the reflection gives `R_c`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Nine
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R} {r s : R} {u v w : Vertex R}

/-! ## Numbered labels and literals -/

omit [Fintype R] in
private theorem L0 (r s t : R) : lab (rows3 r s t) 0 = (r, 0) := lab3_r r s t 0
omit [Fintype R] in
private theorem L1 (r s t : R) : lab (rows3 r s t) 1 = (r, 1) := lab3_r r s t 1
omit [Fintype R] in
private theorem L2 (r s t : R) : lab (rows3 r s t) 2 = (r, 2) := lab3_r r s t 2
omit [Fintype R] in
private theorem L3 (r s t : R) : lab (rows3 r s t) 3 = (r, 3) := lab3_r r s t 3
omit [Fintype R] in
private theorem L4 (r s t : R) : lab (rows3 r s t) 4 = (s, 0) := lab3_s r s t 0
omit [Fintype R] in
private theorem L5 (r s t : R) : lab (rows3 r s t) 5 = (s, 1) := lab3_s r s t 1
omit [Fintype R] in
private theorem L6 (r s t : R) : lab (rows3 r s t) 6 = (s, 2) := lab3_s r s t 2
omit [Fintype R] in
private theorem L7 (r s t : R) : lab (rows3 r s t) 7 = (s, 3) := lab3_s r s t 3
omit [Fintype R] in
private theorem L8 (r s t : R) : lab (rows3 r s t) 8 = (t, 0) := lab3_t r s t 0

/-- `leftZ[0]`. -/
private def TZ0 : List (List ℕ) :=
  [[1, 2], [2, 6], [3], [5, 6], [7], [9], [9], [10], [10], [11], [11]]

private theorem TZ0len : TZ0.length = 11 := rfl

/-- The symmetries exchanging `9` with `9`, `10`, `11`. -/
private def piZ9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def piZ10 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
private def piZ11 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]

/-- No entry of a boundary of `leftZ` contains two labels of the third row. -/
private theorem leftZ_eight :
    ∀ T ∈ leftZ, ∀ d ∈ T, ∀ p ∈ d, ∀ q ∈ d, 8 ≤ p → 8 ≤ q → p = q := by decide

/-- The entries of `leftZ[0]` with a label of the third row. -/
private theorem TZ0_high : ∀ j, j < 11 → ∀ a ∈ TZ0.getD j [], 8 ≤ a →
    ((j = 5 ∨ j = 6) ∧ a = 9) ∨ ((j = 7 ∨ j = 8) ∧ a = 10) ∨ ((j = 9 ∨ j = 10) ∧ a = 11) := by
  decide

private theorem getD_mem {T : List (List ℕ)} {j : ℕ} (hj : j < T.length) : T.getD j [] ∈ T := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {tab : List (α × β)} {a : α}
    {l : β} (h : tab.lookup a = some l) : (a, l) ∈ tab := by
  induction tab with
  | nil => simp at h
  | cons p tab ih =>
    obtain ⟨k, b⟩ := p
    rw [List.lookup_cons] at h
    cases hb : (a == k) with
    | false =>
      simp only [hb] at h
      exact List.mem_cons.mpr (Or.inr (ih h))
    | true =>
      simp only [hb, Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp hb]
      exact List.mem_cons.mpr (Or.inl rfl)

/-! ## The search -/

/-- The result of the search for family `z`. -/
theorem z_core (hmin : Crit G) {t : R} (h : NineAt G r s 0 1 2 0 1 2 u v w)
    (hu : u.1 ≠ t) (hv : v.1 ≠ t) (hw : w.1 ≠ t) (hz3 : G.adj (r, 3) (t, 0))
    (hz7 : G.adj (s, 3) (t, 0)) :
    actualE G 3 (rows3 r s t) = mustZ ∧
      normD 3 (intTab 3 mustZ) (cfg G 3 (rows3 r s t)) ∈ leftZ := by
  have hrs := canon_rs h
  have hrt : r ≠ t := fun e => (nb_r3_out h hz3).1 e.symm
  have hst : s ≠ t := fun e => (nb_s3_out h hz7).2 e.symm
  have hinj := rowsInj3 hrs hrt hst
  have hh := h
  obtain ⟨-, -, -, -, -, -, -, hur, hus, hvr, hvs, hwr, hws, huv, hvw, -, h1u, hu2, h2v, hv6,
    h6w, hw5⟩ := hh
  have huD : u.1 ∉ Dset 3 (rows3 r s t) := not_mem_rst hur hus hu
  have hvD : v.1 ∉ Dset 3 (rows3 r s t) := not_mem_rst hvr hvs hv
  have hwD : w.1 ∉ Dset 3 (rows3 r s t) := not_mem_rst hwr hws hw
  have hrD : ((r, 0) : Vertex R).1 ∈ Dset 3 (rows3 r s t) := mem_Dset3.mpr (Or.inl rfl)
  have hsD : ((s, 0) : Vertex R).1 ∈ Dset 3 (rows3 r s t) := mem_Dset3.mpr (Or.inr (Or.inl rfl))
  have hrow : ∀ y, y < 12 → (lab (rows3 r s t) y).1 = r ∨ (lab (rows3 r s t) y).1 = s ∨
      (lab (rows3 r s t) y).1 = t := by
    intro y hy
    rw [lab3_fst r s t hy]
    split_ifs <;> simp
  have hnot : ∀ x : Vertex R, x.1 ∉ Dset 3 (rows3 r s t) → ∀ y, y < 12 →
      lab (rows3 r s t) y ≠ x := by
    intro x hx y hy e
    apply hx
    rw [← e, mem_Dset3]
    exact hrow y hy
  have hid : ∀ c, c < 12 → ∀ y, y < 12 → lab (rows3 r s t) y = lab (rows3 r s t) c → y = c :=
    fun c hc y hy e => lab_inj hinj (by omega) (by omega) e
  have hne37 : ((r, 3) : Vertex R) ≠ (s, 3) := fun e => hrs (congrArg Prod.fst e)
  -- conflicts of status 1
  have hmust : ∀ e ∈ allPairs 3, stZ e = 1 →
      G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) := by
    intro e _ he
    have hm : e ∈ mustZ := must_of_st (full := fullZ) he
    simp only [mustZ, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · show G.adj (lab (rows3 r s t) 0) (lab (rows3 r s t) 4)
      rw [L0, L4]
      exact (canon_link h 0 0).2 (Or.inl ⟨rfl, rfl⟩)
    · show G.adj (lab (rows3 r s t) 0) (lab (rows3 r s t) 5)
      rw [L0, L5]
      exact (canon_link h 0 1).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · show G.adj (lab (rows3 r s t) 1) (lab (rows3 r s t) 4)
      rw [L1, L4]
      exact (canon_link h 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · show G.adj (lab (rows3 r s t) 3) (lab (rows3 r s t) 8)
      rw [L3, L8]
      exact hz3
    · show G.adj (lab (rows3 r s t) 7) (lab (rows3 r s t) 8)
      rw [L7, L8]
      exact hz7
  -- the labels of `fullZ`
  have hfull : ∀ x ∈ fullZ, ∀ y, y < 4 * 3 →
      G.adj (lab (rows3 r s t) x) (lab (rows3 r s t) y) → inE mustZ x y = true := by
    intro x hx y hy hadj
    have hy' : y < 12 := by omega
    simp only [fullZ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [L0] at hadj
      rcases (nb_r0 h _).mp hadj with e | e
      · rw [← L4 r s t] at e
        obtain rfl := hid 4 (by norm_num) y hy' e
        decide
      · rw [← L5 r s t] at e
        obtain rfl := hid 5 (by norm_num) y hy' e
        decide
    · rw [L1] at hadj
      rcases (nb_r1 h _).mp hadj with e | e
      · rw [← L4 r s t] at e
        obtain rfl := hid 4 (by norm_num) y hy' e
        decide
      · exact absurd e (hnot u huD y hy')
    · rw [L2] at hadj
      rcases (nb_r2 h _).mp hadj with e | e
      · exact absurd e (hnot u huD y hy')
      · exact absurd e (hnot v hvD y hy')
    · rw [L3] at hadj
      rcases hrow y hy' with e | e | e
      · exact absurd e (nb_r3_out h hadj).1
      · exact absurd e (nb_r3_out h hadj).2
      · have e2 := three_rowZ hmin h hz3 (fun e' => hu e'.symm) (fun e' => hv e'.symm) e hadj
        rw [← L8 r s t] at e2
        obtain rfl := hid 8 (by norm_num) y hy' e2
        decide
    · rw [L4] at hadj
      rcases (nb_s0 h _).mp hadj with e | e
      · rw [← L0 r s t] at e
        obtain rfl := hid 0 (by norm_num) y hy' e
        decide
      · rw [← L1 r s t] at e
        obtain rfl := hid 1 (by norm_num) y hy' e
        decide
    · rw [L5] at hadj
      rcases (nb_s1 h _).mp hadj with e | e
      · rw [← L0 r s t] at e
        obtain rfl := hid 0 (by norm_num) y hy' e
        decide
      · exact absurd e (hnot w hwD y hy')
    · rw [L6] at hadj
      rcases (nb_s2 h _).mp hadj with e | e
      · exact absurd e (hnot v hvD y hy')
      · exact absurd e (hnot w hwD y hy')
    · rw [L7] at hadj
      rcases hrow y hy' with e | e | e
      · exact absurd e (nb_s3_out h hadj).1
      · exact absurd e (nb_s3_out h hadj).2
      · have e2 := seven_rowZ hmin h hz7 (fun e' => hv e'.symm) (fun e' => hw e'.symm) e hadj
        rw [← L8 r s t] at e2
        obtain rfl := hid 8 (by norm_num) y hy' e2
        decide
    · rw [L8] at hadj
      rcases nbr_cases G (G.symm hz3) (G.symm hz7) hne37 hadj with e | e
      · rw [← L3 r s t] at e
        obtain rfl := hid 3 (by norm_num) y hy' e
        decide
      · rw [← L7 r s t] at e
        obtain rfl := hid 7 (by norm_num) y hy' e
        decide
  have hforb : ∀ e ∈ allPairs 3, stZ e = 0 →
      ¬ G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) :=
    forb_of_st (must := mustZ) (full := fullZ) (by decide) (canon_low h t (by decide)) hfull
  -- the slot table
  have h14 : G.adj (r, 1) (s, 0) := (canon_link h 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have h05 : G.adj (r, 0) (s, 1) := (canon_link h 0 1).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hN3 : N G 3 (rows3 r s t) 3 = some u :=
    slot_second hinj (a := 1) (v := u) (w := (s, 0)) (by norm_num) huD hsD
      (by rw [L1]; exact h1u) (by rw [L1]; exact h14)
  have hN11 : N G 3 (rows3 r s t) 11 = some w :=
    slot_second hinj (a := 5) (v := w) (w := (r, 0)) (by norm_num) hwD hrD
      (by rw [L5]; exact G.symm hw5) (by rw [L5]; exact G.symm h05)
  obtain ⟨S2, T2, hS2, hT2, hST2, hNS2, hNT2⟩ := slot_two (G := G) (k := 3)
    (rows := rows3 r s t) (a := 2) (by norm_num) huv (by rw [L2]; exact G.symm hu2)
    (by rw [L2]; exact h2v)
  obtain ⟨S6, T6, hS6, hT6, -, hNS6, hNT6⟩ := slot_two (G := G) (k := 3)
    (rows := rows3 r s t) (a := 6) (by norm_num) hvw (by rw [L6]; exact G.symm hv6)
    (by rw [L6]; exact h6w)
  have p3 : pairK G 3 (rows3 r s t) 3 = S2 := pairK_shared hinj huD hN3 hNS2 (by omega)
  have pS2 : pairK G 3 (rows3 r s t) S2 = 3 := pairK_shared hinj huD hNS2 hN3 (by omega)
  have pT2 : pairK G 3 (rows3 r s t) T2 = S6 := pairK_shared hinj hvD hNT2 hNS6 (by omega)
  have p11 : pairK G 3 (rows3 r s t) 11 = T6 := pairK_shared hinj hwD hN11 hNT6 (by omega)
  have htab : ∀ n l, tabZ.lookup n = some l → pairK G 3 (rows3 r s t) n ∈ l := by
    intro n l hl
    have hm := lookup_mem hl
    simp only [tabZ, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p3]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rcases (by omega : S2 = 4 ∨ T2 = 4) with e | e
      · have q : pairK G 3 (rows3 r s t) 4 = 3 := by rw [← e]; exact pS2
        rw [q]
        simp
      · have q : pairK G 3 (rows3 r s t) 4 = S6 := by rw [← e]; exact pT2
        rw [q]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
    · rcases (by omega : S2 = 5 ∨ T2 = 5) with e | e
      · have q : pairK G 3 (rows3 r s t) 5 = 3 := by rw [← e]; exact pS2
        rw [q]
        simp
      · have q : pairK G 3 (rows3 r s t) 5 = S6 := by rw [← e]; exact pT2
        rw [q]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
    · rw [p11]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hallow : ∀ n < 8 * 3,
      alZ ((List.range (n + 1)).map (pairK G 3 (rows3 r s t))) = true :=
    fun n _ => alFam_of (tab := tabZ) (free := false) htab
      (fun hf => absurd hf Bool.false_ne_true) n
  have hsp := gext_core extZ hmin (Or.inl jobsZ_tight) (rows3 r s t) hinj (by norm_num)
    (by have := hmin.four r; omega) hmust hforb rfl hallow
  obtain ⟨hE0, hmem⟩ := spFam_iff.mp hsp
  rw [hE0] at hmem
  exact ⟨hE0, hmem⟩

/-! ## Reading the boundary -/

private theorem z_setup (hmin : Crit G) {t : R} (h : NineAt G r s 0 1 2 0 1 2 u v w)
    (hu : u.1 ≠ t) (hv : v.1 ≠ t) (hw : w.1 ≠ t) (hz3 : G.adj (r, 3) (t, 0))
    (hz7 : G.adj (s, 3) (t, 0)) :
    r ≠ t ∧ s ≠ t ∧ RowsInj 3 (rows3 r s t) ∧ Describes G 3 (rows3 r s t) mustZ ∧
      normD 3 (intTab 3 mustZ) (cfg G 3 (rows3 r s t)) ∈ leftZ := by
  have hrt : r ≠ t := fun e => (nb_r3_out h hz3).1 e.symm
  have hst : s ≠ t := fun e => (nb_s3_out h hz7).2 e.symm
  have hinj := rowsInj3 (canon_rs h) hrt hst
  obtain ⟨hE0, hmem⟩ := z_core hmin h hu hv hw hz3 hz7
  refine ⟨hrt, hst, hinj, ?_, hmem⟩
  rw [← hE0]
  exact describes_actualE hinj

/-- With `z` the only common neighbour of `3` and `7`, the boundary is `leftZ[0]`: the entry
`[3, 7]` of `leftZ[1]` would be a second one. -/
private theorem z_left0 (hmin : Crit G) {t : R} (h : NineAt G r s 0 1 2 0 1 2 u v w)
    (hu : u.1 ≠ t) (hv : v.1 ≠ t) (hw : w.1 ≠ t) (hz3 : G.adj (r, 3) (t, 0))
    (hz7 : G.adj (s, 3) (t, 0))
    (huniq : ∀ z' : Vertex R, G.adj (r, 3) z' → G.adj (s, 3) z' → z' = (t, 0)) :
    normD 3 (intTab 3 mustZ) (cfg G 3 (rows3 r s t)) = TZ0 := by
  obtain ⟨-, -, hinj, hE, hmem⟩ := z_setup hmin h hu hv hw hz3 hz7
  simp only [leftZ, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hT | hT
  · exact hT
  · exfalso
    obtain ⟨y', hy'⟩ := normF_pair hinj (by norm_num) hE (j := 2) (by rw [hT]; rfl)
    obtain ⟨hout, -, hiff⟩ := adj_of_index hinj (by norm_num) hE hy'
    rw [hT] at hiff
    have a3 := (hiff 3 (by norm_num)).mp (by decide)
    have a7 := (hiff 7 (by norm_num)).mp (by decide)
    rw [L3] at a3
    rw [L7] at a7
    apply hout
    rw [huniq _ (G.symm a3) (G.symm a7), mem_Dset3]
    exact Or.inr (Or.inr rfl)

/-- A label `p` of the third row with the two singleton entries `[p]` at `jp`, `jp + 1` has two
neighbours (`exZ0`: otherwise one of these indices carries no label). -/
private theorem z_full (hmin : Crit G) {t : R} (hinj : RowsInj 3 (rows3 r s t))
    (hE : Describes G 3 (rows3 r s t) mustZ)
    (hT : normD 3 (intTab 3 mustZ) (cfg G 3 (rows3 r s t)) = TZ0)
    {p jp : ℕ} (hp : p < 12) (hjp : jp + 1 < 11) (h1 : TZ0.getD jp [] = [p])
    (h2 : TZ0.getD (jp + 1) [] = [p]) {π : List ℕ} (hπ : validSym 3 π = true)
    (hB : eqBS exZ0.B 3 (symE π mustZ) (symD π TZ0) exZ0.B.forb = true)
    (hord : (symOrder π TZ0).getD 5 0 = jp) :
    ∃ x y : Vertex R, x ≠ y ∧ G.adj (lab (rows3 r s t) p) x ∧ G.adj (lab (rows3 r s t) p) y := by
  have hk : 3 < Fintype.card R := by have := hmin.four r; omega
  have forb0 : exZ0.B.forb = [(5, 5)] := congrArg Boundary.forb exZ0_B
  have dummy : ∀ j, j < 11 → TZ0.getD jp [] = TZ0.getD j [] →
      normF G 3 (rows3 r s t) mustZ j = none → False := by
    intro j hj hij hnone
    refine cert_contra hmin hinj (by norm_num) (by norm_num) hk hE hT (by decide) hπ
      ⟨exZ0_ok, exZ0_tight⟩ hB
      jp j (by rw [TZ0len]; omega) (by rw [TZ0len]; exact hj) hij ?_
    intro e he
    rw [forb0, List.mem_singleton] at he
    subst he
    refine Or.inl ?_
    show normF G 3 (rows3 r s t) mustZ (swapIdx jp j ((symOrder π TZ0).getD 5 0)) = none
    have s5 : swapIdx jp j jp = j := by simp [swapIdx]
    rw [hord, s5]
    exact hnone
  cases hA : normF G 3 (rows3 r s t) mustZ jp with
  | none => exact (dummy jp (by omega) rfl hA).elim
  | some y1 =>
    cases hA2 : normF G 3 (rows3 r s t) mustZ (jp + 1) with
    | none => exact (dummy (jp + 1) hjp (h1.trans h2.symm) hA2).elim
    | some y2 =>
      obtain ⟨-, -, hi1⟩ := adj_of_index hinj (by norm_num) hE hA
      obtain ⟨-, -, hi2⟩ := adj_of_index hinj (by norm_num) hE hA2
      rw [hT] at hi1 hi2
      refine ⟨includeV y1, includeV y2, ?_, G.symm ((hi1 p (by omega)).mp (by rw [h1]; simp)),
        G.symm ((hi2 p (by omega)).mp (by rw [h2]; simp))⟩
      intro e
      have e' := DegreeTwo.OneRow.includeV_inj e
      rw [← e'] at hA2
      have := index_inj hinj (by norm_num) hE hA hA2
      omega

/-- A neighbour `y` (at index `j`, entry `[p]`) of a label of the third row cannot share its row
with `u` (`exZ1`: `u` sits at index `0`, entry `[1, 2]`). -/
private theorem z_edge (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) {t : R}
    (hinj : RowsInj 3 (rows3 r s t)) (hrt : r ≠ t) (hE : Describes G 3 (rows3 r s t) mustZ)
    (hT : normD 3 (intTab 3 mustZ) (cfg G 3 (rows3 r s t)) = TZ0)
    {π : List ℕ} (hπ : validSym 3 π = true)
    (hB : eqBS exZ1.B 3 (symE π mustZ) (symD π TZ0) exZ1.B.forb = true)
    {jp j : ℕ} (hjp : 5 ≤ jp ∧ jp < 11) (hj : 5 ≤ j ∧ j < 11)
    (hij : TZ0.getD jp [] = TZ0.getD j [])
    (hord0 : (symOrder π TZ0).getD 0 0 = 0) (hord5 : (symOrder π TZ0).getD 5 0 = jp)
    {y' : Vertex ↥((Dset 3 (rows3 r s t))ᶜ)} (hnF : normF G 3 (rows3 r s t) mustZ j = some y')
    (hy : (includeV y').1 = u.1) {q : Vertex R} (hq : q.1 = t)
    (hadj : G.adj (includeV y') q) : False := by
  have hk : 3 < Fintype.card R := by have := hmin.four r; omega
  obtain ⟨y0, hy0⟩ := normF_pair hinj (by norm_num) hE (j := 0) (by rw [hT]; rfl)
  obtain ⟨hout0, -, hiff0⟩ := adj_of_index hinj (by norm_num) hE hy0
  rw [hT] at hiff0
  have a1 : G.adj (includeV y0) (r, 1) := by
    rw [← L1 r s t]
    exact (hiff0 1 (by norm_num)).mp (by decide)
  have hu0 : includeV y0 = u := by
    rcases (nb_r1 h _).mp (G.symm a1) with e | e
    · exfalso
      apply hout0
      rw [e, mem_Dset3]
      exact Or.inr (Or.inl rfl)
    · exact e
  have forb1 : exZ1.B.forb = [(0, 5)] := congrArg Boundary.forb exZ1_B
  refine cert_contra hmin hinj (by norm_num) (by norm_num) hk hE hT (by decide) hπ
    ⟨exZ1_ok, exZ1_tight⟩ hB
    jp j (by rw [TZ0len]; omega) (by rw [TZ0len]; omega) hij ?_
  intro e he
  rw [forb1, List.mem_singleton] at he
  subst he
  refine Or.inr (Or.inr ⟨y0, y', ?_, ?_, ?_, ?_⟩)
  · show normF G 3 (rows3 r s t) mustZ (swapIdx jp j ((symOrder π TZ0).getD 0 0)) = some y0
    have s0 : swapIdx jp j 0 = 0 := by
      unfold swapIdx
      split_ifs <;> omega
    rw [hord0, s0]
    exact hy0
  · show normF G 3 (rows3 r s t) mustZ (swapIdx jp j ((symOrder π TZ0).getD 5 0)) = some y'
    have s5 : swapIdx jp j jp = j := by simp [swapIdx]
    rw [hord5, s5]
    exact hnF
  · apply Subtype.ext
    show (includeV y0).1 = (includeV y').1
    rw [hu0, hy]
  · intro e
    rw [← e, hu0] at hadj
    rcases (nb_u h q).mp hadj with e' | e' <;>
      exact hrt ((congrArg Prod.fst e').symm.trans hq)

/-- The row of `z` has no conflict with the row of `u`. -/
private theorem z_noEdges (hmin : Crit G) {t : R} (h : NineAt G r s 0 1 2 0 1 2 u v w)
    (hu : u.1 ≠ t) (hv : v.1 ≠ t) (hw : w.1 ≠ t) (hz3 : G.adj (r, 3) (t, 0))
    (hz7 : G.adj (s, 3) (t, 0))
    (huniq : ∀ z' : Vertex R, G.adj (r, 3) z' → G.adj (s, 3) z' → z' = (t, 0)) :
    NoEdges G t u.1 := by
  obtain ⟨hrt, -, hinj, hE, -⟩ := z_setup hmin h hu hv hw hz3 hz7
  have hT := z_left0 hmin h hu hv hw hz3 hz7 huniq
  have hh := h
  obtain ⟨-, -, -, -, -, -, -, hur, hus, -⟩ := hh
  intro q y hq hy hadj
  have hyD : y.1 ∉ Dset 3 (rows3 r s t) := by
    rw [hy]
    exact not_mem_rst hur hus hu
  obtain ⟨a, ha8, ha12, rfl⟩ := (exists_lab3 r s t q).2.2 hq
  obtain ⟨j, y', hnF, hinc, hjlen, hjiff⟩ :=
    index_of_adj hinj (by norm_num) hE hyD (by omega : a < 4 * 3) (G.symm hadj)
  rw [hT] at hjlen hjiff
  have hmem := (hjiff a (by omega)).mpr (G.symm hadj)
  rw [TZ0len] at hjlen
  have hcase := TZ0_high j hjlen a hmem ha8
  have hadj' : G.adj (includeV y') (lab (rows3 r s t) a) := by
    rw [hinc]
    exact G.symm hadj
  have hy' : (includeV y').1 = u.1 := by
    rw [hinc]
    exact hy
  rcases hcase with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩
  · exact z_edge hmin h hinj hrt hE hT (π := piZ9) (by decide) (by rw [exZ1_B]; decide)
      (jp := 5) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩
      (by rcases hj with rfl | rfl <;> rfl) (by decide) (by decide) hnF hy' hq hadj'
  · exact z_edge hmin h hinj hrt hE hT (π := piZ10) (by decide) (by rw [exZ1_B]; decide)
      (jp := 7) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩
      (by rcases hj with rfl | rfl <;> rfl) (by decide) (by decide) hnF hy' hq hadj'
  · exact z_edge hmin h hinj hrt hE hT (π := piZ11) (by decide) (by rw [exZ1_B]; decide)
      (jp := 9) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩
      (by rcases hj with rfl | rfl <;> rfl) (by decide) (by decide) hnF hy' hq hadj'

theorem zRow_canon (hmin : Crit G) {t : R} (h : NineAt G r s 0 1 2 0 1 2 u v w)
    (hu : u.1 ≠ t) (hv : v.1 ≠ t) (hw : w.1 ≠ t) (hz3 : G.adj (r, 3) (t, 0))
    (hz7 : G.adj (s, 3) (t, 0)) :
    donors G t = ∅ ∧ OnlyAt G r s (t, 0) ∧
      ((∀ z' : Vertex R, G.adj (r, 3) z' → G.adj (s, 3) z' → z' = (t, 0)) →
        FullRow G t ∧ NoEdges G t u.1 ∧ NoEdges G t w.1) := by
  obtain ⟨hrt, hst, hinj, hE, hmem⟩ := z_setup hmin h hu hv hw hz3 hz7
  -- the only conflicts of `A`, `B` with row `t` are `38`, `78`
  have honly : OnlyAt G r s (t, 0) := by
    intro x y hx hy hxy
    obtain ⟨b, hb8, hb12, rfl⟩ := (exists_lab3 r s t y).2.2 hy
    have ha : ∃ a, a < 8 ∧ lab (rows3 r s t) a = x := by
      rcases hx with hx | hx
      · obtain ⟨a, ha, e⟩ := (exists_lab3 r s t x).1 hx
        exact ⟨a, by omega, e⟩
      · obtain ⟨a, -, ha, e⟩ := (exists_lab3 r s t x).2.1 hx
        exact ⟨a, ha, e⟩
    obtain ⟨a, ha8, rfl⟩ := ha
    have hin := (hE a b (by omega) (by omega)).mpr hxy
    have hb : b = 8 := by
      rcases mem_of_inE hin with hm | hm <;> simp [mustZ] at hm <;> omega
    subst hb
    exact L8 r s t
  -- no donors: an outside label meets the third row at most once
  have hdon : donors G t = ∅ := by
    rw [donors_eq_empty_iff]
    intro y a a' hne h1 h2
    by_cases hyD : y.1 ∈ Dset 3 (rows3 r s t)
    · rw [mem_Dset3] at hyD
      rcases hyD with hy | hy | hy
      · have e1 := honly y (t, a) (Or.inl hy) rfl h1
        have e2 := honly y (t, a') (Or.inl hy) rfl h2
        exact hne ((congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm)
      · have e1 := honly y (t, a) (Or.inr hy) rfl h1
        have e2 := honly y (t, a') (Or.inr hy) rfl h2
        exact hne ((congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm)
      · exact G.cross h1 hy
    · have ha := a.isLt
      have ha' := a'.isLt
      obtain ⟨j, y', -, -, hjlen, hjiff⟩ := index_of_adj hinj (by norm_num) hE hyD
        (a := a.val + 8) (by omega) (by rw [lab3_t]; exact h1)
      have m1 := (hjiff (a.val + 8) (by omega)).mpr (by rw [lab3_t]; exact h1)
      have m2 := (hjiff (a'.val + 8) (by omega)).mpr (by rw [lab3_t]; exact h2)
      have := leftZ_eight _ hmem _ (getD_mem hjlen) _ m1 _ m2 (by omega) (by omega)
      exact hne (Fin.ext (by omega))
  refine ⟨hdon, honly, fun huniq => ⟨?_, z_noEdges hmin h hu hv hw hz3 hz7 huniq,
    z_noEdges hmin (canon_swap h) hw hv hu hz7 hz3 (fun z' a b => huniq z' b a)⟩⟩
  -- the row `t` is full
  have hT := z_left0 hmin h hu hv hw hz3 hz7 huniq
  intro a
  obtain ⟨n, hn⟩ := a
  have hlab : lab (rows3 r s t) (n + 8) = (t, ⟨n, hn⟩) := lab3_t r s t ⟨n, hn⟩
  rw [← hlab]
  interval_cases n
  · rw [hlab]
    exact ⟨(r, 3), (s, 3), fun e => canon_rs h (congrArg Prod.fst e), G.symm hz3, G.symm hz7⟩
  · exact z_full hmin hinj hE hT (p := 9) (jp := 5) (by norm_num) (by norm_num) (by decide)
      (by decide) (π := piZ9) (by decide) (by rw [exZ0_B]; decide) (by decide)
  · exact z_full hmin hinj hE hT (p := 10) (jp := 7) (by norm_num) (by norm_num) (by decide)
      (by decide) (π := piZ10) (by decide) (by rw [exZ0_B]; decide) (by decide)
  · exact z_full hmin hinj hE hT (p := 11) (jp := 9) (by norm_num) (by norm_num) (by decide)
      (by decide) (π := piZ11) (by decide) (by rw [exZ0_B]; decide) (by decide)

/-- **The row of a common neighbour `z` of `3` and `7`**, given that the rows of `a, b, c` have
no further contact with `A`, `B`. (The clause on `R_b` is `mid_single`.) -/
theorem zRow (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (hA : OnlyAt G r s u)
    (hB : OnlyAt G r s v) (hC : OnlyAt G r s w) {z : Vertex R} (hz3 : G.adj (r, 3) z)
    (hz7 : G.adj (s, 3) z) :
    (z.1 ≠ r ∧ z.1 ≠ s ∧ z.1 ≠ u.1 ∧ z.1 ≠ v.1 ∧ z.1 ≠ w.1) ∧ donors G z.1 = ∅ ∧
      OnlyAt G r s z ∧
      ((∀ z' : Vertex R, G.adj (r, 3) z' → G.adj (s, 3) z' → z' = z) →
        FullRow G z.1 ∧ NoEdges G z.1 u.1 ∧ NoEdges G z.1 w.1) := by
  have hzr : z.1 ≠ r := (nb_r3_out h hz3).1
  have hzs : z.1 ≠ s := (nb_r3_out h hz3).2
  have hzu : z.1 ≠ u.1 := by
    intro e
    have e2 := hA (r, 3) z (Or.inl rfl) e hz3
    rw [e2] at hz3
    rcases (nb_u h _).mp (G.symm hz3) with e3 | e3 <;> simp at e3
  have hzv : z.1 ≠ v.1 := by
    intro e
    have e2 := hB (r, 3) z (Or.inl rfl) e hz3
    rw [e2] at hz3
    rcases (nb_v h _).mp (G.symm hz3) with e3 | e3 <;> simp at e3
  have hzw : z.1 ≠ w.1 := by
    intro e
    have e2 := hC (r, 3) z (Or.inl rfl) e hz3
    rw [e2] at hz3
    rcases (nb_w h _).mp (G.symm hz3) with e3 | e3 <;> simp at e3
  have hrz : r ≠ z.1 := Ne.symm hzr
  have hsz : s ≠ z.1 := Ne.symm hzs
  -- relabel the row of `z` so that `z` becomes its label `0`
  have h' : NineAt (G.relabel (relabelRow z.1 (Equiv.swap 0 z.2))) r s 0 1 2 0 1 2 u v w := by
    apply NineAt.to_relabel
    rw [relabelRow_of_ne _ hrz, relabelRow_of_ne _ hsz,
      relV_relabelRow_of_ne _ (Ne.symm hzu), relV_relabelRow_of_ne _ (Ne.symm hzv),
      relV_relabelRow_of_ne _ (Ne.symm hzw)]
    simp only [Equiv.Perm.one_apply]
    exact h
  have hz3' : (G.relabel (relabelRow z.1 (Equiv.swap 0 z.2))).adj (r, 3) (z.1, 0) := by
    rw [relabelRow_adj_right G z.1 (Equiv.swap 0 z.2) (a := 0) (y := (r, 3)) hrz,
      Equiv.swap_apply_left]
    exact hz3
  have hz7' : (G.relabel (relabelRow z.1 (Equiv.swap 0 z.2))).adj (s, 3) (z.1, 0) := by
    rw [relabelRow_adj_right G z.1 (Equiv.swap 0 z.2) (a := 0) (y := (s, 3)) hsz,
      Equiv.swap_apply_left]
    exact hz7
  obtain ⟨hdon, honly, hsingle⟩ := zRow_canon (hmin.relabel _) h' (Ne.symm hzu) (Ne.symm hzv)
    (Ne.symm hzw) hz3' hz7'
  have hrel : relV (relabelRow z.1 (Equiv.swap 0 z.2)) (z.1, 0) = z := by
    simp only [relV_relabelRow_self, Equiv.swap_apply_left, Prod.mk.eta]
  refine ⟨⟨hzr, hzs, hzu, hzv, hzw⟩, donors_of_relabel _ hdon, ?_, ?_⟩
  · have := OnlyAt.of_relabel _ honly
    rwa [hrel] at this
  · intro huniq
    have huniq' : ∀ z' : Vertex R, (G.relabel (relabelRow z.1 (Equiv.swap 0 z.2))).adj (r, 3) z' →
        (G.relabel (relabelRow z.1 (Equiv.swap 0 z.2))).adj (s, 3) z' → z' = (z.1, 0) := by
      intro z' h1 h2
      rw [relabel_adj_relV, relV_relabelRow_of_ne _ (show ((r, 3) : Vertex R).1 ≠ z.1 from hrz)]
        at h1
      rw [relabel_adj_relV, relV_relabelRow_of_ne _ (show ((s, 3) : Vertex R).1 ≠ z.1 from hsz)]
        at h2
      apply relV_injective (relabelRow z.1 (Equiv.swap 0 z.2))
      rw [hrel]
      exact huniq _ h1 h2
    obtain ⟨hf, he1, he2⟩ := hsingle huniq'
    exact ⟨FullRow.of_relabel _ hf, NoEdges.of_relabel _ he1, NoEdges.of_relabel _ he2⟩

end DegreeTwo.Nine
