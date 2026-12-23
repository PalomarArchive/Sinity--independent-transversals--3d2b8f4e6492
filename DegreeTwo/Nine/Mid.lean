module

public import DegreeTwo.Nine.Canon

@[expose] public section

/-!
# The nine-cycle exception: families `ac` and `b`

* `ac`: `a`, `c` in one row and `b` elsewhere. Delete `A`, `B` and that row with `a, c = 8, 9`;
  the search `extAC` sets nothing aside, so this cannot occur.
* `b`: `b` in a row without `a`, `c`. Delete `A`, `B`, `R_b` with `b = 8`; the search `extB`
  leaves the three boundaries of `leftB` (no further conflict inside the three rows, `x = 0, 1, 2`
  copies of the pair `37`, and singletons). The certificates `exB0`, `exB1`, `exB3` (a singleton
  slot of a free label of `R_b` carries no label) show that `R_b` is full, and `exB2` (the common
  neighbour `z` of `3`, `7` and a neighbour of a free label are not selected together) excludes
  a conflict between `R_z` and `R_b` when `x = 1`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Nine
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R} {r s : R} {u v w : Vertex R}

/-! ## Helpers -/

omit [Fintype R] in
private theorem rows_of (h : NineAt G r s 0 1 2 0 1 2 u v w) :
    u.1 ≠ r ∧ u.1 ≠ s ∧ v.1 ≠ r ∧ v.1 ≠ s ∧ w.1 ≠ r ∧ w.1 ≠ s ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

omit [Fintype R] in
/-- The configuration after relabeling a row `t` other than `r`, `s`. -/
private theorem nine_rel {t : R} (σ : Equiv.Perm Label) (h : NineAt G r s 0 1 2 0 1 2 u v w)
    {u' v' w' : Vertex R} (hu : relV (relabelRow t σ) u' = u) (hv : relV (relabelRow t σ) v' = v)
    (hw : relV (relabelRow t σ) w' = w) (hrt : r ≠ t) (hst : s ≠ t) :
    NineAt (G.relabel (relabelRow t σ)) r s 0 1 2 0 1 2 u' v' w' := by
  apply NineAt.to_relabel
  rw [relabelRow_of_ne σ hrt, relabelRow_of_ne σ hst, hu, hv, hw]
  simpa only [Equiv.Perm.one_apply] using h

private theorem mem_of_lookup {tab : List (ℕ × List ℕ)} {q : ℕ} {l : List ℕ}
    (h : tab.lookup q = some l) : (q, l) ∈ tab := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

private theorem getD_mem {T : List (List ℕ)} {j : ℕ} (hj : j < T.length) : T.getD j [] ∈ T := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

omit [Fintype R] in
private theorem lab_low {r s t : R} {x : Vertex R} (hx : x.1 = r ∨ x.1 = s) :
    ∃ b, b < 8 ∧ lab (rows3 r s t) b = x := by
  rcases hx with hx | hx
  · obtain ⟨a, ha, e⟩ := (exists_lab3 r s t x).1 hx
    exact ⟨a, by omega, e⟩
  · obtain ⟨a, -, ha, e⟩ := (exists_lab3 r s t x).2.1 hx
    exact ⟨a, ha, e⟩

/-! ### The labels of `full` -/

omit [Fintype R] in
private theorem full_of_nb {rows : ℕ → R} {E : List (ℕ × ℕ)} {x : ℕ} {p q : Vertex R}
    (hx : ∀ y, G.adj (lab rows x) y → y = p ∨ y = q)
    (hp : ∀ y < 12, lab rows y = p → inE E x y = true)
    (hq : ∀ y < 12, lab rows y = q → inE E x y = true) :
    ∀ y, y < 4 * 3 → G.adj (lab rows x) (lab rows y) → inE E x y = true := by
  intro y hy hadj
  rcases hx _ hadj with e | e
  · exact hp y (by omega) e
  · exact hq y (by omega) e

omit [Fintype R] in
private theorem del_ok {rows : ℕ → R} (hinj : RowsInj 3 rows) {E : List (ℕ × ℕ)} {x c : ℕ}
    {p : Vertex R} (hc : c < 12) (hpc : lab rows c = p) (hxc : inE E x c = true) :
    ∀ y < 12, lab rows y = p → inE E x y = true := by
  intro y hy e
  rw [lab_inj hinj (by omega) (by omega) (e.trans hpc.symm)]
  exact hxc

omit [Fintype R] in
private theorem out_ok {rows : ℕ → R} {E : List (ℕ × ℕ)} {x : ℕ} {p : Vertex R}
    (hp : p.1 ∉ Dset 3 rows) : ∀ y < 12, lab rows y = p → inE E x y = true := by
  intro y hy e
  exact absurd (mem_Dset_iff.mpr ⟨y, by omega, e⟩) hp

/-! ### Certificates with forbidden pairs -/

/-- A label `p` whose singleton entry occupies the indices `j`, `j + 1` has two neighbours, by
a certificate whose forbidden pair `(e, e)` is the index `j`. -/
private theorem full_at (hmin : Crit G) {rows : ℕ → R} (hinj : RowsInj 3 rows)
    (hk : 3 < Fintype.card R) {E : List (ℕ × ℕ)} (hE : Describes G 3 rows E) {T : List (List ℕ)}
    (hT : normD 3 (intTab 3 E) (cfg G 3 rows) = T) (hlen : T.length ≤ 32) {π : List ℕ}
    (hπ : validSym 3 π = true) {c : Entry} (hc : c.ok = true ∧ Equality.Tightened c)
    (hB : eqBS c.B 3 (symE π E) (symD π T) c.B.forb = true) {e : ℕ} (hforb : c.B.forb = [(e, e)])
    {p j : ℕ} (hp : p < 12) (hsym : (symOrder π T).getD e 0 = j) (hj1 : j + 1 < T.length)
    (h1 : T.getD j [] = [p]) (h2 : T.getD (j + 1) [] = [p]) :
    ∃ x y : Vertex R, x ≠ y ∧ G.adj (lab rows p) x ∧ G.adj (lab rows p) y := by
  have none_false : ∀ j0, (j0 = j ∨ j0 = j + 1) → normF G 3 rows E j0 = none → False := by
    intro j0 hj0 hn
    refine cert_contra hmin hinj (by norm_num) (by norm_num) hk hE hT hlen hπ hc hB j j0
      (by omega) (by omega) ?_ ?_
    · rcases hj0 with rfl | rfl
      · rfl
      · rw [h1, h2]
    · intro e' he'
      rw [hforb, List.mem_singleton] at he'
      subst he'
      refine Or.inl ?_
      show normF G 3 rows E (swapIdx j j0 ((symOrder π T).getD e 0)) = none
      rw [hsym, swapIdx, ite_eq_left rfl]
      exact hn
  cases hf1 : normF G 3 rows E j with
  | none => exact (none_false j (Or.inl rfl) hf1).elim
  | some y1 =>
    cases hf2 : normF G 3 rows E (j + 1) with
    | none => exact (none_false (j + 1) (Or.inr rfl) hf2).elim
    | some y2 =>
      have a1 := (adj_of_index hinj (by norm_num) hE hf1).2.2 p (by omega)
      have a2 := (adj_of_index hinj (by norm_num) hE hf2).2.2 p (by omega)
      rw [hT] at a1 a2
      refine ⟨includeV y1, includeV y2, ?_, G.symm (a1.mp ?_), G.symm (a2.mp ?_)⟩
      · intro hy
        have := index_inj hinj (by norm_num) hE hf1
          (hf2.trans (congrArg some (DegreeTwo.OneRow.includeV_inj hy).symm))
        omega
      · rw [h1]
        exact List.mem_singleton.mpr rfl
      · rw [h2]
        exact List.mem_singleton.mpr rfl

/-- A certificate whose forbidden pair `(e1, e2)` joins the index `i` and the index `j` (or `j0`
after exchanging `j` and `j0`), which carry two different labels of one row. -/
private theorem cert_pair (hmin : Crit G) {rows : ℕ → R} (hinj : RowsInj 3 rows)
    (hk : 3 < Fintype.card R) {E : List (ℕ × ℕ)} (hE : Describes G 3 rows E) {T : List (List ℕ)}
    (hT : normD 3 (intTab 3 E) (cfg G 3 rows) = T) (hlen : T.length ≤ 32) {π : List ℕ}
    (hπ : validSym 3 π = true) {c : Entry} (hc : c.ok = true ∧ Equality.Tightened c)
    (hB : eqBS c.B 3 (symE π E) (symD π T) c.B.forb = true) {e1 e2 : ℕ}
    (hforb : c.B.forb = [(e1, e2)]) {i j j0 : ℕ} (hs1 : (symOrder π T).getD e1 0 = i)
    (hs2 : (symOrder π T).getD e2 0 = j) (hj : j < T.length) (hj0 : j0 < T.length)
    (hjj0 : T.getD j [] = T.getD j0 []) (hi : i ≠ j) (hi0 : i ≠ j0)
    {y1 y2 : Vertex ↥((Dset 3 rows)ᶜ)} (h1 : normF G 3 rows E i = some y1)
    (h2 : normF G 3 rows E j0 = some y2) (hrow : y1.1 = y2.1) (hne : y1 ≠ y2) : False := by
  refine cert_contra hmin hinj (by norm_num) (by norm_num) hk hE hT hlen hπ hc hB j j0
    hj hj0 hjj0 ?_
  intro e he
  rw [hforb, List.mem_singleton] at he
  subst he
  refine Or.inr (Or.inr ⟨y1, y2, ?_, ?_, hrow, hne⟩)
  · show normF G 3 rows E (swapIdx j j0 ((symOrder π T).getD e1 0)) = some y1
    rw [hs1, swapIdx, ite_eq_right hi, ite_eq_right hi0]
    exact h1
  · show normF G 3 rows E (swapIdx j j0 ((symOrder π T).getD e2 0)) = some y2
    rw [hs2, swapIdx, ite_eq_left rfl]
    exact h2

/-! ### Literals of family `b` -/

/-- The symmetry exchanging the labels `9` and `p` of the third row. -/
private def swp (p : ℕ) : List ℕ :=
  (List.range 12).map fun i => if i = 9 then p else if i = p then 9 else i

private def TB0 : List (List ℕ) :=
  [[1, 2], [3], [3], [5, 6], [7], [7], [9], [9], [10], [10], [11], [11]]
private def TB1 : List (List ℕ) :=
  [[1, 2], [3], [3, 7], [5, 6], [7], [9], [9], [10], [10], [11], [11]]
private def TB2 : List (List ℕ) :=
  [[1, 2], [3, 7], [3, 7], [5, 6], [9], [9], [10], [10], [11], [11]]

private theorem leftB_eq : leftB = [TB0, TB1, TB2] := rfl

/-- An entry with a label of the third row is a singleton. -/
private theorem lit_sing : ∀ T ∈ leftB, ∀ d ∈ T, ∀ x ∈ d, 8 ≤ x → d = [x] := by decide +kernel

private theorem lit_37 : ∀ T ∈ leftB, ∀ d ∈ T, 3 ∈ d → 7 ∈ d → d = [3, 7] := by decide +kernel

private theorem lit_only : ∀ a < 8, ∀ b < 12, 8 ≤ b → inE mustB a b = true → b = 8 := by
  decide +kernel

private theorem lit_three : ∀ b < 12, 8 ≤ b → inE mustB 3 b = false := by decide +kernel

private theorem TB0_no37 : ∀ j < TB0.length, TB0.getD j [] ≠ [3, 7] := by decide +kernel

private theorem TB1_37 : ∀ j < TB1.length, TB1.getD j [] = [3, 7] → j = 2 := by decide +kernel

private theorem TB1_sing : ∀ j < TB1.length, ∀ p < 12, 9 ≤ p → TB1.getD j [] = [p] →
    j = 2 * p - 13 ∨ j = 2 * p - 12 := by decide +kernel

private theorem TB0_fill : ∀ p < 12, 9 ≤ p → validSym 3 (swp p) = true ∧
    eqBS exB0.B 3 (symE (swp p) mustB) (symD (swp p) TB0) exB0.B.forb = true ∧
    (symOrder (swp p) TB0).getD 6 0 = 2 * p - 12 ∧ 2 * p - 12 + 1 < TB0.length ∧
    TB0.getD (2 * p - 12) [] = [p] ∧ TB0.getD (2 * p - 12 + 1) [] = [p] := by decide +kernel

private theorem TB1_fill : ∀ p < 12, 9 ≤ p → validSym 3 (swp p) = true ∧
    eqBS exB1.B 3 (symE (swp p) mustB) (symD (swp p) TB1) exB1.B.forb = true ∧
    (symOrder (swp p) TB1).getD 5 0 = 2 * p - 13 ∧ 2 * p - 13 + 1 < TB1.length ∧
    TB1.getD (2 * p - 13) [] = [p] ∧ TB1.getD (2 * p - 13 + 1) [] = [p] := by decide +kernel

private theorem TB2_fill : ∀ p < 12, 9 ≤ p → validSym 3 (swp p) = true ∧
    eqBS exB3.B 3 (symE (swp p) mustB) (symD (swp p) TB2) exB3.B.forb = true ∧
    (symOrder (swp p) TB2).getD 4 0 = 2 * p - 14 ∧ 2 * p - 14 + 1 < TB2.length ∧
    TB2.getD (2 * p - 14) [] = [p] ∧ TB2.getD (2 * p - 14 + 1) [] = [p] := by decide +kernel

private theorem TB1_pair : ∀ p < 12, 9 ≤ p → validSym 3 (swp p) = true ∧
    eqBS exB2.B 3 (symE (swp p) mustB) (symD (swp p) TB1) exB2.B.forb = true ∧
    (symOrder (swp p) TB1).getD 2 0 = 2 ∧ (symOrder (swp p) TB1).getD 5 0 = 2 * p - 13 := by
  decide +kernel

/-! ## Family `ac` -/

private theorem ac_canon (hmin : Crit G) {t : R} {v : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 (t, 0) v (t, 1)) (hv : v.1 ≠ t) : False := by
  obtain ⟨hur, hus, hvr, hvs, -⟩ := rows_of h
  have hrs := canon_rs h
  have hrt : r ≠ t := fun e => hur e.symm
  have hst : s ≠ t := fun e => hus e.symm
  have hinj := rowsInj3 hrs hrt hst
  have hvD := not_mem_rst hvr hvs hv
  have lab_mem : ∀ c < 12, (lab (rows3 r s t) c).1 ∈ Dset 3 (rows3 r s t) :=
    fun c hc => mem_Dset_iff.mpr ⟨c, by omega, rfl⟩
  have hmust : ∀ e ∈ allPairs 3, stAC e = 1 →
      G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) := by
    intro e _ he
    have hm := must_of_st he
    simp only [mustAC, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (canon_link h 0 0).mpr (Or.inl ⟨rfl, rfl⟩)
    · exact (canon_link h 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact (canon_link h 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact (nb_r1 h _).mpr (Or.inr rfl)
    · exact (nb_r2 h _).mpr (Or.inl rfl)
    · exact (nb_s1 h _).mpr (Or.inr rfl)
    · exact (nb_s2 h _).mpr (Or.inr rfl)
  have hfull : ∀ x ∈ fullAC, ∀ y, y < 4 * 3 →
      G.adj (lab (rows3 r s t) x) (lab (rows3 r s t) y) → inE mustAC x y = true := by
    intro x hx
    simp only [fullAC, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact full_of_nb (fun y hy => (nb_r0 h y).mp hy)
        (del_ok hinj (c := 4) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 5) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_r1 h y).mp hy)
        (del_ok hinj (c := 4) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 8) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_r2 h y).mp hy)
        (del_ok hinj (c := 8) (by norm_num) rfl (by decide)) (out_ok hvD)
    · exact full_of_nb (fun y hy => (nb_s0 h y).mp hy)
        (del_ok hinj (c := 0) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 1) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_s1 h y).mp hy)
        (del_ok hinj (c := 0) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 9) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_s2 h y).mp hy) (out_ok hvD)
        (del_ok hinj (c := 9) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_u h y).mp hy)
        (del_ok hinj (c := 1) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 2) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_w h y).mp hy)
        (del_ok hinj (c := 6) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 5) (by norm_num) rfl (by decide))
  have hforb : ∀ e ∈ allPairs 3, stAC e = 0 →
      ¬ G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) :=
    forb_of_st (by decide) (canon_low h t (by decide)) hfull
  -- `b = v` sits in the second slots of `2` and `6`.
  have n5 : N G 3 (rows3 r s t) (2 * 2 + 1) = some v :=
    slot_second hinj (a := 2) (by norm_num) hvD (w := (t, 0)) (lab_mem 8 (by norm_num))
      ((nb_r2 h v).mpr (Or.inr rfl)) ((nb_r2 h _).mpr (Or.inl rfl))
  have n13 : N G 3 (rows3 r s t) (2 * 6 + 1) = some v :=
    slot_second hinj (a := 6) (by norm_num) hvD (w := (t, 1)) (lab_mem 9 (by norm_num))
      ((nb_s2 h v).mpr (Or.inl rfl)) ((nb_s2 h _).mpr (Or.inr rfl))
  have pk5 : pairK G 3 (rows3 r s t) 5 = 13 := pairK_shared hinj hvD n5 n13 (by norm_num)
  have htab : ∀ q l, tabAC.lookup q = some l → pairK G 3 (rows3 r s t) q ∈ l := by
    intro q l hl
    have hm := mem_of_lookup hl
    simp only [tabAC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact List.mem_singleton.mpr pk5
  have hsp := gext_core extAC hmin (Or.inl jobsAC_tight) (rows3 r s t) hinj (by norm_num)
    (by have := hmin.four r; omega) hmust hforb (linkFilter_actual hmin hinj)
    (fun q _ => alFam_of htab (fun hf => absurd hf Bool.false_ne_true) q)
  obtain ⟨-, hT⟩ := spFam_iff.mp hsp
  simp [leftAC] at hT

/-- `a` and `c` do not share a row without `b`. -/
theorem ac_contra (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (huw : u.1 = w.1)
    (huv : u.1 ≠ v.1) : False := by
  obtain ⟨hur, hus, -, -, -, -, -, -, hneuw⟩ := rows_of h
  have h2 : u.2 ≠ w.2 := fun e => hneuw (Prod.ext huw e)
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_two h2
  have hrt : r ≠ u.1 := fun e => hur e.symm
  have hst : s ≠ u.1 := fun e => hus e.symm
  have eu : relV (relabelRow u.1 σ) (u.1, 0) = u := by
    rw [relV_relabelRow_self, hσ0]
  have ew : relV (relabelRow u.1 σ) (u.1, 1) = w := by
    rw [relV_relabelRow_self, hσ1, huw]
  have ev : relV (relabelRow u.1 σ) v = v := relV_relabelRow_of_ne σ (Ne.symm huv)
  exact ac_canon (hmin.relabel _) (nine_rel σ h eu ev ew hrt hst) (Ne.symm huv)

/-! ## Family `b` -/

/-- The result of the search for family `b`. -/
theorem b_core (hmin : Crit G) {t : R} {u w : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 u (t, 0) w) (hu : u.1 ≠ t) (hw : w.1 ≠ t) :
    actualE G 3 (rows3 r s t) = mustB ∧
      normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t)) ∈ leftB := by
  obtain ⟨hur, hus, hvr, hvs, hwr, hws, -⟩ := rows_of h
  have hrs := canon_rs h
  have hrt : r ≠ t := fun e => hvr e.symm
  have hst : s ≠ t := fun e => hvs e.symm
  have hinj := rowsInj3 hrs hrt hst
  have huD := not_mem_rst hur hus hu
  have hwD := not_mem_rst hwr hws hw
  have lab_mem : ∀ c < 12, (lab (rows3 r s t) c).1 ∈ Dset 3 (rows3 r s t) :=
    fun c hc => mem_Dset_iff.mpr ⟨c, by omega, rfl⟩
  have hmust : ∀ e ∈ allPairs 3, stB e = 1 →
      G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) := by
    intro e _ he
    have hm := must_of_st he
    simp only [mustB, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact (canon_link h 0 0).mpr (Or.inl ⟨rfl, rfl⟩)
    · exact (canon_link h 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact (canon_link h 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact (nb_r2 h _).mpr (Or.inr rfl)
    · exact (nb_s2 h _).mpr (Or.inl rfl)
  have hfull : ∀ x ∈ fullB, ∀ y, y < 4 * 3 →
      G.adj (lab (rows3 r s t) x) (lab (rows3 r s t) y) → inE mustB x y = true := by
    intro x hx
    simp only [fullB, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact full_of_nb (fun y hy => (nb_r0 h y).mp hy)
        (del_ok hinj (c := 4) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 5) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_r1 h y).mp hy)
        (del_ok hinj (c := 4) (by norm_num) rfl (by decide)) (out_ok huD)
    · exact full_of_nb (fun y hy => (nb_r2 h y).mp hy) (out_ok huD)
        (del_ok hinj (c := 8) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_s0 h y).mp hy)
        (del_ok hinj (c := 0) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 1) (by norm_num) rfl (by decide))
    · exact full_of_nb (fun y hy => (nb_s1 h y).mp hy)
        (del_ok hinj (c := 0) (by norm_num) rfl (by decide)) (out_ok hwD)
    · exact full_of_nb (fun y hy => (nb_s2 h y).mp hy)
        (del_ok hinj (c := 8) (by norm_num) rfl (by decide)) (out_ok hwD)
    · exact full_of_nb (fun y hy => (nb_v h y).mp hy)
        (del_ok hinj (c := 2) (by norm_num) rfl (by decide))
        (del_ok hinj (c := 6) (by norm_num) rfl (by decide))
  have hforb : ∀ e ∈ allPairs 3, stB e = 0 →
      ¬ G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) :=
    forb_of_st (by decide) (canon_low h t (by decide)) hfull
  -- `a = u` sits in the second slots of `1` and `2`, `c = w` in those of `5` and `6`.
  have n3 : N G 3 (rows3 r s t) (2 * 1 + 1) = some u :=
    slot_second hinj (a := 1) (by norm_num) huD (w := (s, 0)) (lab_mem 4 (by norm_num))
      ((nb_r1 h u).mpr (Or.inr rfl)) ((nb_r1 h _).mpr (Or.inl rfl))
  have n5 : N G 3 (rows3 r s t) (2 * 2 + 1) = some u :=
    slot_second hinj (a := 2) (by norm_num) huD (w := (t, 0)) (lab_mem 8 (by norm_num))
      ((nb_r2 h u).mpr (Or.inl rfl)) ((nb_r2 h _).mpr (Or.inr rfl))
  have n11 : N G 3 (rows3 r s t) (2 * 5 + 1) = some w :=
    slot_second hinj (a := 5) (by norm_num) hwD (w := (r, 0)) (lab_mem 0 (by norm_num))
      ((nb_s1 h w).mpr (Or.inr rfl)) ((nb_s1 h _).mpr (Or.inl rfl))
  have n13 : N G 3 (rows3 r s t) (2 * 6 + 1) = some w :=
    slot_second hinj (a := 6) (by norm_num) hwD (w := (t, 0)) (lab_mem 8 (by norm_num))
      ((nb_s2 h w).mpr (Or.inr rfl)) ((nb_s2 h _).mpr (Or.inl rfl))
  have pk3 : pairK G 3 (rows3 r s t) 3 = 5 := pairK_shared hinj huD n3 n5 (by norm_num)
  have pk11 : pairK G 3 (rows3 r s t) 11 = 13 := pairK_shared hinj hwD n11 n13 (by norm_num)
  have htab : ∀ q l, tabB.lookup q = some l → pairK G 3 (rows3 r s t) q ∈ l := by
    intro q l hl
    have hm := mem_of_lookup hl
    simp only [tabB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_singleton.mpr pk3
    · exact List.mem_singleton.mpr pk11
  have hsp := gext_core extB hmin (Or.inl jobsB_tight) (rows3 r s t) hinj (by norm_num)
    (by have := hmin.four r; omega) hmust hforb (linkFilter_actual hmin hinj)
    (fun q _ => alFam_of htab (fun hf => absurd hf Bool.false_ne_true) q)
  obtain ⟨hE, hT⟩ := spFam_iff.mp hsp
  rw [hE] at hT
  exact ⟨hE, hT⟩

private theorem b_ctx (hmin : Crit G) {t : R} {u w : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 u (t, 0) w) (hu : u.1 ≠ t) (hw : w.1 ≠ t) :
    r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ Describes G 3 (rows3 r s t) mustB ∧
      normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t)) ∈ leftB := by
  obtain ⟨hE, hT⟩ := b_core hmin h hu hw
  obtain ⟨-, -, hvr, hvs, -⟩ := rows_of h
  have hrs := canon_rs h
  have hrt : r ≠ t := fun e => hvr e.symm
  have hst : s ≠ t := fun e => hvs e.symm
  refine ⟨hrs, hrt, hst, ?_, hT⟩
  rw [← hE]
  exact describes_actualE (rowsInj3 hrs hrt hst)

theorem midRow_canon (hmin : Crit G) {t : R} {u w : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 u (t, 0) w) (hu : u.1 ≠ t) (hw : w.1 ≠ t) :
    MidRow G r s (t, 0) := by
  obtain ⟨hrs, hrt, hst, hE, hT⟩ := b_ctx hmin h hu hw
  have hinj := rowsInj3 hrs hrt hst
  have hk : 3 < Fintype.card R := by have := hmin.four r; omega
  have sing : ∀ j, j < (normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t))).length →
      ∀ x ∈ (normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t))).getD j [], 8 ≤ x →
        (normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t))).getD j [] = [x] :=
    fun j hj x hx h8 => lit_sing _ hT _ (getD_mem hj) x hx h8
  -- No further contact with `A`, `B`.
  have only : OnlyAt G r s (t, 0) := by
    intro x y hx hy hxy
    obtain ⟨a, ha, rfl⟩ := lab_low (t := t) hx
    obtain ⟨b, hb8, hb, rfl⟩ := (exists_lab3 r s t y).2.2 hy
    have := lit_only a ha b hb hb8 ((hE a b (by omega) (by omega)).mpr hxy)
    subst this
    rfl
  -- No double hit.
  have noDonor : donors G t = ∅ := by
    rw [donors_eq_empty_iff]
    intro y a a' haa' h1 h2
    have ha4 := a.isLt
    have ha4' := a'.isLt
    have h1' : G.adj y (lab (rows3 r s t) (a.val + 8)) := by rw [lab3_t]; exact h1
    have h2' : G.adj y (lab (rows3 r s t) (a'.val + 8)) := by rw [lab3_t]; exact h2
    by_cases hyD : y.1 ∈ Dset 3 (rows3 r s t)
    · obtain ⟨c, hc, rfl⟩ := mem_Dset_iff.mp hyD
      have hc8 : c < 8 := by
        by_contra hc8
        apply G.cross h1
        rw [lab3_fst r s t (show c < 12 by omega), ite_eq_right (show ¬ c < 4 by omega),
          ite_eq_right hc8]
      have e1 := lit_only c hc8 _ (by omega) (by omega) ((hE c _ (by omega) (by omega)).mpr h1')
      have e2 := lit_only c hc8 _ (by omega) (by omega) ((hE c _ (by omega) (by omega)).mpr h2')
      exact haa' (Fin.ext (by omega))
    · obtain ⟨j, -, -, -, hj, hiff⟩ :=
        index_of_adj hinj (by norm_num) hE hyD (a := a.val + 8) (by omega) h1'
      have m1 := (hiff (a.val + 8) (by omega)).mpr h1'
      have m2 := (hiff (a'.val + 8) (by omega)).mpr h2'
      rw [sing j hj _ m1 (by omega), List.mem_singleton] at m2
      exact haa' (Fin.ext (by omega))
  -- Fullness.
  have hTc := hT
  rw [leftB_eq] at hTc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hTc
  have full : FullRow G t := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨(r, 2), (s, 2), fun e => hrs (congrArg Prod.fst e),
        G.symm ((nb_r2 h _).mpr (Or.inr rfl)), G.symm ((nb_s2 h _).mpr (Or.inl rfl))⟩
    have ha4 := a.isLt
    have hp9 : 9 ≤ a.val + 8 := by
      have : a.val ≠ 0 := fun e => ha0 (Fin.ext e)
      omega
    have hp12 : a.val + 8 < 12 := by omega
    rw [← lab3_t r s t a]
    rcases hTc with hT0 | hT1 | hT2
    · obtain ⟨hπ, hB, hs, hj1, h1, h2⟩ := TB0_fill _ hp12 hp9
      exact full_at hmin hinj hk hE hT0 (by decide) hπ ⟨exB0_ok, exB0_tight⟩ hB
        (by rw [exB0_B])
        hp12 hs hj1 h1 h2
    · obtain ⟨hπ, hB, hs, hj1, h1, h2⟩ := TB1_fill _ hp12 hp9
      exact full_at hmin hinj hk hE hT1 (by decide) hπ ⟨exB1_ok, exB1_tight⟩ hB
        (by rw [exB1_B])
        hp12 hs hj1 h1 h2
    · obtain ⟨hπ, hB, hs, hj1, h1, h2⟩ := TB2_fill _ hp12 hp9
      exact full_at hmin hinj hk hE hT2 (by decide) hπ ⟨exB3_ok, exB3_tight⟩ hB
        (by rw [exB3_B])
        hp12 hs hj1 h1 h2
  -- The neighbours of the other labels do not meet `A`, `B`.
  have apart : ∀ q y x : Vertex R, q.1 = t → q ≠ (t, 0) → G.adj q y → (x.1 = r ∨ x.1 = s) →
      ¬ G.adj y x := by
    intro q y x hq hq0 hqy hx hyx
    obtain ⟨p, hp8, hp, rfl⟩ := (exists_lab3 r s t q).2.2 hq
    have hyt : y.1 ≠ t := fun e => G.cross hqy (hq.trans e.symm)
    have hyr : y.1 ≠ r := fun e => hq0 (only y _ (Or.inl e) hq (G.symm hqy))
    have hys : y.1 ≠ s := fun e => hq0 (only y _ (Or.inr e) hq (G.symm hqy))
    obtain ⟨b, hb, rfl⟩ := lab_low (t := t) hx
    obtain ⟨j, -, -, -, hj, hiff⟩ :=
      index_of_adj hinj (by norm_num) hE (not_mem_rst hyr hys hyt) (a := p) (by omega) (G.symm hqy)
    have m1 := (hiff p (by omega)).mpr (G.symm hqy)
    have m2 := (hiff b (by omega)).mpr hyx
    rw [sing j hj p m1 hp8, List.mem_singleton] at m2
    omega
  exact ⟨⟨full, noDonor, only, scattered_of_noDonor noDonor⟩, apart⟩

/-- **The row of `b`** in the separate case. -/
theorem midRow (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (huv : u.1 ≠ v.1)
    (hvw : v.1 ≠ w.1) : MidRow G r s v := by
  obtain ⟨-, -, hvr, hvs, -⟩ := rows_of h
  have hrt : r ≠ v.1 := fun e => hvr e.symm
  have hst : s ≠ v.1 := fun e => hvs e.symm
  have hσ : relV (relabelRow v.1 (Equiv.swap 0 v.2)) (v.1, 0) = v := by
    rw [relV_relabelRow_self, Equiv.swap_apply_left]
  have h' := nine_rel (Equiv.swap 0 v.2) h (relV_relabelRow_of_ne _ huv) hσ
    (relV_relabelRow_of_ne _ (Ne.symm hvw)) hrt hst
  have := MidRow.of_relabel _ (midRow_canon (hmin.relabel _) h' huv (Ne.symm hvw))
  rwa [hσ] at this

theorem mid_single_canon (hmin : Crit G) {t : R} {u w : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 u (t, 0) w) (hu : u.1 ≠ t) (hw : w.1 ≠ t) {z : Vertex R}
    (hz3 : G.adj (r, 3) z) (hz7 : G.adj (s, 3) z)
    (huniq : ∀ z' : Vertex R, G.adj (r, 3) z' → G.adj (s, 3) z' → z' = z) : NoEdges G z.1 t := by
  obtain ⟨hrs, hrt, hst, hE, hT⟩ := b_ctx hmin h hu hw
  have hinj := rowsInj3 hrs hrt hst
  have hk : 3 < Fintype.card R := by have := hmin.four r; omega
  obtain ⟨hzr, hzs⟩ := nb_r3_out h hz3
  have hzt : z.1 ≠ t := by
    intro hzt
    obtain ⟨b, hb8, hb, rfl⟩ := (exists_lab3 r s t z).2.2 hzt
    have h3b := (hE 3 b (by norm_num) (by omega)).mpr hz3
    rw [lit_three b hb hb8] at h3b
    exact Bool.false_ne_true h3b
  have hzD := not_mem_rst hzr hzs hzt
  obtain ⟨jz, z', hz', hzz', hjz, hizz⟩ :=
    index_of_adj hinj (by norm_num) hE hzD (a := 3) (by norm_num) (G.symm hz3)
  have h37 := lit_37 _ hT _ (getD_mem hjz) ((hizz 3 (by norm_num)).mpr (G.symm hz3))
    ((hizz 7 (by norm_num)).mpr (G.symm hz7))
  have hsing : ∀ j, j < (normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t))).length →
      ∀ x ∈ (normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t))).getD j [], 8 ≤ x →
        (normD 3 (intTab 3 mustB) (cfg G 3 (rows3 r s t))).getD j [] = [x] :=
    fun j hj x hx h8 => lit_sing _ hT _ (getD_mem hj) x hx h8
  rw [leftB_eq] at hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with hT0 | hT1 | hT2
  · -- No entry `[3, 7]`.
    rw [hT0] at h37 hjz
    exact absurd h37 (TB0_no37 jz hjz)
  · -- `z` is at index `2`.
    have hjz2 : jz = 2 := by
      rw [hT1] at h37 hjz
      exact TB1_37 jz hjz h37
    subst hjz2
    intro x y hx hy hxy
    obtain ⟨q, hq8, hq, rfl⟩ := (exists_lab3 r s t y).2.2 hy
    have hxz : x ≠ z := by
      rintro rfl
      rcases nbr_cases G (G.symm hz3) (G.symm hz7) (fun e => hrs (congrArg Prod.fst e)) hxy
        with e | e
      · exact hrt ((congrArg Prod.fst e).symm.trans hy)
      · exact hst ((congrArg Prod.fst e).symm.trans hy)
    have hq9 : q ≠ 8 := by
      rintro rfl
      rcases (nb_v h x).mp (G.symm hxy) with e | e
      · exact hzr (hx.symm.trans (congrArg Prod.fst e))
      · exact hzs (hx.symm.trans (congrArg Prod.fst e))
    have hxD : x.1 ∉ Dset 3 (rows3 r s t) := by rw [hx]; exact hzD
    obtain ⟨jx, x', hx', hxx', hjx, hixx⟩ :=
      index_of_adj hinj (by norm_num) hE hxD (a := q) (by omega) hxy
    have hsq := hsing jx hjx q ((hixx q (by omega)).mpr hxy) hq8
    rw [hT1] at hsq hjx
    obtain ⟨hπ, hB, hs2, hs5⟩ := TB1_pair q hq (by omega)
    obtain ⟨-, -, -, hj1, hg1, -⟩ := TB1_fill q hq (by omega)
    have hjx' := TB1_sing jx hjx q hq (by omega) hsq
    refine cert_pair hmin hinj hk hE hT1 (by decide) hπ ⟨exB2_ok, exB2_tight⟩ hB
      (by rw [exB2_B])
      hs2 hs5 (by omega) hjx (hg1.trans hsq.symm) (by omega) (by omega) hz' hx' ?_ ?_
    · exact Subtype.ext ((congrArg Prod.fst hzz').trans
        (hx.symm.trans (congrArg Prod.fst hxx').symm))
    · intro e
      exact hxz (hxx'.symm.trans ((congrArg includeV e).symm.trans hzz'))
  · -- Two common neighbours of `3` and `7`.
    exfalso
    obtain ⟨z1, z2, hne, -, -, hz1, hz2⟩ := two_of_pair hinj (by norm_num) hE (x := 3) (y := 7)
      (i := 1) (j := 2) (by norm_num) (by rw [hT2]; rfl) (by rw [hT2]; rfl)
    have e1 := huniq z1 (G.symm ((hz1 3 (by norm_num)).mpr (Or.inl rfl)))
      (G.symm ((hz1 7 (by norm_num)).mpr (Or.inr rfl)))
    have e2 := huniq z2 (G.symm ((hz2 3 (by norm_num)).mpr (Or.inl rfl)))
      (G.symm ((hz2 7 (by norm_num)).mpr (Or.inr rfl)))
    exact hne (e1.trans e2.symm)

/-- When `3` and `7` have exactly one common neighbour `z`, no conflict joins `R_z` and `R_b`. -/
theorem mid_single (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (huv : u.1 ≠ v.1)
    (hvw : v.1 ≠ w.1) {z : Vertex R} (hz3 : G.adj (r, 3) z) (hz7 : G.adj (s, 3) z)
    (huniq : ∀ z' : Vertex R, G.adj (r, 3) z' → G.adj (s, 3) z' → z' = z) :
    NoEdges G z.1 v.1 := by
  obtain ⟨-, -, hvr, hvs, -⟩ := rows_of h
  have hrt : r ≠ v.1 := fun e => hvr e.symm
  have hst : s ≠ v.1 := fun e => hvs e.symm
  have hσ : relV (relabelRow v.1 (Equiv.swap 0 v.2)) (v.1, 0) = v := by
    rw [relV_relabelRow_self, Equiv.swap_apply_left]
  have h' := nine_rel (Equiv.swap 0 v.2) h (relV_relabelRow_of_ne _ huv) hσ
    (relV_relabelRow_of_ne _ (Ne.symm hvw)) hrt hst
  obtain ⟨z', rfl⟩ := relV_surjective (relabelRow v.1 (Equiv.swap 0 v.2)) z
  have e3 : relV (relabelRow v.1 (Equiv.swap 0 v.2)) (r, 3) = (r, 3) :=
    relV_relabelRow_of_ne _ (fun e => hvr e.symm)
  have e7 : relV (relabelRow v.1 (Equiv.swap 0 v.2)) (s, 3) = (s, 3) :=
    relV_relabelRow_of_ne _ (fun e => hvs e.symm)
  have hz3' : (G.relabel (relabelRow v.1 (Equiv.swap 0 v.2))).adj (r, 3) z' := by
    rw [relabel_adj_relV, e3]
    exact hz3
  have hz7' : (G.relabel (relabelRow v.1 (Equiv.swap 0 v.2))).adj (s, 3) z' := by
    rw [relabel_adj_relV, e7]
    exact hz7
  have huniq' : ∀ z'' : Vertex R, (G.relabel (relabelRow v.1 (Equiv.swap 0 v.2))).adj (r, 3) z'' →
      (G.relabel (relabelRow v.1 (Equiv.swap 0 v.2))).adj (s, 3) z'' → z'' = z' := by
    intro z'' h1 h2
    rw [relabel_adj_relV, e3] at h1
    rw [relabel_adj_relV, e7] at h2
    exact relV_injective _ (huniq _ h1 h2)
  exact NoEdges.of_relabel _
    (mid_single_canon (z := z') (hmin.relabel _) h' huv (Ne.symm hvw) hz3' hz7' huniq')

end DegreeTwo.Nine
