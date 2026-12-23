module

public import DegreeTwo.Nine.Canon

@[expose] public section

/-!
# The nine-cycle exception: family `a`

`a` lies in a row without `b`, `c`. Delete `A`, `B`, `R_a` with `a = 8`. By hand (`Canon`):
`3` does not meet `R_a`, `7` has at most one conflict with it, and `R_a` receives no double hit.
The search `extA` leaves the nine boundaries of `leftA`: no further conflict inside the three
rows, `x = 0, 1, 2` copies of `37`, at most one pair joining `7` to a free label `9, 10, 11` of
`R_a`, and singletons. The certificates `exA0 … exA6` (a singleton slot of a free label carries
no label) show that `R_a` is full.
-/

noncomputable section
namespace DegreeTwo.Nine
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

/-! ## Facts about the literals of family `a` (before `open Classical`, so that `decide`
finds the computable instances) -/

private theorem mustA_low : ∀ a < 8, ∀ b < 12, 8 ≤ b → inE mustA a b = true → b = 8 := by
  decide

private theorem leftA_meets :
    ∀ T ∈ leftA, ∀ d ∈ T, ∀ a ∈ d, ∀ b ∈ d, a < 8 → 9 ≤ b → a = 7 := by
  decide +kernel

/-- An entry joining `7` to a label `≥ 9`. -/
private def high7 (d : List ℕ) : Bool := d.contains 7 && d.any (fun b => decide (9 ≤ b))

private theorem leftA_once : ∀ T ∈ leftA, ∀ j < 12, ∀ j' < 12,
    high7 (T.getD j []) = true → high7 (T.getD j' []) = true → j = j' := by
  decide +kernel

private theorem leftA_len : ∀ T ∈ leftA, T.length ≤ 12 := by
  decide +kernel

private theorem high7_of {d : List ℕ} (h7 : 7 ∈ d) (h : ∃ b ∈ d, 9 ≤ b) : high7 d = true := by
  obtain ⟨b, hb, h9⟩ := h
  unfold high7
  rw [Bool.and_eq_true]
  exact ⟨List.contains_iff_mem.mpr h7, List.any_eq_true.mpr ⟨b, hb, decide_eq_true h9⟩⟩

open Classical

variable {R : Type} [Fintype R] {G : Graph R} {r s : R} {u v w : Vertex R}

/-! ## Helpers -/

omit [Fintype R] in
private theorem nine_rows (h : NineAt G r s 0 1 2 0 1 2 u v w) :
    u.1 ≠ r ∧ u.1 ≠ s ∧ v.1 ≠ r ∧ v.1 ≠ s ∧ w.1 ≠ r ∧ w.1 ≠ s := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem length_le_one {α : Type} {l : List α} (h : l.Nodup)
    (h2 : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  match l, h, h2 with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: l, h, h2 =>
    exfalso
    have e := h2 a (by simp) b (by simp)
    subst e
    simp at h

omit [Fintype R] in
private theorem lab_t_fst (r s t : R) {n : ℕ} (h8 : 8 ≤ n) (h12 : n < 12) :
    (lab (rows3 r s t) n).1 = t := by
  rw [lab_rows3_ge8 r s t h8 h12]

omit [Fintype R] in
private theorem lab_low (r s t : R) {x : Vertex R} (hx : x.1 = r ∨ x.1 = s) :
    ∃ a, a < 8 ∧ lab (rows3 r s t) a = x := by
  rcases hx with hx | hx
  · obtain ⟨a, ha, e⟩ := (exists_lab3 r s t x).1 hx
    exact ⟨a, by omega, e⟩
  · obtain ⟨a, -, ha, e⟩ := (exists_lab3 r s t x).2.1 hx
    exact ⟨a, ha, e⟩

omit [Fintype R] in
private theorem lab_high (r s t : R) {q : Vertex R} (hq : q.1 = t) (hq0 : q ≠ (t, 0)) :
    ∃ b, 9 ≤ b ∧ b < 12 ∧ lab (rows3 r s t) b = q := by
  obtain ⟨b, hb8, hb12, e⟩ := (exists_lab3 r s t q).2.2 hq
  refine ⟨b, ?_, hb12, e⟩
  by_contra hb
  apply hq0
  rw [← e, show b = 8 by omega]
  exact lab3_eight

/-- A row without donors: no vertex has two different neighbours in it. -/
private theorem no_two {t : R} (hd : donors G t = ∅) {y x x' : Vertex R} (hx : x.1 = t)
    (hx' : x'.1 = t) (hne : x ≠ x') (h1 : G.adj y x) (h2 : G.adj y x') : False := by
  obtain ⟨t1, a⟩ := x
  obtain ⟨t2, a'⟩ := x'
  simp only at hx hx'
  subst hx
  subst hx'
  exact (donors_eq_empty_iff.mp hd) y a a' (fun e => hne (by rw [e])) h1 h2

private theorem getD_mem {T : List (List ℕ)} {j : ℕ} (hj : j < T.length) : T.getD j [] ∈ T := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

/-! ## The search -/

/-- The result of the search for family `a`. -/
theorem a_core (hmin : Crit G) {t : R} {v w : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 (t, 0) v w) (hv : v.1 ≠ t) (hw : w.1 ≠ t) :
    actualE G 3 (rows3 r s t) = mustA ∧
      normD 3 (intTab 3 mustA) (cfg G 3 (rows3 r s t)) ∈ leftA := by
  have hrs := canon_rs h
  obtain ⟨hur, hus, hvr, hvs, hwr, hws⟩ := nine_rows h
  have hrt : r ≠ t := fun e => hur e.symm
  have hst : s ≠ t := fun e => hus e.symm
  have hinj := rowsInj3 hrs hrt hst
  have h4 := hmin.four r
  have hnd : donors G t = ∅ := noDonor_rowA hmin h (Ne.symm hv)
  -- the known conflicts
  have hmust : ∀ e ∈ allPairs 3, stA e = 1 →
      G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) := by
    intro e _ he
    have hm : e ∈ mustA := must_of_st (must := mustA) (full := fullA) he
    simp only [mustA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact (nb_r0 h _).mpr (Or.inl rfl)
    · exact (nb_r0 h _).mpr (Or.inr rfl)
    · exact (nb_r1 h _).mpr (Or.inl rfl)
    · exact (nb_r1 h _).mpr (Or.inr rfl)
    · exact (nb_r2 h _).mpr (Or.inl rfl)
  -- the labels with both neighbours known
  have hfull : ∀ x ∈ fullA, ∀ y, y < 4 * 3 →
      G.adj (lab (rows3 r s t) x) (lab (rows3 r s t) y) → inE mustA x y = true := by
    intro x hx y hy hadj
    have hout : ∀ z : Vertex R, z.1 ≠ r → z.1 ≠ s → z.1 ≠ t → lab (rows3 r s t) y ≠ z := by
      intro z h1 h2 h3 e
      have hf := lab3_fst r s t (a := y) (by omega)
      rw [e] at hf
      split_ifs at hf
      · exact h1 hf
      · exact h2 hf
      · exact h3 hf
    have hlab : ∀ c, c < 12 → lab (rows3 r s t) y = lab (rows3 r s t) c →
        inE mustA x c = true → inE mustA x y = true := by
      intro c hc e hi
      rw [lab_inj hinj hy (by omega) e]
      exact hi
    simp only [fullA, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (nb_r0 h _).mp hadj with e | e
      · exact hlab 4 (by norm_num) e (by decide)
      · exact hlab 5 (by norm_num) e (by decide)
    · rcases (nb_r1 h _).mp hadj with e | e
      · exact hlab 4 (by norm_num) e (by decide)
      · exact hlab 8 (by norm_num) e (by decide)
    · rcases (nb_r2 h _).mp hadj with e | e
      · exact hlab 8 (by norm_num) e (by decide)
      · exact absurd e (hout v hvr hvs hv)
    · rcases (nb_s0 h _).mp hadj with e | e
      · exact hlab 0 (by norm_num) e (by decide)
      · exact hlab 1 (by norm_num) e (by decide)
    · rcases (nb_s1 h _).mp hadj with e | e
      · exact hlab 0 (by norm_num) e (by decide)
      · exact absurd e (hout w hwr hws hw)
    · rcases (nb_s2 h _).mp hadj with e | e
      · exact absurd e (hout v hvr hvs hv)
      · exact absurd e (hout w hwr hws hw)
    · rcases (nb_u h _).mp hadj with e | e
      · exact hlab 1 (by norm_num) e (by decide)
      · exact hlab 2 (by norm_num) e (by decide)
  have hforb : ∀ e ∈ allPairs 3, stA e = 0 →
      ¬ G.adj (lab (rows3 r s t) e.1) (lab (rows3 r s t) e.2) :=
    forb_of_st (must := mustA) (full := fullA) (by decide) (canon_low h t (by decide)) hfull
  -- the filter: links of the three rows, and `7` has at most one conflict with row `t`
  have hok : okA (actualE G 3 (rows3 r s t)) = true := by
    unfold okA
    rw [linkFilter_actual hmin hinj, Bool.true_and]
    unfold oneAtSeven
    apply decide_eq_true
    apply length_le_one
    · exact ((nodup_allPairs 3).filter _).filter _
    · intro e he e' he'
      rw [List.mem_filter] at he he'
      obtain ⟨he, hc⟩ := he
      obtain ⟨he', hc'⟩ := he'
      unfold actualE at he he'
      rw [List.mem_filter] at he he'
      obtain ⟨hpe, hae⟩ := he
      obtain ⟨hpe', hae'⟩ := he'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc hc' hae hae'
      obtain ⟨-, he2, -, -⟩ := mem_allPairs.mp hpe
      obtain ⟨-, he2', -, -⟩ := mem_allPairs.mp hpe'
      have h7 : G.adj (s, 3) (lab (rows3 r s t) e.2) := by
        have hh := hae
        rw [hc.1] at hh
        exact hh
      have h7' : G.adj (s, 3) (lab (rows3 r s t) e'.2) := by
        have hh := hae'
        rw [hc'.1] at hh
        exact hh
      have hy := seven_rowA hmin h (Ne.symm hv) (Ne.symm hw)
        (lab_t_fst r s t hc.2 (by omega)) (lab_t_fst r s t hc'.2 (by omega)) h7 h7'
      exact Prod.ext (hc.1.trans hc'.1.symm) (lab_inj hinj he2 he2' hy)
  -- the branch condition
  have p5 : pairK G 3 (rows3 r s t) 5 ∈ [12, 13] := by
    have hvD : v.1 ∉ Dset 3 (rows3 r s t) := not_mem_rst hvr hvs hv
    have hN : N G 3 (rows3 r s t) 5 = some v :=
      slot_second (a := 2) hinj (by norm_num) hvD (mem_Dset3.mpr (Or.inr (Or.inr rfl)))
        ((nb_r2 h v).mpr (Or.inr rfl)) ((nb_r2 h (t, 0)).mpr (Or.inl rfl))
    obtain ⟨S, hS, hNS⟩ := exists_slot (k := 3) (rows := rows3 r s t) (a := 6) (by norm_num)
      ((nb_s2 h v).mpr (Or.inl rfl))
    rw [pairK_shared hinj hvD hN hNS (by omega)]
    have : S = 12 ∨ S = 13 := by omega
    rcases this with rfl | rfl <;> simp
  have p11 : pairK G 3 (rows3 r s t) 11 ∈ [12, 13] := by
    have hwD : w.1 ∉ Dset 3 (rows3 r s t) := not_mem_rst hwr hws hw
    have hN : N G 3 (rows3 r s t) 11 = some w :=
      slot_second (a := 5) hinj (by norm_num) hwD (mem_Dset3.mpr (Or.inl rfl))
        ((nb_s1 h w).mpr (Or.inr rfl)) ((nb_s1 h (r, 0)).mpr (Or.inl rfl))
    obtain ⟨S, hS, hNS⟩ := exists_slot (k := 3) (rows := rows3 r s t) (a := 6) (by norm_num)
      ((nb_s2 h w).mpr (Or.inr rfl))
    rw [pairK_shared hinj hwD hN hNS (by omega)]
    have : S = 12 ∨ S = 13 := by omega
    rcases this with rfl | rfl <;> simp
  have htab : ∀ q l, tabA.lookup q = some l → pairK G 3 (rows3 r s t) q ∈ l := by
    intro q l hl
    by_cases h5 : q = 5
    · subst h5
      have e : tabA.lookup 5 = some [12, 13] := rfl
      rw [e, Option.some_inj] at hl
      subst hl
      exact p5
    · by_cases h11 : q = 11
      · subst h11
        have e : tabA.lookup 11 = some [12, 13] := rfl
        rw [e, Option.some_inj] at hl
        subst hl
        exact p11
      · exfalso
        have e : tabA.lookup q = none := by
          unfold tabA
          rw [List.lookup_cons, List.lookup_cons, List.lookup_nil, beq_false_of_ne h5,
            beq_false_of_ne h11]
        rw [e] at hl
        cases hl
  have hfree : true = true → ∀ q, 16 ≤ q →
      pairK G 3 (rows3 r s t) q = q ∨ pairK G 3 (rows3 r s t) q < 16 := by
    intro _ q hq
    by_cases hp : pairK G 3 (rows3 r s t) q = q
    · exact Or.inl hp
    · right
      by_contra hge
      obtain ⟨hq24, hp24, y, -, hy1, hy2⟩ := adj_of_pairK hp
      have hne := pairK_label_ne hinj hp
      exact no_two hnd (lab_t_fst r s t (by omega) (by omega))
        (lab_t_fst r s t (by omega) (by omega))
        (fun e => hne (lab_inj hinj (by omega) (by omega) e).symm) (G.symm hy1) (G.symm hy2)
  have hsp := gext_core extA hmin (Or.inl jobsA_tight) (rows3 r s t) hinj (by norm_num) (by omega)
      hmust hforb hok
    (fun q _ => alFam_of (P := pairK G 3 (rows3 r s t)) htab hfree q)
  obtain ⟨hE, hT⟩ := spFam_iff.mp hsp
  rw [hE] at hT
  exact ⟨hE, hT⟩

/-! ## Fullness from the certificates -/

/-- A label `p` of the third row with two boundary indices `i1 ≠ i2`: either both carry
labels (two different neighbours of `p`), or one of them carries none, which the certificate
`c` (through the symmetry `π`, its forbidden pair at `i1`) excludes. -/
private theorem full_one (hmin : Crit G) {rows : ℕ → R} (hinj : RowsInj 3 rows)
    (hk : 3 < Fintype.card R) {E : List (ℕ × ℕ)} (hE : Describes G 3 rows E)
    {T : List (List ℕ)} (hT : normD 3 (intTab 3 E) (cfg G 3 rows) = T) {p : ℕ} (hp : p < 12)
    (π : List ℕ) (c : Entry) (i1 i2 : ℕ) (hc : c.ok = true ∧ Equality.Tightened c)
    (hside : T.length ≤ 32 ∧ validSym 3 π = true ∧
      eqBS c.B 3 (symE π E) (symD π T) c.B.forb = true ∧
      (∀ e ∈ c.B.forb, (symOrder π T).getD e.1 0 = i1 ∧ (symOrder π T).getD e.2 0 = i1) ∧
      i1 ≠ i2 ∧ i1 < T.length ∧ i2 < T.length ∧ p ∈ T.getD i1 [] ∧ p ∈ T.getD i2 [] ∧
      (T.getD i1 [] = T.getD i2 [] ∨ (T.getD i2 []).length = 2)) :
    ∃ x y : Vertex R, x ≠ y ∧ G.adj (lab rows p) x ∧ G.adj (lab rows p) y := by
  obtain ⟨hlen, hπ, hB, hf, h12, hi1, hi2, hp1, hp2, hsame⟩ := hside
  have hk4 : (3 : ℕ) ≤ 4 := by norm_num
  by_cases hn1 : normF G 3 rows E i1 = none
  · exfalso
    refine cert_contra hmin hinj (by norm_num) hk4 hk hE hT hlen hπ hc hB i1 i1 hi1 hi1 rfl ?_
    intro e he
    obtain ⟨e1, e2⟩ := hf e he
    rw [e1, e2]
    refine Or.inl ?_
    show normF G 3 rows E (swapIdx i1 i1 i1) = none
    rw [show swapIdx i1 i1 i1 = i1 by simp [swapIdx]]
    exact hn1
  obtain ⟨y1, hy1⟩ := Option.ne_none_iff_exists'.mp hn1
  by_cases hn2 : normF G 3 rows E i2 = none
  · exfalso
    have hsame' : T.getD i1 [] = T.getD i2 [] := by
      rcases hsame with e | e
      · exact e
      · obtain ⟨y2, hy2⟩ := normF_pair hinj hk4 hE (j := i2) (by rw [hT]; exact e)
        rw [hn2] at hy2
        cases hy2
    refine cert_contra hmin hinj (by norm_num) hk4 hk hE hT hlen hπ hc hB i1 i2 hi1 hi2 hsame' ?_
    intro e he
    obtain ⟨e1, e2⟩ := hf e he
    rw [e1, e2]
    refine Or.inl ?_
    show normF G 3 rows E (swapIdx i1 i2 i1) = none
    rw [show swapIdx i1 i2 i1 = i2 by simp [swapIdx]]
    exact hn2
  obtain ⟨y2, hy2⟩ := Option.ne_none_iff_exists'.mp hn2
  obtain ⟨-, -, ha1⟩ := adj_of_index hinj hk4 hE hy1
  obtain ⟨-, -, ha2⟩ := adj_of_index hinj hk4 hE hy2
  rw [hT] at ha1 ha2
  refine ⟨includeV y1, includeV y2, ?_, G.symm ((ha1 p hp).mp hp1), G.symm ((ha2 p hp).mp hp2)⟩
  intro e
  have e' := OneRow.includeV_inj e
  subst e'
  exact h12 (index_inj hinj hk4 hE hy1 hy2)

/-! ## The row of `a` -/

theorem sideRow_canon (hmin : Crit G) {t : R} {v w : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 (t, 0) v w) (hv : v.1 ≠ t) (hw : w.1 ≠ t) :
    SideRow G r s (t, 0) (s, 3) := by
  have hrs := canon_rs h
  obtain ⟨hur, hus, hvr, hvs, hwr, hws⟩ := nine_rows h
  have hrt : r ≠ t := fun e => hur e.symm
  have hst : s ≠ t := fun e => hus e.symm
  have hinj := rowsInj3 hrs hrt hst
  have h4 := hmin.four r
  have hk : 3 < Fintype.card R := by omega
  have hk4 : (3 : ℕ) ≤ 4 := by norm_num
  have hnd : donors G t = ∅ := noDonor_rowA hmin h (Ne.symm hv)
  obtain ⟨hE0, hmem⟩ := a_core hmin h hv hw
  have hE : Describes G 3 (rows3 r s t) mustA := by
    rw [← hE0]
    exact describes_actualE hinj
  generalize hT : normD 3 (intTab 3 mustA) (cfg G 3 (rows3 r s t)) = T at hmem
  -- no contact with `A`, `B` except at `a`
  have honly : OnlyAt G r s (t, 0) := by
    intro x y hx hy hxy
    obtain ⟨a, ha, rfl⟩ := lab_low r s t hx
    obtain ⟨b, hb8, hb12, rfl⟩ := (exists_lab3 r s t y).2.2 hy
    have hb := mustA_low a ha b hb12 hb8 ((hE a b (by omega) (by omega)).mpr hxy)
    subst hb
    exact lab3_eight
  -- the neighbours of the other labels of row `t` lie outside the three rows
  have hout : ∀ q y : Vertex R, q.1 = t → q ≠ (t, 0) → G.adj q y →
      y.1 ∉ Dset 3 (rows3 r s t) := by
    intro q y hq hq0 hqy
    refine not_mem_rst (fun e => hq0 (honly y q (Or.inl e) hq (G.symm hqy)))
      (fun e => hq0 (honly y q (Or.inr e) hq (G.symm hqy)))
      (fun e => G.cross hqy (hq.trans e.symm))
  -- such a neighbour has an index whose entry contains a label `≥ 9`
  have hidx : ∀ q y : Vertex R, q.1 = t → q ≠ (t, 0) → G.adj q y →
      ∃ j y', normF G 3 (rows3 r s t) mustA j = some y' ∧ includeV y' = y ∧ j < T.length ∧
        (∃ b ∈ T.getD j [], 9 ≤ b) ∧
        ∀ a < 12, (a ∈ T.getD j [] ↔ G.adj y (lab (rows3 r s t) a)) := by
    intro q y hq hq0 hqy
    obtain ⟨b, hb9, hb12, rfl⟩ := lab_high r s t hq hq0
    obtain ⟨j, y', hj, hy', hjl, hmj⟩ :=
      index_of_adj hinj hk4 hE (hout _ y hq hq0 hqy) hb12 (G.symm hqy)
    rw [hT] at hjl hmj
    exact ⟨j, y', hj, hy', hjl, ⟨b, (hmj b hb12).mpr (G.symm hqy), hb9⟩, fun a ha => hmj a ha⟩
  -- fullness
  have hkey : ∀ p, 9 ≤ p → p < 12 → ∃ x y : Vertex R, x ≠ y ∧
      G.adj (lab (rows3 r s t) p) x ∧ G.adj (lab (rows3 r s t) p) y := by
    intro p hp9 hp12
    simp only [leftA, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
          exA0 6 7 ⟨exA0_ok, exA0_tight⟩ (by rw [exA0_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
          exA0 8 9 ⟨exA0_ok, exA0_tight⟩ (by rw [exA0_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]
          exA0 10 11 ⟨exA0_ok, exA0_tight⟩ (by rw [exA0_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
          exA1 6 5 ⟨exA1_ok, exA1_tight⟩ (by rw [exA1_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
          exA2 7 8 ⟨exA2_ok, exA2_tight⟩ (by rw [exA2_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]
          exA2 9 10 ⟨exA2_ok, exA2_tight⟩ (by rw [exA2_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
          exA2 6 7 ⟨exA2_ok, exA2_tight⟩ (by rw [exA2_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
          exA1 8 5 ⟨exA1_ok, exA1_tight⟩ (by rw [exA1_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]
          exA2 9 10 ⟨exA2_ok, exA2_tight⟩ (by rw [exA2_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]
          exA2 6 7 ⟨exA2_ok, exA2_tight⟩ (by rw [exA2_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]
          exA2 8 9 ⟨exA2_ok, exA2_tight⟩ (by rw [exA2_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]
          exA1 10 5 ⟨exA1_ok, exA1_tight⟩ (by rw [exA1_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
          exA3 5 6 ⟨exA3_ok, exA3_tight⟩ (by rw [exA3_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
          exA3 7 8 ⟨exA3_ok, exA3_tight⟩ (by rw [exA3_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]
          exA3 9 10 ⟨exA3_ok, exA3_tight⟩ (by rw [exA3_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
          exA4 5 4 ⟨exA4_ok, exA4_tight⟩ (by rw [exA4_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
          exA5 6 7 ⟨exA5_ok, exA5_tight⟩ (by rw [exA5_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]
          exA5 8 9 ⟨exA5_ok, exA5_tight⟩ (by rw [exA5_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
          exA5 5 6 ⟨exA5_ok, exA5_tight⟩ (by rw [exA5_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
          exA4 7 4 ⟨exA4_ok, exA4_tight⟩ (by rw [exA4_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]
          exA5 8 9 ⟨exA5_ok, exA5_tight⟩ (by rw [exA5_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]
          exA5 5 6 ⟨exA5_ok, exA5_tight⟩ (by rw [exA5_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]
          exA5 7 8 ⟨exA5_ok, exA5_tight⟩ (by rw [exA5_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]
          exA4 9 4 ⟨exA4_ok, exA4_tight⟩ (by rw [exA4_B]; decide +kernel)
    · interval_cases p
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
          exA6 4 5 ⟨exA6_ok, exA6_tight⟩ (by rw [exA6_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]
          exA6 6 7 ⟨exA6_ok, exA6_tight⟩ (by rw [exA6_B]; decide +kernel)
      · exact full_one hmin hinj hk hE hT (by norm_num) [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]
          exA6 8 9 ⟨exA6_ok, exA6_tight⟩ (by rw [exA6_B]; decide +kernel)
  refine
    { full := ?_
      noDonor := hnd
      only := honly
      scattered := scattered_of_noDonor hnd
      meets := ?_
      once := ?_ }
  · intro a
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨(r, 1), (r, 2), fun e => absurd (Prod.mk.inj e).2 (by decide),
        (nb_u h _).mpr (Or.inl rfl), (nb_u h _).mpr (Or.inr rfl)⟩
    · have ha := a.isLt
      have ha' : a.val ≠ 0 := fun e => ha0 (Fin.ext e)
      have hx := hkey (a.val + 8) (by omega) (by omega)
      rw [lab3_t] at hx
      exact hx
  · intro q y x hq hq0 hqy hx hyx
    obtain ⟨j, -, -, -, hjl, ⟨b, hbj, hb9⟩, hmj⟩ := hidx q y hq hq0 hqy
    obtain ⟨a, ha, rfl⟩ := lab_low r s t hx
    have haj := (hmj a (by omega)).mpr hyx
    have h7 := leftA_meets T hmem _ (getD_mem hjl) a haj b hbj ha hb9
    subst h7
    rfl
  · intro q y q' y' hq hq0 hqy hy7 hq' hq0' hqy' hy7'
    obtain ⟨j, y1, hj, hy1, hjl, hb, hmj⟩ := hidx q y hq hq0 hqy
    obtain ⟨j', y1', hj', hy1', hjl', hb', hmj'⟩ := hidx q' y' hq' hq0' hqy'
    have h7 : 7 ∈ T.getD j [] := (hmj 7 (by norm_num)).mpr hy7
    have h7' : 7 ∈ T.getD j' [] := (hmj' 7 (by norm_num)).mpr hy7'
    have hl := leftA_len T hmem
    have hjj := leftA_once T hmem j (by omega) j' (by omega) (high7_of h7 hb) (high7_of h7' hb')
    subst hjj
    rw [← hy1, ← hy1', Option.some_inj.mp (hj.symm.trans hj')]

/-- **The row of `a`** in the separate case. For the row of `c`, apply this to `NineAt.swap`. -/
theorem sideRow (hmin : Crit G) (h : NineAt G r s 0 1 2 0 1 2 u v w) (huv : u.1 ≠ v.1)
    (huw : u.1 ≠ w.1) : SideRow G r s u (s, 3) := by
  obtain ⟨t, c⟩ := u
  obtain ⟨hur, hus, hvr, hvs, hwr, hws⟩ := nine_rows h
  have hrt : r ≠ t := fun e => hur e.symm
  have hst : s ≠ t := fun e => hus e.symm
  have hvt : v.1 ≠ t := fun e => huv e.symm
  have hwt : w.1 ≠ t := fun e => huw e.symm
  have h' : NineAt (G.relabel (relabelRow t (Equiv.swap 0 c))) r s 0 1 2 0 1 2 (t, 0) v w := by
    apply NineAt.to_relabel
    rw [relabelRow_of_ne _ hrt, relabelRow_of_ne _ hst, relV_relabelRow_self,
      Equiv.swap_apply_left, relV_relabelRow_of_ne _ hvt, relV_relabelRow_of_ne _ hwt]
    simp only [Equiv.Perm.one_apply]
    exact h
  have hS := SideRow.of_relabel _ (sideRow_canon (hmin.relabel _) h' hvt hwt)
  rw [relV_relabelRow_self, Equiv.swap_apply_left,
    relV_relabelRow_of_ne (x := (s, 3)) _ (show s ≠ t from hst)] at hS
  exact hS

end DegreeTwo.Nine
