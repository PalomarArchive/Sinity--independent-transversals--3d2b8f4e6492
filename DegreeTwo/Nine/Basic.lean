module

public import DegreeTwo.Cover.GenEnum
public import DegreeTwo.Nine.Statement

@[expose] public section

/-!
# The nine-cycle exception: tools

Generic lemmas used by all five deletion families: donors, the link filter, the status and
branch conditions of a family, reading a boundary, and the use of a certificate with forbidden
pairs through a symmetry (`cert_contra`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Nine
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Donors -/

theorem donors_eq_empty_iff {t : R} :
    donors G t = ∅ ↔ ∀ (y : Vertex R) (a a' : Label), a ≠ a' → G.adj y (t, a) → ¬ G.adj y (t, a') :=
      by
  constructor
  · intro h y a a' hne h1 h2
    have hm := mem_donors_of_two hne h1 h2
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨a, a', hne, h1, h2⟩ := exists_two_of_mem_donors hy
    exact h y a a' hne h1 h2

theorem scattered_of_noDonor {t : R} (h : donors G t = ∅) : Scattered G t := by
  intro q q' y hq hq' hne h1 h2
  obtain ⟨q1, q2⟩ := q
  obtain ⟨q1', q2'⟩ := q'
  simp only at hq hq'
  subst hq hq'
  exact (donors_eq_empty_iff.mp h) y q2 q2' (fun e => hne (by rw [e])) (G.symm h1) (G.symm h2)

/-- Two labels with the same two neighbours: these neighbours lie in different rows, since
otherwise their row would receive two donors hitting the same pair (`Crit.allowed`). -/
theorem rows_ne_of_shared (hmin : Crit G) {p q z1 z2 : Vertex R} (hpq : p ≠ q) (hz : z1 ≠ z2)
    (h1 : G.adj p z1) (h2 : G.adj p z2) (h3 : G.adj q z1) (h4 : G.adj q z2) : z1.1 ≠ z2.1 := by
  intro he
  obtain ⟨t, a⟩ := z1
  obtain ⟨t', a'⟩ := z2
  simp only at he
  subst he
  have haa : a ≠ a' := fun e => hz (by rw [e])
  have hp := mem_donors_of_two haa h1 h2
  have hq := mem_donors_of_two haa h3 h4
  rcases hmin.allowed t with h0 | ⟨_, hinj, _⟩
  · rw [h0] at hp
    exact Finset.notMem_empty _ hp
  · exact hpq (hinj (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq)
      (by rw [hits_eq_pair haa h1 h2, hits_eq_pair haa h3 h4]))

/-! ## Three numbered rows -/

section Rows3
variable {r s t : R}

omit [Fintype R] in
/-- The label `4 i + a` is label `a` of row `rows i`. -/
theorem lab_mk {rows : ℕ → R} (i : ℕ) (a : Label) : lab rows (4 * i + a.val) = (rows i, a) := by
  have := a.isLt
  apply Prod.ext
  · show rows ((4 * i + a.val) / 4) = rows i
    rw [show (4 * i + a.val) / 4 = i by omega]
  · apply Fin.ext
    show (4 * i + a.val) % 4 = a.val
    omega

omit [Fintype R] in
theorem lab3_r (r s t : R) (a : Label) : lab (rows3 r s t) a.val = (r, a) := by
  have h := lab_mk (rows := rows3 r s t) 0 a
  rw [show 4 * 0 + a.val = a.val by omega] at h
  rw [h]
  rfl

omit [Fintype R] in
theorem lab3_s (r s t : R) (b : Label) : lab (rows3 r s t) (b.val + 4) = (s, b) := by
  have h := lab_mk (rows := rows3 r s t) 1 b
  rw [show 4 * 1 + b.val = b.val + 4 by omega] at h
  rw [h]
  rfl

omit [Fintype R] in
theorem lab3_t (r s t : R) (c : Label) : lab (rows3 r s t) (c.val + 8) = (t, c) := by
  have h := lab_mk (rows := rows3 r s t) 2 c
  rw [show 4 * 2 + c.val = c.val + 8 by omega] at h
  rw [h]
  rfl

omit [Fintype R] in
/-- Every vertex of the three rows is a numbered label. -/
theorem exists_lab3 (r s t : R) (x : Vertex R) :
    (x.1 = r → ∃ a, a < 4 ∧ lab (rows3 r s t) a = x) ∧
    (x.1 = s → ∃ a, 4 ≤ a ∧ a < 8 ∧ lab (rows3 r s t) a = x) ∧
    (x.1 = t → ∃ a, 8 ≤ a ∧ a < 12 ∧ lab (rows3 r s t) a = x) := by
  obtain ⟨x1, x2⟩ := x
  have hx := x2.isLt
  refine ⟨fun h => ⟨x2.val, hx, ?_⟩, fun h => ⟨x2.val + 4, by omega, by omega, ?_⟩,
    fun h => ⟨x2.val + 8, by omega, by omega, ?_⟩⟩
  · simp only at h
    rw [h, lab3_r]
  · simp only at h
    rw [h, lab3_s]
  · simp only at h
    rw [h, lab3_t]

omit [Fintype R] in
theorem lab3_fst (r s t : R) {a : ℕ} (ha : a < 12) :
    (lab (rows3 r s t) a).1 = if a < 4 then r else if a < 8 then s else t := by
  show rows3 r s t (a / 4) = _
  unfold rows3
  by_cases h4 : a < 4
  · rw [ite_eq_left h4, ite_eq_left (show a / 4 = 0 by omega)]
  · by_cases h8 : a < 8
    · rw [ite_eq_right h4, ite_eq_left h8, ite_eq_right (show a / 4 ≠ 0 by omega),
        ite_eq_left (show a / 4 = 1 by omega)]
    · rw [ite_eq_right h4, ite_eq_right h8, ite_eq_right (show a / 4 ≠ 0 by omega),
        ite_eq_right (show a / 4 ≠ 1 by omega)]

omit [Fintype R] in
theorem mem_Dset3 {r s t x : R} : x ∈ Dset 3 (rows3 r s t) ↔ x = r ∨ x = s ∨ x = t := by
  rw [Dset_rows3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

end Rows3

/-! ## The link filter -/

private theorem two_le_countP {α : Type} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {p : α → Bool} {x y : α} (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) (hpx : p x = true)
    (hpy : p y = true) : 2 ≤ L.countP p := by
  rw [List.countP_eq_length_filter]
  have hn : (L.filter p).Nodup := hL.filter p
  have hsub : ({x, y} : Finset α) ⊆ (L.filter p).toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset, List.mem_filter]
    rcases hz with rfl | rfl
    · exact ⟨hx, hpx⟩
    · exact ⟨hy, hpy⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hxy, List.toFinset_card_of_nodup hn] at this
  exact this

private def fin4 (n : ℕ) : Label := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

omit [Fintype R] in
private theorem lab_eq {rows : ℕ → R} {a i : ℕ} (h : a / 4 = i) : lab rows a = (rows i, fin4 a) :=
  by
  subst h
  rfl

/-- The conflicts between the deleted rows `i < j` have the shape of `link_cases`. -/
theorem pathShape_actual (hmin : Crit G) {k : ℕ} {rows : ℕ → R} (hinj : RowsInj k rows)
    {i j : ℕ} (hij : i < j) (hjk : j < k) :
    pathShape ((actualE G k rows).filter fun e => e.1 / 4 == i && e.2 / 4 == j) = true := by
  obtain ⟨L, hL⟩ : ∃ L, L = (actualE G k rows).filter fun e => e.1 / 4 == i && e.2 / 4 == j :=
    ⟨_, rfl⟩
  rw [← hL]
  have hmem : ∀ e, e ∈ L ↔ (e ∈ allPairs k ∧ G.adj (lab rows e.1) (lab rows e.2)) ∧
      e.1 / 4 = i ∧ e.2 / 4 = j := by
    intro e
    rw [hL]
    simp only [actualE, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  have hLn : L.Nodup := by
    rw [hL]
    exact ((nodup_allPairs k).filter _).filter _
  have hrs : rows i ≠ rows j := fun h => by
    have := hinj i (by omega) j hjk h
    omega
  have hlen : L.length ≤ (link G (rows i) (rows j)).card := by
    rw [← List.toFinset_card_of_nodup hLn]
    refine Finset.card_le_card_of_injOn (fun e => (fin4 e.1, fin4 e.2)) ?_ ?_
    · intro e he
      have he' := (hmem e).mp (List.mem_toFinset.mp (Finset.mem_coe.mp he))
      rw [Finset.mem_coe, mem_link]
      have h := he'.1.2
      rw [lab_eq he'.2.1, lab_eq he'.2.2] at h
      exact h
    · intro e he e' he' hee
      have h1 := (hmem e).mp (List.mem_toFinset.mp (Finset.mem_coe.mp he))
      have h2 := (hmem e').mp (List.mem_toFinset.mp (Finset.mem_coe.mp he'))
      simp only [Prod.mk.injEq, fin4, Fin.mk.injEq] at hee
      apply Prod.ext <;> omega
  have hmk : ∀ a b : Label, G.adj (rows i, a) (rows j, b) → (4 * i + a.val, 4 * j + b.val) ∈ L := by
    intro a b hab
    have := a.isLt
    have := b.isLt
    rw [hmem]
    refine ⟨⟨mem_allPairs.mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩, by omega, by omega⟩
    rw [lab_mk, lab_mk]
    exact hab
  unfold pathShape
  by_cases h2 : L.length ≤ 2
  · simp [h2]
  · rcases link_cases hmin hrs with hc | ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, -, -, hb01, -, -,
      hl, -⟩
    · omega
    · have h3 : L.length = 3 := by
        have := Finset.card_le_three (a := (a0, b0)) (b := (a0, b1)) (c := (a1, b0))
        rw [hl] at hlen
        omega
      have hlk : ∀ a b : Label, (a, b) ∈ link G (rows i) (rows j) → G.adj (rows i, a) (rows j, b) :=
        fun a b h => mem_link.mp h
      have hx := hmk a0 b0 (hlk _ _ (by rw [hl]; simp))
      have hy := hmk a0 b1 (hlk _ _ (by rw [hl]; simp))
      have hz := hmk a1 b0 (hlk _ _ (by rw [hl]; simp))
      have hxy : (4 * i + a0.val, 4 * j + b0.val) ≠ (4 * i + a0.val, 4 * j + b1.val) := by
        intro h
        apply hb01
        apply Fin.ext
        have := congrArg Prod.snd h
        simp only at this
        omega
      have hxz : (4 * i + a0.val, 4 * j + b0.val) ≠ (4 * i + a1.val, 4 * j + b0.val) := by
        intro h
        apply h01
        apply Fin.ext
        have := congrArg Prod.fst h
        simp only at this
        omega
      have hA : (L.any fun e => decide (2 ≤ L.countP fun f => f.1 == e.1)) = true :=
        List.any_eq_true.mpr
          ⟨_, hx, decide_eq_true (two_le_countP hLn hxy hx hy (by simp) (by simp))⟩
      have hB : (L.any fun e => decide (2 ≤ L.countP fun f => f.2 == e.2)) = true :=
        List.any_eq_true.mpr
          ⟨_, hx, decide_eq_true (two_le_countP hLn hxz hx hz (by simp) (by simp))⟩
      simp [h3, hA, hB]

/-- In a smallest counterexample the conflicts inside any deleted rows pass the link filter
(`link_cases` for every pair of rows). -/
theorem linkFilter_actual (hmin : Crit G) {k : ℕ} {rows : ℕ → R} (hinj : RowsInj k rows) :
    linkFilter k (actualE G k rows) = true := by
  unfold linkFilter
  rw [List.all_eq_true]
  intro i hi
  rw [List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hi hj
  by_cases hji : j ≤ i
  · simp [hji]
  · rw [pathShape_actual hmin hinj (by omega) hj, Bool.or_true]

/-! ## Status, branch condition and set-aside test of a family -/

private theorem inE_comm (E : List (ℕ × ℕ)) (a b : ℕ) : inE E a b = inE E b a := by
  unfold inE
  congr 1
  funext e
  rw [Bool.or_comm]

theorem must_of_st {must : List (ℕ × ℕ)} {full : List ℕ} {e : ℕ × ℕ} (h : stFam must full e = 1) :
    e ∈ must := stOf_one h

omit [Fintype R] in
/-- The pairs of status `0` are not conflicts, given that the conflicts inside the first two
rows and at the labels of `full` are all listed in `must`. -/
theorem forb_of_st {k : ℕ} {rows : ℕ → R} {must : List (ℕ × ℕ)} {full : List ℕ}
    (hlt : ∀ p ∈ must, p.1 < p.2)
    (hlow : ∀ a b, a < 8 → b < 8 → G.adj (lab rows a) (lab rows b) → inE must a b = true)
    (hfull : ∀ x ∈ full, ∀ y, y < 4 * k → G.adj (lab rows x) (lab rows y) → inE must x y = true) :
    ∀ e ∈ allPairs k, stFam must full e = 0 → ¬ G.adj (lab rows e.1) (lab rows e.2) := by
  intro e he hst hadj
  obtain ⟨hnm, hf⟩ := stOf_zero hst
  obtain ⟨h1, h2, h12, -⟩ := mem_allPairs.mp he
  have hfalse := inE_false hlt hnm h12
  have htrue : inE must e.1 e.2 = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
    rcases hf with (h8 | hm) | hm
    · exact hlow _ _ (by omega) h8 hadj
    · exact hfull _ (List.contains_iff_mem.mp hm) _ h2 hadj
    · rw [inE_comm]
      exact hfull _ (List.contains_iff_mem.mp hm) _ h1 (G.symm hadj)
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

theorem alFam_of {tab : List (ℕ × List ℕ)} {free : Bool} {P : ℕ → ℕ}
    (h1 : ∀ t l, tab.lookup t = some l → P t ∈ l)
    (h2 : free = true → ∀ t, 16 ≤ t → P t = t ∨ P t < 16) (t : ℕ) :
    alFam tab free ((List.range (t + 1)).map P) = true := by
  rw [alFam_eq]
  have hlen : ((List.range (t + 1)).map P).length - 1 = t := by simp
  rw [hlen, getD_map_range P (Nat.lt_succ_self t), Bool.and_eq_true]
  constructor
  · cases hl : tab.lookup t with
    | none => rfl
    | some l => exact List.contains_iff_mem.mpr (h1 t l hl)
  · cases free with
    | false => rfl
    | true =>
      by_cases ht : t < 16
      · simp [ht]
      · rcases h2 rfl t (by omega) with h | h <;> simp [h]

theorem spFam_iff {E0 E : List (ℕ × ℕ)} {left : List (List (List ℕ))} {T : List (List ℕ)} :
    spFam E0 left E T = true ↔ E = E0 ∧ T ∈ left := by
  unfold spFam
  rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]

/-! ## Slots -/

section Slots
variable {k : ℕ} {rows : ℕ → R}

/-- A slot whose partner is another slot: both hold the same outside label, adjacent to the
labels of the two slots. -/
theorem adj_of_pairK {S : ℕ} (h : pairK G k rows S ≠ S) :
    S < 8 * k ∧ pairK G k rows S < 8 * k ∧ ∃ y : Vertex R, y.1 ∉ Dset k rows ∧
      G.adj (lab rows (S / 2)) y ∧ G.adj (lab rows (pairK G k rows S / 2)) y := by
  obtain ⟨hlt, v, hv, h1, h2⟩ := pairK_ne h
  obtain ⟨hS, ha1⟩ := N_adj h1
  obtain ⟨-, ha2⟩ := N_adj h2
  exact ⟨hS, hlt, v, hv, ha1, ha2⟩

/-- Partner slots belong to different labels. -/
theorem pairK_label_ne (_hinj : RowsInj k rows) {S : ℕ} (h : pairK G k rows S ≠ S) :
    pairK G k rows S / 2 ≠ S / 2 := by
  obtain ⟨-, v, -, h1, h2⟩ := pairK_ne h
  intro he
  exact h (N_inj h2 h1 he)

end Slots

/-! ## Reading a boundary -/

section Read
variable {k : ℕ} {rows : ℕ → R} {E : List (ℕ × ℕ)}

/-- An outside label with a deleted neighbour has a boundary index, whose entry lists exactly
its deleted neighbours. -/
theorem index_of_adj (hinj : RowsInj k rows) (hk4 : k ≤ 4) (hE : Describes G k rows E)
    {y : Vertex R} (hy : y.1 ∉ Dset k rows) {a : ℕ} (ha : a < 4 * k)
    (h : G.adj y (lab rows a)) :
    ∃ j y', normF G k rows E j = some y' ∧ includeV y' = y ∧
      j < (normD k (intTab k E) (cfg G k rows)).length ∧
      ∀ b < 4 * k, (b ∈ (normD k (intTab k E) (cfg G k rows)).getD j [] ↔ G.adj y (lab rows b)) :=
        by
  have hR := realizes_norm hinj hk4 hE
  obtain ⟨y1, y2⟩ := y
  let y' : Vertex ↥((Dset k rows)ᶜ) := (⟨y1, Finset.mem_compl.mpr hy⟩, y2)
  obtain ⟨j, hj⟩ := hR.cover y' a ha h
  exact ⟨j, y', hj, rfl, hR.f_lt j y' hj, fun b hb => hR.f_adj j y' hj b hb⟩

/-- The label at a boundary index is outside the deleted rows and its deleted neighbours are
the entry of the index. -/
theorem adj_of_index (hinj : RowsInj k rows) (hk4 : k ≤ 4) (hE : Describes G k rows E)
    {j : ℕ} {y' : Vertex ↥((Dset k rows)ᶜ)} (h : normF G k rows E j = some y') :
    (includeV y').1 ∉ Dset k rows ∧ j < (normD k (intTab k E) (cfg G k rows)).length ∧
      ∀ b < 4 * k, (b ∈ (normD k (intTab k E) (cfg G k rows)).getD j [] ↔
        G.adj (includeV y') (lab rows b)) := by
  have hR := realizes_norm hinj hk4 hE
  exact ⟨Finset.mem_compl.mp y'.1.2, hR.f_lt j y' h, hR.f_adj j y' h⟩

/-- Distinct indices carry distinct labels. -/
theorem index_inj (hinj : RowsInj k rows) (hk4 : k ≤ 4) (hE : Describes G k rows E)
    {i j : ℕ} {y' : Vertex ↥((Dset k rows)ᶜ)} (hi : normF G k rows E i = some y')
    (hj : normF G k rows E j = some y') : i = j :=
  (realizes_norm hinj hk4 hE).f_inj i j y' hi hj

/-- Two indices with the entry `[x, y]` give two different outside labels adjacent exactly to
`x` and `y`. -/
theorem two_of_pair (hinj : RowsInj k rows) (hk4 : k ≤ 4) (hE : Describes G k rows E)
    {x y i j : ℕ} (hij : i ≠ j)
    (hi : (normD k (intTab k E) (cfg G k rows)).getD i [] = [x, y])
    (hj : (normD k (intTab k E) (cfg G k rows)).getD j [] = [x, y]) :
    ∃ z1 z2 : Vertex R, z1 ≠ z2 ∧ z1.1 ∉ Dset k rows ∧ z2.1 ∉ Dset k rows ∧
      (∀ a < 4 * k, (G.adj z1 (lab rows a) ↔ a = x ∨ a = y)) ∧
      (∀ a < 4 * k, (G.adj z2 (lab rows a) ↔ a = x ∨ a = y)) := by
  have hR := realizes_norm hinj hk4 hE
  obtain ⟨u1, hu1⟩ := normF_pair hinj hk4 hE (j := i) (by rw [hi]; rfl)
  obtain ⟨u2, hu2⟩ := normF_pair hinj hk4 hE (j := j) (by rw [hj]; rfl)
  refine ⟨includeV u1, includeV u2, ?_, Finset.mem_compl.mp u1.1.2, Finset.mem_compl.mp u2.1.2,
    ?_, ?_⟩
  · intro he
    have h12 := OneRow.includeV_inj he
    subst h12
    exact hij (hR.f_inj i j u1 hu1 hu2)
  · intro a ha
    have hf : a ∈ (normD k (intTab k E) (cfg G k rows)).getD i [] ↔
        G.adj (includeV u1) (lab rows a) := hR.f_adj i u1 hu1 a ha
    rw [← hf, hi]
    simp
  · intro a ha
    have hf : a ∈ (normD k (intTab k E) (cfg G k rows)).getD j [] ↔
        G.adj (includeV u2) (lab rows a) := hR.f_adj j u2 hu2 a ha
    rw [← hf, hj]
    simp

/-- Every entry of a boundary consists of deleted labels. -/
theorem normD_lt (_hinj : RowsInj k rows) (hk4 : k ≤ 4) (_hE : Describes G k rows E) :
    ∀ d ∈ normD k (intTab k E) (cfg G k rows), ∀ a ∈ d, a < 4 * k := by
  intro d hd a ha
  unfold normD at hd
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hd
  have hS8 := ((mem_normSlots hk4).mp hS).1
  have hP := pairK_lt (G := G) (rows := rows) hS8
  rw [slotD_cfg hS8] at ha
  split_ifs at ha
  · simp at ha
  · rw [List.mem_singleton] at ha
    omega
  · rw [List.mem_cons, List.mem_singleton] at ha
    omega
  · simp at ha

end Read

/-! ## Certificates with forbidden pairs -/

/-- The transposition of the indices `i` and `j`. -/
def swapIdx (i j n : ℕ) : ℕ := if n = i then j else if n = j then i else n

theorem swapIdx_invol (i j n : ℕ) : swapIdx i j (swapIdx i j n) = n := by
  unfold swapIdx
  split_ifs <;> omega

theorem swapIdx_lt {i j n L : ℕ} (hi : i < L) (hj : j < L) (h : swapIdx i j n < L) : n < L := by
  unfold swapIdx at h
  split_ifs at h <;> omega

theorem getD_swapIdx {T : List (List ℕ)} {i j : ℕ} (hij : T.getD i [] = T.getD j []) (n : ℕ) :
    T.getD (swapIdx i j n) [] = T.getD n [] := by
  unfold swapIdx
  by_cases h1 : n = i
  · rw [ite_eq_left h1, h1, hij]
  · by_cases h2 : n = j
    · rw [ite_eq_right h1, ite_eq_left h2, h2, hij]
    · rw [ite_eq_right h1, ite_eq_right h2]

/-- The labels at the indices `a` and `b` are never selected together: one of the indices
carries no label, or they carry two different labels of one row. -/
def NeverBoth {D : Finset R} (f : ℕ → Option (Vertex ↥(Dᶜ))) (a b : ℕ) : Prop :=
  f a = none ∨ f b = none ∨ ∃ y1 y2, f a = some y1 ∧ f b = some y2 ∧ y1.1 = y2.1 ∧ y1 ≠ y2

/-- Exchanging two indices with the same entry keeps `Realizes`. -/
theorem realizes_swap {D : Finset R} {k : ℕ} {E : List (ℕ × ℕ)} {T : List (List ℕ)}
    {rows : ℕ → R} {f : ℕ → Option (Vertex ↥(Dᶜ))} (h : Realizes G D ⟨k, E, T, []⟩ rows f)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) (hij : T.getD i [] = T.getD j []) :
    Realizes G D ⟨k, E, T, []⟩ rows (fun n => f (swapIdx i j n)) where
  card := h.card
  rows_inj := h.rows_inj
  rows_mem := h.rows_mem
  f_inj := fun a b u ha hb => by
    have e := congrArg (swapIdx i j) (h.f_inj _ _ u ha hb)
    rw [swapIdx_invol, swapIdx_invol] at e
    exact e
  f_lt := fun n u hn => swapIdx_lt hi hj (h.f_lt _ u hn)
  f_adj := fun n u hn a ha => by
    have e : a ∈ T.getD (swapIdx i j n) [] ↔ G.adj (includeV u) (lab rows a) := h.f_adj _ u hn a ha
    rw [getD_swapIdx hij] at e
    exact e
  cover := fun u a ha hadj => by
    obtain ⟨m, hm⟩ := h.cover u a ha hadj
    refine ⟨swapIdx i j m, ?_⟩
    show f (swapIdx i j (swapIdx i j m)) = some u
    rw [swapIdx_invol]
    exact hm
  internal := h.internal
  forb := fun e he => by cases he

/-- **A certificate with forbidden pairs excludes a configuration.** Let `T` be the boundary
of the deleted rows, `π` a symmetry of the deleted labels and `c` a checked entry whose boundary
is the image of `T` under `π`, with forbidden pairs. Index `e` of `c` is the index
`(symOrder π T).getD e 0` of `T`; the indices `i`, `j` of `T`, which have the same entry, may be
exchanged first. If the labels at the indices of every forbidden pair are never selected
together, `G` is not a smallest counterexample. -/
theorem cert_contra (hmin : Crit G) {k : ℕ} {rows : ℕ → R} (hinj : RowsInj k rows)
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hk : k < Fintype.card R) {E : List (ℕ × ℕ)}
    (hE : Describes G k rows E) {T : List (List ℕ)}
    (hT : normD k (intTab k E) (cfg G k rows) = T) (hlen : T.length ≤ 32)
    {π : List ℕ} (hπ : validSym k π = true) {c : Entry} (hc : c.ok = true ∧ Equality.Tightened c)
    (hB : eqBS c.B k (symE π E) (symD π T) c.B.forb = true)
    (i j : ℕ) (hi : i < T.length) (hj : j < T.length) (hij : T.getD i [] = T.getD j [])
    (hforb : ∀ e ∈ c.B.forb, NeverBoth (fun n => normF G k rows E (swapIdx i j n))
      ((symOrder π T).getD e.1 0) ((symOrder π T).getD e.2 0)) : False := by
  have hR0 : Realizes G (Dset k rows) ⟨k, E, T, []⟩ rows (normF G k rows E) := by
    rw [← hT]
    exact realizes_norm hinj hk4 hE
  have hR := realizes_swap hR0 hi hj hij
  have hTa : ∀ d ∈ T, ∀ a ∈ d, a < 4 * k := by
    rw [← hT]
    exact normD_lt hinj hk4 hE
  refine sym_bound hinj hk4 hR hlen hTa hπ hc.1 hB ?_ hmin hk1 hk (Or.inl hc.2)
  intro e he x _ hsel
  obtain ⟨⟨u1, hu1, hx1⟩, ⟨u2, hu2, hx2⟩⟩ := hsel
  have hnb := hforb e he
  unfold NeverBoth at hnb
  rcases hnb with h0 | h0 | ⟨y1, y2, h1, h2, h12, hne⟩
  · exact absurd (hu1.symm.trans h0) (by simp)
  · exact absurd (hu2.symm.trans h0) (by simp)
  · have e1 : u1 = y1 := Option.some_inj.mp (hu1.symm.trans h1)
    have e2 : u2 = y2 := Option.some_inj.mp (hu2.symm.trans h2)
    subst e1 e2
    apply hne
    refine Prod.ext h12 ?_
    rw [← hx1, ← hx2, h12]

end DegreeTwo.Nine
