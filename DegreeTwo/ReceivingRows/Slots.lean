module

public import DegreeTwo.ReceivingRows.FrameNormal

@[expose] public section

/-!
# Slots of rows in normal form

* `alw_cfg`: the slot configuration of deleted rows in normal form satisfies the branch condition
  `alw` of the kernel searches.
* `index_of_outside`, `two_outside`, `three_outside`: an outside label with two deleted
  neighbours `x < y` contributes the entry `[x, y]` to the boundary `normD`, and different
  outside labels contribute at different positions.
-/

noncomputable section
open Classical
namespace DegreeTwo.ReceivingRows
open Cover Cert

variable {R : Type} [Fintype R] {G : Graph R} {k : ℕ} {rows : ℕ → R}

/-! ## Helpers -/

omit [Fintype R] in
private lemma slots_lab (rows : ℕ → R) {n i : ℕ} {c : Label} (hn : n / 4 = i)
    (hc : n % 4 = c.val) : lab rows n = (rows i, c) :=
  Prod.ext (show rows (n / 4) = rows i by rw [hn]) (Fin.ext hc)

private lemma slots_slv (S : ℕ) : (OneRow.slotLab (S % 8)).val = S % 8 / 2 := by
  show S % 8 / 2 % 4 = S % 8 / 2
  omega

/-- A donor hits no three different labels. -/
private lemma slots_three {r : R} {u : Vertex R} (hu : u ∈ donors G r) {a b c : Label}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : G.adj u (r, a)) (hb : G.adj u (r, b))
    (hc : G.adj u (r, c)) : False := by
  obtain ⟨x, y, -, -, -, hall⟩ := donor_hits hu
  have e1 := hall _ ha
  have e2 := hall _ hb
  have e3 := hall _ hc
  simp only [Prod.mk.injEq, true_and] at e1 e2 e3
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;>
    first | exact hab rfl | exact hac rfl | exact hbc rfl

/-- A donor hitting label `c` hits a second label. -/
private lemma slots_other {r : R} {u : Vertex R} (hu : u ∈ donors G r) {c : Label}
    (hc : G.adj u (r, c)) : ∃ m, m ≠ c ∧ G.adj u (r, m) := by
  obtain ⟨x, y, hxy, hx, hy, hall⟩ := donor_hits hu
  have e := hall _ hc
  simp only [Prod.mk.injEq, true_and] at e
  rcases e with rfl | rfl
  · exact ⟨y, hxy.ne', hy⟩
  · exact ⟨x, hxy.ne, hx⟩

/-- A donor of `r` has all its neighbours in row `r`. -/
private lemma slots_row {r : R} {u y : Vertex R} (hu : u ∈ donors G r) (hy : G.adj u y) :
    y.1 = r := by
  obtain ⟨x, z, -, -, -, hall⟩ := donor_hits hu
  rcases hall y hy with rfl | rfl <;> rfl

/-- The slots of label `0` of a row in frame normal form point to labels `1` and `2`. -/
private lemma slots_zero {qs : List ℕ} (h : FNormal G k rows qs) {t : ℕ} (ht : t < 8 * k)
    (h0 : t % 8 / 2 = 0) :
    pairK G k rows t / 8 = t / 8 ∧ pairK G k rows t % 8 / 2 = 1 + t % 2 := by
  have hinj := h.inj
  obtain ⟨i, hi⟩ : ∃ i, t / 8 = i := ⟨_, rfl⟩
  have hik : i < k := by omega
  have hN := h.normal i hik
  obtain ⟨w1, hw1a, hw1b⟩ := hN.d01
  obtain ⟨w2, hw2a, hw2b⟩ := hN.d02
  have hd1 : w1 ∈ donors G (rows i) := mem_donors_of_two (by decide) hw1a hw1b
  have hd2 : w2 ∈ donors G (rows i) := mem_donors_of_two (by decide) hw2a hw2b
  have hne : w1 ≠ w2 := by
    rintro rfl
    exact slots_three hd1 (by decide) (by decide) (by decide) hw1a hw1b hw2b
  have l0 : lab rows (4 * i) = (rows i, 0) :=
    slots_lab rows (by omega) (by show (4 * i) % 4 = 0; omega)
  have l1 : lab rows (4 * i + 1) = (rows i, 1) :=
    slots_lab rows (by omega) (by show (4 * i + 1) % 4 = 1; omega)
  have l2 : lab rows (4 * i + 2) = (rows i, 2) :=
    slots_lab rows (by omega) (by show (4 * i + 2) % 4 = 2; omega)
  obtain ⟨S, T, hS, hT, hST, hNS, hNT⟩ := slot_two (G := G) (k := k) (rows := rows)
    (a := 4 * i) (by omega) hne (by rw [l0]; exact G.symm hw1a) (by rw [l0]; exact G.symm hw2a)
  have hS8 : S = 8 * i := by
    by_contra hc
    have hT8 : T = 8 * i := by omega
    rw [hT8] at hNT
    exact slots_three hd2 (by decide) (by decide) (by decide) hw2a (h.first i hik w2 hNT) hw2b
  have hT8 : T = 8 * i + 1 := by omega
  subst hS8 hT8
  have ho1 := h.out i hik w1 hd1
  have ho2 := h.out i hik w2 hd2
  rcases (show t = 8 * i ∨ t = 8 * i + 1 by omega) with rfl | rfl
  · obtain ⟨T1, hT1, hN1⟩ := exists_slot (G := G) (k := k) (rows := rows) (a := 4 * i + 1)
      (by omega) (by rw [l1]; exact G.symm hw1b)
    rw [pairK_shared hinj ho1 hNS hN1 (by omega)]
    omega
  · obtain ⟨T2, hT2, hN2⟩ := exists_slot (G := G) (k := k) (rows := rows) (a := 4 * i + 2)
      (by omega) (by rw [l2]; exact G.symm hw2b)
    rw [pairK_shared hinj ho2 hNT hN2 (by omega)]
    omega

private lemma slots_sub2 {α : Type} (l : List α) : ∀ {i j : ℕ} {a b : α}, i < j →
    l[i]? = some a → l[j]? = some b → [a, b].Sublist l := by
  induction l with
  | nil => intro i j a b _ hi _; simp at hi
  | cons d l ih =>
    intro i j a b hij hi hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hj
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some_inj] at hi
      subst hi
      exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr (List.mem_of_getElem? hj))
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      exact List.Sublist.cons _ (ih (by omega) hi hj)

private lemma slots_sub3 {α : Type} (l : List α) : ∀ {i j m : ℕ} {a b c : α}, i < j → j < m →
    l[i]? = some a → l[j]? = some b → l[m]? = some c → [a, b, c].Sublist l := by
  induction l with
  | nil => intro i j m a b c _ _ hi _ _; simp at hi
  | cons d l ih =>
    intro i j m a b c hij hjm hi hj hm
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hj hm
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some_inj] at hi
      subst hi
      exact List.Sublist.cons_cons _ (slots_sub2 l (by omega) hj hm)
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      exact List.Sublist.cons _ (ih (by omega) (by omega) hi hj hm)

private lemma slots_count3 {α : Type} (l : List α) (p : α → Bool) {i j m : ℕ} {a b c : α}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (hi : l[i]? = some a) (hj : l[j]? = some b)
    (hm : l[m]? = some c) (pa : p a = true) (pb : p b = true) (pc : p c = true) :
    3 ≤ (l.filter p).length := by
  have key : ∀ {i j m : ℕ} {a b c : α}, i < j → j < m → l[i]? = some a → l[j]? = some b →
      l[m]? = some c → p a = true → p b = true → p c = true → 3 ≤ (l.filter p).length := by
    intro i j m a b c h1 h2 hi hj hm pa pb pc
    have := ((slots_sub3 l h1 h2 hi hj hm).filter p).length_le
    simpa [pa, pb, pc] using this
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne him with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hjm with h3 | h3 <;>
    first
    | omega
    | exact key (by omega) (by omega) hi hj hm pa pb pc
    | exact key (by omega) (by omega) hi hm hj pa pc pb
    | exact key (by omega) (by omega) hj hi hm pb pa pc
    | exact key (by omega) (by omega) hj hm hi pb pc pa
    | exact key (by omega) (by omega) hm hi hj pc pa pb
    | exact key (by omega) (by omega) hm hj hi pc pb pa

/-- **The branch condition holds.** `hx`: when cross pairs are switched off, no outside label
meets two different deleted rows. -/
theorem alw_cfg {qs : List ℕ} (h : FNormal G k rows qs) (x : Bool)
    (hx : x = false → ∀ v : Vertex R, v.1 ∉ Dset k rows → ∀ a < 4 * k, ∀ b < 4 * k,
      G.adj v (lab rows a) → G.adj v (lab rows b) → a / 4 = b / 4) :
    ∀ t < 8 * k, alw qs x ((List.range (t + 1)).map (pairK G k rows)) = true := by
  intro t ht
  have hinj := h.inj
  have hik : t / 8 < k := by omega
  have hN := h.normal (t / 8) hik
  have hlabt : lab rows (t / 2) = (rows (t / 8), OneRow.slotLab (t % 8)) := lab_half t
  have hslv := slots_slv t
  rw [alw_eq, List.length_map, List.length_range, Nat.add_sub_cancel,
    getD_map_range _ (Nat.lt_succ_self t)]
  by_cases h1 : pairK G k rows t < t
  · rw [ite_eq_left h1]
  rw [ite_eq_right h1]
  by_cases h2 : t % 8 / 2 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h2)]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact slots_zero h ht h2
  rw [ite_eq_right (fun e => h2 (beq_iff_eq.mp e))]
  by_cases h3 : pairK G k rows t = t
  · -- a single slot: its label has a neighbour that is not a donor
    rw [ite_eq_left (beq_iff_eq.mpr h3)]
    cases hq : exh (qs.getD (t / 8) 0) (t % 8 / 2)
    · rfl
    · exfalso
      have hq' : exh (qs.getD (t / 8) 0) (OneRow.slotLab (t % 8)).val = true := by
        rw [hslv]; exact hq
      obtain ⟨v, w, hvw, hv, hw⟩ := hN.two_of_exh hq'
      obtain ⟨S, T, hS, hT, hST, hNS, hNT⟩ := slot_two (G := G) (k := k) (rows := rows)
        (a := t / 2) (by omega) hvw (by rw [hlabt]; exact hv) (by rw [hlabt]; exact hw)
      obtain ⟨u, hNu⟩ : ∃ u, N G k rows t = some u := by
        rcases (show t = S ∨ t = T by omega) with e | e
        · exact ⟨v, e ▸ hNS⟩
        · exact ⟨w, e ▸ hNT⟩
      have hadj := (N_adj hNu).2
      rw [hlabt] at hadj
      have hdu := hN.donor_of_exh hq' hadj
      obtain ⟨m, hm, hum⟩ := slots_other hdu (G.symm hadj)
      have hm4 := m.isLt
      have hmv : m.val ≠ t % 8 / 2 := fun e => hm (Fin.ext (by rw [e, hslv]))
      have hlm : lab rows (4 * (t / 8) + m.val) = (rows (t / 8), m) :=
        slots_lab rows (by omega) (by omega)
      obtain ⟨T', hT', hNT'⟩ := exists_slot (G := G) (k := k) (rows := rows)
        (a := 4 * (t / 8) + m.val) (by omega) (by rw [hlm]; exact G.symm hum)
      have := pairK_shared hinj (h.out _ hik u hdu) hNu hNT' (by omega)
      omega
  rw [ite_eq_right (fun e => h3 (beq_iff_eq.mp e))]
  obtain ⟨ha8, v, hv, hNt, hNa⟩ := pairK_ne h3
  have hhalf : t / 2 ≠ pairK G k rows t / 2 := fun e => h3 (N_inj hNt hNa e).symm
  have hadj1 := (N_adj hNt).2
  have hadj2 := (N_adj hNa).2
  have hsla := slots_slv (pairK G k rows t)
  by_cases h4 : pairK G k rows t / 8 = t / 8
  · -- a pair inside one row: labels `1`, `2` of type `q_3`
    rw [ite_eq_left (beq_iff_eq.mpr h4)]
    rw [hlabt] at hadj1
    rw [lab_half, h4] at hadj2
    have hlt : OneRow.slotLab (t % 8) < OneRow.slotLab (pairK G k rows t % 8) := by
      rw [Fin.lt_def, hslv, hsla]
      omega
    rcases hN.only v _ _ hlt (G.symm hadj1) (G.symm hadj2) with
      ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨hq3, e1, e2⟩
    · have := congrArg Fin.val e1
      rw [hslv] at this
      exact absurd this h2
    · have := congrArg Fin.val e1
      rw [hslv] at this
      exact absurd this h2
    · have v1 := congrArg Fin.val e1
      have v2 := congrArg Fin.val e2
      rw [hslv] at v1
      rw [hsla] at v2
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hq3, v1⟩, v2⟩
  · -- a pair between two rows
    rw [ite_eq_right (fun e => h4 (beq_iff_eq.mp e))]
    have hj : pairK G k rows t / 8 < k := by omega
    cases x
    · exfalso
      have := hx rfl v hv (t / 2) (by omega) _ (by omega) (G.symm hadj1) (G.symm hadj2)
      omega
    rw [hlabt] at hadj1
    rw [lab_half] at hadj2
    have hrne : rows (pairK G k rows t / 8) ≠ rows (t / 8) := fun e => h4 (hinj _ hj _ hik e)
    have e1 : exh (qs.getD (t / 8) 0) (t % 8 / 2) = false := by
      cases hq : exh (qs.getD (t / 8) 0) (t % 8 / 2)
      · rfl
      · exfalso
        have hq' : exh (qs.getD (t / 8) 0) (OneRow.slotLab (t % 8)).val = true := by
          rw [hslv]; exact hq
        exact hrne (slots_row (hN.donor_of_exh hq' hadj1) (G.symm hadj2))
    have e2 : exh (qs.getD (pairK G k rows t / 8) 0) (pairK G k rows t % 8 / 2) = false := by
      cases hq : exh (qs.getD (pairK G k rows t / 8) 0) (pairK G k rows t % 8 / 2)
      · rfl
      · exfalso
        have hq' : exh (qs.getD (pairK G k rows t / 8) 0)
            (OneRow.slotLab (pairK G k rows t % 8)).val = true := by
          rw [hsla]; exact hq
        exact hrne (slots_row ((h.normal _ hj).donor_of_exh hq' hadj2) (G.symm hadj1)).symm
    rw [e1, e2]
    rfl

/-- An outside label with the two deleted neighbours `x < y` has a boundary index `j`, with the
entry `[x, y]`; the slot at that index holds the label. (Converse of `outside_of_pair`.) -/
theorem index_of_outside (hinj : RowsInj k rows) (hk4 : k ≤ 4) {E : List (ℕ × ℕ)}
    (hE : Describes G k rows E) {u : Vertex R} (hu : u.1 ∉ Dset k rows) {x y : ℕ}
    (hx : x < 4 * k) (hy : y < 4 * k) (hxy : x < y) (h1 : G.adj u (lab rows x))
    (h2 : G.adj u (lab rows y)) :
    ∃ j S : ℕ, (normSlots k (intTab k E) (cfg G k rows))[j]? = some S ∧
      (normD k (intTab k E) (cfg G k rows))[j]? = some [x, y] ∧ N G k rows S = some u := by
  obtain ⟨S, hS, hNS⟩ := exists_slot hx (G.symm h1)
  obtain ⟨T, hT, hNT⟩ := exists_slot hy (G.symm h2)
  have hS8 := N_lt hNS
  have hpk : pairK G k rows S = T := pairK_shared hinj hu hNS hNT (by omega)
  have h0 := entry_of_out hinj hE hu hNS
  have hlt : S < pairK G k rows S := by rw [hpk]; omega
  have hD : slotD (intTab k E) (cfg G k rows) S = [x, y] := by
    rw [slotD_pair hS8 h0 hlt, hpk, hS, hT]
  have hmem : S ∈ normSlots k (intTab k E) (cfg G k rows) :=
    (mem_normSlots hk4).mpr ⟨hS8, by rw [hD]; simp⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  refine ⟨j, S, hj, ?_, hNS⟩
  unfold normD
  rw [List.getElem?_map, hj, Option.map_some, hD]

/-- Two different outside labels with two deleted neighbours each: their entries form a sublist
of the boundary, filtered by any test `p` that both pass. -/
theorem two_outside (hinj : RowsInj k rows) (hk4 : k ≤ 4) {E : List (ℕ × ℕ)}
    (hE : Describes G k rows E) {u u' : Vertex R} (hne : u ≠ u') (hu : u.1 ∉ Dset k rows)
    (hu' : u'.1 ∉ Dset k rows) {x y x' y' : ℕ} (hx : x < 4 * k) (hy : y < 4 * k) (hxy : x < y)
    (hx' : x' < 4 * k) (hy' : y' < 4 * k) (hxy' : x' < y')
    (h1 : G.adj u (lab rows x)) (h2 : G.adj u (lab rows y))
    (h1' : G.adj u' (lab rows x')) (h2' : G.adj u' (lab rows y'))
    (p : List ℕ → Bool) (hp : p [x, y] = true) (hp' : p [x', y'] = true) :
    [[x, y], [x', y']].Sublist ((normD k (intTab k E) (cfg G k rows)).filter p) ∨
    [[x', y'], [x, y]].Sublist ((normD k (intTab k E) (cfg G k rows)).filter p) := by
  obtain ⟨j, S, hjS, hjd, hNS⟩ := index_of_outside hinj hk4 hE hu hx hy hxy h1 h2
  obtain ⟨j', S', hjS', hjd', hNS'⟩ := index_of_outside hinj hk4 hE hu' hx' hy' hxy' h1' h2'
  have hjj : j ≠ j' := by
    rintro rfl
    rw [hjS] at hjS'
    obtain rfl := Option.some_inj.mp hjS'
    rw [hNS] at hNS'
    exact hne (Option.some_inj.mp hNS')
  have hf : ∀ {d d' : List ℕ}, p d = true → p d' = true → [d, d'].filter p = [d, d'] := by
    intro d d' hd hd'
    simp [hd, hd']
  rcases Nat.lt_or_gt_of_ne hjj with hlt | hlt
  · left
    have := (slots_sub2 _ hlt hjd hjd').filter p
    rwa [hf hp hp'] at this
  · right
    have := (slots_sub2 _ hlt hjd' hjd).filter p
    rwa [hf hp' hp] at this

/-- Three different outside labels with two deleted neighbours each give three entries. -/
theorem three_outside (hinj : RowsInj k rows) (hk4 : k ≤ 4) {E : List (ℕ × ℕ)}
    (hE : Describes G k rows E) {u1 u2 u3 : Vertex R} (h12 : u1 ≠ u2) (h13 : u1 ≠ u3)
    (h23 : u2 ≠ u3) (p : List ℕ → Bool)
    (hu : ∀ u ∈ [u1, u2, u3], u.1 ∉ Dset k rows ∧ ∃ x y, x < 4 * k ∧ y < 4 * k ∧ x < y ∧
      G.adj u (lab rows x) ∧ G.adj u (lab rows y) ∧ p [x, y] = true) :
    3 ≤ ((normD k (intTab k E) (cfg G k rows)).filter p).length := by
  obtain ⟨hu1, x1, y1, hx1, hy1, hxy1, a1, b1, p1⟩ := hu u1 (by simp)
  obtain ⟨hu2, x2, y2, hx2, hy2, hxy2, a2, b2, p2⟩ := hu u2 (by simp)
  obtain ⟨hu3, x3, y3, hx3, hy3, hxy3, a3, b3, p3⟩ := hu u3 (by simp)
  obtain ⟨j1, S1, hjS1, hjd1, hN1⟩ := index_of_outside hinj hk4 hE hu1 hx1 hy1 hxy1 a1 b1
  obtain ⟨j2, S2, hjS2, hjd2, hN2⟩ := index_of_outside hinj hk4 hE hu2 hx2 hy2 hxy2 a2 b2
  obtain ⟨j3, S3, hjS3, hjd3, hN3⟩ := index_of_outside hinj hk4 hE hu3 hx3 hy3 hxy3 a3 b3
  have hne : ∀ {j j' S S' : ℕ} {v v' : Vertex R},
      (normSlots k (intTab k E) (cfg G k rows))[j]? = some S →
      (normSlots k (intTab k E) (cfg G k rows))[j']? = some S' →
      N G k rows S = some v → N G k rows S' = some v' → v ≠ v' → j ≠ j' := by
    intro j j' S S' v v' hS hS' hv hv' hvv e
    subst e
    rw [hS] at hS'
    obtain rfl := Option.some_inj.mp hS'
    rw [hv] at hv'
    exact hvv (Option.some_inj.mp hv')
  exact slots_count3 _ p (hne hjS1 hjS2 hN1 hN2 h12) (hne hjS1 hjS3 hN1 hN3 h13)
    (hne hjS2 hjS3 hN2 hN3 h23) hjd1 hjd2 hjd3 p1 p2 p3

end DegreeTwo.ReceivingRows
