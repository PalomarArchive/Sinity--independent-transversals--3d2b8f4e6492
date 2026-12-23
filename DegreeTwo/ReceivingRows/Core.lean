module

public import DegreeTwo.ReceivingRows.Slots
public import DegreeTwo.Cover.GenEnum
public import DegreeTwo.ReceivingRows.Tables

@[expose] public section

/-!
# Two receiving rows in normal form: what the kernel search leaves

`core2` applies `gext_core` to two rows in normal form whose link has at most two conflicts:
the configuration is one of those set aside by `spOf`. The other statements are the dictionary
between the lists seen by the search and the graph: the internal conflicts are the link, and the
entries `[x, y]` with `x < 4 ≤ y` of the boundary are the common outside neighbours.
-/

noncomputable section
open Classical
namespace DegreeTwo.ReceivingRows
open Cover Cert

variable {R : Type} [Fintype R] {G : Graph R} {r s : R}

/-- The endpoint pairs of the common outside neighbours of the rows `r`, `s`, as listed in the
boundary of the two-row deletion: label `a` of `r` is `a`, label `b` of `s` is `b + 4`. -/
def crossList (G : Graph R) (r s : R) : List (List ℕ) :=
  (normD 2 (intTab 2 (actualE G 2 (rows2 r s))) (cfg G 2 (rows2 r s))).filter crossQ

/-! ## The conflicts between the two rows -/

omit [Fintype R] in
private theorem core_notD {u : Vertex R} (h1 : u.1 ≠ r) (h2 : u.1 ≠ s) :
    u.1 ∉ Dset 2 (rows2 r s) := by
  rw [Dset_rows2, Finset.mem_insert, Finset.mem_singleton]
  exact fun h => h.elim h1 h2

omit [Fintype R] in
private theorem core_adj_r {u : Vertex R} {a : Label} (h : G.adj u (r, a)) :
    G.adj u (lab (rows2 r s) a.val) := by
  rw [lab2_r]
  exact h

omit [Fintype R] in
private theorem core_adj_s {u : Vertex R} {b : Label} (h : G.adj u (s, b)) :
    G.adj u (lab (rows2 r s) (b.val + 4)) := by
  rw [lab2_s]
  exact h

private theorem core_crossQ (a b : Label) : crossQ [a.val, b.val + 4] = true := by
  have ha := a.isLt
  change (decide (a.val < 4) && decide (4 ≤ b.val + 4)) = true
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

private theorem core_crossQ_spec {d : List ℕ} (h : crossQ d = true) :
    ∃ x y, d = [x, y] ∧ x < 4 ∧ 4 ≤ y := by
  rcases d with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · exact (Bool.false_ne_true h).elim
  · exact (Bool.false_ne_true h).elim
  · change (decide (x < 4) && decide (4 ≤ y)) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact ⟨x, y, rfl, h.1, h.2⟩
  · exact (Bool.false_ne_true h).elim

omit [Fintype R] in
theorem mem_actualE2 (_hrs : r ≠ s) {e : ℕ × ℕ} :
    e ∈ actualE G 2 (rows2 r s) ↔ ∃ a b : Label, e = (a.val, b.val + 4) ∧ G.adj (r, a) (s, b) := by
  unfold actualE
  rw [List.mem_filter, decide_eq_true_eq, mem_allPairs]
  constructor
  · rintro ⟨⟨h1, h2, h12, hq⟩, hadj⟩
    have hx : e.1 < 4 := by omega
    have hy : 4 ≤ e.2 := by omega
    rw [lab_rows2_lt4 r s hx, lab_rows2_ge4 r s hy (by omega)] at hadj
    refine ⟨⟨e.1, hx⟩, ⟨e.2 - 4, by omega⟩, Prod.ext rfl ?_, hadj⟩
    show e.2 = e.2 - 4 + 4
    omega
  · rintro ⟨a, b, rfl, hadj⟩
    have ha := a.isLt
    have hb := b.isLt
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show a.val < 4 * 2
      omega
    · show b.val + 4 < 4 * 2
      omega
    · show a.val < b.val + 4
      omega
    · show a.val / 4 ≠ (b.val + 4) / 4
      omega
    · show G.adj (lab (rows2 r s) a.val) (lab (rows2 r s) (b.val + 4))
      rw [lab2_r, lab2_s]
      exact hadj

omit [Fintype R] in
theorem actualE2_length (hrs : r ≠ s) :
    (actualE G 2 (rows2 r s)).length = (link G r s).card := by
  have hnd : (actualE G 2 (rows2 r s)).Nodup := (nodup_allPairs 2).filter _
  have hinj : Function.Injective (fun p : Label × Label => (p.1.val, p.2.val + 4)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : a.val = a'.val := congrArg Prod.fst h
    have h2 : b.val + 4 = b'.val + 4 := congrArg Prod.snd h
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext h1, Fin.ext (by omega)⟩
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  rw [List.mem_toFinset, mem_actualE2 hrs, Finset.mem_image]
  constructor
  · rintro ⟨a, b, rfl, h⟩
    exact ⟨(a, b), mem_link.mpr h, rfl⟩
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    exact ⟨a, b, rfl, mem_link.mp h⟩

/-! ## The common outside neighbours -/

theorem common_mem (hrs : r ≠ s) {u : Vertex R} {a b : Label} (hu : Common G r s u a b) :
    [a.val, b.val + 4] ∈ crossList G r s := by
  have hinj := rowsInj2 hrs
  have ha := a.isLt
  have hb := b.isLt
  obtain ⟨j, S, -, hj, -⟩ := index_of_outside hinj (by norm_num) (describes_actualE (G := G) hinj)
    (core_notD hu.1 hu.2.1) (x := a.val) (y := b.val + 4) (by omega) (by omega) (by omega)
    (core_adj_r hu.2.2.1) (core_adj_s hu.2.2.2)
  unfold crossList
  rw [List.mem_filter]
  exact ⟨List.mem_of_getElem? hj, core_crossQ a b⟩

theorem two_common (hrs : r ≠ s) {u u' : Vertex R} {a b a' b' : Label} (hne : u ≠ u')
    (hu : Common G r s u a b) (hu' : Common G r s u' a' b') :
    [[a.val, b.val + 4], [a'.val, b'.val + 4]].Sublist (crossList G r s) ∨
    [[a'.val, b'.val + 4], [a.val, b.val + 4]].Sublist (crossList G r s) := by
  have hinj := rowsInj2 hrs
  have ha := a.isLt
  have hb := b.isLt
  have ha' := a'.isLt
  have hb' := b'.isLt
  unfold crossList
  exact two_outside hinj (by norm_num) (describes_actualE (G := G) hinj) hne
    (core_notD hu.1 hu.2.1) (core_notD hu'.1 hu'.2.1) (x := a.val) (y := b.val + 4)
    (x' := a'.val) (y' := b'.val + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (core_adj_r hu.2.2.1) (core_adj_s hu.2.2.2) (core_adj_r hu'.2.2.1)
    (core_adj_s hu'.2.2.2) crossQ (core_crossQ a b) (core_crossQ a' b')

theorem three_common (hrs : r ≠ s) {u1 u2 u3 : Vertex R} {a1 b1 a2 b2 a3 b3 : Label}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) (hu1 : Common G r s u1 a1 b1)
    (hu2 : Common G r s u2 a2 b2) (hu3 : Common G r s u3 a3 b3) :
    3 ≤ (crossList G r s).length := by
  have hinj := rowsInj2 hrs
  have key : ∀ {u : Vertex R} {a b : Label}, Common G r s u a b →
      u.1 ∉ Dset 2 (rows2 r s) ∧ ∃ x y, x < 4 * 2 ∧ y < 4 * 2 ∧ x < y ∧
        G.adj u (lab (rows2 r s) x) ∧ G.adj u (lab (rows2 r s) y) ∧ crossQ [x, y] = true := by
    intro u a b hu
    have ha := a.isLt
    have hb := b.isLt
    exact ⟨core_notD hu.1 hu.2.1, a.val, b.val + 4, by omega, by omega, by omega,
      core_adj_r hu.2.2.1, core_adj_s hu.2.2.2, core_crossQ a b⟩
  unfold crossList
  refine three_outside hinj (by norm_num) (describes_actualE (G := G) hinj) h12 h13 h23 crossQ ?_
  intro u hu
  rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hu
  rcases hu with h | h | h
  · rw [h]
    exact key hu1
  · rw [h]
    exact key hu2
  · rw [h]
    exact key hu3

/-! ## The search -/

/-- **Two receiving rows in normal form.** If their link has at most two conflicts, the internal
conflicts and the common outside neighbours form one of the configurations that `spOf` sets
aside. -/
theorem core2 {qa qb : ℕ} {jobs : List GJob}
    (hext : GExt (sp2 qa qb) (alw [qa, qb] true) (syms2 qa qb) (st2 qa qb) ok2 2 jobs)
    (hmin : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    (hn : FNormal G 2 (rows2 r s) [qa, qb]) :
    spOf qa qb (actualE G 2 (rows2 r s)) (crossList G r s) = true := by
  have hinj := rowsInj2 hrs
  have hnr : Normal G r qa := hn.normal 0 (by norm_num)
  have hns : Normal G s qb := hn.normal 1 (by norm_num)
  have hrD : r ∈ Dset 2 (rows2 r s) := by
    rw [Dset_rows2, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl rfl
  have hsD : s ∈ Dset 2 (rows2 r s) := by
    rw [Dset_rows2, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr rfl
  have hmust : ∀ e ∈ allPairs 2, st2 qa qb e = 1 →
      G.adj (lab (rows2 r s) e.1) (lab (rows2 r s) e.2) := by
    intro e _ h
    exfalso
    have : st2 qa qb e ≠ 1 := by
      unfold st2
      split <;> omega
    exact this h
  have hforb : ∀ e ∈ allPairs 2, st2 qa qb e = 0 →
      ¬ G.adj (lab (rows2 r s) e.1) (lab (rows2 r s) e.2) := by
    intro e he h0 hadj
    obtain ⟨h1, h2, h12, hq⟩ := mem_allPairs.mp he
    have hx : e.1 < 4 := by omega
    have hy : 4 ≤ e.2 := by omega
    rw [lab_rows2_lt4 r s hx, lab_rows2_ge4 r s hy (by omega)] at hadj
    have hex : (exh qa e.1 || exh qb (e.2 - 4)) = true := by
      unfold st2 at h0
      split at h0
      · assumption
      · omega
    rw [Bool.or_eq_true] at hex
    rcases hex with hA | hB
    · have hd := hnr.donor_of_exh (a := ⟨e.1, hx⟩) hA hadj
      exact hn.out 0 (by norm_num) _ hd hsD
    · have hd := hns.donor_of_exh (a := ⟨e.2 - 4, by omega⟩) hB (G.symm hadj)
      exact hn.out 1 (by norm_num) _ hd hrD
  have hok : ok2 (actualE G 2 (rows2 r s)) = true := by
    have hr : qtype G r ≠ 0 := by
      rw [hnr.qtype]
      rcases hnr.type with h | h <;> omega
    have hs : qtype G s ≠ 0 := by
      rw [hns.qtype]
      rcases hns.type with h | h <;> omega
    obtain ⟨hm1, hm2⟩ := link_matching hmin hrs hl hr hs
    unfold ok2
    rw [Bool.and_eq_true, decide_eq_true_eq, actualE2_length hrs, List.all_eq_true]
    refine ⟨hl, fun e he => ?_⟩
    rw [List.all_eq_true]
    intro f hf
    obtain ⟨a, b, rfl, hab⟩ := (mem_actualE2 hrs).mp he
    obtain ⟨a', b', rfl, hab'⟩ := (mem_actualE2 hrs).mp hf
    rw [Bool.or_eq_true]
    by_cases haa : a = a'
    · subst haa
      obtain rfl := hm1 a b b' hab hab'
      left
      simp
    · right
      rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
      refine ⟨fun h => haa (Fin.ext h), fun h => haa (hm2 a a' b hab ?_)⟩
      have h' : b.val + 4 = b'.val + 4 := h
      rwa [show b = b' from Fin.ext (by omega)]
  have hallow := alw_cfg hn true (fun h => Bool.noConfusion h)
  have hk : 2 < Fintype.card R := by
    have := hmin.four r
    omega
  have hc := gext_core hext hmin.toCrit (Or.inr ⟨rfl, hmin.big⟩) (rows2 r s) hinj (by norm_num) hk
      hmust hforb hok hallow
  rw [sp2_eq] at hc
  exact hc

end DegreeTwo.ReceivingRows
