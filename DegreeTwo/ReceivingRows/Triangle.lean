module

public import DegreeTwo.ReceivingRows.Pairs
public import DegreeTwo.Equality.Tables.MoreM2

@[expose] public section

/-!
# No triangle on three receiving rows

By `q3_neighbours` the three rows have type `q_2`. No two of them are joined by the link of a
nine-cycle, because on that link every label has its second neighbour in one of the two rows or
the pair is not joined. So `pair22` applies to each pair: the three labels are the spares, each
pair of rows has exactly that conflict, and no outside label meets two of the rows. After
normalization the three rows realize the boundary of the last certificate of `nine/more`
(`tri_ok`).
-/

noncomputable section
open Classical
namespace DegreeTwo.ReceivingRows
open Cover Cert

variable {R : Type} [Fintype R] {G : Graph R}

/-- The rows of two labels of a triangle are not joined by the link of a nine-cycle. -/
theorem not_nine_of_triangle {x y z : Vertex R} (hxy : G.adj x y) (hyz : G.adj y z)
    (hxz : G.adj x z) : ¬ NineCycle G x.1 y.1 := by
  rintro ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, -, -, hb01, -, -, hl, -⟩
  have hm : (x.2, y.2) ∈ link G x.1 y.1 := mem_link.mpr hxy
  have h00 : G.adj (x.1, a0) (y.1, b0) := (mem_link (p := (a0, b0))).mp (by rw [hl]; simp)
  have h0b : G.adj (x.1, a0) (y.1, b1) := (mem_link (p := (a0, b1))).mp (by rw [hl]; simp)
  have h10 : G.adj (x.1, a1) (y.1, b0) := (mem_link (p := (a1, b0))).mp (by rw [hl]; simp)
  rw [hl] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  have hxa : ∀ a, x.2 = a → x = (x.1, a) := fun a ha => Prod.ext rfl ha
  have hyb : ∀ b, y.2 = b → y = (y.1, b) := fun b hb => Prod.ext rfl hb
  have hcase : x.2 = a0 → False := by
    intro ha
    have e := hxa a0 ha
    have n1 : G.adj x (y.1, b0) := by rw [e]; exact h00
    have n2 : G.adj x (y.1, b1) := by rw [e]; exact h0b
    have hne : (y.1, b0) ≠ (y.1, b1) := fun h => hb01 (congrArg Prod.snd h)
    rcases nbr_cases G n1 n2 hne hxz with hz | hz
    · exact G.cross hyz (by rw [hz])
    · exact G.cross hyz (by rw [hz])
  rcases hm with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨-, hb⟩
  · exact hcase ha
  · exact hcase ha
  · have e := hyb b0 hb
    have n1 : G.adj y (x.1, a0) := by rw [e]; exact G.symm h00
    have n2 : G.adj y (x.1, a1) := by rw [e]; exact G.symm h10
    have hne : (x.1, a0) ≠ (x.1, a1) := fun h => h01 (congrArg Prod.snd h)
    rcases nbr_cases G n1 n2 hne hyz with hz | hz
    · exact G.cross hxz (by rw [hz])
    · exact G.cross hxz (by rw [hz])

/-- Two rows of a triangle on spares of rows of type `q_2` in normal form: only the spares are
joined, and every common outside neighbour lies in the third row. -/
private theorem tri_pair (hmin : BigCrit G) {p q o : R} (hpq : p ≠ q) (hqo : q ≠ o)
    (hp : Normal G p 2) (hq : Normal G q 2)
    (h1 : G.adj (p, 3) (q, 3)) (h2 : G.adj (p, 3) (o, 3)) (h3 : G.adj (q, 3) (o, 3)) :
    (∀ a b, G.adj (p, a) (q, b) → a = 3 ∧ b = 3) ∧
    (∀ (u : Vertex R) (a b : Label), Common G p q u a b → u.1 = o) := by
  have hC : Concl22 G p q := pair22 hmin hpq hp.qtype hq.qtype
    (not_nine_of_triangle (x := (p, 3)) (y := (q, 3)) (z := (o, 3)) h1 h3 h2)
  obtain ⟨hc1, -, hc3, -⟩ := hC
  refine ⟨fun a b hab => ?_, fun u a b hu => ?_⟩
  · have e := Finset.card_le_one.mp hc1 (a, b) (mem_link.mpr hab) (3, 3) (mem_link.mpr h1)
    simp only [Prod.mk.injEq] at e
    exact e
  · obtain ⟨ha, hb, -, -⟩ := hc3 3 3 h1 u a b hu
    subst ha hb
    have hne : ((q, 3) : Vertex R) ≠ (o, 3) := fun h => hqo (congrArg Prod.fst h)
    rcases nbr_cases G h1 h2 hne (G.symm hu.2.2.1) with e | e
    · exact absurd (by rw [e]) hu.2.1
    · rw [e]

omit [Fintype R] in
private theorem tri_iff {p q : R} (hl : ∀ a b, G.adj (p, a) (q, b) → a = 3 ∧ b = 3)
    (h : G.adj (p, 3) (q, 3)) (a b : Label) :
    (G.adj (p, a) (q, b) ↔ a = 3 ∧ b = 3) ∧ (G.adj (q, b) (p, a) ↔ b = 3 ∧ a = 3) := by
  refine ⟨⟨hl a b, ?_⟩, ⟨fun h' => (hl a b (G.symm h')).symm, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact h
  · rintro ⟨rfl, rfl⟩
    exact G.symm h

private theorem tri_fin (n : ℕ) (h : n < 4) : ((⟨n, h⟩ : Fin 4) = 3 ↔ n = 3) := by
  simp [Fin.ext_iff]

private theorem tri_inE : ∀ a < 12, ∀ b < 12,
    (inE triE a b = true ↔ (a / 4 ≠ b / 4 ∧ a % 4 = 3 ∧ b % 4 = 3)) := by
  decide +kernel

/-- The triangle on the labels `3` of three rows of type `q_2` in normal form cannot occur. -/
theorem normal_triangle (hmin : BigCrit G) {r s t : R} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hn : FNormal G 3 (rows3 r s t) [2, 2, 2])
    (h1 : G.adj (r, 3) (s, 3)) (h2 : G.adj (r, 3) (t, 3)) (h3 : G.adj (s, 3) (t, 3)) : False := by
  have hr : Normal G r 2 := by simpa [rows3] using hn.normal 0 (by norm_num)
  have hs : Normal G s 2 := by simpa [rows3] using hn.normal 1 (by norm_num)
  have ht : Normal G t 2 := by simpa [rows3] using hn.normal 2 (by norm_num)
  have Prs := tri_pair hmin hrs hst hr hs h1 h2 h3
  have Prt := tri_pair hmin hrt hst.symm hr ht h2 h1 (G.symm h3)
  have Pst := tri_pair hmin hst hrt.symm hs ht h3 (G.symm h1) (G.symm h2)
  have hinj := rowsInj3 hrs hrt hst
  -- adjacency among the three rows
  have F1 : ∀ (p q : R) (a b : Label), (p = r ∨ p = s ∨ p = t) → (q = r ∨ q = s ∨ q = t) →
      (G.adj (p, a) (q, b) ↔ p ≠ q ∧ a = 3 ∧ b = 3) := by
    intro p q a b hp hq
    by_cases hpq : p = q
    · subst hpq
      exact ⟨fun h => ((G.cross h) rfl).elim, fun h => (h.1 rfl).elim⟩
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | (rw [(tri_iff Prs.1 h1 a b).1]; simp [hrs])
      | (rw [(tri_iff Prs.1 h1 b a).2]; simp [hrs.symm])
      | (rw [(tri_iff Prt.1 h2 a b).1]; simp [hrt])
      | (rw [(tri_iff Prt.1 h2 b a).2]; simp [hrt.symm])
      | (rw [(tri_iff Pst.1 h3 a b).1]; simp [hst])
      | (rw [(tri_iff Pst.1 h3 b a).2]; simp [hst.symm])
  -- no outside label meets two of the rows
  have F2 : ∀ v : Vertex R, v.1 ≠ r → v.1 ≠ s → v.1 ≠ t → ∀ (p q : R) (a b : Label),
      (p = r ∨ p = s ∨ p = t) → (q = r ∨ q = s ∨ q = t) →
      G.adj v (p, a) → G.adj v (q, b) → p = q := by
    intro v hvr hvs hvt p q a b hp hq ha hb
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact (hvt (Prs.2 v a b ⟨hvr, hvs, ha, hb⟩)).elim
      | exact (hvt (Prs.2 v b a ⟨hvr, hvs, hb, ha⟩)).elim
      | exact (hvs (Prt.2 v a b ⟨hvr, hvt, ha, hb⟩)).elim
      | exact (hvs (Prt.2 v b a ⟨hvr, hvt, hb, ha⟩)).elim
      | exact (hvr (Pst.2 v a b ⟨hvs, hvt, ha, hb⟩)).elim
      | exact (hvr (Pst.2 v b a ⟨hvs, hvt, hb, ha⟩)).elim
  have hmem : ∀ i < 3, rows3 r s t i = r ∨ rows3 r s t i = s ∨ rows3 r s t i = t := by
    intro i hi
    interval_cases i <;> simp [rows3]
  have hrowseq : ∀ a < 12, ∀ b < 12, (rows3 r s t (a / 4) = rows3 r s t (b / 4) ↔ a / 4 = b / 4) :=
    fun a ha b hb => ⟨hinj _ (by omega) _ (by omega), fun e => by rw [e]⟩
  have hE : Describes G 3 (rows3 r s t) triE := by
    intro a b ha hb
    have ha' : a < 12 := by omega
    have hb' : b < 12 := by omega
    rw [tri_inE a ha' b hb']
    show _ ↔ G.adj (rows3 r s t (a / 4), ⟨a % 4, _⟩) (rows3 r s t (b / 4), ⟨b % 4, _⟩)
    rw [F1 _ _ _ _ (hmem _ (by omega)) (hmem _ (by omega)), tri_fin, tri_fin, Ne, Ne,
      hrowseq a ha' b hb']
  have hx : false = false → ∀ v : Vertex R, v.1 ∉ Dset 3 (rows3 r s t) → ∀ a < 4 * 3,
      ∀ b < 4 * 3, G.adj v (lab (rows3 r s t) a) → G.adj v (lab (rows3 r s t) b) →
      a / 4 = b / 4 := by
    intro _ v hv a ha b hb hva hvb
    rw [Dset_rows3] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨hvr, hvs, hvt⟩ := hv
    exact (hrowseq a (by omega) b (by omega)).mp
      (F2 v hvr hvs hvt _ _ _ _ (hmem _ (by omega)) (hmem _ (by omega)) hva hvb)
  have hallow := alw_cfg hn false hx
  have hk : 3 < Fintype.card R := by have := hmin.four r; omega
  have hc := GJob.core Jobs.tri tri_ok hmin.toCrit (Or.inl Jobs.tri_tight) (rows3 r s t)
      (by rw [tri_k]; exact hinj)
    (by rw [tri_k]; norm_num) (by rw [tri_k]; exact hk) (by rw [tri_k, tri_E]; exact hE)
    (by rw [tri_k]; exact hallow)
  simp [sp3] at hc

/-- **No triangle has all three labels in receiving rows.** -/
theorem no_receiving_triangle (h : BigCrit G) {x y z : Vertex R} (hxy : G.adj x y)
    (hyz : G.adj y z) (hxz : G.adj x z) :
    qtype G x.1 = 0 ∨ qtype G y.1 = 0 ∨ qtype G z.1 = 0 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hx0, hy0, hz0⟩ := hc
  have hrs : x.1 ≠ y.1 := G.cross hxy
  have hst : y.1 ≠ z.1 := G.cross hyz
  have hrt : x.1 ≠ z.1 := G.cross hxz
  -- all three rows have type `q_2`
  have two : ∀ {u v : Vertex R}, G.adj u v → qtype G u.1 ≠ 0 → qtype G v.1 ≠ 0 →
      qtype G u.1 = 2 := by
    intro u v huv hu hv
    rcases qtype_cases (h.allowed u.1) with e | e | e
    · exact absurd e hu
    · exact e
    · exact absurd (q3_neighbours h e (a := u.2) (v := v) huv) hv
  have hx2 := two hxy hx0 hy0
  have hy2 := two hyz hy0 hz0
  have hz2 := two (G.symm hxz) hz0 hx0
  -- the three links have at most two conflicts
  have lk : ∀ {r s : R}, r ≠ s → ¬ NineCycle G r s → (link G r s).card ≤ 2 := by
    intro r s hne hn
    rcases link_cases h.toCrit hne with e | e
    · exact e
    · exact absurd e hn
  have lrs := lk hrs (not_nine_of_triangle hxy hyz hxz)
  have lrt := lk hrt (not_nine_of_triangle hxz (G.symm hyz) hxy)
  have lst := lk hst (not_nine_of_triangle hyz (G.symm hxz) (G.symm hxy))
  have lsr : (link G y.1 x.1).card ≤ 2 := by rw [link_swap_card]; exact lrs
  have ltr : (link G z.1 x.1).card ≤ 2 := by rw [link_swap_card]; exact lrt
  have lts : (link G z.1 y.1).card ≤ 2 := by rw [link_swap_card]; exact lst
  have hout : ∀ i < 3, ∀ u ∈ donors G (rows3 x.1 y.1 z.1 i), u.1 ∉ Dset 3 (rows3 x.1 y.1 z.1) := by
    intro i hi u hu
    rw [Dset_rows3]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    interval_cases i
    · simp only [rows3, ite_true] at hu
      exact ⟨(donor_outside h hrs lrs hy0 hu).1, (donor_outside h hrs lrs hy0 hu).2,
        (donor_outside h hrt lrt hz0 hu).2⟩
    · simp only [rows3, ite_true, one_ne_zero, ite_false] at hu
      exact ⟨(donor_outside h hrs.symm lsr hx0 hu).2, (donor_outside h hst lst hz0 hu).1,
        (donor_outside h hst lst hz0 hu).2⟩
    · simp only [rows3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false] at hu
      exact ⟨(donor_outside h hrt.symm ltr hx0 hu).2, (donor_outside h hst.symm lts hy0 hu).2,
        (donor_outside h hst.symm lts hy0 hu).1⟩
  have hqs : ∀ i < 3, [2, 2, 2].getD i 0 = qtype G (rows3 x.1 y.1 z.1 i) := by
    intro i hi
    interval_cases i <;> simp [rows3, hx2, hy2, hz2]
  have hq : ∀ i < 3, qtype G (rows3 x.1 y.1 z.1 i) ≠ 0 := by
    intro i hi
    interval_cases i <;> simp [rows3, hx2, hy2, hz2]
  obtain ⟨π, hn⟩ := exists_fnormal (rowsInj3 hrs hrt hst) (fun i _ => h.allowed _) hout
    [2, 2, 2] hqs hq
  have h' := h.relabel π
  set G' := G.relabel π with hG'
  have hnr : Normal G' x.1 2 := by simpa [rows3] using hn.normal 0 (by norm_num)
  have hns : Normal G' y.1 2 := by simpa [rows3] using hn.normal 1 (by norm_num)
  have hnt : Normal G' z.1 2 := by simpa [rows3] using hn.normal 2 (by norm_num)
  -- the triangle in `G'`
  have tr : ∀ {u v : Vertex R}, G.adj u v →
      G'.adj (u.1, (π u.1).symm u.2) (v.1, (π v.1).symm v.2) := by
    intro u v huv
    rw [hG', relabel_adj]
    simpa using huv
  have exy := tr hxy
  have eyz := tr hyz
  have exz := tr hxz
  -- the spares
  have spare : ∀ {u v w : Vertex R}, G'.adj u v → G'.adj v w → G'.adj u w →
      Normal G' u.1 2 → Normal G' v.1 2 → u.2 = 3 ∧ v.2 = 3 := by
    intro u v w huv hvw huw hu hv
    have hC := pair22 h' (G'.cross huv) hu.qtype hv.qtype (not_nine_of_triangle huv hvw huw)
    obtain ⟨-, -, hc3, -⟩ := hC
    obtain ⟨-, -, hsu, hsv⟩ := hc3 u.2 v.2 huv w u.2 v.2
      ⟨(G'.cross huw).symm, (G'.cross hvw).symm, G'.symm huw, G'.symm hvw⟩
    exact ⟨(hu.isSpare_iff _).mp hsu, (hv.isSpare_iff _).mp hsv⟩
  obtain ⟨sx, sy⟩ := spare exy eyz exz hnr hns
  obtain ⟨-, sz⟩ := spare exz (G'.symm eyz) exy hnr hnt
  simp only at sx sy sz
  rw [sx, sy] at exy
  rw [sy, sz] at eyz
  rw [sx, sz] at exz
  exact normal_triangle h' hrs hrt hst hn exy exz eyz

end DegreeTwo.ReceivingRows
