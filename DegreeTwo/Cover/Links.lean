module

public import DegreeTwo.Cover.ThreeRow

@[expose] public section

/-!
# Two- and three-row coverage: sparse links

In a smallest counterexample every pair of rows spans at most two conflicts, or
is the nine-cycle configuration (`link_cases`); and a label with two neighbours
in another row, on a link of exactly two conflicts, lies in a row that receives
no donor (`donor_two_link`). This is the proposition of `pivots/README.md`,
with its case coverage: the kernel checks the orbit certificate for the 7,343
labelled links and reruns the search over all slot configurations of the 28
representatives, of the six-cycle and path-and-edge three-row deletions, and of
the two-conflict link.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R]

/-- The nine-cycle configuration: the link between `r` and `s` is the path
`b1 - a0 - b0 - a1`, and three distinct labels `u, v, w` outside the two rows close the cycle
`a0 - b0 - a1 - u - a2 - v - b2 - w - b1 - a0`. -/
def NineCycle (G : Graph R) (r s : R) : Prop :=
  ∃ (a0 a1 a2 b0 b1 b2 : Label) (u v w : Vertex R),
    a0 ≠ a1 ∧ a2 ≠ a0 ∧ a2 ≠ a1 ∧ b0 ≠ b1 ∧ b2 ≠ b0 ∧ b2 ≠ b1 ∧
    link G r s = {(a0, b0), (a0, b1), (a1, b0)} ∧
    u.1 ≠ r ∧ u.1 ≠ s ∧ v.1 ≠ r ∧ v.1 ≠ s ∧ w.1 ≠ r ∧ w.1 ≠ s ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
    G.adj (r, a1) u ∧ G.adj u (r, a2) ∧ G.adj (r, a2) v ∧ G.adj v (s, b2) ∧
    G.adj (s, b2) w ∧ G.adj w (s, b1)

/-! ## Invariance under relabeling and exchanging the rows -/

omit [Fintype R] in
theorem link_relabel_card (G : Graph R) (π : R → Equiv.Perm Label) (r s : R) :
    (link (G.relabel π) r s).card = (link G r s).card := by
  have e :
      link G r s = (link (G.relabel π) r s).map (Equiv.prodCongr (π r) (π s)).toEmbedding := by
    ext ⟨a, b⟩
    rw [Finset.mem_map_equiv, mem_link, mem_link]
    show G.adj (r, a) (s, b) ↔ G.adj (r, π r ((π r).symm a)) (s, π s ((π s).symm b))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [e, Finset.card_map]

omit [Fintype R] in
theorem NineCycle.of_relabel {G : Graph R} (π : R → Equiv.Perm Label) {r s : R}
    (h : NineCycle (G.relabel π) r s) : NineCycle G r s := by
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, h20, h21, g01, g20, g21, hl, hu1, hu2, hv1, hv2,
    hw1, hw2, huv, hvw, huw, e1, e2, e3, e4, e5, e6⟩ := h
  have hφ : ∀ x y : Vertex R, ((x.1, π x.1 x.2) : Vertex R) = (y.1, π y.1 y.2) → x = y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, h2⟩ := hxy
    rw [(π x1).injective h2]
  refine ⟨π r a0, π r a1, π r a2, π s b0, π s b1, π s b2, (u.1, π u.1 u.2), (v.1, π v.1 v.2),
    (w.1, π w.1 w.2),
    fun e => h01 ((π r).injective e), fun e => h20 ((π r).injective e),
    fun e => h21 ((π r).injective e), fun e => g01 ((π s).injective e),
    fun e => g20 ((π s).injective e), fun e => g21 ((π s).injective e),
    ?_, hu1, hu2, hv1, hv2, hw1, hw2,
    fun e => huv (hφ _ _ e), fun e => hvw (hφ _ _ e), fun e => huw (hφ _ _ e),
    e1, e2, e3, e4, e5, e6⟩
  ext ⟨a, b⟩
  have := Finset.ext_iff.mp hl ((π r).symm a, (π s).symm b)
  simp only [mem_link, relabel_adj, Equiv.apply_symm_apply, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Equiv.symm_apply_eq] at this ⊢
  exact this

omit [Fintype R] in
theorem link_swap_card (G : Graph R) (r s : R) : (link G s r).card = (link G r s).card := by
  have e : link G r s = (link G s r).map (Equiv.prodComm Label Label).toEmbedding := by
    ext ⟨a, b⟩
    rw [Finset.mem_map_equiv, mem_link, mem_link]
    show G.adj (r, a) (s, b) ↔ G.adj (s, b) (r, a)
    exact ⟨G.symm, G.symm⟩
  rw [e, Finset.card_map]

omit [Fintype R] in
theorem NineCycle.swap {G : Graph R} {r s : R} (h : NineCycle G s r) : NineCycle G r s := by
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, h01, h20, h21, g01, g20, g21, hl, hu1, hu2, hv1, hv2,
    hw1, hw2, huv, hvw, huw, e1, e2, e3, e4, e5, e6⟩ := h
  refine ⟨b0, b1, b2, a0, a1, a2, w, v, u, g01, g20, g21, h01, h20, h21, ?_, hw2, hw1, hv2, hv1,
    hu2, hu1, fun e => hvw e.symm, fun e => huv e.symm, fun e => huw e.symm,
    G.symm e6, G.symm e5, G.symm e4, G.symm e3, G.symm e2, G.symm e1⟩
  ext ⟨x, y⟩
  have := Finset.ext_iff.mp hl (y, x)
  simp only [mem_link, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this ⊢
  rw [show G.adj (r, x) (s, y) ↔ G.adj (s, y) (r, x) from ⟨G.symm, G.symm⟩, this]
  tauto

/-! ## Labels of two rows -/

omit [Fintype R] in
theorem lab2_r (r s : R) (a : Label) : lab (rows2 r s) a.val = (r, a) := by
  have ha := a.isLt
  refine Prod.ext ?_ (Fin.ext ?_)
  · show rows2 r s (a.val / 4) = r
    simp [rows2, show a.val / 4 = 0 by omega]
  · show a.val % 4 = a.val
    omega

omit [Fintype R] in
theorem lab2_s (r s : R) (b : Label) : lab (rows2 r s) (b.val + 4) = (s, b) := by
  have hb := b.isLt
  refine Prod.ext ?_ (Fin.ext ?_)
  · show rows2 r s ((b.val + 4) / 4) = s
    simp [rows2, show (b.val + 4) / 4 = 1 by omega]
  · show (b.val + 4) % 4 = b.val
    omega

omit [Fintype R] in
theorem adj_of_describes {G : Graph R} {r s : R} {E : List (ℕ × ℕ)}
    (hE : Describes G 2 (rows2 r s) E) (a b : Label) :
    G.adj (r, a) (s, b) ↔ inE E a.val (b.val + 4) = true := by
  have ha := a.isLt
  have hb := b.isLt
  rw [hE a.val (b.val + 4) (by omega) (by omega), lab2_r, lab2_s]

omit [Fintype R] in
theorem describes_of_code {G : Graph R} {r s : R} (hrs : r ≠ s) {c : ℕ} {E : List (ℕ × ℕ)}
    (hrep : repOK c E = true) (hc : linkCode G r s = c) : Describes G 2 (rows2 r s) E := by
  intro a b ha hb
  exact inE_of_rep hrs hrep hc (by omega) (by omega)

/-! ## Links with at most two conflicts -/

omit [Fintype R] in
theorem link_sub (G : Graph R) (r s : R) :
    link G r s ⊆ Finset.univ.filter (fun p : Label × Label =>
      (linkCode G r s).testBit (4 * (3 - p.1.val) + (3 - p.2.val)) = true) := by
  rintro ⟨a, b⟩ h
  rw [mem_link] at h
  have ha := a.isLt
  have hb := b.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [testBit_linkCode G r s (by omega)]
  have e1 : rev4 ((4 * (3 - a.val) + (3 - b.val)) / 4) = a := by
    apply Fin.ext
    show 3 - (4 * (3 - a.val) + (3 - b.val)) / 4 % 4 = a.val
    omega
  have e2 : rev4 ((4 * (3 - a.val) + (3 - b.val)) % 4) = b := by
    apply Fin.ext
    show 3 - (4 * (3 - a.val) + (3 - b.val)) % 4 % 4 = b.val
    omega
  rw [e1, e2]
  exact h

omit [Fintype R] in
theorem link_small {G : Graph R} {r s : R} (h : linkCode G r s ∈ smallCodes) :
    (link G r s).card ≤ 2 := by
  refine le_trans (Finset.card_le_card (link_sub G r s)) ?_
  simp only [smallCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-! ## The representative links -/

/-- The conclusion of the two-row job of a representative link. -/
theorem link_core {G : Graph R} (h : Crit G) {r s : R} (hrs : r ≠ s) {e : ℕ × Job}
    (he : LinkOK e) (ht : ∀ c ∈ e.2.ents, Equality.Tightened c) (hc : linkCode G r s = e.1) :
    Describes G 2 (rows2 r s) e.2.E ∧
    specialOf e.2.spec (normD 2 (intTab 2 e.2.E) (cfg G 2 (rows2 r s))) = true ∧
    specOK e.2.spec e.2.E = true := by
  have hs := he.shape
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨hk, ha⟩, hsp⟩ := hs
  have hpre := he.ok.pre
  simp only [Job.pre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨hI, _⟩, _⟩, _⟩ := hpre
  have hD : Describes G 2 (rows2 r s) e.2.E := describes_of_code hrs he.rep hc
  have h4 := h.four r
  have hcore :=
    Job.core e.2 he.ok ht h (rows2 r s) (by rw [hk]; exact rowsInj2 hrs) (by rw [hk]; omega)
    (by rw [hk]; omega) (by rw [hk]; exact hD) (by intro t _; rw [ha]; rfl)
  rw [hI, hk] at hcore
  exact ⟨hD, hcore, hsp⟩

/-- The nine-cycle from the three boundary pairs `[1, x]`, `[x, y]`, `[5, y]`. -/
theorem nine_of_pairs {G : Graph R} {r s : R} (hrs : r ≠ s) (hE : Describes G 2 (rows2 r s) path3)
    (a2 b2 : Label) (ha2 : a2 = 2 ∨ a2 = 3) (hb2 : b2 = 2 ∨ b2 = 3) {x y : ℕ}
    (hx : a2.val = x) (hy : b2.val + 4 = y)
    (h1 : [1, x] ∈ normD 2 (intTab 2 path3) (cfg G 2 (rows2 r s)))
    (h2 : [x, y] ∈ normD 2 (intTab 2 path3) (cfg G 2 (rows2 r s)))
    (h3 : [5, y] ∈ normD 2 (intTab 2 path3) (cfg G 2 (rows2 r s))) : NineCycle G r s := by
  have hxv : x = 2 ∨ x = 3 := by subst hx; rcases ha2 with rfl | rfl <;> decide
  have hyv : y = 6 ∨ y = 7 := by subst hy; rcases hb2 with rfl | rfl <;> decide
  have hinj := rowsInj2 hrs
  obtain ⟨u, hu0, hu⟩ := outside_of_pair hinj (by norm_num) hE h1
  obtain ⟨v, hv0, hv⟩ := outside_of_pair hinj (by norm_num) hE h2
  obtain ⟨w, hw0, hw⟩ := outside_of_pair hinj (by norm_num) hE h3
  rw [Dset_rows2, Finset.mem_insert, Finset.mem_singleton, not_or] at hu0 hv0 hw0
  have L1 : lab (rows2 r s) 1 = (r, 1) := lab2_r r s 1
  have L5 : lab (rows2 r s) 5 = (s, 1) := lab2_s r s 1
  have Lx : lab (rows2 r s) x = (r, a2) := by rw [← hx]; exact lab2_r r s a2
  have Ly : lab (rows2 r s) y = (s, b2) := by rw [← hy]; exact lab2_s r s b2
  have hx8 : x < 4 * 2 := by omega
  have hy8 : y < 4 * 2 := by omega
  have hu1 : G.adj u (r, 1) := L1 ▸ (hu 1 (by norm_num)).mpr (Or.inl rfl)
  have hux : G.adj u (r, a2) := Lx ▸ (hu x hx8).mpr (Or.inr rfl)
  have hvx : G.adj v (r, a2) := Lx ▸ (hv x hx8).mpr (Or.inl rfl)
  have hvy : G.adj v (s, b2) := Ly ▸ (hv y hy8).mpr (Or.inr rfl)
  have hwy : G.adj w (s, b2) := Ly ▸ (hw y hy8).mpr (Or.inr rfl)
  have hw5 : G.adj w (s, 1) := L5 ▸ (hw 5 (by norm_num)).mpr (Or.inl rfl)
  have huv : u ≠ v := by
    rintro rfl
    have := (hv 1 (by norm_num)).mp ((hu 1 (by norm_num)).mpr (Or.inl rfl))
    omega
  have hvw : v ≠ w := by
    rintro rfl
    have := (hv 5 (by norm_num)).mp ((hw 5 (by norm_num)).mpr (Or.inl rfl))
    omega
  have huw : u ≠ w := by
    rintro rfl
    have := (hw 1 (by norm_num)).mp ((hu 1 (by norm_num)).mpr (Or.inl rfl))
    omega
  have hl : link G r s = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨a, b⟩
    simp only [mem_link, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [adj_of_describes hE]
    revert a b
    decide
  refine ⟨0, 1, a2, 0, 1, b2, u, v, w, by decide, ?_, ?_, by decide, ?_, ?_, hl,
    hu0.1, hu0.2, hv0.1, hv0.2, hw0.1, hw0.2, huv, hvw, huw,
    G.symm hu1, hux, G.symm hvx, hvy, G.symm hwy, hw5⟩ <;>
  first
  | (rcases ha2 with rfl | rfl <;> decide)
  | (rcases hb2 with rfl | rfl <;> decide)

theorem link_base {G : Graph R} {r s : R} (hrs : r ≠ s) (hc : linkCode G r s ∈ repCodes) :
    Crit G → (link G r s).card ≤ 2 ∨ NineCycle G r s := by
  intro h
  rw [repCodes_eq, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl (link_small hc)
  obtain ⟨e, he, hce⟩ := List.mem_map.mp hc
  obtain ⟨hD, hcore, hsp⟩ :=
    link_core h hrs (AllLinks.mem linkJobs_ok he) (linkJobs_tight _ he) hce.symm
  simp only [specOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
  rcases hsp with ((h0 | ⟨h1, hE⟩) | ⟨h2, hE⟩) | ⟨h3, hE⟩
  · rw [h0] at hcore
    exact absurd hcore (by simp [specialOf])
  · rw [h1, hE] at hcore
    rw [hE] at hD
    right
    have hn : nineAbs (normD 2 (intTab 2 path3) (cfg G 2 (rows2 r s))) = true := hcore
    simp only [nineAbs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, List.contains_iff_mem] at hn
    rcases hn with ((⟨⟨g1, g2⟩, g3⟩ | ⟨⟨g1, g2⟩, g3⟩) | (⟨⟨g1, g2⟩, g3⟩ | ⟨⟨g1, g2⟩, g3⟩))
    · exact nine_of_pairs hrs hD 2 2 (Or.inl rfl) (Or.inl rfl) (x := 2) (y := 6) rfl rfl g1 g2 g3
    · exact nine_of_pairs hrs hD 2 3 (Or.inl rfl) (Or.inr rfl) (x := 2) (y := 7) rfl rfl g1 g2 g3
    · exact nine_of_pairs hrs hD 3 2 (Or.inr rfl) (Or.inl rfl) (x := 3) (y := 6) rfl rfl g1 g2 g3
    · exact nine_of_pairs hrs hD 3 3 (Or.inr rfl) (Or.inr rfl) (x := 3) (y := 7) rfl rfl g1 g2 g3
  · rw [h2] at hcore
    exact (cycle_contra h hrs hE hD hcore).elim
  · rw [h3, hE] at hcore
    rw [hE] at hD
    exact (path_contra h hrs hD (beq_iff_eq.mp hcore)).elim

/-- **Sparse links.** In a smallest counterexample, two rows span at most two
conflicts unless they form the nine-cycle configuration. -/
theorem link_cases {G : Graph R} (h : Crit G) {r s : R} (hrs : r ≠ s) :
    (link G r s).card ≤ 2 ∨ NineCycle G r s := by
  have key := canon_induction (R := R) (reps := repCodes) (H := hints) (fuel := orbitFuel) orbit_ok
    (fun G r s => Crit G → (link G r s).card ≤ 2 ∨ NineCycle G r s)
    (fun G π r s hQ hG => by
      rcases hQ (hG.relabel π) with hc | hn
      · exact Or.inl (by rw [← link_relabel_card G π r s]; exact hc)
      · exact Or.inr (NineCycle.of_relabel π hn))
    (fun G r s hQ hG => by
      rcases hQ hG with hc | hn
      · exact Or.inl (by rw [← link_swap_card G r s]; exact hc)
      · exact Or.inr (NineCycle.swap hn))
    (fun G r s hrs hc => link_base hrs hc)
  exact key G r s hrs h

/-! ## A donor on a two-conflict link -/

namespace OneRow

theorem pairsOf_nil_iff (κ : Vertex R → ℕ) (G : Graph R) (r : R) :
    Cert.OneRow.pairsOf (pairing κ G r) = [] ↔ donors G r = ∅ := by
  rw [pairsOf_pairing, donors_eq (κ := κ), List.map_eq_nil_iff, Finset.image_eq_empty,
    List.filter_eq_nil_iff, donorSlots, Finset.filter_eq_empty_iff]
  simp only [List.mem_range, Finset.mem_range, decide_eq_true_eq]

end OneRow

omit [Fintype R] in
theorem hits_relabel (G : Graph R) (π : R → Equiv.Perm Label) (r : R) (u : Vertex R) :
    hits G r u = (hits (G.relabel π) r (u.1, (π u.1).symm u.2)).map (π r).toEmbedding := by
  obtain ⟨t, c⟩ := u
  ext a
  rw [Finset.mem_map_equiv]
  simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, relabel_adj,
    Equiv.apply_symm_apply]

theorem donors_of_relabel {G : Graph R} (π : R → Equiv.Perm Label) {r : R}
    (h : donors (G.relabel π) r = ∅) : donors G r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  intro u hu
  apply h (u.1, (π u.1).symm u.2)
  simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rw [hits_relabel G π r u, Finset.card_map] at hu
  exact hu

/-- The canonical case: label 0 of `r` meets labels 0 and 1 of `s`, and nothing else. -/
theorem donor_canon {G : Graph R} (h : Crit G) {r s : R} (hrs : r ≠ s)
    (hl : ∀ a b, G.adj (r, a) (s, b) ↔ a = 0 ∧ (b = 0 ∨ b = 1)) : donors G r = ∅ := by
  by_contra hdon
  have hc : linkCode G r s = 49152 := by
    apply linkCode_eq (by norm_num)
    intro q hq
    rw [hl]
    revert q
    decide
  have hrep : repOK 49152 Jobs.donor.E = true := by decide
  have hD : Describes G 2 (rows2 r s) Jobs.donor.E := describes_of_code hrs hrep hc
  have hinj := rowsInj2 hrs
  have hk : Jobs.donor.k = 2 := rfl
  have hpre := donor_ok.pre
  simp only [Job.pre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨hI, _⟩, _⟩, _⟩ := hpre
  rw [hk] at hI
  have h4 := h.four r
  have hne : Cert.OneRow.pairsOf (OneRow.pairing (kap 2 (rows2 r s)) G (rows2 r s 0)) ≠ [] := by
    intro h0
    exact hdon ((OneRow.pairsOf_nil_iff _ G r).mp h0)
  have hcore := Job.core Jobs.donor donor_ok Jobs.donor_tight h (rows2 r s) (by rw [hk]; exact hinj)
    (by rw [hk]; omega) (by rw [hk]; omega) (by rw [hk]; exact hD) (by
      intro t ht
      rw [show Jobs.donor.alw = 1 from rfl, hI, hk, allowOf_one]
      rw [hk] at ht
      by_cases h7 : t + 1 = 8
      · rw [h7, rowPairing_prefix 2 (intTab 2 Jobs.donor.E) (pairK G 2 (rows2 r s)) (i := 0)
          (m := 8) (n := 8 * 2) (by norm_num) (by norm_num),
          show (List.range (8 * 2)).map (pairK G 2 (rows2 r s)) = cfg G 2 (rows2 r s) from rfl,
          rowPairing_cfg hinj hD (by norm_num : 0 < 2)]
        obtain ⟨p, ps, hp⟩ := List.exists_cons_of_ne_nil hne
        rw [hp]
        simp
      · rw [Bool.or_eq_true]
        left
        simp only [List.length_map, List.length_range, bne_iff_ne, ne_eq]
        exact h7)
  rw [show Jobs.donor.spec = 0 from rfl] at hcore
  exact absurd hcore (by simp [specialOf])

theorem exists_perm_two {y0 y1 : Label} (hy : y0 ≠ y1) :
    ∃ τ : Equiv.Perm Label, τ 0 = y0 ∧ τ 1 = y1 := by
  refine ⟨Equiv.swap 0 y0 * Equiv.swap 1 (Equiv.swap 0 y0 y1), ?_⟩
  revert y0 y1
  decide

/-- **A donor on a two-conflict link lies in a row that receives no donor.** If the only
conflicts between rows `r` and `s` join label `x` of `r` to two labels of `s`, then no label
outside `r` has two neighbours in `r`. -/
theorem donor_two_link {G : Graph R} (h : Crit G) {r s : R} (hrs : r ≠ s) (x y0 y1 : Label)
    (hy : y0 ≠ y1) (hl : ∀ a b, G.adj (r, a) (s, b) ↔ a = x ∧ (b = y0 ∨ b = y1)) :
    donors G r = ∅ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm Label, σ 0 = x := ⟨Equiv.swap 0 x, Equiv.swap_apply_left 0 x⟩
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_two hy
  let π : R → Equiv.Perm Label := Function.update (Function.update (fun _ => 1) r σ) s τ
  have hπr : π r = σ := by
    simp only [π]
    rw [Function.update_of_ne hrs, Function.update_self]
  have hπs : π s = τ := by
    simp only [π]
    rw [Function.update_self]
  apply donors_of_relabel π
  apply donor_canon (h.relabel π) hrs
  intro a b
  rw [relabel_adj]
  show G.adj (r, π r a) (s, π s b) ↔ _
  rw [hπr, hπs, hl, ← hσ, ← hτ0, ← hτ1]
  simp only [Equiv.apply_eq_iff_eq]

end DegreeTwo
