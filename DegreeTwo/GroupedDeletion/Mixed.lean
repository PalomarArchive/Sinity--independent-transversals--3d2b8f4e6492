module

public import DegreeTwo.GroupedDeletion.Frame
public import DegreeTwo.GroupedDeletion.Sum
public import DegreeTwo.GroupedDeletion.Tables

@[expose] public section

/-!
# A row of type 2 and a row of type 3 with donors from one row: the common part

`MixedPos` is the configuration of `dtc/linked/mixed.md` in fixed labels: the frame `mixedB` is
realized, and the sum of the margins over the four labels of `B` is `G(S, u)`.
-/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R]

/-- The row `r` receives the donors `(b, αl)`, `c1` (hitting its labels `0, 1` and `0, 2`), the
row `s` receives `(b, δl)`, `d1`, `d2` (hitting `0, 1`, `0, 2`, `1, 2`), and neither receives
another donor from outside the two rows; row `b` has no further conflict with `r`, `s` and
receives no donor; there is no conflict between `r` and `s`. -/
structure MixedPos (G : Graph R) (r s b : R) (αl δl : Label) (c1 d1 d2 : Vertex R) : Prop where
  hrs : r ≠ s
  hbr : b ≠ r
  hbs : b ≠ s
  hαδ : αl ≠ δl
  c1r : c1.1 ≠ r
  c1s : c1.1 ≠ s
  d1r : d1.1 ≠ r
  d1s : d1.1 ≠ s
  d2r : d2.1 ≠ r
  d2s : d2.1 ≠ s
  α_adj : ∀ v, G.adj (b, αl) v ↔ v = (r, 0) ∨ v = (r, 1)
  c1_adj : ∀ v, G.adj c1 v ↔ v = (r, 0) ∨ v = (r, 2)
  δ_adj : ∀ v, G.adj (b, δl) v ↔ v = (s, 0) ∨ v = (s, 1)
  d1_adj : ∀ v, G.adj d1 v ↔ v = (s, 0) ∨ v = (s, 2)
  d2_adj : ∀ v, G.adj d2 v ↔ v = (s, 1) ∨ v = (s, 2)
  don_r : ∀ u : Vertex R, u.1 ≠ r → u.1 ≠ s → ∀ a a' : Label, a ≠ a' → G.adj u (r, a) →
    G.adj u (r, a') → u = (b, αl) ∨ u = c1
  don_s : ∀ u : Vertex R, u.1 ≠ r → u.1 ≠ s → ∀ a a' : Label, a ≠ a' → G.adj u (s, a) →
    G.adj u (s, a') → u = (b, δl) ∨ u = d1 ∨ u = d2
  b_r : ∀ l a, G.adj (b, l) (r, a) → l = αl
  b_s : ∀ l a, G.adj (b, l) (s, a) → l = δl
  no_rs : ∀ a d, ¬ G.adj (r, a) (s, d)
  b0 : donors G b = ∅

/-- The named labels of the frame `mixedNamed`. -/
def mixedNm (b : R) (αl δl : Label) (c1 d1 d2 : Vertex R) : ℕ → Vertex R
  | 0 => (b, αl)
  | 1 => c1
  | 2 => (b, δl)
  | 3 => d1
  | _ => d2

/-- The outside label at an index of the frame `mixedB`. -/
abbrev mixedF (G : Graph R) (r s b : R) (αl δl : Label) (c1 d1 d2 : Vertex R) :
    ℕ → Option (Vertex ↥((Dset 2 (rows2 r s))ᶜ)) :=
  frameF G 2 (rows2 r s) (mixedNm b αl δl c1 d1 d2) 5

/-- A row other than `r`, `s` as an outside row. -/
def oRow (r s : R) (ρ : R) (hr : ρ ≠ r) (hs : ρ ≠ s) : ↥((Dset 2 (rows2 r s))ᶜ) :=
  ⟨ρ, by rw [Finset.mem_compl, Dset_rows2]; simp [hr, hs]⟩

variable {G : Graph R} {r s b : R} {αl δl : Label} {c1 d1 d2 : Vertex R}

omit [Fintype R] in
private theorem ne_of_not_mem_D {w : R} (hw : w ∉ Dset 2 (rows2 r s)) : w ≠ r ∧ w ≠ s := by
  rw [Dset_rows2] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact hw

private theorem compl_ne (v : ↥((Dset 2 (rows2 r s))ᶜ)) : v.val ≠ r ∧ v.val ≠ s :=
  ne_of_not_mem_D (Finset.mem_compl.mp v.2)

omit [Fintype R] in
private theorem not_mem_D {v : R} (h : v ∈ Dset 2 (rows2 r s)) : v = r ∨ v = s := by
  rw [Dset_rows2] at h
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

omit [Fintype R] in
private theorem lab_r {a : ℕ} (ha : a < 4) :
    lab (rows2 r s) a = (r, (lab (rows2 r s) a).2) :=
  Prod.ext (by rw [lab_rows2_lt4 r s ha]) rfl

omit [Fintype R] in
private theorem lab_s {a : ℕ} (h4 : 4 ≤ a) (h8 : a < 8) :
    lab (rows2 r s) a = (s, (lab (rows2 r s) a).2) :=
  Prod.ext (by rw [lab_rows2_ge4 r s h4 h8]) rfl

theorem mixed_named (h : MixedPos G r s b αl δl c1 d1 d2) :
    Named G 2 (rows2 r s) mixedNamed (mixedNm b αl δl c1 d1 d2) where
  out := by
    intro i hi
    have hi5 : i < 5 := hi
    intro hD
    interval_cases i
    · rcases not_mem_D hD with e | e
      · exact h.hbr e
      · exact h.hbs e
    · rcases not_mem_D hD with e | e
      · exact h.c1r e
      · exact h.c1s e
    · rcases not_mem_D hD with e | e
      · exact h.hbr e
      · exact h.hbs e
    · rcases not_mem_D hD with e | e
      · exact h.d1r e
      · exact h.d1s e
    · rcases not_mem_D hD with e | e
      · exact h.d2r e
      · exact h.d2s e
  adj := by
    intro i hi a ha
    have hinj := rowsInj2 h.hrs
    have e : ∀ c < 8, (lab (rows2 r s) a = lab (rows2 r s) c ↔ a = c) :=
      fun c hc => ⟨lab_inj hinj (by omega) (by omega), fun h => h ▸ rfl⟩
    have l0 : ((r, 0) : Vertex R) = lab (rows2 r s) 0 := rfl
    have l1 : ((r, 1) : Vertex R) = lab (rows2 r s) 1 := rfl
    have l2 : ((r, 2) : Vertex R) = lab (rows2 r s) 2 := rfl
    have l4 : ((s, 0) : Vertex R) = lab (rows2 r s) 4 := rfl
    have l5 : ((s, 1) : Vertex R) = lab (rows2 r s) 5 := rfl
    have l6 : ((s, 2) : Vertex R) = lab (rows2 r s) 6 := rfl
    have hi5 : i < 5 := hi
    interval_cases i
    · show G.adj (b, αl) _ ↔ a ∈ [0, 1]
      rw [h.α_adj, l0, l1, e 0 (by norm_num), e 1 (by norm_num)]
      simp
    · show G.adj c1 _ ↔ a ∈ [0, 2]
      rw [h.c1_adj, l0, l2, e 0 (by norm_num), e 2 (by norm_num)]
      simp
    · show G.adj (b, δl) _ ↔ a ∈ [4, 5]
      rw [h.δ_adj, l4, l5, e 4 (by norm_num), e 5 (by norm_num)]
      simp
    · show G.adj d1 _ ↔ a ∈ [4, 6]
      rw [h.d1_adj, l4, l6, e 4 (by norm_num), e 6 (by norm_num)]
      simp
    · show G.adj d2 _ ↔ a ∈ [5, 6]
      rw [h.d2_adj, l5, l6, e 5 (by norm_num), e 6 (by norm_num)]
      simp
  inj := by
    intro i hi j hj hij
    have key : ∀ v, G.adj (mixedNm b αl δl c1 d1 d2 i) v ↔ G.adj (mixedNm b αl δl c1 d1 d2 j) v :=
      fun v => by rw [hij]
    have k0 := key (r, 0)
    have k1 := key (r, 1)
    have k2 := key (s, 0)
    have k3 := key (s, 1)
    have hi5 : i < 5 := hi
    have hj5 : j < 5 := hj
    have hsr := h.hrs.symm
    interval_cases i <;> interval_cases j <;>
      first
      | rfl
      | (exfalso
         simp only [mixedNm, h.α_adj, h.c1_adj, h.δ_adj, h.d1_adj, h.d2_adj] at k0 k1 k2 k3
         simp [Prod.ext_iff, h.hrs] at k0 k1 k2 k3)
  don := by
    intro u hu a ha a' ha' hne hdiv hadj hadj'
    have hur : u.1 ≠ r := fun e => hu (by rw [Dset_rows2, e]; simp)
    have hus : u.1 ≠ s := fun e => hu (by rw [Dset_rows2, e]; simp)
    by_cases h4 : a < 4
    · have h4' : a' < 4 := by omega
      rw [lab_rows2_lt4 r s h4] at hadj
      rw [lab_rows2_lt4 r s h4'] at hadj'
      rcases h.don_r u hur hus ⟨a, h4⟩ ⟨a', h4'⟩ (fun e => hne (congrArg Fin.val e)) hadj hadj'
        with e | e
      · exact ⟨0, by decide, e.symm⟩
      · exact ⟨1, by decide, e.symm⟩
    · have h4' : 4 ≤ a' := by omega
      rw [lab_rows2_ge4 r s (by omega) (by omega)] at hadj
      rw [lab_rows2_ge4 r s h4' (by omega)] at hadj'
      rcases h.don_s u hur hus ⟨a - 4, by omega⟩ ⟨a' - 4, by omega⟩
        (fun e => hne (by have := congrArg Fin.val e; simp only at this; omega)) hadj hadj'
        with e | e | e
      · exact ⟨2, by decide, e.symm⟩
      · exact ⟨3, by decide, e.symm⟩
      · exact ⟨4, by decide, e.symm⟩

theorem mixed_describes (h : MixedPos G r s b αl δl c1 d1 d2) :
    Describes G 2 (rows2 r s) [] := by
  intro a c ha hc
  have hf : inE [] a c = false := rfl
  rw [hf]
  refine ⟨fun h => absurd h (by decide), fun hadj => ?_⟩
  exfalso
  by_cases h4 : a < 4
  · obtain ⟨p, hp⟩ : ∃ p, lab (rows2 r s) a = (r, p) := ⟨_, lab_r h4⟩
    rw [hp] at hadj
    by_cases h4' : c < 4
    · obtain ⟨q, hq⟩ : ∃ q, lab (rows2 r s) c = (r, q) := ⟨_, lab_r h4'⟩
      rw [hq] at hadj
      exact G.cross hadj rfl
    · obtain ⟨q, hq⟩ : ∃ q, lab (rows2 r s) c = (s, q) := ⟨_, lab_s (by omega) (by omega)⟩
      rw [hq] at hadj
      exact h.no_rs _ _ hadj
  · obtain ⟨p, hp⟩ : ∃ p, lab (rows2 r s) a = (s, p) := ⟨_, lab_s (by omega) (by omega)⟩
    rw [hp] at hadj
    by_cases h4' : c < 4
    · obtain ⟨q, hq⟩ : ∃ q, lab (rows2 r s) c = (r, q) := ⟨_, lab_r h4'⟩
      rw [hq] at hadj
      exact h.no_rs _ _ (G.symm hadj)
    · obtain ⟨q, hq⟩ : ∃ q, lab (rows2 r s) c = (s, q) := ⟨_, lab_s (by omega) (by omega)⟩
      rw [hq] at hadj
      exact G.cross hadj rfl

theorem mixed_realizes (h : MixedPos G r s b αl δl c1 d1 d2) :
    WRealizes G (Dset 2 (rows2 r s)) mixedB (rows2 r s) (mixedF G r s b αl δl c1 d1 d2) :=
  frame_realizes (rowsInj2 h.hrs) (mixed_describes h) (mixed_named h)

theorem mixed_free (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ}
    {u : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} (hu : mixedF G r s b αl δl c1 d1 d2 i = some u) :
    i ∈ freeIdx 2 [] mixedNamed :=
  frameF_free (rowsInj2 h.hrs) (mixed_describes h) List.nodup_nil (by simp) (mixed_named h) hu

/-- The index of a named label: `mixedF i = some u` with `includeV u = mixedNm … i` for `i < 5`. -/
theorem mixed_at (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ} (hi : i < 5) :
    ∃ u, mixedF G r s b αl δl c1 d1 d2 i = some u ∧
      includeV u = mixedNm b αl δl c1 d1 d2 i :=
  frameF_named_some (mixed_named h) (show i < mixedNamed.length from hi)

private theorem nm_fst (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ} (hi : i < 5)
    (hi0 : i ≠ 0) (hi2 : i ≠ 2) : (mixedNm b αl δl c1 d1 d2 i).1 ≠ b := by
  intro hc
  have hN := mixed_named h
  obtain ⟨p, hp⟩ : ∃ p, mixedNm b αl δl c1 d1 d2 i = (b, p) := ⟨_, Prod.ext hc rfl⟩
  have kr : ∀ a, G.adj (mixedNm b αl δl c1 d1 d2 i) (r, a) → False := by
    intro a hv
    rw [hp] at hv
    have hl := h.b_r _ _ hv
    have e : mixedNm b αl δl c1 d1 d2 0 = mixedNm b αl δl c1 d1 d2 i := by
      rw [hp, hl]; rfl
    exact hi0 (hN.inj 0 (by decide) i hi e).symm
  have ks : ∀ a, G.adj (mixedNm b αl δl c1 d1 d2 i) (s, a) → False := by
    intro a hv
    rw [hp] at hv
    have hl := h.b_s _ _ hv
    have e : mixedNm b αl δl c1 d1 d2 2 = mixedNm b αl δl c1 d1 d2 i := by
      rw [hp, hl]; rfl
    exact hi2 (hN.inj 2 (by decide) i hi e).symm
  interval_cases i
  · exact hi0 rfl
  · exact kr 0 ((h.c1_adj _).mpr (Or.inl rfl))
  · exact hi2 rfl
  · exact ks 0 ((h.d1_adj _).mpr (Or.inl rfl))
  · exact ks 1 ((h.d2_adj _).mpr (Or.inl rfl))

/-- An index carrying a label of row `b` is `0` or `2`. -/
theorem mixed_b_only (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ}
    {u : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} (hu : mixedF G r s b αl δl c1 d1 d2 i = some u)
    (hb : u.1.1 = b) : i = 0 ∨ i = 2 := by
  have hl5 : mixedNamed.length = 5 := rfl
  have hu' : includeV u = (b, u.2) := Prod.ext hb rfl
  by_cases hi : i < 5
  · by_cases hi0 : i = 0
    · exact Or.inl hi0
    by_cases hi2 : i = 2
    · exact Or.inr hi2
    exfalso
    obtain ⟨v, hv, hve⟩ := mixed_at h hi
    rw [hu] at hv
    cases hv
    apply nm_fst h hi hi0 hi2
    rw [← hve]
    exact hb
  · exfalso
    push Not at hi
    obtain ⟨hlt, hadj, hnn⟩ := frameF_single (G := G) (nm := mixedNm b αl δl c1 d1 d2) hu hi
    rw [hu'] at hadj hnn
    by_cases ha : (i - 5) / 2 < 4
    · rw [lab_r ha] at hadj
      have := h.b_r _ _ hadj
      exact hnn 0 (by norm_num) (by rw [this]; rfl)
    · rw [lab_s (by omega) (by omega)] at hadj
      have := h.b_s _ _ hadj
      exact hnn 2 (by norm_num) (by rw [this]; rfl)

/-- A grouped certificate with nonnegative total margin contradicts minimality. -/
theorem mixed_bound (hmin : BigCrit G) (h : MixedPos G r s b αl δl c1 d1 d2) {c : MCase}
    (hp : gpre mixedB c.mv c.opts c.mm c.W = true)
    (hsum : 0 ≤ ∑ x : Choice ↥((Dset 2 (rows2 r s))ᶜ),
      am G (Dset 2 (rows2 r s)) (mixedF G r s b αl δl c1 d1 d2) 21 2 c.W c.opts c.mm x) :
    False := by
  have hinj := rowsInj2 h.hrs
  have hcard : (Dset 2 (rows2 r s)).card = 2 := card_Dset hinj
  have h4 := hmin.four r
  exact no_group hmin (mixed_realizes h) hp hsum rfl

/-- The sum over the four labels of `b` is `G(S, u)`. -/
theorem mixed_updSum_b (h : MixedPos G r s b αl δl c1 d1 d2) (c : MCase)
    (x : Choice ↥((Dset 2 (rows2 r s))ᶜ)) :
    updSum (oRow r s b h.hbr h.hbs)
        (am G (Dset 2 (rows2 r s)) (mixedF G r s b αl δl c1 d1 d2) 21 2 c.W c.opts c.mm) x =
      if LegalOff G (Dset 2 (rows2 r s)) {oRow r s b h.hbr h.hbs} x then
        gz 2 c.W c.opts c.mm 0 2
          (selMask (SelOff (mixedF G r s b αl δl c1 d1 d2) {oRow r s b h.hbr h.hbs} x) 21)
          (uFree G (Dset 2 (rows2 r s)) {oRow r s b h.hbr h.hbs} x (oRow r s b h.hbr h.hbs) αl δl)
      else 0 := by
  have hα : mixedF G r s b αl δl c1 d1 d2 0 = some (oRow r s b h.hbr h.hbs, αl) :=
    (frameF_named (G := G) (k := 2) (rows := rows2 r s) (nm := mixedNm b αl δl c1 d1 d2)
      (named := mixedNamed) (show 0 < mixedNamed.length by decide)).trans
      (outV_includeV (oRow r s b h.hbr h.hbs, αl))
  have hδ : mixedF G r s b αl δl c1 d1 d2 2 = some (oRow r s b h.hbr h.hbs, δl) :=
    (frameF_named (G := G) (k := 2) (rows := rows2 r s) (nm := mixedNm b αl δl c1 d1 d2)
      (named := mixedNamed) (show 2 < mixedNamed.length by decide)).trans
      (outV_includeV (oRow r s b h.hbr h.hbs, δl))
  have honly : ∀ i u, mixedF G r s b αl δl c1 d1 d2 i = some u →
      u.1 = oRow r s b h.hbr h.hbs → i = 0 ∨ i = 2 :=
    fun i u hfu hub => mixed_b_only h hfu (congrArg Subtype.val hub)
  have hαf : ∀ v : Vertex ↥((Dset 2 (rows2 r s))ᶜ),
      ¬ G.adj (includeV (oRow r s b h.hbr h.hbs, αl)) (includeV v) := by
    intro v hv
    rcases (h.α_adj _).mp hv with e | e
    · exact (compl_ne v.1).1 (congrArg Prod.fst e)
    · exact (compl_ne v.1).1 (congrArg Prod.fst e)
  have hδf : ∀ v : Vertex ↥((Dset 2 (rows2 r s))ᶜ),
      ¬ G.adj (includeV (oRow r s b h.hbr h.hbs, δl)) (includeV v) := by
    intro v hv
    rcases (h.δ_adj _).mp hv with e | e
    · exact (compl_ne v.1).2 (congrArg Prod.fst e)
    · exact (compl_ne v.1).2 (congrArg Prod.fst e)
  exact updSum_donorRow h.hαδ (by norm_num) (by norm_num) (by norm_num) hα hδ honly hαf hδf
    2 c.W c.opts c.mm x

end DegreeTwo.GroupedDeletion
