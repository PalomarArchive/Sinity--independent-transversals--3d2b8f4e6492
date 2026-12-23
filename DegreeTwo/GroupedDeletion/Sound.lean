module

public import DegreeTwo.Equality.Crit
public import DegreeTwo.GroupedDeletion.Delete
public import DegreeTwo.GroupedDeletion.Margin

@[expose] public section

/-!
# Grouped deletion certificates: meaning

`WRealizes` weakens `Cert.Realizes`: an outside label may occupy two boundary indices that
`coB` allows to coincide, and there are no forbidden pairs. `gsound` is the soundness of the
grouped checker: if the abstract margins `am` of all outside choices have a nonnegative sum,
the deletion inequality holds for `G`. `bound_of_group` is the corollary for `Bound`.
-/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-- The rows `D` of `G` and their outside neighbours look like the boundary `B`; the same
outside label may sit at two indices `i`, `j` with `coB B.D i j`. `B.forb` is not used. -/
structure WRealizes (G : Graph R) (D : Finset R) (B : Boundary) (rows : ℕ → R)
    (f : ℕ → Option (Vertex ↥(Dᶜ))) : Prop where
  card : D.card = B.k
  rows_inj : ∀ i < B.k, ∀ j < B.k, rows i = rows j → i = j
  rows_mem : ∀ r, r ∈ D ↔ ∃ i < B.k, rows i = r
  f_lt : ∀ i u, f i = some u → i < B.D.length
  /-- the deleted labels listed at `i` are neighbours of the label at `i` -/
  f_adj : ∀ i u, f i = some u → ∀ a ∈ B.D.getD i [], G.adj (includeV u) (lab rows a)
  /-- indices carrying the same label are allowed to -/
  f_co : ∀ i j u, f i = some u → f j = some u → i = j ∨ coB B.D i j = true
  /-- every conflict between an outside label and a deleted label is listed at some index -/
  cover : ∀ (u : Vertex ↥(Dᶜ)) (a : ℕ), a < 4 * B.k →
    G.adj (includeV u) (lab rows a) → ∃ i, f i = some u ∧ a ∈ B.D.getD i []
  internal : ∀ a < 4 * B.k, ∀ a' < 4 * B.k,
    G.adj (lab rows a) (lab rows a') → (a, a') ∈ B.E ∨ (a', a) ∈ B.E

variable {G : Graph R} {D : Finset R} {B : Boundary} {rows : ℕ → R}
  {f : ℕ → Option (Vertex ↥(Dᶜ))}

/-! ## Helpers -/

lemma wf_mem (hwf : wf B = true) {i : ℕ} (hi : i < B.D.length) :
    (∀ a ∈ B.D.getD i [], a < 4 * B.k) ∧ (B.D.getD i []).Nodup := by
  have hmem : B.D.getD i [] ∈ B.D := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  simp only [wf, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
  obtain ⟨hlt, hcnt⟩ := hwf _ hmem
  refine ⟨hlt, ?_⟩
  rw [List.nodup_iff_count_le_one]
  intro a
  by_cases ha : a ∈ B.D.getD i []
  · have := hcnt a ha
    rw [List.count_eq_countP]
    omega
  · rw [List.count_eq_zero_of_not_mem ha]; omega

lemma coB_spec {L : List (List ℕ)} {i j : ℕ} (h : coB L i j = true) :
    ∃ a b, L.getD i [] = [a] ∧ L.getD j [] = [b] ∧ a / 4 ≠ b / 4 := by
  unfold coB at h
  split at h
  next a b h1 h2 => exact ⟨a, b, h1, h2, by simpa using h⟩
  next => simp at h

lemma gpre_spec {mv : List WMove} {opts : List ℕ} {mm : List (ℕ × List ℕ)} {W : ℕ}
    (hp : gpre B mv opts mm W = true) :
    opts = mkOpts B ∧ mm = mkMoves mv ∧ W = (mv.map Prod.fst).sum ∧ 0 < W ∧
      wf B = true ∧ budgetOK B mv = true ∧ coOK B mv = true := by
  simp only [gpre, pre, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hp
  exact ⟨h1.symm, h2.symm, h3, h4, h5, h6, h7⟩

namespace WRealizes

lemma rows_mem' (h : WRealizes G D B rows f) {j : ℕ} (hj : j < B.k) : rows j ∈ D :=
  (h.rows_mem _).mpr ⟨j, hj, rfl⟩

/-- The number of a deleted row. -/
def idx (h : WRealizes G D B rows f) (r : ↥D) : ℕ :=
  Classical.choose ((h.rows_mem r.1).mp r.2)

lemma idx_spec (h : WRealizes G D B rows f) (r : ↥D) : h.idx r < B.k ∧ rows (h.idx r) = r.1 :=
  Classical.choose_spec ((h.rows_mem r.1).mp r.2)

lemma idx_eq (h : WRealizes G D B rows f) {j : ℕ} (hj : j < B.k) :
    h.idx ⟨rows j, h.rows_mem' hj⟩ = j :=
  h.rows_inj _ (h.idx_spec _).1 _ hj (h.idx_spec _).2

end WRealizes

/-- Deleted labels adjacent to `v` number at most `contacts G D v`. -/
lemma card_le_contacts (h : WRealizes G D B rows f) {v : Vertex R} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a < 4 * B.k ∧ G.adj v (lab rows a)) : A.card ≤ contacts G D v := by
  unfold contacts
  rw [← Finset.card_filter]
  let g : Vertex ↥D → ℕ := fun w => 4 * h.idx w.1 + w.2
  calc A.card
      ≤ ((Finset.univ.filter fun w : Vertex ↥D => G.adj v (includeV w)).image g).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨ha4, hadj⟩ := hA a ha
        have hk : a / 4 < B.k := by omega
        rw [Finset.mem_image]
        refine ⟨(⟨rows (a / 4), h.rows_mem' hk⟩, ⟨a % 4, Nat.mod_lt _ (by decide)⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hadj⟩
        · simp only [g]
          rw [h.idx_eq hk]
          omega
    _ ≤ _ := Finset.card_image_le

lemma countP_le_sum {α ι : Type} (l : List α) (s : Finset ι) (q : ι → α → Bool) (p : α → Bool)
    (hp : ∀ e, p e = true → ∃ i ∈ s, q i e = true) :
    l.countP p ≤ ∑ i ∈ s, l.countP (q i) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.countP_cons]
    rw [Finset.sum_add_distrib]
    have : (if p e = true then 1 else 0) ≤ ∑ i ∈ s, (if q i e = true then 1 else 0) := by
      by_cases hpe : p e = true
      · obtain ⟨i, hi, hq⟩ := hp e hpe
        rw [ite_eq_left hpe]
        calc 1 = (if q i e = true then 1 else 0) := by rw [ite_eq_left hq]
          _ ≤ _ := Finset.single_le_sum (f := fun i => if q i e = true then 1 else 0)
              (fun _ _ => Nat.zero_le _) hi
      · rw [ite_eq_right hpe]; exact Nat.zero_le _
    omega

lemma gdeg_le (h : WRealizes G D B rows f) (hwf : wf B = true) (es : List (ℕ × ℕ))
    (hb : ∀ i < B.D.length,
      es.countP (fun e => e.1 == i || e.2 == i) ≤ (B.D.getD i []).length)
    (x : Vertex ↥(Dᶜ)) : deg (addRel f es) x ≤ contacts G D (includeV x) := by
  let I := (Finset.range B.D.length).filter (fun i => f i = some x)
  have hI : ∀ i, i ∈ I ↔ f i = some x := by
    intro i
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h' => h'.2, fun h' => ⟨h.f_lt i x h', h'⟩⟩
  let other : ℕ × ℕ → Option (Vertex ↥(Dᶜ)) := fun e => if f e.1 = some x then f e.2 else f e.1
  let p : ℕ × ℕ → Bool := fun e => decide (f e.1 = some x) || decide (f e.2 = some x)
  let L := (es.filter p).map other
  let T := I.biUnion (fun i => (B.D.getD i []).toFinset)
  have hdisj : (I : Set ℕ).PairwiseDisjoint (fun i => (B.D.getD i []).toFinset) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, hI] at hi hj
    rcases h.f_co i j x hi hj with h' | h'
    · exact absurd h' hij
    obtain ⟨a, b, ha, hb', hab⟩ := coB_spec h'
    show Disjoint (B.D.getD i []).toFinset (B.D.getD j []).toFinset
    rw [ha, hb', Finset.disjoint_left]
    intro c hc hc'
    simp only [List.mem_toFinset, List.mem_singleton] at hc hc'
    exact hab (by rw [← hc, ← hc'])
  unfold deg
  rw [← Finset.card_filter]
  calc (Finset.univ.filter (addRel f es x)).card ≤ L.toFinset.card := by
        apply Finset.card_le_card_of_injOn some
        · intro y hy
          have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          obtain ⟨hne, e, he, hcase⟩ := hy'
          apply Finset.mem_coe.mpr
          rw [List.mem_toFinset, List.mem_map]
          refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, ?_⟩
          · rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp [p, h1]
            · simp [p, h2]
          · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [other, h1, h2]
            · have h3 : f e.1 ≠ some x := by
                rw [h1]; intro h4; exact hne (by rw [Option.some_inj.mp h4])
              show (if f e.1 = some x then f e.2 else f e.1) = some y
              rw [ite_eq_right h3, h1]
        · intro a _ b _ hab
          exact Option.some_inj.mp hab
    _ ≤ L.length := List.toFinset_card_le L
    _ = es.countP p := by simp [L, List.countP_eq_length_filter]
    _ ≤ ∑ i ∈ I, es.countP (fun e => e.1 == i || e.2 == i) := by
        apply countP_le_sum
        intro e he
        simp only [p, Bool.or_eq_true, decide_eq_true_eq] at he
        rcases he with he | he
        · exact ⟨e.1, (hI _).mpr he, by simp⟩
        · exact ⟨e.2, (hI _).mpr he, by simp⟩
    _ ≤ ∑ i ∈ I, (B.D.getD i []).length := by
        apply Finset.sum_le_sum
        intro i hi
        exact hb i (h.f_lt i x ((hI i).mp hi))
    _ = T.card := by
        rw [Finset.card_biUnion hdisj]
        apply Finset.sum_congr rfl
        intro i hi
        rw [List.toFinset_card_of_nodup (wf_mem hwf (h.f_lt i x ((hI i).mp hi))).2]
    _ ≤ contacts G D (includeV x) := by
        apply card_le_contacts h
        intro a ha
        simp only [T, Finset.mem_biUnion, List.mem_toFinset] at ha
        obtain ⟨i, hi, ha⟩ := ha
        have hi' := (hI i).mp hi
        exact ⟨(wf_mem hwf (h.f_lt i x hi')).1 a ha, h.f_adj i x hi' a ha⟩

/-- The move given by index edges `es`. -/
def gmove (h : WRealizes G D B rows f) (hwf : wf B = true) (es : List (ℕ × ℕ))
    (hb : ∀ i < B.D.length,
      es.countP (fun e => e.1 == i || e.2 == i) ≤ (B.D.getD i []).length) : Move G D where
  add := addRel f es
  symm := by
    rintro x y ⟨hne, e, he, hc⟩
    exact ⟨Ne.symm hne, e, he, hc.symm⟩
  cross := fun hxy => hxy.1
  budget := gdeg_le h hwf es hb

/-- A move with a selected edge kills every choice. -/
lemma galive_of_legal (h : WRealizes G D B rows f) {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < e.2) (hco : ∀ e ∈ es, coB B.D e.1 e.2 = false)
    {x : Choice ↥(Dᶜ)} (hx : ∀ i j, ¬ addRel f es (i, x i) (j, x j)) (w : ℕ) :
    alive (selMask (Sel f x) B.D.length) (w, es.map edgeMask) = true := by
  unfold alive
  rw [List.all_eq_true]
  intro e' he'
  rw [List.mem_map] at he'
  obtain ⟨e, he, rfl⟩ := he'
  by_contra hne
  have heq : edgeMask e &&& selMask (Sel f x) B.D.length = edgeMask e := by simpa using hne
  obtain ⟨b1, b2⟩ := bits_of_edgeMask heq
  obtain ⟨u1, hu1, hx1⟩ := ((testBit_selMask _ _ _).mp b1).2
  obtain ⟨u2, hu2, hx2⟩ := ((testBit_selMask _ _ _).mp b2).2
  have hne12 : e.1 ≠ e.2 := Nat.ne_of_lt (hes e he)
  have hu : u1.1 ≠ u2.1 := by
    intro h12
    have hu12 : u1 = u2 := Prod.ext h12 (by rw [← hx1, ← hx2, h12])
    rw [hu12] at hu1
    rcases h.f_co e.1 e.2 u2 hu1 hu2 with h' | h'
    · exact hne12 h'
    · rw [hco e he] at h'
      simp at h'
  apply hx u1.1 u2.1
  refine ⟨hu, e, he, Or.inl ⟨?_, ?_⟩⟩
  · rw [hu1, hx1]
  · rw [hu2, hx2]

/-- Distinct legal abstract completions give distinct actual completions. -/
lemma glegal_glue (h : WRealizes G D B rows f) {x : Choice ↥(Dᶜ)} (hx : OutLegal G D x)
    {c : ℕ → Fin 4} (hleg : legal B.E (gen c B.k) = true)
    (hP : blockMask (gen c B.k) B.D 0 &&& selMask (Sel f x) B.D.length = 0) :
    Legal G (glue D x (fun r => c (h.idx r))) := by
  have vD : ∀ r (hr : r ∈ D), ∃ a ∈ gen c B.k, a < 4 * B.k ∧
      (r, glue D x (fun r => c (h.idx r)) r) = lab rows a := by
    intro r hr
    obtain ⟨hk, hrow⟩ := h.idx_spec ⟨r, hr⟩
    have hc4 := (c (h.idx ⟨r, hr⟩)).isLt
    refine ⟨4 * h.idx ⟨r, hr⟩ + c (h.idx ⟨r, hr⟩), mem_gen_of_lt c hk, by omega, ?_⟩
    simp only [glue, dite_eq_left hr, lab]
    refine Prod.ext ?_ ?_
    · show r = rows ((4 * h.idx ⟨r, hr⟩ + c (h.idx ⟨r, hr⟩)) / 4)
      rw [show (4 * h.idx ⟨r, hr⟩ + (c (h.idx ⟨r, hr⟩) : ℕ)) / 4 = h.idx ⟨r, hr⟩ by omega, hrow]
    · apply Fin.ext
      show (c (h.idx ⟨r, hr⟩) : ℕ) = (4 * h.idx ⟨r, hr⟩ + c (h.idx ⟨r, hr⟩)) % 4
      omega
  have vO : ∀ r (hr : r ∉ D), (r, glue D x (fun r => c (h.idx r)) r) =
      includeV ((⟨r, Finset.mem_compl.mpr hr⟩ : ↥(Dᶜ)), x ⟨r, Finset.mem_compl.mpr hr⟩) := by
    intro r hr
    simp [glue, hr, includeV]
  have hOD : ∀ u : Vertex ↥(Dᶜ), x u.1 = u.2 → ∀ a ∈ gen c B.k, a < 4 * B.k →
      ¬ G.adj (includeV u) (lab rows a) := by
    intro u hu a ha ha4 hadj
    obtain ⟨m, hm, hamem⟩ := h.cover u a ha4 hadj
    have hb1 : (blockMask (gen c B.k) B.D 0).testBit m = true := by
      rw [testBit_blockMask, List.any_eq_true]
      exact ⟨a, hamem, List.contains_iff_mem.mpr ha⟩
    have hb2 : (selMask (Sel f x) B.D.length).testBit m = true :=
      (testBit_selMask _ _ _).mpr ⟨h.f_lt m u hm, u, hm, hu⟩
    have := congrArg (fun n => Nat.testBit n m) hP
    simp [hb1, hb2] at this
  intro i j hadj
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
  · obtain ⟨a, ha, ha4, ea⟩ := vD i hi
    obtain ⟨a', ha', ha4', ea'⟩ := vD j hj
    rw [ea, ea'] at hadj
    have hall := List.all_eq_true.mp hleg
    rcases h.internal a ha4 a' ha4' hadj with hE | hE
    · have := hall _ hE
      simp [ha, ha'] at this
    · have := hall _ hE
      simp [ha, ha'] at this
  · obtain ⟨a, ha, ha4, ea⟩ := vD i hi
    rw [ea, vO j hj] at hadj
    exact hOD _ rfl a ha ha4 (G.symm hadj)
  · obtain ⟨a', ha', ha4', ea'⟩ := vD j hj
    rw [vO i hi, ea'] at hadj
    exact hOD _ rfl a' ha' ha4' hadj
  · rw [vO i hi, vO j hj] at hadj
    exact hx _ _ hadj

lemma gcountC_le_ext (h : WRealizes G D B rows f) {x : Choice ↥(Dᶜ)} (hx : OutLegal G D x) :
    countC (mkOpts B) (selMask (Sel f x) B.D.length) ≤ ext G D x := by
  let S := selMask (Sel f x) B.D.length
  let L := ((completions B.k).filter (legal B.E)).filter
    (fun t => blockMask t B.D 0 &&& S == 0)
  have hcount : countC (mkOpts B) S = L.length := by
    simp only [countC, mkOpts, List.countP_eq_length_filter, List.filter_map,
      List.length_map, L]
    rfl
  have hnd : L.Nodup := ((nodup_completions B.k).filter _).filter _
  let ψ : Choice ↥D → List ℕ := fun y =>
    gen (fun j => if hj : rows j ∈ D then y ⟨rows j, hj⟩ else 0) B.k
  rw [hcount, ← List.toFinset_card_of_nodup hnd, ext, Fintype.card_subtype]
  calc L.toFinset.card
      ≤ ((Finset.univ.filter fun y => Legal G (glue D x y)).image ψ).card := by
        apply Finset.card_le_card
        intro t ht
        rw [List.mem_toFinset] at ht
        simp only [L, List.mem_filter] at ht
        obtain ⟨⟨htc, hleg⟩, hP⟩ := ht
        obtain ⟨c, rfl⟩ := mem_completions htc
        rw [Finset.mem_image]
        refine ⟨fun r => c (h.idx r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact glegal_glue h hx hleg (by simpa using hP)
        · apply gen_congr
          intro j hj
          simp only [h.rows_mem' hj, dite_eq_left]
          rw [h.idx_eq hj]
    _ ≤ _ := Finset.card_image_le

/-- The abstract margin of an outside choice: `F` at its selection, `0` if it is not independent. -/
def am (G : Graph R) (D : Finset R) (f : ℕ → Option (Vertex ↥(Dᶜ))) (n k W : ℕ) (opts : List ℕ)
    (mm : List (ℕ × List ℕ)) (x : Choice ↥(Dᶜ)) : ℤ :=
  if OutLegal G D x then marg k W opts mm (selMask (Sel f x) n) else 0

/-- **Soundness of the grouped checker.** -/
theorem gsound (h : WRealizes G D B rows f) {mv : List WMove} {opts : List ℕ}
    {mm : List (ℕ × List ℕ)} {W : ℕ} (hp : gpre B mv opts mm W = true)
    (hsum : 0 ≤ ∑ x : Choice ↥(Dᶜ), am G D f B.D.length B.k W opts mm x) :
    ∃ M : Fin mv.length → Move G D,
      2 ^ B.k * ∑ i, (mv.get i).1 * count (rewire (M i)) ≤ W * count G := by
  obtain ⟨hopts, hmm, hW, -, hwf, hbud, hco⟩ := gpre_spec hp
  subst hopts hmm
  simp only [budgetOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.ble_eq] at hbud
  have hbud' : ∀ i : Fin mv.length,
      (∀ e ∈ (mv.get i).2, e.1 < e.2 ∧ e.2 < B.D.length) ∧
      ∀ j < B.D.length, (mv.get i).2.countP (fun e => e.1 == j || e.2 == j) ≤
        (B.D.getD j []).length := by
    intro i
    obtain ⟨h1, h2⟩ := hbud _ (List.get_mem _ _)
    exact ⟨h1, fun j hj => h2 j (List.mem_range.mpr hj)⟩
  have hco' : ∀ i : Fin mv.length, ∀ e ∈ (mv.get i).2, coB B.D e.1 e.2 = false := by
    intro i e he
    have := List.all_eq_true.mp (List.all_eq_true.mp hco _ (List.get_mem _ _)) e he
    simpa using this
  let M : Fin mv.length → Move G D := fun i => gmove h hwf (mv.get i).2 (hbud' i).2
  refine ⟨M, ?_⟩
  have hsumW : ∑ i : Fin mv.length, (mv.get i).1 = W := by rw [hW, sum_get_fst]
  have hx : ∀ x : Choice ↥(Dᶜ), am G D f B.D.length B.k W (mkOpts B) (mkMoves mv) x ≤
      (W : ℤ) * (ext G D x : ℤ) - 2 ^ B.k * (surv (fun i => (mv.get i).1) M x : ℤ) := by
    intro x
    by_cases hl : OutLegal G D x
    · have hsurv : surv (fun i => (mv.get i).1) M x ≤
          survW (mkMoves mv) (selMask (Sel f x) B.D.length) := by
        simp only [surv]
        rw [survW_mkMoves]
        have hfin := Fin.sum_univ_fun_getElem mv (fun m =>
          if alive (selMask (Sel f x) B.D.length) (m.1, m.2.map edgeMask) then m.1 else 0)
        rw [← hfin]
        apply Finset.sum_le_sum
        intro i _
        have hget : mv.get i = mv[i.1] := List.get_eq_getElem
        by_cases hL : Legal (rewire (M i)) x
        · have hA := galive_of_legal h (es := (mv.get i).2)
            (fun e he => ((hbud' i).1 e he).1) (hco' i)
            (x := x) (fun a b hab => hL a b (Or.inr hab)) (mv.get i).1
          rw [ite_eq_left hL, ← hget, ite_eq_left hA]
        · rw [ite_eq_right hL]
          exact Nat.zero_le _
      have hcnt := gcountC_le_ext h hl
      have h1 : ((W * countC (mkOpts B) (selMask (Sel f x) B.D.length) : ℕ) : ℤ) ≤
          ((W * ext G D x : ℕ) : ℤ) := Nat.cast_le.mpr (Nat.mul_le_mul_left _ hcnt)
      have h2 : ((2 ^ B.k * surv (fun i => (mv.get i).1) M x : ℕ) : ℤ) ≤
          ((2 ^ B.k * survW (mkMoves mv) (selMask (Sel f x) B.D.length) : ℕ) : ℤ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_left _ hsurv)
      push_cast at h1 h2
      unfold am marg
      rw [ite_eq_left hl]
      linarith
    · have hn : ∀ i, ¬ Legal (rewire (M i)) x := fun i hL =>
        hl fun a b e => hL a b (Or.inl e)
      have h0 : surv (fun i => (mv.get i).1) M x = 0 := by
        simp only [surv]
        simp [hn]
      have hpos : (0 : ℤ) ≤ (W : ℤ) * (ext G D x : ℤ) := by positivity
      unfold am
      rw [ite_eq_right hl, h0]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact hpos
  have htot : (2 : ℤ) ^ B.k * ∑ x, (surv (fun i => (mv.get i).1) M x : ℤ) ≤
      (W : ℤ) * ∑ x, (ext G D x : ℤ) := by
    have := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hx x)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
    linarith
  have hnat : 2 ^ D.card * ∑ x, surv (fun i => (mv.get i).1) M x ≤
      (∑ i, (mv.get i).1) * ∑ x, ext G D x := by
    rw [h.card, hsumW]
    exact_mod_cast htot
  have key := deletion_total G D (fun i => (mv.get i).1) M hnat
  rw [hsumW, h.card] at key
  exact key

/-- If the bound holds for all graphs on the remaining rows, it holds for `G`. -/
theorem bound_of_group (h : WRealizes G D B rows f) {mv : List WMove} {opts : List ℕ}
    {mm : List (ℕ × List ℕ)} {W : ℕ} (hp : gpre B mv opts mm W = true)
    (hsum : 0 ≤ ∑ x : Choice ↥(Dᶜ), am G D f B.D.length B.k W opts mm x)
    (hs : ∀ G' : Graph ↥(Dᶜ), Bound G') : Bound G := by
  obtain ⟨M, hM⟩ := gsound h hp hsum
  obtain ⟨-, -, hW, hWpos, -, -, -⟩ := gpre_spec hp
  have hsum : ∑ i : Fin mv.length, (mv.get i).1 = W := by rw [hW, sum_get_fst]
  have hk : B.k ≤ Fintype.card R := by
    rw [← h.card]; exact Finset.card_le_univ D
  have hcardc : Fintype.card ↥(Dᶜ) = Fintype.card R - B.k := by
    rw [Fintype.card_coe, Finset.card_compl, h.card]
  have hlow : 2 ^ B.k * (W * 2 ^ (Fintype.card R - B.k + 1)) ≤
      2 ^ B.k * ∑ i, (mv.get i).1 * count (rewire (M i)) := by
    apply Nat.mul_le_mul_left
    rw [← hsum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    have := hs (rewire (M i))
    unfold Bound at this
    rwa [hcardc] at this
  have heq : 2 ^ B.k * (W * 2 ^ (Fintype.card R - B.k + 1)) = W * 2 ^ (Fintype.card R + 1) := by
    rw [Nat.mul_left_comm, ← pow_add]
    congr 2
    omega
  rw [heq] at hlow
  exact Nat.le_of_mul_le_mul_left (le_trans hlow hM) hWpos

/-- A grouped certificate for two deleted rows does not occur in a critical graph which is a
counterexample or has at least eleven rows. -/
theorem no_group (hG : BigCrit G) (h : WRealizes G D B rows f) {mv : List WMove} {opts : List ℕ}
    {mm : List (ℕ × List ℕ)} {W : ℕ} (hp : gpre B mv opts mm W = true)
    (hsum : 0 ≤ ∑ x : Choice ↥(Dᶜ), am G D f B.D.length B.k W opts mm x) (hk : B.k = 2) :
    False := by
  obtain ⟨M, hM⟩ := gsound h hp hsum
  obtain ⟨-, -, hW, hWpos, -, -, -⟩ := gpre_spec hp
  rw [hW, ← sum_get_fst] at hM hWpos
  rw [← h.card] at hM
  exact hG.pair hG.big (h.card.trans hk) _ M hWpos hM

end DegreeTwo.GroupedDeletion
