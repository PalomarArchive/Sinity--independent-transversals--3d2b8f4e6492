module

public import RingLinks.Cycle
public import RingLinks.Path
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Every row is linked to at most two others

* `weighted_bound`: independent random labels, at most two linked rows for each row, and the
  probabilities of the links at each row add up to at most `1/2`. Then no link is hit with
  probability at least `2 / 2 ^ n`.
* `count_bound`: at least `2 * d ^ n` independent transversals, if each row `r` has at least `2 * d`
  labels and at most `d * |L r|` edges to other rows.
* `count_bound_degree`: the same under maximum degree `d`. This corollary is due to science-prince
  (github.com/science-prince/ai-math-research-2026, PR 275,
  `weighted-suppression-20261221/PROGRESS.md`, Section 5), with a direct proof that is not used
  here.
-/

noncomputable section
open Classical
namespace RingLinks

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {G : SimpleGraph (Σ r, L r)} {w : ∀ r, L r → ℝ}

/-- Two different rows with an edge between them. -/
def Linked (G : SimpleGraph (Σ r, L r)) (r s : R) : Prop := s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem linked_symm (r s : R) (h : Linked G r s) : Linked G s r := by
  obtain ⟨h, a, b, e⟩ := h
  exact ⟨h.symm, b, a, e.symm⟩

/-- The chosen labels in the rows `A` are independent. -/
def Indep (G : SimpleGraph (Σ r, L r)) (A : Finset R) (x : ∀ r, L r) : Prop :=
  ∀ r ∈ A, ∀ s ∈ A, r ≠ s → ¬Hit G r s x

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem on_indep (A : Finset R) : On (A : Set R) (Indep G A) := by
  intro x x' h
  unfold Indep
  refine forall₂_congr fun r hr => forall₂_congr fun s hs => imp_congr_right fun _ => not_congr ?_
  refine on_hit _ _ x x' ?_
  rintro z (rfl | rfl)
  exacts [h _ hr, h _ hs]

theorem set_bound (h0 : ∀ r a, 0 ≤ w r a) (h1 : ∀ r, ∑ a, w r a = 1)
    (hd : ∀ r, (Finset.univ.filter (Linked G r)).card ≤ 2)
    (hp : ∀ r, ∑ s ∈ Finset.univ.erase r, Pr w (Hit G r s) ≤ 1 / 2) (A : Finset R) :
    A.Nonempty → 2 ≤ 2 ^ A.card * Pr w (Indep G A) := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    intro hA
    obtain ⟨m, f, hm, hf, hfA, hcl⟩ := exists_closed (link := Linked G) linked_symm
      (fun r h => h.1 rfl) hd hA
    let C : Finset R := (Finset.range m).image f
    have hCA : C ⊆ A := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact hfA i (Finset.mem_range.mp hi)
    have hCc : C.card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj e
      exact hf i (by simpa using hi) j (by simpa using hj) e
    have hpair : ∀ r s, s ≠ r → Pr w (Hit G r s) ≤ 1 / 2 := fun r s hs =>
      (Finset.single_le_sum (f := fun s => Pr w (Hit G r s)) (fun s _ => Pr_nonneg h0 _)
        (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)).trans (hp r)
    -- the component itself
    have hC : 2 ≤ 2 ^ m * Pr w (Indep G C) := by
      have mem : ∀ r ∈ C, ∃ i < m, r = f i := by
        intro r hr
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨i, Finset.mem_range.mp hi, rfl⟩
      rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
      · have : Pr w (Indep G C) = 1 := by
          rw [← Pr_true (w := w) h1]
          refine Pr_congr fun x => iff_true_intro fun r hr s hs hrs => ?_
          obtain ⟨i, hi, rfl⟩ := mem r hr
          obtain ⟨j, hj, rfl⟩ := mem s hs
          obtain rfl : i = j := by omega
          exact absurd rfl hrs
        rw [this]
        norm_num
      · have h01 : f 1 ≠ f 0 := fun e => by
          have := hf 1 (by omega) 0 (by omega) e
          omega
        have h2 : Pr w (fun x => ¬Hit G (f 0) (f 1) x) ≤ Pr w (Indep G C) := by
          refine Pr_mono h0 fun x hx r hr s hs hrs => ?_
          obtain ⟨i, hi, rfl⟩ := mem r hr
          obtain ⟨j, hj, rfl⟩ := mem s hs
          rcases (by omega : i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 1 ∧ j = 1) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hrs
          · exact hx
          · rwa [hit_comm]
          · exact absurd rfl hrs
        rw [Pr_not h1] at h2
        have := hpair _ _ h01
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        let g : ℕ → R := fun i => f (i % (k + 3))
        have hlt : ∀ i, i % (k + 3) < k + 3 := fun i => Nat.mod_lt _ (by omega)
        have hgne : ∀ i j, i < j → j < i + (k + 3) → g i ≠ g j := by
          intro i j hij hj e
          have e' : i ≡ j [MOD k + 3] := hf _ (hlt i) _ (hlt j) e
          have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hij.le).mp e')
          omega
        have hb := cycle_bound (G := G) h0 h1 k g (fun i => by simp [g]) hgne fun i => by
          have hs : ({g i, g (i + 2)} : Finset R) ⊆ Finset.univ.erase (g (i + 1)) := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Finset.mem_erase]
            rcases hz with rfl | rfl
            · exact ⟨hgne _ _ (by omega) (by omega), Finset.mem_univ _⟩
            · exact ⟨(hgne _ _ (by omega) (by omega)).symm, Finset.mem_univ _⟩
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun s => Pr w (Hit G (g (i + 1)) s)) hs fun s _ _ => Pr_nonneg h0 _
          rw [Finset.sum_pair (hgne i (i + 2) (by omega) (by omega))] at h2
          rw [Pr_congr (hit_comm (G := G) (g i) (g (i + 1)))]
          exact h2.trans (hp _)
        refine hb.trans (mul_le_mul_of_nonneg_left (Pr_mono h0 fun x hx r hr s hs hrs hh => ?_)
          (by positivity))
        obtain ⟨i, hi, rfl⟩ := mem r hr
        obtain ⟨j, hj, e, hc⟩ := hcl i hi s (hCA hs) ⟨hrs.symm, _, _, hh⟩
        subst e
        have hg : ∀ i, i < k + 3 → g i = f i := fun i hi => by simp [g, Nat.mod_eq_of_lt hi]
        have hx' : ∀ i, i < k + 3 → ¬Hit G (g i) (g (i + 1)) x := fun i hi => by
          simpa using hx i hi
        have hglast : g (k + 3) = f 0 := by simp [g]
        rcases hc with rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · have := hx' i hi
          rw [hg i hi, hg _ hj] at this
          exact this hh
        · have := hx' j hj
          rw [hg j hj, hg _ hi] at this
          exact this ((hit_comm _ _ _).mp hh)
        · obtain rfl : j = k + 2 := by omega
          have := hx' (k + 2) hj
          rw [hg _ hj, hglast] at this
          exact this ((hit_comm _ _ _).mp hh)
        · obtain rfl : i = k + 2 := by omega
          have := hx' (k + 2) hi
          rw [hg _ hi, hglast] at this
          exact this hh
    -- the rest
    have hT : 1 ≤ 2 ^ (A \ C).card * Pr w (Indep G (A \ C)) := by
      rcases (A \ C).eq_empty_or_nonempty with he | hne
      · rw [he]
        have : Pr w (Indep G ∅) = 1 := by
          rw [← Pr_true (w := w) h1]
          exact Pr_congr fun x => iff_true_intro fun r hr => absurd hr (Finset.notMem_empty r)
        rw [this]
        norm_num
      · have hss : A \ C ⊂ A := by
          refine Finset.sdiff_ssubset hCA ?_
          exact ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩⟩
        linarith [ih _ hss hne]
    have hsplit : Pr w (Indep G A) = Pr w (Indep G C) * Pr w (Indep G (A \ C)) := by
      rw [← Pr_and h1 (by
        rw [Finset.disjoint_coe]
        exact Finset.disjoint_sdiff) (on_indep C) (on_indep (A \ C))]
      refine Pr_congr fun x => ⟨fun h => ⟨fun r hr s hs => h r (hCA hr) s (hCA hs),
        fun r hr s hs => h r (Finset.sdiff_subset hr) s (Finset.sdiff_subset hs)⟩, ?_⟩
      have cross : ∀ r ∈ C, ∀ s ∈ A, s ∉ C → ¬Hit G r s x := by
        intro r hr s hs hsC hh
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨j, hj, e, -⟩ := hcl i (Finset.mem_range.mp hi) s hs
          ⟨fun e => hsC (e ▸ hr), _, _, hh⟩
        exact hsC (e ▸ Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
      rintro ⟨h2, h3⟩ r hr s hs hrs
      by_cases a : r ∈ C <;> by_cases b : s ∈ C
      · exact h2 r a s b hrs
      · exact cross r a s hs b
      · rw [hit_comm]
        exact cross s b r hr a
      · exact h3 r (Finset.mem_sdiff.mpr ⟨hr, a⟩) s (Finset.mem_sdiff.mpr ⟨hs, b⟩) hrs
    have hcard : A.card = m + (A \ C).card := by
      rw [← hCc, Finset.card_sdiff_of_subset hCA]
      have := Finset.card_le_card hCA
      omega
    rw [hsplit, hcard, pow_add]
    calc (2 : ℝ) = 2 * 1 := by norm_num
      _ ≤ (2 ^ m * Pr w (Indep G C)) * (2 ^ (A \ C).card * Pr w (Indep G (A \ C))) :=
        mul_le_mul hC hT zero_le_one (by linarith)
      _ = _ := by ring

/-- **Independent random labels.** -/
theorem weighted_bound [Nonempty R] (h0 : ∀ r a, 0 ≤ w r a) (h1 : ∀ r, ∑ a, w r a = 1)
    (hd : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (hp : ∀ r, ∑ s ∈ Finset.univ.erase r, ∑ a, ∑ b,
      w r a * w s b * (if G.Adj ⟨r, a⟩ ⟨s, b⟩ then 1 else 0) ≤ 1 / 2) :
    2 / 2 ^ Fintype.card R ≤ ∑ x : ∀ r, L r, (∏ r, w r (x r)) *
      (if ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ then 1 else 0) := by
  have h := set_bound (G := G) h0 h1 (fun r => by
    rw [← Set.ncard_coe_finset]
    simpa [Linked] using hd r) (fun r => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_)) (hp r)
    exact Pr_pair h1 (Finset.ne_of_mem_erase hs).symm fun a b => G.Adj ⟨r, a⟩ ⟨s, b⟩)
    Finset.univ Finset.univ_nonempty
  rw [Finset.card_univ] at h
  rw [div_le_iff₀ (by positivity), mul_comm]
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Indep, Hit, wt]

/-- **At least `2 * d ^ n` independent transversals**, if every row `r` is linked to at most two
other rows, has at least `2 * d` labels, and has at most `d * |L r|` edges to other rows. -/
theorem count_bound [Nonempty R] (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (hsize : ∀ r, 2 * d ≤ Fintype.card (L r))
    (hd : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (he : ∀ r, {e : L r × (Σ s, L s) | e.2.1 ≠ r ∧ G.Adj ⟨r, e.1⟩ e.2}.ncard ≤
      d * Fintype.card (L r)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [Fintype.card_ne_zero]
  have hc : ∀ r, (0 : ℝ) < Fintype.card (L r) := fun r => by
    have := hsize r
    exact_mod_cast (by omega : 0 < Fintype.card (L r))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have key := weighted_bound (G := G) (w := fun r _ => 1 / (Fintype.card (L r) : ℝ))
    (fun r a => (one_div_pos.mpr (hc r)).le) (fun r => by
      have := (hc r).ne'
      simp [this]) hd (fun r => by
    have e1 : (∑ s ∈ Finset.univ.erase r, ∑ a : L r, ∑ b : L s,
        (if G.Adj ⟨r, a⟩ ⟨s, b⟩ then (1 : ℝ) else 0)) =
        ({e : L r × (Σ s, L s) | e.2.1 ≠ r ∧ G.Adj ⟨r, e.1⟩ e.2}.ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Nat.cast_sum,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_subset_zero_on_sdiff (Finset.erase_subset r Finset.univ) ?_ ?_
      · intro s hs
        obtain rfl : s = r := by simpa using hs
        simp
      · intro s hs
        refine Finset.sum_congr rfl fun b _ => ?_
        have := Finset.ne_of_mem_erase hs
        by_cases h : G.Adj ⟨r, a⟩ ⟨s, b⟩ <;> simp [this, h]
    have e2 : ∀ s ∈ Finset.univ.erase r, ∑ a : L r, ∑ b : L s,
        1 / (Fintype.card (L r) : ℝ) * (1 / (Fintype.card (L s) : ℝ)) *
          (if G.Adj ⟨r, a⟩ ⟨s, b⟩ then 1 else 0) ≤
        1 / (Fintype.card (L r) : ℝ) * (1 / (2 * d)) *
          ∑ a : L r, ∑ b : L s, (if G.Adj ⟨r, a⟩ ⟨s, b⟩ then (1 : ℝ) else 0) := by
      intro s _
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr (hc r)).le)
        (by split_ifs <;> norm_num)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hsize s)
    refine (Finset.sum_le_sum e2).trans ?_
    rw [← Finset.mul_sum, e1]
    have e3 : ({e : L r × (Σ s, L s) | e.2.1 ≠ r ∧ G.Adj ⟨r, e.1⟩ e.2}.ncard : ℝ) ≤
        d * Fintype.card (L r) := by exact_mod_cast he r
    refine (mul_le_mul_of_nonneg_left e3 ?_).trans (le_of_eq ?_)
    · have := hc r
      positivity
    · have := (hc r).ne'
      field_simp)
  have hprod : (2 * d : ℝ) ^ Fintype.card R ≤ ∏ r, (Fintype.card (L r) : ℝ) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r _ => by exact_mod_cast hsize r
  have e4 : (∑ x : ∀ r, L r, (∏ r, 1 / (Fintype.card (L r) : ℝ)) *
      (if ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ then 1 else 0)) =
      (∏ r, 1 / (Fintype.card (L r) : ℝ)) *
        ({x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard : ℝ) := by
    rw [← Finset.mul_sum, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    push_cast
    rfl
  rw [e4, Finset.prod_div_distrib, Finset.prod_const_one, one_div, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) (Finset.prod_pos fun r _ => hc r)] at key
  have h5 : (2 * (d : ℝ) ^ Fintype.card R) * 2 ^ Fintype.card R ≤
      ({x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard : ℝ) *
        2 ^ Fintype.card R := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hprod zero_le_two).trans key)
    rw [mul_pow]
    ring
  exact_mod_cast le_of_mul_le_mul_right h5 (by positivity)

/-- The bound under maximum degree `d`; edges inside a row are not counted. -/
theorem count_bound_degree [Nonempty R] (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (hsize : ∀ r, 2 * d ≤ Fintype.card (L r))
    (hd : ∀ r, {s | s ≠ r ∧ ∃ a b, G.Adj ⟨r, a⟩ ⟨s, b⟩}.ncard ≤ 2)
    (hdeg : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine count_bound G d hsize hd fun r => ?_
  have h : {e : L r × (Σ s, L s) | e.2.1 ≠ r ∧ G.Adj ⟨r, e.1⟩ e.2}.ncard =
      ∑ a : L r, {u : Σ s, L s | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}.ncard := by
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  rw [h]
  refine (Finset.sum_le_sum fun a _ => hdeg ⟨r, a⟩).trans (le_of_eq ?_)
  simp [mul_comm]

end RingLinks
