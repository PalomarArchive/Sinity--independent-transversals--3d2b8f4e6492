module

public import DegreeTwo.Entropy.CoverHubsFree
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The star of a hub of type 3

The three donor rows, without the donors, form a star with three rows; with the spare of `A`
selected it is the residual star of these rows less three labels, so it is admissible and listed
(`exists_core_graph`). `coreStar` adds the donors and the row `A`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-- Change a permutation so that the place `n` goes to `u`. -/
theorem fix_perm (π : Equiv.Perm Label) {E : Finset Label} {u : Label} (hu : u ∉ E)
    {n : ℕ} (hn : n < 4)
    (hπ : ∀ k, π k ∈ E ↔ k.val < n) : ∃ e : Equiv.Perm Label, (∀ k, k.val < n → e k = π k) ∧
      (∀ k, e k ∈ insert u E ↔ k.val < n + 1) ∧ ∀ k, e k = u ↔ k.val = n := by
  let m : Label := ⟨n, hn⟩
  let e := π.trans (Equiv.swap (π m) u)
  have hm : e m = u := by simp [e]
  have h1 : ∀ k, k.val < n → e k = π k := fun k hk => by
    have a1 : π k ≠ π m := fun c => by
      have := congrArg Fin.val (π.injective c); simp only [m] at this; omega
    have a2 : π k ≠ u := fun c => hu (c ▸ (hπ k).mpr hk)
    simp only [e, Equiv.trans_apply]
    exact Equiv.swap_apply_of_ne_of_ne a1 a2
  have h2 : ∀ k, e k = u ↔ k.val = n := fun k => by
    rw [← hm, e.injective.eq_iff]
    exact ⟨fun c => by rw [c], fun c => Fin.ext c⟩
  refine ⟨e, h1, fun k => ?_, h2⟩
  rw [mem_insert, h2]
  constructor
  · rintro (h | h)
    · omega
    · by_contra hc
      have hk : n < k.val := by omega
      simp only [e, Equiv.trans_apply] at h
      by_cases c : π k = u
      · rw [c, Equiv.swap_apply_right] at h
        have := (hπ m).mp h; simp only [m] at this; omega
      · rw [Equiv.swap_apply_of_ne_of_ne (fun c => by
          have := congrArg Fin.val (π.injective c); simp only [m] at this; omega) c] at h
        have := (hπ k).mp h; omega
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact .inr (by rw [h1 k h]; exact (hπ k).mpr h)
    · exact .inl h

theorem tb_mk3_row {n : Fin 3 → ℕ} (hn : ∀ i, n i ≤ 4) (Gm : ℕ) (i : Fin 3) (k : Label) :
    tb (mk3 (n 0) (n 1) (n 2) Gm).P (4 * i.val + k.val) = true ↔ k.val < n i := by
  have hk := k.isLt
  rw [tb_mk3_P (hn 0) (hn 1) (hn 2), decide_eq_true_eq]
  have e1 : (4 * i.val + k.val) / 4 = i.val := by omega
  have e2 : (4 * i.val + k.val) % 4 = k.val := by omega
  rw [e1, e2]
  fin_cases i <;> simp

set_option maxHeartbeats 1600000 in
/-- The donor rows of a hub of type 3, as they are placed: `v i` are the donors, `n i` the numbers
of other survivors. -/
theorem exists_core_graph (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R}
    (h3 : qtype G A = 3) {D : Finset R}
    (x : Choice ↥(Dᶜ)) (v : Fin 3 → Vertex R) (hv : ∀ i, ∃ j ∈ L.dix A, v i = L.d A j)
      (hrow : ∀ i j, (v i).1 = (v j).1 → i = j)
    (hD : ∀ r, r ∈ D ↔ r = A ∨ ∃ i, r = (v i).1) (n : Fin 3 → ℕ)
      (hn : ∀ i, n i = (others G x (v i)).card)
    (hal : ∀ i, (v i).2 ∈ aliveSet G D x (v i).1) (hle : n 2 ≤ n 1) :
    ∃ G0 ∈ reps (n 0) (n 1) (n 2), mk3Wf (n 0) (n 1) (n 2) G0 ∧ ∃ e : Fin 3 → Equiv.Perm Label,
      (∀ i k, e i k ∈ aliveSet G D x (v i).1 ↔ k.val < n i + 1) ∧
        (∀ i k, e i k = (v i).2 ↔ k.val = n i) ∧
      ∀ i j, i ≠ j → ∀ k l : Label, k.val < n i → l.val < n j →
        (tb ((mk3 (n 0) (n 1) (n 2) G0).nb (4 * i.val + k.val)) (4 * j.val + l.val) = true ↔
          G.adj ((v i).1, e i k) ((v j).1, e j l)) := by
  have hdon : ∀ i, v i ∈ donors G A := fun i => by
    obtain ⟨j, hj, e⟩ := hv i; rw [e]; exact hL.d_mem hj
  have q0 : ∀ i, qtype G (v i).1 = 0 := fun i => by
    obtain ⟨j, hj, e⟩ := hv i; rw [e]; exact hL.three_zero A h3 j hj
  have h3A : ∀ i, ¬ G.adj (v i) (L.lab A 3) := fun i => by
    obtain ⟨j, hj, e⟩ := hv i; rw [e, hL.d_three A h3 j hj]; exact fun c => c.1 rfl
  let D' : Finset R := {(v 0).1, (v 1).1, (v 2).1}
  have hD' : ∀ r, r ∈ D' ↔ ∃ i, r = (v i).1 := fun r => by
    simp only [D', mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨i, h⟩; fin_cases i
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  let x' : Choice ↥(D'ᶜ) := fun r => if h : r.1 ∈ Dᶜ then x ⟨r.1, h⟩ else L.σ A 3
  have hF : ∀ i, aliveSet G D' x' (v i).1 = aliveSet G D x (v i).1 := fun i => by
    ext l
    simp only [aliveSet, mem_filter, mem_univ, true_and]
    constructor
    · intro h q e
      have hq : q.1 ∉ D := mem_compl.mp q.2
      have hq' : q.1 ∈ D'ᶜ := mem_compl.mpr fun c => hq ((hD _).mpr (.inr ((hD' _).mp c)))
      refine h ⟨q.1, hq'⟩ ?_
      simp only [x']
      rw [dite_eq_left q.2]; exact e
    · intro h q e
      simp only [x'] at e
      by_cases hq : q.1 ∈ Dᶜ
      · rw [dite_eq_left hq] at e; exact h ⟨q.1, hq⟩ e
      · rw [dite_eq_right hq] at e
        have hqA : q.1 = A := by
          rcases (hD _).mp (not_not.mp fun c => hq (mem_compl.mpr c)) with c | c
          · exact c
          · exact absurd ((hD' _).mpr c) (mem_compl.mp q.2)
        rw [hqA] at e
        have := hL.donor_alone (hdon i) (q0 i) (G.symm e)
        rw [this] at e
        exact h3A i e
  have hcard : ∀ i, (aliveSet G D' x' (v i).1).card = n i + 1 := fun i => by
    rw [hF, hn, others, card_erase_of_mem (hal i)]
    have := card_pos.mpr ⟨_, hal i⟩; omega
  have hn3 : ∀ i, n i ≤ 3 := fun i => by
    have := aliveSet_le G D' x' (v i).1; rw [hcard] at this; omega
  have hlab : ∀ i, ∃ π : Equiv.Perm Label,
      (∀ a, π a ∈ aliveSet G D' x' (v i).1 ↔ a.val < (aliveSet G D' x' (v i).1).card) ∧
      ∀ a, π a = (v i).2 ↔ a.val = n i := fun i => by
    have hm : (v i).2 ∈ aliveSet G D' x' (v i).1 := by rw [hF]; exact hal i
    obtain ⟨π, h1, h2⟩ := exists_perm_alive_last _ hm
    refine ⟨π, h1, fun a => ?_⟩
    rw [← h2, π.injective.eq_iff, Fin.ext_iff]
    simp only [hcard]
    rfl
  choose lab hlab1 hlab2 using hlab
  let labN : ℕ → Equiv.Perm Label := fun i => lab ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩
  have ne : ∀ i j : Fin 3, i ≠ j → (v i).1 ≠ (v j).1 := fun i j h e => h (hrow i j e)
  obtain ⟨Gm, hR⟩ := exists_mk3 (G := G) (D := D') rfl (ne 0 1 (by decide)) (ne 0 2 (by decide))
    (ne 1 2 (by decide)) x' labN
    (hlab1 0) (hlab1 1) (hlab1 2)
  rw [hcard 0, hcard 1, hcard 2] at hR
  have n0 := hn3 0
  have n1 := hn3 1
  have n2 := hn3 2
  have wf0 := mk3Wf_of_realizes (by omega) (by omega) (by omega) hR
  have ad0 := admissible_of_realizes hL.red rfl hR
  have A0 : Adds (n 0) (n 1 + 1) (n 2 + 1) (n 0 + 1) (n 1 + 1) (n 2 + 1) (n 0) :=
    adds_row0 (by omega) (by omega) (by omega)
  have A1 : Adds (n 0) (n 1) (n 2 + 1) (n 0) (n 1 + 1) (n 2 + 1) (4 + n 1) :=
    ⟨by omega, by omega, by omega, by omega, fun u hu => by omega, fun u hu => by omega⟩
  have A2 : Adds (n 0) (n 1) (n 2) (n 0) (n 1) (n 2 + 1) (8 + n 2) :=
    ⟨by omega, by omega, by omega, by omega, fun u hu => by omega, fun u hu => by omega⟩
  have wf1 := wf_del A0 wf0
  have ad1 := adm_del A0 wf0 ad0
  have wf2 := wf_del A1 wf1
  have ad2 := adm_del A1 wf1 ad1
  have wf3 := wf_del A2 wf2
  have ad3 := adm_del A2 wf2 ad2
  set G3 := delLabelG (delLabelG (delLabelG Gm (n 0)) (4 + n 1)) (8 + n 2)
  have hedge : ∀ u < 12, ∀ w < 12, u ≠ n 0 → u ≠ 4 + n 1 → u ≠ 8 + n 2 → w ≠ n 0 →
      w ≠ 4 + n 1 → w ≠ 8 + n 2 →
      tb ((mk3 (n 0) (n 1) (n 2) G3).nb u) w =
        tb ((mk3 (n 0 + 1) (n 1 + 1) (n 2 + 1) Gm).nb u) w := by
    intro u hu w hw a1 a2 a3 b1 b2 b3
    have s1 := delLabelG_spec (v := n 0) wf0 u (by omega) w (by omega)
    have s2 := delLabelG_spec (v := 4 + n 1) wf1 u (by omega) w (by omega)
    have s3 := delLabelG_spec (v := 8 + n 2) wf2 u (by omega) w (by omega)
    rw [ite_eq_left ⟨a1, b1⟩] at s1
    rw [ite_eq_left ⟨a2, b2⟩] at s2
    rw [ite_eq_left ⟨a3, b3⟩] at s3
    exact s3.trans (s2.trans s1)
  obtain ⟨σ, G0, hG0, hs⟩ :=
    exists_rep3 hC (n 0) n0 (n 1) (by omega) (n 2) (by omega) (.inr hle) G3 wf3 ad3
  have hcl := hC.reps_clean _ _ _ _ hG0
  have wfr := mk3Wf_of_perm wf3 hcl hs
  obtain ⟨sP, sN⟩ := sameBy_iff.mp hs
  have hn4 : ∀ i, n i ≤ 4 := fun i => (hn3 i).trans (by norm_num)
  have hσ : ∀ (i : Fin 3) k, ((σ i.val).symm k).val < n i ↔ k.val < n i := fun i k => by
    have hi := i.isLt
    have hk := ((σ i.val).symm k).isLt
    have := sP (4 * i.val + ((σ i.val).symm k).val) (by omega)
    rw [relabPerm_row, Equiv.apply_symm_apply] at this
    rw [← tb_mk3_row hn4 G3 i, ← tb_mk3_row hn4 G0 i, this]
  have hE : ∀ i k, lab i k ∈ others G x (v i) ↔ k.val < n i := fun i k => by
    have h1 := hlab1 i k
    rw [hcard, hF] at h1
    rw [others, mem_erase, h1, ne_eq, hlab2 i k]
    omega
  have hfix : ∀ i, ∃ e : Equiv.Perm Label, (∀ k, k.val < n i → e k = lab i ((σ i.val).symm k)) ∧
      (∀ k, e k ∈ aliveSet G D x (v i).1 ↔ k.val < n i + 1) ∧ ∀ k, e k = (v i).2 ↔
        k.val = n i := fun i => by
    obtain ⟨e, h1, h2, h3⟩ :=
      fix_perm ((σ i.val).symm.trans (lab i)) (E := others G x (v i)) (u := (v i).2)
      (notMem_others _ _)
      (n := n i) (by have := hn3 i; omega) fun k => by rw [Equiv.trans_apply, hE, hσ]
    refine ⟨e, h1, fun k => ?_, h3⟩
    rw [← h2, others, insert_erase (hal i)]
  choose e e1 e2 e3 using hfix
  refine ⟨G0, hG0, wfr, e, e2, e3, fun i j hij k l hk hl => ?_⟩
  have hi := i.isLt
  have hj := j.isLt
  set k' := (σ i.val).symm k with hk'
  set l' := (σ j.val).symm l with hl'
  have k1 : k'.val < n i := (hσ i k).mpr hk
  have l1 : l'.val < n j := (hσ j l).mpr hl
  have k4 := k'.isLt
  have l4 := l'.isLt
  have step := sN (4 * i.val + k'.val) (by omega) (4 * j.val + l'.val) (by omega)
  rw [relabPerm_row, relabPerm_row, hk', hl', Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hk',
    ← hl'] at step
  have hne : ∀ (i : Fin 3) (k : Label), k.val < n i → 4 * i.val + k.val ≠ n 0 ∧
      4 * i.val + k.val ≠ 4 + n 1 ∧ 4 * i.val + k.val ≠ 8 + n 2 := by
    intro i k hk
    have := k.isLt
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at * <;> omega
  obtain ⟨x1, x2, x3⟩ := hne i k' k1
  obtain ⟨z1, z2, z3⟩ := hne j l' l1
  rw [← step, hedge _ (by omega) _ (by omega) x1 x2 x3 z1 z2 z3, e1 i k hk, e1 j l hl]
  have hrowN : ∀ i : Fin 3,
      (if i.val = 0 then (v 0).1 else if i.val = 1 then (v 1).1 else (v 2).1) =
      (v i).1 := fun i => by
    fin_cases i <;> rfl
  have hlabN : ∀ i : Fin 3, labN i.val = lab i := fun i => by fin_cases i <;> rfl
  have hn5 : ∀ i, n i + 1 ≤ 4 := fun i => by have := hn3 i; omega
  have := hR.adj i.val hi j.val hj k' l'
      ((tb_mk3_row (n := fun i => n i + 1) hn5 Gm i k').mpr (by omega))
    ((tb_mk3_row (n := fun i => n i + 1) hn5 Gm j l').mpr (by omega))
  simp only [hrowN, hlabN] at this
  exact this

/-! ## The bits of `coreStar` -/

theorem tb_coreEdge {Gm u w u' w' : ℕ} (hw' : w' < 16) (hw : w < 16) (hu : u < 16) :
    tb (addEdge Gm u w) (16 * u' + w') = true ↔ tb Gm (16 * u' + w') = true ∨ (u' = u ∧ w' = w) ∨
      (u' = w ∧ w' = u) := by
  unfold addEdge
  rw [tb_lor, tb_lor, tb_shiftLeft_one, tb_shiftLeft_one, Bool.or_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  refine or_congr_right (or_congr ?_ ?_) <;> omega

theorem tb_coreP {a b c sp G0 : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hs : sp < 2) {u : ℕ}
    (hu : u < 16) :
    tb (coreStar a b c sp G0).P u = true ↔ (u < 3 ∨ (u = 3 ∧ sp = 1)) ∨
      (u / 4 = 1 ∧ u % 4 < a + 1) ∨ (u / 4 = 2 ∧ u % 4 < b + 1) ∨
      (u / 4 = 3 ∧ u % 4 < c + 1) := by
  unfold coreStar
  simp only [tb_lor, tb_fullM (show a + 1 ≤ 4 by omega), tb_fullM (show b + 1 ≤ 4 by omega),
    tb_fullM (show c + 1 ≤ 4 by omega),
    Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr (core_row0 sp hs u hu) Iff.rfl

theorem tb_coreNb {a b c sp G0 : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hcl : Clean G0)
    {u w : ℕ} (hu : u < 16) (hw : w < 16) :
    tb ((coreStar a b c sp G0).nb u) w = true ↔
      (4 ≤ u ∧ 4 ≤ w ∧ tb ((mk3 a b c G0).nb (u - 4)) (w - 4) = true) ∨
      ((u = 1 ∨ u = 2) ∧ w = 4 + a ∨ (u = 0 ∨ u = 2) ∧ w = 8 + b ∨ (u = 0 ∨ u = 1) ∧ w = 12 + c) ∨
      ((w = 1 ∨ w = 2) ∧ u = 4 + a ∨ (w = 0 ∨ w = 2) ∧ u = 8 + b ∨ (w = 0 ∨ w = 1) ∧
        u = 12 + c) := by
  rw [tb_nb hw]
  unfold coreStar
  simp only
  rw [tb_coreEdge hw (by omega) (by omega), tb_coreEdge hw (by omega) (by omega),
    tb_coreEdge hw (by omega) (by omega),
    tb_coreEdge hw (by omega) (by omega), tb_coreEdge hw (by omega) (by omega),
      tb_coreEdge hw (by omega) (by omega)]
  have hz : tb (Nat.shiftLeft G0 68) (16 * u + w) = true ↔ 4 ≤ u ∧ 4 ≤ w ∧
      tb ((mk3 a b c G0).nb (u - 4)) (w - 4) = true := by
    rw [tb_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hu4 : 4 ≤ u := by omega
      have hw4 : 4 ≤ w := by
        by_contra hc
        have h5 : 5 ≤ u := by omega
        have := hcl (u - 5) (by omega) (w + 12) (by omega) (.inr (by omega))
        rw [tb_nb (by omega), show 16 * (u - 5) + (w + 12) = 16 * u + w - 68 by omega] at this
        have h2' : tb (⟨3, 0, G0⟩ : Star).G (16 * u + w - 68) = true := h2
        rw [h2'] at this; exact Bool.noConfusion this
      refine ⟨hu4, hw4, ?_⟩
      rw [tb_nb (by omega), show 16 * (u - 4) + (w - 4) = 16 * u + w - 68 by omega]
      exact h2
    · rintro ⟨h1, h2, h3⟩
      rw [tb_nb (by omega), show 16 * (u - 4) + (w - 4) = 16 * u + w - 68 by omega] at h3
      exact ⟨by omega, h3⟩
  rw [hz]
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h))
    · exact .inl h
    all_goals right; omega
  · rintro (h | h)
    · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
    · rcases h with (⟨h | h, h'⟩ | ⟨h | h, h'⟩ | ⟨h | h, h'⟩) |
        (⟨h | h, h'⟩ | ⟨h | h, h'⟩ | ⟨h | h, h'⟩)
      · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl ⟨h, h'⟩))))))
      · exact .inl (.inl (.inl (.inl (.inr (.inl ⟨h, h'⟩)))))
      · exact .inl (.inl (.inl (.inr (.inl ⟨h, h'⟩))))
      · exact .inl (.inl (.inr (.inl ⟨h, h'⟩)))
      · exact .inl (.inr (.inl ⟨h, h'⟩))
      · exact .inr (.inl ⟨h, h'⟩)
      · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr ⟨h', h⟩))))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr ⟨h', h⟩)))))
      · exact .inl (.inl (.inl (.inr (.inr ⟨h', h⟩))))
      · exact .inl (.inl (.inr (.inr ⟨h', h⟩)))
      · exact .inl (.inr (.inr ⟨h', h⟩))
      · exact .inr (.inr ⟨h', h⟩)

/-! ## The net score -/

theorem Layout.Good.hits_three (hL : L.Good) {A : R} (h3 : qtype G A = 3) (z : Choice R) :
    hitsOn G univ z A = ∑ i : Fin 3, if Sel z (L.d A (i.val + 1)) then 1 else 0 := by
  unfold hitsOn
  rw [hL.donors_eq A, card_filter, sum_image fun i hi j hj e =>
    hL.d_row A i hi j hj (congrArg Prod.fst e), L.dix_three h3,
    sum_insert (by decide), sum_insert (by decide), sum_singleton, Fin.sum_univ_three]
  simp only [mem_univ, true_and]
  exact (add_assoc _ _ _).symm

theorem Layout.Good.roots_three (hL : L.Good) {A : R} (h3 : qtype G A = 3) (f : Vertex R → ℤ) :
    ∑ v ∈ L.roots A, f v = ∑ i : Fin 3, f (L.lab A i.castSucc) + ∑ i : Fin 3,
      f (L.d A (i.val + 1)) := by
  have hd : ∀ i : Fin 3, i.val + 1 ∈ L.dix A := fun i => by rw [L.dix_three h3]; revert i; decide
  have e : L.roots A = univ.image (fun i : Fin 3 => L.lab A i.castSucc) ∪ univ.image fun i :
      Fin 3 => L.d A (i.val + 1) := by
    unfold Layout.roots
    rw [ite_eq_left h3, L.dix_three h3]
    congr 1
    ext v
    simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  rw [e, sum_union, sum_image, sum_image]
  · intro i _ j _ e
    have := hL.d_row A _ (hd i) _ (hd j) (congrArg Prod.fst e)
    exact Fin.ext (by omega)
  · intro i _ j _ e
    exact Fin.castSucc_injective _ (L.lab_cancel e)
  · rw [disjoint_left]
    rintro v h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.mp h1
    obtain ⟨j, -, e⟩ := mem_image.mp h2
    exact hL.d_ne_row (hd j) (congrArg Prod.fst e)

theorem core_two : ∀ i : Fin 3, ∃ j j' : Fin 3, j ≠ j' ∧ i ≠ j ∧ i ≠ j' := by decide

/-- The donor `j` hits the core labels other than `j`. -/
theorem Layout.Good.d_core (hL : L.Good) {A : R} (h3 : qtype G A = 3) (j : Fin 3) (a : Label) :
    G.adj (L.d A (j.val + 1)) (L.lab A a) ↔ a ≠ 3 ∧ a ≠ j.castSucc := by
  rw [hL.d_three A h3 _ (by rw [L.dix_three h3]; revert j; decide)]
  refine and_congr_right fun _ =>
    not_congr ⟨fun e => Fin.ext (by rw [Fin.val_castSucc]; omega), fun e => by rw [e]; rfl⟩

theorem castSucc_ne3 : ∀ i : Fin 3, i.castSucc ≠ (3 : Label) := by decide

/-- A core label has exactly two neighbours, both donors. -/
theorem Layout.Good.core_nbr (hL : L.Good) {A : R} (h3 : qtype G A = 3) (i : Fin 3) {w : Vertex R}
    (e : G.adj (L.lab A i.castSucc) w) : ∃ j : Fin 3, w = L.d A (j.val + 1) := by
  obtain ⟨j, j', hj, h1, h2⟩ := core_two i
  have a1 :=
    G.symm ((hL.d_core h3 j i.castSucc).mpr ⟨castSucc_ne3 i, fun c =>
    h1 (Fin.castSucc_injective _ c)⟩)
  have a2 :=
    G.symm ((hL.d_core h3 j' i.castSucc).mpr ⟨castSucc_ne3 i, fun c =>
    h2 (Fin.castSucc_injective _ c)⟩)
  have hd : ∀ i : Fin 3, i.val + 1 ∈ L.dix A := fun i => by rw [L.dix_three h3]; revert i; decide
  have hne : L.d A (j.val + 1) ≠ L.d A (j'.val + 1) := fun c => hj (Fin.ext (by
    have := hL.d_row A _ (hd j) _ (hd j') (congrArg Prod.fst c); omega))
  rcases nbr_cases G a1 a2 hne e with c | c
  · exact ⟨j, c⟩
  · exact ⟨j', c⟩

theorem core_other : ∀ j : Fin 3, ∃ i i' : Fin 3, i ≠ i' ∧ i ≠ j ∧ i' ≠ j := by decide

theorem Layout.Good.donor_nbr (hL : L.Good) {A : R} (h3 : qtype G A = 3) (j : Fin 3) {w : Vertex R}
    (e : G.adj (L.d A (j.val + 1)) w) : w.1 = A := by
  obtain ⟨i, i', hi, h1, h2⟩ := core_other j
  have a1 :=
    (hL.d_core h3 j i.castSucc).mpr ⟨castSucc_ne3 i, fun c => h1 (Fin.castSucc_injective _ c)⟩
  have a2 :=
    (hL.d_core h3 j i'.castSucc).mpr ⟨castSucc_ne3 i', fun c => h2 (Fin.castSucc_injective _ c)⟩
  rcases nbr_cases G a1 a2 (Layout.lab_ne' fun c => hi (Fin.castSucc_injective _ c)) e with c | c
    <;> rw [c] <;> rfl

theorem Layout.Good.no_tri (hL : L.Good) {A : R} (h3 : qtype G A = 3) {v : Vertex R}
    (hv : (∃ i : Fin 3, v = L.lab A i.castSucc) ∨ ∃ j : Fin 3, v = L.d A (j.val + 1)) :
      ¬ L.InTri v := by
  have key : ∀ (j : Fin 3) (a b : Vertex R), G.adj (L.d A (j.val + 1)) a →
      G.adj (L.d A (j.val + 1)) b → G.adj a b → False :=
    fun j a b e1 e2 e3 => G.cross e3 ((hL.donor_nbr h3 j e1).trans (hL.donor_nbr h3 j e2).symm)
  rintro ⟨a, b, e1, e2, e3⟩
  rcases hv with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨j, rfl⟩ := hL.core_nbr h3 i e1
    exact key j _ _ (G.symm e1) e3 e2
  · exact key j _ _ e1 e2 e3

section Star
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

set_option maxHeartbeats 1600000 in
theorem coreNet_eq (hL : L.Good) (h : Realizes G D x S row lab) (hx : OutLegal G D x) (hn : S.n = 4)
    {A : R} (h3 : qtype G A = 3)
    (hD : D = L.hubRows A) (s : Equiv.Perm (Fin 3)) (p : Fin 3 → Label) (r0 : row 0 = A)
    (l0 : ∀ i : Fin 3, lab 0 i.castSucc = L.σ A (s i).castSucc) (l3 : lab 0 3 = L.σ A 3)
    (hd : ∀ i : Fin 3, (row (i.val + 1), lab (i.val + 1) (p i)) = L.d A ((s i).val + 1))
    (hsp : ∀ w, w.1 ∈ D → ¬ G.adj (L.lab A 3) w) :
    coreNet atomQ S S.fills (4 + (p 0).val) (8 + (p 1).val) (12 + (p 2).val) = ∑ y ∈ fiber G D x,
      L.hubScore (glue D x y) A := by
  have h0 : 0 < S.n := by omega
  have hi : ∀ i : Fin 3, i.val + 1 < S.n := fun i => by have := i.isLt; omega
  have hdix : ∀ i : Fin 3, i.val + 1 ∈ L.dix A := fun i => by rw [L.dix_three h3]; revert i; decide
  have p0 := (p 0).isLt
  have p1 := (p 1).isLt
  have p2 := (p 2).isLt
  set DM :=
    Nat.lor (Nat.shiftLeft 1 (4 + (p 0).val))
    (Nat.lor (Nat.shiftLeft 1 (8 + (p 1).val)) (Nat.shiftLeft 1 (12 + (p 2).val))) with hDM
  have hcore : ∀ i : Fin 3, (row 0, lab 0 i.castSucc) = L.lab A (s i).castSucc := fun i =>
    Prod.ext r0 (l0 i)
  have hpop : ∀ y : Choice ↥D, pop (Nat.land (h.enc y) DM) = hitsOn G univ (glue D x y) A :=
    fun y => by
    have b : ∀ i : Fin 3, bn (tb (h.enc y) (4 * (i.val + 1) + (p i).val)) =
        if Sel (glue D x y) (L.d A ((s i).val + 1)) then 1 else 0 := fun i => by
      rw [← hd i]; exact bn_sel (h.tb_enc_iff y (hi i) (p i))
    have b0 : bn (tb (h.enc y) (4 + (p 0).val)) = _ := b 0
    have b1 : bn (tb (h.enc y) (8 + (p 1).val)) = _ := b 1
    have b2 : bn (tb (h.enc y) (12 + (p 2).val)) = _ := b 2
    rw [hDM, pop_land_lor (by omega) (by
        rw [tb_lor, tb_shiftLeft_one, tb_shiftLeft_one, decide_eq_false (by omega),
          decide_eq_false (by omega)]; rfl),
      pop_land_lor (by omega) (by rw [tb_shiftLeft_one]; exact decide_eq_false (by omega)),
        pop_land_one (by omega), b0, b1, b2,
      hL.hits_three h3,
        ← Equiv.sum_comp s (fun i : Fin 3 => if Sel (glue D x y) (L.d A (i.val + 1)) then 1 else 0),
        Fin.sum_univ_three]
    exact (add_assoc _ _ _).symm
  have hHc : h.HitsMatch 0 (some (0, DM)) :=
    ⟨by rw [r0]; omega, fun y _ => by rw [zero_add, hpop, r0]⟩
  have hvc : ∀ i : Fin 3, (row 0, lab 0 i.castSucc) ∈ L.roots A := fun i => by
    rw [hcore]
    unfold Layout.roots
    rw [ite_eq_left h3]
    refine mem_union_left _ ?_
    have : ∀ j : Fin 3,
        L.lab A j.castSucc ∈ ({L.lab A 0, L.lab A 1, L.lab A 2} : Finset (Vertex R)) := fun j => by
      fin_cases j <;> simp
    exact this _
  have hvd : ∀ i : Fin 3, (row (i.val + 1), lab (i.val + 1) (p i)) ∈ L.roots A := fun i => by
    rw [hd]; exact hL.d_root (hdix _)
  have hq : ∀ {v}, v ∈ L.roots A → L.Quiet v := fun hv => (hL.quiet_iff hv).mpr h3
  have rc : ∀ i : Fin 3, rootNet atomQ S S.fills i.val (some (0, DM)) [] = ∑ y ∈ fiber G D x,
      L.score (glue D x y) (L.lab A (s i).castSucc) := fun i => by
    have := h.rootNet_hub hL hx hD h0 i.castSucc (hvc i) hHc
      (Realizes.slotsMatch_nil hL h _ (hq (hvc i)) (hL.no_tri h3 (.inl ⟨s i, hcore i⟩)))
    rw [mul_zero, zero_add] at this
    refine this.trans (sum_congr rfl fun y _ => ?_)
    rw [← hcore, hL.hub_score (hvc i),
      Layout.ownCh_zero (by show qtype G (row 0) ≠ 0; rw [r0]; omega), mul_zero, sub_zero]
  have rd : ∀ i : Fin 3, rootNet atomQ S S.fills (4 * (i.val + 1) + (p i).val) none [] +
      ownNet S.fills (i.val + 1) (4 * (i.val + 1) + (p i).val) =
      ∑ y ∈ fiber G D x, L.score (glue D x y) (L.d A ((s i).val + 1)) := fun i => by
    have q0 : qtype G (row (i.val + 1)) = 0 := by
      have := hL.three_zero A h3 _ (hdix (s i)); rw [← hd i] at this; exact this
    have hdon : (row (i.val + 1), lab (i.val + 1) (p i)) ∈ donors G A := by
      rw [hd]; exact hL.d_mem (hdix _)
    rw [h.rootNet_hub hL hx hD (hi i) (p i) (hvd i) (hh := none) q0
      (Realizes.slotsMatch_nil hL h _ (hq (hvd i)) (hL.no_tri h3 (.inr ⟨s i, hd i⟩))),
        h.ownNet_eq hx hL (hi i) (p i) hdon q0, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← hd, hL.hub_score (hvd i)]; ring
  have hch := h.sum_fiber_eq_sumF hx (fun z => L.hubCh z A + L.fee z A) (coreCh S DM) fun y hy => by
    have t5 := h.pop4_freeMask hy h0
    have t3 := h.st_eq_stat hy h0 3
    have hdd :=
      h.dead_eq h0 3 (by rw [show (row 0, lab 0 3) = L.lab A 3 from Prod.ext r0 l3]; exact hsp) hy
    rw [r0] at t5
    rw [show (row 0, lab 0 3) = L.lab A 3 from Prod.ext r0 l3, mul_zero, zero_add] at t3 hdd
    have t3' : st (h.enc y) (h.freeMask y) 3 = _ := t3
    have hd' : dead S 3 = _ := hdd
    have hro : role G A = 3 := ite_eq_left h3
    unfold coreCh
    simp only [force_eq]
    rw [t5, hpop, t3', hd']
    unfold Layout.hubCh Layout.fee Layout.feeMask Layout.extraAt
    rw [hro, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3, add_zero, sub_zero]
    rfl
  have c0 : rootNet atomQ S S.fills 0 (some (0, DM)) [] = _ := rc 0
  have c1 : rootNet atomQ S S.fills 1 (some (0, DM)) [] = _ := rc 1
  have c2 : rootNet atomQ S S.fills 2 (some (0, DM)) [] = _ := rc 2
  have e0 : rootNet atomQ S S.fills (4 + (p 0).val) none [] +
      ownNet S.fills 1 (4 + (p 0).val) = _ := rd 0
  have e1 : rootNet atomQ S S.fills (8 + (p 1).val) none [] +
      ownNet S.fills 2 (8 + (p 1).val) = _ := rd 1
  have e2 : rootNet atomQ S S.fills (12 + (p 2).val) none [] +
      ownNet S.fills 3 (12 + (p 2).val) = _ := rd 2
  unfold coreNet
  simp only [force_eq]
  rw [← hDM, c0, c1, c2, e0, e1, e2, ← hch, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold Layout.hubScore
  rw [hL.roots_three h3,
    ← Equiv.sum_comp s (fun i : Fin 3 => L.score (glue D x y) (L.lab A i.castSucc)),
    ← Equiv.sum_comp s (fun i : Fin 3 => L.score (glue D x y) (L.d A (i.val + 1))),
      Fin.sum_univ_three, Fin.sum_univ_three]
  ring

end Star

/-! ## The star -/

theorem exists_sort3 (f : Fin 3 → ℕ) : ∃ s : Equiv.Perm (Fin 3), f (s 0) ≤ f (s 2) ∧
    f (s 2) ≤ f (s 1) := by
  have h := Tuple.monotone_sort f
  refine ⟨(Equiv.swap 1 2).trans (Tuple.sort f), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide)]
    exact h (show (0 : Fin 3) ≤ 1 by decide)
  · simp only [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact h (show (1 : Fin 3) ≤ 2 by decide)

theorem core_nodup : ∀ s : Equiv.Perm (Fin 3),
    [(s 0).castSucc, (s 1).castSucc, (s 2).castSucc, (3 : Label)].Nodup := by decide

/-- The star of a hub of type 3 with its bits and its check. -/
theorem core_pack (hC : KernelCerts reps rootReps) {a b c sp G0 : ℕ} (ha : a ≤ 3) (hb : b ≤ 3)
    (hcb : c ≤ b) (hac : a ≤ c) (hs : sp < 2)
    (hG0 : G0 ∈ reps a b c) (hcl : clear3 G0 = true) : ∃ S : Star, S.n = 4 ∧ S.P < 2 ^ 16 ∧
      (∀ u < 16, (tb S.P u = true ↔ (u < 3 ∨ (u = 3 ∧ sp = 1)) ∨ (u / 4 = 1 ∧ u % 4 < a + 1) ∨
        (u / 4 = 2 ∧ u % 4 < b + 1) ∨
        (u / 4 = 3 ∧ u % 4 < c + 1))) ∧
      (∀ u < 16, ∀ w < 16,
        (tb (S.nb u) w = true ↔ (4 ≤ u ∧ 4 ≤ w ∧ tb ((mk3 a b c G0).nb (u - 4)) (w - 4) = true) ∨
        ((u = 1 ∨ u = 2) ∧ w = 4 + a ∨ (u = 0 ∨ u = 2) ∧ w = 8 + b ∨ (u = 0 ∨ u = 1) ∧ w = 12 + c) ∨
        ((w = 1 ∨ w = 2) ∧ u = 4 + a ∨ (w = 0 ∨ w = 2) ∧ u = 8 + b ∨ (w = 0 ∨ w = 1) ∧ u = 12 + c)))
          ∧
      okNet 6 S.fills (coreNet atomT S S.fills (4 + a) (8 + b) (12 + c)) = true := by
  refine ⟨coreStar a b c sp G0, coreStar_n _ _ _ _ _, ?_, fun u hu =>
    tb_coreP ha hb (by omega) hs hu,
    fun u hu w hw => tb_coreNb ha hb (by omega) (hC.reps_clean _ _ _ _ hG0) hu hw, ?_⟩
  · show Nat.lor (7 + 8 * sp)
      (Nat.lor (fullM (a + 1) 1) (Nat.lor (fullM (b + 1) 2) (fullM (c + 1) 3))) < 2 ^ 16
    simp only [lor_eq]
    exact Nat.or_lt_two_pow (by omega) (Nat.or_lt_two_pow (fullM_lt (by omega) (by norm_num))
      (Nat.or_lt_two_pow (fullM_lt (by omega) (by norm_num)) (fullM_lt (by omega) (by norm_num))))
  · have := hC.core_ok a ha b hb c hcb hac G0 hG0 hcl
    rcases (by omega : sp = 0 ∨ sp = 1) with rfl | rfl
    · exact this.1
    · exact this.2

/-- The rows of the star of a hub of type 3. -/
def row4 (A : R) (v : Fin 3 → Vertex R) : ℕ → R
  | 0 => A
  | 1 => (v 0).1
  | 2 => (v 1).1
  | _ => (v 2).1

/-- The numberings of the labels in the four rows. -/
def lab4 (e0 : Equiv.Perm Label) (e : Fin 3 → Equiv.Perm Label) : ℕ → Equiv.Perm Label
  | 0 => e0
  | 1 => e 0
  | 2 => e 1
  | _ => e 2

set_option maxHeartbeats 1600000 in
theorem hub_type3 (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R} (h3 : qtype G A = 3)
    (x : Choice ↥((L.hubRows A)ᶜ)) (hne : (fiber G (L.hubRows A) x).Nonempty) :
      HubFiber L A 6 x := by
  obtain ⟨y0, hy0⟩ := hne
  have hx := outLegal_of_mem_fiber hy0
  obtain ⟨s, hs1, hs2⟩ := exists_sort3 fun i => (others G x (L.d A (i.val + 1))).card
  have hdix : ∀ i : Fin 3, i.val + 1 ∈ L.dix A := fun i => by rw [L.dix_three h3]; revert i; decide
  let v : Fin 3 → Vertex R := fun i => L.d A ((s i).val + 1)
  let n : Fin 3 → ℕ := fun i => (others G x (v i)).card
  have hrow : ∀ i j, (v i).1 = (v j).1 → i = j := fun i j e => s.injective (Fin.ext (by
    have := hL.d_row A _ (hdix (s i)) _ (hdix (s j)) e; omega))
  have hD : ∀ r, r ∈ L.hubRows A ↔ r = A ∨ ∃ i, r = (v i).1 := fun r => by
    unfold Layout.hubRows
    rw [mem_insert, mem_image]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      have : ∃ k : Fin 3, j = k.val + 1 := by
        rw [L.dix_three h3] at hj; simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨k, rfl⟩ := this
      exact ⟨s.symm k, by simp only [v, Equiv.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, hdix (s i), rfl⟩
  have hA : A ∈ L.hubRows A := (hD A).mpr (.inl rfl)
  have hvD : ∀ i, (v i).1 ∈ L.hubRows A := fun i => (hD _).mpr (.inr ⟨i, rfl⟩)
  have hAv : ∀ i, A ≠ (v i).1 := fun i => (hL.d_ne_row (hdix (s i))).symm
  have hal : ∀ i, (v i).2 ∈ aliveSet G (L.hubRows A) x (v i).1 := fun i =>
    mem_filter.mpr ⟨mem_univ _, alive_ow.mpr fun w e =>
      not_ow (by rw [hL.donor_nbr h3 (s i) (w := w) e]; exact hA)⟩
  have hdon : ∀ i, v i ∈ donors G A := fun i => hL.d_mem (hdix (s i))
  have q0 : ∀ i, qtype G (v i).1 = 0 := fun i => hL.three_zero A h3 _ (hdix (s i))
  obtain ⟨G0, hG0, wf, e, he1, he2, hed⟩ :=
    exists_core_graph hC hL h3 x v (fun i => ⟨_, hdix (s i), rfl⟩) hrow hD n (fun _ => rfl) hal hs2
  have hcl := hC.reps_clean _ _ _ _ hG0
  have hn3 : ∀ i, n i ≤ 3 := fun i => by
    have := card_le_univ (insert (v i).2 (others G x (v i)))
    rw [card_insert_of_notMem (notMem_others _ _)] at this
    simp only [Fintype.card_fin] at this
    show (others G x (v i)).card ≤ 3; omega
  have n0 := hn3 0
  have n1 := hn3 1
  have n2 := hn3 2
  obtain ⟨ρ, hρ, -⟩ := exists_perm_list _ (core_nodup s)
  have ρi : ∀ i : Fin 3, ρ i.castSucc = (s i).castSucc := fun i => by
    fin_cases i
    · exact hρ 0 (by simp) (by norm_num)
    · exact hρ 1 (by simp) (by norm_num)
    · exact hρ 2 (by simp) (by norm_num)
  have ρ3 : ρ 3 = 3 := hρ 3 (by simp) (by norm_num)
  obtain ⟨sp, hsp2, hsp1⟩ := bit_of (∀ r : ↥((L.hubRows A)ᶜ), ¬ G.adj (L.lab A 3) (r.1, x r))
  have hclear : clear3 G0 = true := by
    have cl : ∀ i : Fin 3, clear (⟨3, 0, G0⟩ : Star) i.val = true := fun i => by
      unfold clear
      rw [all12_iff]
      intro u hu
      refine Nat.ble_eq_true_of_le ?_
      rw [pop4_nib_eq, card_le_one]
      intro b hb c hc
      by_contra hne
      have hb' : tb ((mk3 (n 0) (n 1) (n 2) G0).nb u) (4 * i.val + b.val) = true :=
        (mem_filter.mp hb).2
      have hc' : tb ((mk3 (n 0) (n 1) (n 2) G0).nb u) (4 * i.val + c.val) = true :=
        (mem_filter.mp hc).2
      have hi := i.isLt
      have hbl := b.isLt
      have hcl := c.isLt
      obtain ⟨p1, p2, p3, -⟩ := wf.2.2.2 u (by omega) _ (by omega) hb'
      obtain ⟨-, p4, -⟩ := wf.2.2.2 u (by omega) _ (by omega) hc'
      let j : Fin 3 := ⟨u / 4, by omega⟩
      let l : Label := ⟨u % 4, Nat.mod_lt _ (by norm_num)⟩
      have hu' : u = 4 * j.val + l.val := by simp only [j, l]; omega
      have hn4 : ∀ i, n i ≤ 4 := fun i => (hn3 i).trans (by norm_num)
      rw [hu'] at hb' hc' p1
      have q1 := (tb_mk3_row hn4 G0 j l).mp p1
      have hji : j ≠ i := fun c => p3 (by rw [← c]; simp only [j]; omega)
      have e1 := (hed j i hji l b q1 ((tb_mk3_row hn4 G0 i b).mp p2)).mp hb'
      have e2 := (hed j i hji l c q1 ((tb_mk3_row hn4 G0 i c).mp p4)).mp hc'
      exact qtype_ne_zero (mem_donors_of_two (fun c => hne ((e i).injective c)) e1 e2) (q0 i)
    unfold clear3
    have c0 := cl 0
    have c1 := cl 1
    have c2 := cl 2
    simp only [Bool.and_eq_true]
    exact ⟨⟨c0, c1⟩, c2⟩
  obtain ⟨S, hn, hPlt, hP, hN, hok⟩ :=
    core_pack hC (a := n 0) (b := n 1) (c := n 2) n0 n1 hs2 hs1 hsp2 hG0 hclear
  have hn4 : ∀ i, n i ≤ 4 := fun i => (hn3 i).trans (by norm_num)
  have pv : ∀ i : Fin 3, ∀ k : Label, tb S.P (4 * (i.val + 1) + k.val) = true ↔
      k.val < n i + 1 := fun i k => by
    have hk := k.isLt
    have hi := i.isLt
    rw [hP _ (by omega)]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have row_s : ∀ i : Fin 3, row4 A v (i.val + 1) = (v i).1 := fun i => by fin_cases i <;> rfl
  have lab_s : ∀ i : Fin 3, lab4 (ρ.trans (L.σ A)) e (i.val + 1) = e i := fun i => by
    fin_cases i <;> rfl
  have cA : ∀ (i : Fin 3) (l k : Label), G.adj (L.lab A (ρ l)) ((v i).1, e i k) ↔ k.val = n i ∧
      l ≠ 3 ∧ l ≠ i.castSucc := fun i l k => by
    have key : G.adj (v i) (L.lab A (ρ l)) ↔ l ≠ 3 ∧ l ≠ i.castSucc := by
      refine (hL.d_core h3 (s i) (ρ l)).trans ?_
      rw [← ρi i]
      nth_rw 1 [← ρ3]
      rw [ρ.injective.ne_iff, ρ.injective.ne_iff]
    rw [← key, ← he2 i k]
    constructor
    · intro c
      have hk := hL.donor_alone (hdon i) (q0 i) c
      rw [hk] at c
      exact ⟨hk, G.symm c⟩
    · rintro ⟨hk, c⟩
      rw [hk]; exact G.symm c
  have sym : ∀ u < 16, ∀ w < 16, tb (S.nb u) w = true → tb (S.nb w) u = true := by
    intro u hu w hw c
    rw [hN u hu w hw] at c
    rw [hN w hw u hu]
    rcases c with ⟨a1, a2, a3⟩ | c | c
    · exact .inl ⟨a2, a1, (wf.2.2.2 _ (by omega) _ (by omega) a3).2.2.2⟩
    · exact .inr (.inr c)
    · exact .inr (.inl c)
  have cross : ∀ u < 16, ∀ w < 16, tb (S.nb u) w = true → tb S.P u = true ∧ tb S.P w = true ∧
      u / 4 ≠ w / 4 := by
    intro u hu w hw c
    rw [hN u hu w hw] at c
    rw [hP u hu, hP w hw]
    rcases c with ⟨a1, a2, a3⟩ | c | c
    · obtain ⟨b1, b2, b3, -⟩ := wf.2.2.2 _ (by omega) _ (by omega) a3
      rw [tb_mk3_P (hn4 0) (hn4 1) (hn4 2), decide_eq_true_eq] at b1 b2
      omega
    · omega
    · omega
  -- conflicts from a lower to a higher row
  have adlt : ∀ i < 4, ∀ j < 4, i < j → ∀ a b : Label, tb S.P (4 * i + a.val) = true →
      tb S.P (4 * j + b.val) = true →
      (tb (S.nb (4 * i + a.val)) (4 * j + b.val) = true ↔
        G.adj (row4 A v i, lab4 (ρ.trans (L.σ A)) e i a)
          (row4 A v j, lab4 (ρ.trans (L.σ A)) e j b)) := by
    intro i hi j hj hij a b p1 p2
    have ha := a.isLt
    have hb := b.isLt
    obtain ⟨j', rfl⟩ : ∃ j' : Fin 3, j = j'.val + 1 := ⟨⟨j - 1, by omega⟩, by simp only; omega⟩
    rw [row_s, lab_s, hN _ (by omega) _ (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine Iff.trans ?_ (cA j' a b).symm
      have e3 : a ≠ 3 ↔ a.val ≠ 3 := not_congr Fin.ext_iff
      have e4 : a ≠ j'.castSucc ↔ a.val ≠ j'.val := not_congr Fin.ext_iff
      rw [e3, e4]
      clear * - ha hb n0 n1 n2
      fin_cases j' <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        constructor <;> intro c <;> omega
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin 3, i = i'.val + 1 := ⟨⟨i - 1, by omega⟩, by simp only; omega⟩
      have hne : i' ≠ j' := fun c => by rw [c] at hij; omega
      have q1 := (pv i' a).mp p1
      have q2 := (pv j' b).mp p2
      rw [row_s, lab_s]
      have red : (4 ≤ 4 * (i'.val + 1) + a.val ∧ 4 ≤ 4 * (j'.val + 1) + b.val ∧
          tb ((mk3 (n 0) (n 1) (n 2) G0).nb (4 * (i'.val + 1) + a.val - 4))
            (4 * (j'.val + 1) + b.val - 4) = true) ↔
          tb ((mk3 (n 0) (n 1) (n 2) G0).nb (4 * i'.val + a.val)) (4 * j'.val + b.val) = true := by
        rw [show 4 * (i'.val + 1) + a.val - 4 = 4 * i'.val + a.val by
          omega, show 4 * (j'.val + 1) + b.val - 4 = 4 * j'.val + b.val by omega]
        exact ⟨fun c => c.2.2, fun c => ⟨by omega, by omega, c⟩⟩
      rw [red, or_iff_left (by omega)]
      have hi3 := i'.isLt
      have hj3 := j'.isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp q1 with r1 | r1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp q2 with r2 | r2
        · exact hed i' j' hne a b r1 r2
        · refine iff_of_false (fun c => ?_) fun c => ?_
          · have := (tb_mk3_row hn4 G0 j' b).mp (wf.2.2.2 _ (by omega) _ (by omega) c).2.1; omega
          · have hw : ((v j').1, e j' b) = v j' := Prod.ext rfl ((he2 j' b).mpr r2)
            rw [hw] at c
            exact hAv i' (hL.donor_nbr h3 (s j') (G.symm c)).symm
      · refine iff_of_false (fun c => ?_) fun c => ?_
        · have := (tb_mk3_row hn4 G0 i' a).mp (wf.2.2.2 _ (by omega) _ (by omega) c).1; omega
        · have hw : ((v i').1, e i' a) = v i' := Prod.ext rfl ((he2 i' a).mpr r1)
          rw [hw] at c
          exact hAv j' (hL.donor_nbr h3 (s i') c).symm
  have hrow4 : ∀ i < 4, ∀ j < 4, i < j → row4 A v i ≠ row4 A v j := by
    intro i hi j hj hij
    obtain ⟨j', rfl⟩ : ∃ j' : Fin 3, j = j'.val + 1 := ⟨⟨j - 1, by omega⟩, by simp only; omega⟩
    rw [row_s]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hAv j'
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin 3, i = i'.val + 1 := ⟨⟨i - 1, by omega⟩, by simp only; omega⟩
      rw [row_s]; exact fun c => by have := hrow _ _ c; rw [this] at hij; omega
  have h : Realizes G (L.hubRows A) x S (row4 A v) (lab4 (ρ.trans (L.σ A)) e) :=
    { n_le := le_of_eq hn
      P_lt := hPlt
      G_wf := cross
      row_inj := fun i hi j hj c => by
        rw [hn] at hi hj
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact absurd c (hrow4 i hi j hj h)
        · exact h
        · exact absurd c.symm (hrow4 j hj i hi h)
      row_mem := fun i hi => by
        rw [hn] at hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hA
        · obtain ⟨i', rfl⟩ : ∃ i' : Fin 3, i = i'.val + 1 :=
            ⟨⟨i - 1, by omega⟩, by simp only; omega⟩
          rw [row_s]; exact hvD i'
      card_D := by
        unfold Layout.hubRows
        rw [card_insert_of_notMem, card_image_of_injOn, L.dix_three h3, hn]
        · rfl
        · exact fun i hi j hj c => hL.d_row A i hi j hj c
        · intro c; obtain ⟨j, hj, c⟩ := mem_image.mp c; exact hL.d_ne_row hj c
      P_hi := fun i h1 h2 => by rw [hn] at h1; omega
      alive := fun i hi a => by
        rw [hn] at hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have ha := a.isLt
          rw [hP _ (by omega)]
          show _ ↔ ∀ r : ↥((L.hubRows A)ᶜ), ¬ G.adj (L.lab A (ρ a)) (r.1, x r)
          by_cases h : a = 3
          · subst h
            rw [ρ3, ← hsp1]
            have : ((3 : Label) : ℕ) = 3 := rfl
            omega
          · have hv3 : a.val ≠ 3 := fun c => h (Fin.ext c)
            refine iff_of_true (by omega) (alive_ow.mpr fun w c => ?_)
            obtain ⟨i, rfl⟩ : ∃ i : Fin 3, a = i.castSucc := ⟨⟨a.val, by omega⟩, rfl⟩
            rw [ρi] at c
            obtain ⟨j, rfl⟩ := hL.core_nbr h3 _ c
            exact not_ow (mem_insert_of_mem (mem_image_of_mem (fun j => (L.d A j).1) (hdix j)))
        · obtain ⟨i', rfl⟩ : ∃ i' : Fin 3, i = i'.val + 1 :=
            ⟨⟨i - 1, by omega⟩, by simp only; omega⟩
          rw [row_s, lab_s, pv, ← he1]
          exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
      adj := fun i hi j hj a b p1 p2 => by
        rw [hn] at hi hj
        have ha := a.isLt
        have hb := b.isLt
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact adlt i hi j hj h a b p1 p2
        · subst h
          exact iff_of_false (fun c => (cross _ (by omega) _ (by omega) c).2.2 (by omega)) fun c =>
            G.cross c rfl
        · have := adlt j hj i hi h b a p2 p1
          exact ⟨fun c => G.symm (this.mp (sym _ (by omega) _ (by omega) c)), fun c =>
            sym _ (by omega) _ (by omega) (this.mpr (G.symm c))⟩ }
  have sA : ∀ w, w.1 ∈ L.hubRows A → ¬ G.adj (L.lab A 3) w := by
    rintro ⟨r, k⟩ hw c
    rcases (hD r).mp hw with rfl | ⟨i, rfl⟩
    · exact G.cross c rfl
    · have hk := hL.donor_alone (hdon i) (q0 i) c
      rw [hk] at c
      exact ((hL.d_core h3 (s i) 3).mp (G.symm c)).1 rfl
  have := okNet_iff.mp (okNet_mono (coreNet_mono hC.atoms S S.fills _ _ _) hok)
  have hnet := coreNet_eq hL h hx hn h3 rfl s (fun i => ⟨n i, by have := hn3 i; omega⟩) rfl
      (fun i => congrArg (L.σ A) (ρi i))
    (congrArg (L.σ A) ρ3) (fun i => by rw [row_s, lab_s]; exact Prod.ext rfl ((he2 i _).mpr rfl)) sA
  have hnet' : coreNet atomQ S S.fills (4 + n 0) (8 + n 1) (12 + n 2) = _ := hnet
  rw [hnet', ← h.card_fiber_eq_length hx] at this
  exact this

end DegreeTwo.Entropy
