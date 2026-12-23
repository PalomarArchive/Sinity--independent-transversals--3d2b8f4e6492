module

public import DegreeTwo.Entropy.CoverSingle

@[expose] public section

/-!
# The finite inequality for the spare of a row with donors

The donors of the row lie outside the star of the spare, so the number of selected donors is
constant on a fiber. The conditions `spareCond` of the kernel check hold for the star, and
`one_spare` follows from the check.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-- The conditions on the star of a spare, from the survivors `al k` and the contacts `f k` of the
labels of its row in the numbering of the layout; `s j` says whether the donor `j` is selected. -/
theorem spare_two (al : Fin 4 → Bool) (f : Fin 4 → ℕ) (s1 s2 : Bool) (ro : ℕ) (hro : ro ≤ 2)
    (h3 : al 3 = true) (h0 : al 0 = (!s1 && !s2)) (h1 : s1 = true → al 1 = false)
      (h2 : s2 = true → al 2 = false)
    (f0 : f 0 = 0) (f1 : f 1 ≤ bn (al 1)) (f2 : f 2 ≤ bn (al 2)) (m1 : 1 ≤ ro → f 1 = 0)
      (m2 : 2 ≤ ro → f 2 = 0) :
    let a := bn (al 0) + bn (al 1) + bn (al 2) + bn (al 3)
    let c := f 0 + f 1 + f 2
    let u := min 2 (bn s1 + bn s2)
    (u = 0 → 2 ≤ a ∧ c ≤ a - 2) ∧ (u = 1 → a ≤ 2) ∧ (u = 2 → a = 1) ∧ c ≤ 2 - ro := by
  intro a c u
  have hc : c ≤ 2 - ro := by
    simp only [c, f0]
    have b1 : bn (al 1) ≤ 1 := by cases al 1 <;> simp [bn]
    have b2 : bn (al 2) ≤ 1 := by cases al 2 <;> simp [bn]
    rcases Nat.lt_or_ge ro 1 with h | h
    · omega
    · have := m1 h
      rcases Nat.lt_or_ge ro 2 with h' | h'
      · omega
      · have := m2 h'; omega
  refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_, hc⟩ <;> cases s1 <;> cases s2 <;>
    simp only [u, bn, Bool.cond_true, Bool.cond_false] at hu <;> try omega
  all_goals
    simp only [a, c, h0, h3, f0, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, bn,
      Bool.cond_true, Bool.cond_false] at *
  · omega
  · rw [h2 trivial]; cases al 1 <;> simp
  · rw [h1 trivial]; cases al 2 <;> simp
  · rw [h1 trivial, h2 trivial]; rfl

/-- The survivors of a row of type 3 with the donors selected as `s1`, `s2`, `s3` say. -/
theorem spare_three (al : Fin 4 → Bool) (s1 s2 s3 : Bool) (h3 : al 3 = true)
    (h0 : al 0 = (!s2 && !s3))
    (h1 : al 1 = (!s1 && !s3)) (h2 : al 2 = (!s1 && !s2)) :
    let a := bn (al 0) + bn (al 1) + bn (al 2) + bn (al 3)
    let u := min 2 (bn s1 + bn s2 + bn s3)
    (u = 0 → a = 4) ∧ (u = 1 → a = 2) ∧ (u = 2 → a = 1) := by
  intro a u
  simp only [a, u, h0, h1, h2, h3]
  clear h0 h1 h2 h3 a u
  revert s1 s2 s3
  decide

/-- What a passed check of a spare says. -/
theorem checkSpare_spec {f : ℕ → ℤ} {S : Star} {fl : List (ℕ × ℕ)} {v u ro : ℕ}
    (h : checkSpare f S fl v u = true) (hro : ro < 4)
    (hc : spareCond S v u ro = true) :
    okNet 1 fl (rootNet f S fl v (some (u, 0)) (slots S v false 1 2) - spareNet fl v u ro) =
      true := by
  unfold checkSpare at h
  simp only [forceI_eq, Bool.or_eq_true, Bool.and_eq_true, all4_iff, Bool.not_eq_true'] at h
  rcases h with ⟨-, h⟩ | h
  · exact (h ⟨ro, hro⟩).resolve_left (by simp only; rw [hc]; exact Bool.noConfusion)
  · have := h ⟨ro, hro⟩; simp only at this; rw [hc] at this; exact Bool.noConfusion this

theorem spareCond_of {S : Star} {v u ro : ℕ} (h0 : clear S 0 = true) (h1 : ∀ w : Label, w.val ≠ v →
    pop (S.nb w.val) ≤ 1)
    (hu : u ≤ 2) (k0 : u = 0 → 2 ≤ pop4 (nib S.P 0) ∧ contacts S v ≤ pop4 (nib S.P 0) - 2)
      (k1 : u = 1 → pop4 (nib S.P 0) ≤ 2)
    (k2 : u = 2 → pop4 (nib S.P 0) = 1) (hc : contacts S v ≤ 2 - ro)
    (k3 : ro = 3 → (u = 0 → pop4 (nib S.P 0) = 4) ∧ (u = 1 → pop4 (nib S.P 0) = 2)) :
      spareCond S v u ro = true := by
  have hw : all4 (fun w => Nat.beq w v || Nat.ble (pop (S.nb w)) 1) = true := by
    rw [all4_iff]
    intro w
    by_cases e : w.val = v
    · rw [e, Nat.beq_refl]; rfl
    · rw [Nat.ble_eq_true_of_le (h1 w e), Bool.or_true]
  unfold spareCond
  simp only [force_eq, h0, hw, Nat.ble_eq_true_of_le hc, Bool.true_and, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  by_cases hr : ro = 3
  · obtain ⟨j0, j1⟩ := k3 hr
    interval_cases u
    · obtain ⟨a1, a2⟩ := k0 rfl
      refine ⟨?_, .inr ?_⟩
      · rw [Nat.ble_eq_true_of_le a1, Nat.ble_eq_true_of_le a2]; rfl
      · rw [j0 rfl]; rfl
    · refine ⟨Nat.ble_eq_true_of_le (k1 rfl), .inr ?_⟩
      rw [j1 rfl]; rfl
    · refine ⟨?_, .inr ?_⟩ <;> (rw [k2 rfl]; rfl)
  · refine ⟨?_, .inl (beq_ne hr)⟩
    interval_cases u
    · obtain ⟨a1, a2⟩ := k0 rfl
      rw [Nat.ble_eq_true_of_le a1, Nat.ble_eq_true_of_le a2]; rfl
    · exact Nat.ble_eq_true_of_le (k1 rfl)
    · rw [k2 rfl]; rfl

namespace Layout

/-- No donor hits the spare. -/
theorem Good.spare_free (hL : L.Good) {A : R} {u : Vertex R} (hu : u ∈ donors G A) :
    ¬ G.adj u (L.lab A 3) := by
  obtain ⟨j, hj, rfl⟩ := hL.mem_donors_iff.mp hu
  rcases mem_dix.mp hj with ⟨h3, -⟩ | ⟨h2, hj'⟩
  · rw [hL.d_three A h3 j hj 3]; exact fun c => c.1 rfl
  · rw [hL.d_two A h2 j hj 3]
    rintro (c | c)
    · exact absurd c (by decide)
    · have : (3 : Label).val = 3 := rfl
      omega

/-- The number of selected donors, donor by donor. -/
theorem Good.hits_sum (hL : L.Good) (z : Choice R) (A : R) :
    hitsOn G univ z A = ∑ j ∈ L.dix A, bn (decide (Sel z (L.d A j))) := by
  unfold hitsOn
  rw [hL.donors_eq A, filter_image, card_image_of_injOn, card_filter]
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : Sel z (L.d A j) <;> simp [h, bn]
  · intro i hi j hj e
    exact hL.d_row A i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (congrArg Prod.fst e)

end Layout

/-! ### The row of the spare in its star -/

section Row
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-- The number of the label `σ k` of the first row in the star. -/
def place (L : Layout G) (row : ℕ → R) (lab : ℕ → Equiv.Perm Label) : Equiv.Perm Label :=
  (L.σ (row 0)).trans (lab 0).symm

omit [Fintype R] in
theorem lab_place (k : Label) : (row 0, lab 0 (place L row lab k)) = L.lab (row 0) k := by
  simp [place, Layout.lab]

/-- A label of the first row is dead if a selection outside the star hits it. -/
theorem Realizes.dead_of (h : Realizes G D x S row lab) (h0 : 0 < S.n) {a : Label} {w : Vertex R}
    (hw : w.1 ∉ D)
    (e : G.adj (row 0, lab 0 a) w) {y : Choice ↥D} (hs : Sel (glue D x y) w) :
      tb S.P a.val = false := by
  rw [Bool.eq_false_iff]
  intro c
  have := (h.alive 0 h0 a).mp (by simpa using c) ⟨w.1, mem_compl.mpr hw⟩
  unfold Sel at hs
  rw [glue, dite_eq_right hw] at hs
  rw [hs] at this
  exact this e

/-- It survives if no neighbour outside the star is selected. -/
theorem Realizes.alive_of (h : Realizes G D x S row lab) (h0 : 0 < S.n) {a : Label} (y : Choice ↥D)
    (hs : ∀ w, G.adj (row 0, lab 0 a) w → w.1 ∉ D → ¬ Sel (glue D x y) w) :
      tb S.P a.val = true := by
  have := (h.alive 0 h0 a).mpr fun r e => hs _ e (mem_compl.mp r.2) (by
    unfold Sel; rw [glue, dite_eq_right (mem_compl.mp r.2)])
  simpa using this

/-- No contacts in the star if all neighbours lie outside. -/
theorem Realizes.pop_zero (h : Realizes G D x S row lab) (h0 : 0 < S.n) {a : Label}
    (hs : ∀ w, G.adj (row 0, lab 0 a) w → w.1 ∉ D) : pop (S.nb a.val) = 0 := by
  have := h.pop_nb_le h0 a (k := 0) (by
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun w hw => hs w (mem_nbrs.mp hw))
  simpa using this

/-- At most one contact in the star if some neighbour lies outside, and none if the label is
dead. -/
theorem Realizes.pop_one (h : Realizes G D x S row lab) (h0 : 0 < S.n) {a : Label} {w : Vertex R}
    (e : G.adj (row 0, lab 0 a) w) (hw : w.1 ∉ D) : pop (S.nb a.val) ≤ bn (tb S.P a.val) := by
  cases hP : tb S.P a.val
  · have := h.nb_dead h0 (a := a) (by simpa using hP)
    simp only [mul_zero, zero_add] at this
    rw [this]; exact Nat.le_of_eq rfl
  · have := h.pop_nb_le h0 a (k := 1) (by
      have h2 := nbrs_card (G := G) (row 0, lab 0 a)
      have h3 : (nbrs G (row 0, lab 0 a)).filter (fun w => w.1 ∈ D) ⊆
          (nbrs G (row 0, lab 0 a)).erase w := fun u hu =>
        mem_erase.mpr ⟨fun c => hw (c ▸ (mem_filter.mp hu).2), (mem_filter.mp hu).1⟩
      have h4 := card_le_card h3
      rw [card_erase_of_mem (mem_nbrs.mpr e)] at h4
      omega)
    simpa [bn] using this

omit [Fintype R] in
/-- Sums over the first row in the numbering of the layout. -/
theorem sum_place (f : ℕ → ℕ) : ∑ a : Label, f a.val = f (place L row lab 0).val +
    f (place L row lab 1).val +
    f (place L row lab 2).val + f (place L row lab 3).val := by
  rw [← Equiv.sum_comp (place L row lab), Fin.sum_univ_four]

omit [Fintype R] in
theorem survivors_eq : pop4 (nib S.P 0) = bn (tb S.P (place L row lab 0).val) +
    bn (tb S.P (place L row lab 1).val) +
    bn (tb S.P (place L row lab 2).val) + bn (tb S.P (place L row lab 3).val) := by
  rw [← sum_place (L := L) (row := row) (lab := lab) (fun a => bn (tb S.P a)),
    pop4_nib_eq, card_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_zero, zero_add, bn_eq]

omit [Fintype R] in
theorem contacts_eq {a : Label} (ha : place L row lab 3 = a) : contacts S a.val =
    pop (S.nb (place L row lab 0).val) +
    pop (S.nb (place L row lab 1).val) + pop (S.nb (place L row lab 2).val) := by
  unfold contacts
  rw [sum4_eq,
    sum_place (L := L) (row := row) (lab := lab) (fun w => cond (Nat.beq w a.val) 0 (pop (S.nb w)))]
  have hne : ∀ k, k ≠ 3 → Nat.beq (place L row lab k).val a.val = false := fun k hk =>
    beq_ne fun e =>
    hk ((place L row lab).injective (Fin.ext (e.trans (congrArg Fin.val ha.symm))))
  simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), ha, Nat.beq_refl,
    Bool.cond_true, Bool.cond_false, add_zero]

end Row

section Cond
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-- The conditions of the check hold for the star of a spare; `y` is any filling. -/
theorem Realizes.spareCond (hL : L.Good) (h : Realizes G D x S row lab) (hn : S.n = 3) {a : Label}
    (ha : (row 0, lab 0 a) = L.lab (row 0) 3) (hq : qtype G (row 0) ≠ 0)
      (hin : ∀ w, G.adj (row 0, lab 0 a) w → w.1 ∈ D)
    (hd : ∀ u ∈ donors G (row 0), u.1 ∉ D) (y : Choice ↥D) :
    DegreeTwo.Entropy.spareCond S a.val (min 2 (hitsOn G univ (glue D x y) (row 0)))
      (role G (row 0)) = true := by
  have h0 : 0 < S.n := by omega
  set A := row 0 with hA
  set z := glue D x y with hz
  set p := place L row lab with hp
  have lp : ∀ k, (row 0, lab 0 (p k)) = L.lab A k := fun k => lab_place k
  have p3 : p 3 = a := (lab 0).injective (congrArg Prod.snd ((lp 3).trans ha.symm))
  have mem : ∀ j ∈ L.dix A, (L.d A j).1 ∉ D := fun j hj => hd _ (hL.mem_donors_iff.mpr ⟨j, hj, rfl⟩)
  have clr : clear S 0 = true := by
    unfold clear
    rw [all12_iff]
    intro w hw
    have e : w = 4 * (w / 4) + (⟨w % 4, Nat.mod_lt _ (by norm_num)⟩ : Label).val := by
      simp only; omega
    rw [e]
    exact Nat.ble_eq_true_of_le (h.pop_row_le h0 (show w / 4 < S.n by omega) _ fun c =>
      hd _ c (h.row_mem _ (by omega)))
  have al3 : tb S.P (p 3).val = true := h.alive_of h0 y fun w e hw => absurd (hin w (p3 ▸ e)) hw
  have dead : ∀ k, ∀ j ∈ L.dix A, G.adj (L.d A j) (L.lab A k) → Sel z (L.d A j) →
      tb S.P (p k).val = false := fun k j hj e hs =>
    h.dead_of h0 (mem j hj) (by rw [lp k]; exact G.symm e) hs
  rcases hL.qtype_cases A with h' | h2 | h3
  · exact absurd h' hq
  · -- type 2
    have ro : role G A ≤ 2 := hL.role_le A h2
    obtain ⟨d1, d2⟩ := hL.d_two' h2
    have i1 : 1 ∈ L.dix A := by simp [L.dix_two h2]
    have i2 : 2 ∈ L.dix A := by simp [L.dix_two h2]
    have n0 : ∀ w, G.adj (L.lab A 0) w → w = L.d A 1 ∨ w = L.d A 2 := fun w e =>
      nbr_cases G (G.symm ((d1 0).mpr (.inl rfl))) (G.symm ((d2 0).mpr (.inl rfl)))
        (hL.d_ne i1 i2 (by decide)) e
    have wing : ∀ q ∈ Layout.wings, q.1 ≤ role G A → pop (S.nb (p q.2).val) = 0 := fun q hq hr => by
      obtain ⟨q', hq', hm', -, e2, -⟩ := hL.mate A q hq ⟨h2, hr⟩
      have i : q.1 ∈ L.dix A := by
        rcases Layout.wings_cases hq with rfl | rfl
        · exact i1
        · exact i2
      have hdon : L.lab A q.2 ∈ donors G (L.d A q.1).1 := hL.mem_donors_iff.mpr ⟨q'.1, by
        rcases Layout.wings_cases hq' with rfl | rfl <;>
          simp [L.dix_two (show qtype G (L.d A q.1).1 = 2 from hm'.1)], e2⟩
      obtain ⟨c, c', hcc, g1, g2⟩ := exists_two_of_mem_donors hdon
      refine h.pop_zero h0 fun w e => ?_
      rw [lp] at e
      rcases nbr_cases G g1 g2 (fun c => hcc (congrArg Prod.snd c)) e with rfl | rfl
        <;> exact mem _ i
    have key :=
      spare_two (fun k => tb S.P (p k).val) (fun k => pop (S.nb (p k).val))
      (decide (Sel z (L.d A 1)))
      (decide (Sel z (L.d A 2))) (role G A) ro al3 (by
        by_cases s1 : Sel z (L.d A 1)
        · simp only [dead 0 1 i1 ((d1 0).mpr (.inl rfl)) s1, s1, decide_true, Bool.not_true,
            Bool.false_and]
        · by_cases s2 : Sel z (L.d A 2)
          · simp only [dead 0 2 i2 ((d2 0).mpr (.inl rfl)) s2, s2, decide_true, Bool.not_true,
              Bool.and_false]
          · simp only [s1, s2, decide_false, Bool.not_false, Bool.and_self]
            refine h.alive_of h0 y fun w e _ => ?_
            rw [lp] at e
            rcases n0 w e with rfl | rfl
            · exact s1
            · exact s2)
      (fun s => dead 1 1 i1 ((d1 1).mpr (.inr rfl)) (of_decide_eq_true s))
      (fun s => dead 2 2 i2 ((d2 2).mpr (.inr rfl)) (of_decide_eq_true s))
      (h.pop_zero h0 fun w e => by
        rw [lp] at e
        rcases n0 w e with rfl | rfl
        · exact mem 1 i1
        · exact mem 2 i2)
      (h.pop_one h0 (by rw [lp]; exact G.symm ((d1 1).mpr (.inr rfl))) (mem 1 i1))
      (h.pop_one h0 (by rw [lp]; exact G.symm ((d2 2).mpr (.inr rfl))) (mem 2 i2))
      (wing (1, 1) (by simp [Layout.wings])) (wing (2, 2) (by simp [Layout.wings]))
    have hh : hitsOn G univ z A = bn (decide (Sel z (L.d A 1))) +
        bn (decide (Sel z (L.d A 2))) := by
      rw [hL.hits_sum, L.dix_two h2, sum_pair (by decide)]
    dsimp only at key
    rw [← hh, ← survivors_eq, ← contacts_eq p3] at key
    obtain ⟨k0, k1, k2, k3⟩ := key
    refine spareCond_of clr (fun w hw => ?_) (min_le_left _ _) k0 k1 k2 k3 fun c =>
      absurd c (by omega)
    obtain ⟨k, rfl⟩ := p.surjective w
    have b1 : ∀ b, bn b ≤ 1 := by decide
    fin_cases k
    · exact (h.pop_one h0 (by rw [lp]; exact G.symm ((d1 0).mpr (.inl rfl))) (mem 1 i1)).trans
        (b1 _)
    · exact (h.pop_one h0 (by rw [lp]; exact G.symm ((d1 1).mpr (.inr rfl))) (mem 1 i1)).trans
        (b1 _)
    · exact (h.pop_one h0 (by rw [lp]; exact G.symm ((d2 2).mpr (.inr rfl))) (mem 2 i2)).trans
        (b1 _)
    · exact absurd (congrArg Fin.val p3) hw
  · -- type 3
    have ro : role G A = 3 := ite_eq_left h3
    have i : ∀ j, j = 1 ∨ j = 2 ∨ j = 3 → j ∈ L.dix A := fun j hj =>
      Layout.mem_dix.mpr (.inl ⟨h3, hj⟩)
    have adj : ∀ j, (j = 1 ∨ j = 2 ∨ j = 3) → ∀ k : Label, k ≠ 3 → k.val + 1 ≠ j →
        G.adj (L.d A j) (L.lab A k) :=
      fun j hj k h1 h2 => (hL.d_three A h3 j (i j hj) k).mpr ⟨h1, h2⟩
    -- a core label with the two donors that hit it
    have core : ∀ (k : Label) (j j' : ℕ), (j = 1 ∨ j = 2 ∨ j = 3) → (j' = 1 ∨ j' = 2 ∨ j' = 3) →
        j ≠ j' → k ≠ 3 → k.val + 1 ≠ j →
        k.val + 1 ≠ j' →
          tb S.P (p k).val = (!decide (Sel z (L.d A j)) && !decide (Sel z (L.d A j'))) ∧
          pop (S.nb (p k).val) = 0 := by
      intro k j j' hj hj' hne hk e1 e2
      have a1 := adj j hj k hk e1
      have a2 := adj j' hj' k hk e2
      have nn : ∀ w, G.adj (L.lab A k) w → w = L.d A j ∨ w = L.d A j' := fun w e =>
        nbr_cases G (G.symm a1) (G.symm a2) (hL.d_ne (i j hj) (i j' hj') hne) e
      constructor
      · by_cases s1 : Sel z (L.d A j)
        · simp only [dead k j (i j hj) a1 s1, s1, decide_true, Bool.not_true, Bool.false_and]
        · by_cases s2 : Sel z (L.d A j')
          · simp only [dead k j' (i j' hj') a2 s2, s2, decide_true, Bool.not_true, Bool.and_false]
          · simp only [s1, s2, decide_false, Bool.not_false, Bool.and_self]
            refine h.alive_of h0 y fun w e _ => ?_
            rw [lp] at e
            rcases nn w e with rfl | rfl
            · exact s1
            · exact s2
      · refine h.pop_zero h0 fun w e => ?_
        rw [lp] at e
        rcases nn w e with rfl | rfl
        · exact mem _ (i j hj)
        · exact mem _ (i j' hj')
    obtain ⟨c0, f0⟩ :=
      core 0 2 3 (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c1, f1⟩ :=
      core 1 1 3 (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c2, f2⟩ :=
      core 2 1 2 (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
    have key := spare_three (fun k => tb S.P (p k).val) _ _ _ al3 c0 c1 c2
    have hh : hitsOn G univ z A = bn (decide (Sel z (L.d A 1))) + bn (decide (Sel z (L.d A 2))) +
        bn (decide (Sel z (L.d A 3))) := by
      rw [hL.hits_sum, L.dix_three h3, sum_insert (by decide), sum_pair (by decide), add_assoc]
    dsimp only at key
    rw [← hh, ← survivors_eq] at key
    obtain ⟨k0, k1, k2⟩ := key
    have hc : contacts S a.val = 0 := by rw [contacts_eq p3, f0, f1, f2]
    refine spareCond_of clr (fun w hw => ?_) (min_le_left _ _) (fun e => by rw [hc, k0 e]; omega)
      (fun e => (k1 e).le) k2
      (by rw [hc]; exact Nat.zero_le _) fun _ => ⟨k0, k1⟩
    obtain ⟨k, rfl⟩ := p.surjective w
    fin_cases k
    · exact f0.le.trans (Nat.zero_le _)
    · exact f1.le.trans (Nat.zero_le _)
    · exact f2.le.trans (Nat.zero_le _)
    · exact absurd (congrArg Fin.val p3) hw

end Cond

/-- The score of the spare of a row with donors. -/
theorem Layout.Good.score_spare (hL : L.Good) {A : R} (hq : qtype G A ≠ 0) (z : Choice R) :
    L.score z (L.lab A 3) =
    ((if Sel z (L.lab A 3) then L.atomSum (L.lab A 3) z else 0) + L.moveSum (L.lab A 3) z -
      RR * (L.baseCh z (L.lab A 3) + L.twiceCh z (L.lab A 3) + L.edgeCh z (L.lab A 3) +
        L.dummyCh z (L.lab A 3) +
        L.triCh z (L.lab A 3))) - RR * L.extraAt z A := by
  have e : (univ.filter fun B => qtype G B = 2 ∧ role G B = 1 ∧ L.br B = L.lab A 3) = ∅ :=
    filter_eq_empty_iff.mpr fun B _ ⟨h1, h2, h3⟩ =>
      hq (by have := (hL.bridge B h1 h2).2.2.1; rwa [h3] at this)
  have e2 : L.linkCh z (L.lab A 3) = L.extraAt z A := by
    unfold Layout.linkCh
    rw [e, sum_empty, add_zero, ite_eq_left ⟨hq, rfl⟩, sum_eq_zero, add_zero]
    · rfl
    · intro p hp
      refine ite_eq_right fun c => ?_
      have := L.lab_cancel c.2.2
      rcases Layout.wings_cases hp with rfl | rfl <;> exact absurd this (by decide)
  have e3 : L.ownCh z (L.lab A 3) = 0 := ite_eq_right hq
  unfold Layout.score Layout.rootCh
  rw [e, sum_empty, e2, e3]
  ring

/-- The inequality for the spare of a row with donors. -/
theorem one_spare (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R}
    (hv : L.hub (L.lab A 3) = none) (hq : qtype G A ≠ 0) :
    GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x (L.lab A 3) := by
  have main :=
    sum_legal_le_of_fiber (G := G) (D := insert (L.lab A 3).1 (L.star (L.lab A 3))) (d := 1)
    (f := fun z => L.score z (L.lab A 3)) fun x hne => by
    obtain ⟨y0, hy0⟩ := hne
    have hx := outLegal_of_mem_fiber hy0
    obtain ⟨S, a, row, lab, hn, h, ev, hck⟩ := exists_star hC hL hv x ⟨y0, hy0⟩
    obtain rfl : A = row 0 := congrArg Prod.fst ev
    have h0 : 0 < S.n := by omega
    have hd : ∀ u ∈ donors G (row 0), u.1 ∉ insert (L.lab (row 0) 3).1 (L.star (L.lab (row 0) 3)) :=
      fun u hu c => by
      rcases mem_insert.mp c with c | c
      · obtain ⟨_, _, _, e, _⟩ := exists_two_of_mem_donors hu
        exact G.cross e c
      · exact hL.donor_not_star hv hu (hL.spare_free hu) c
    have hin : ∀ w, G.adj (row 0, lab 0 a) w →
        w.1 ∈ insert (L.lab (row 0) 3).1 (L.star (L.lab (row 0) 3)) := fun w e =>
      mem_insert_of_mem (hL.adj_star (by rw [ev]; exact e))
    have cond := h.spareCond hL hn ev.symm hq hin hd y0
    set u := min 2 (hitsOn G univ (glue _ x y0) (row 0)) with hu
    have hu2 : u ≤ 2 := min_le_left _ _
    have hro : role G (row 0) < 4 := by
      rcases hL.qtype_cases (row 0) with e | e | e
      · exact absurd e hq
      · have := hL.role_le _ e; omega
      · rw [role, ite_eq_left e]; norm_num
    have hits : ∀ y, min 2 (hitsOn G univ (glue _ x y) (row 0)) = u := fun y => by
      rw [hu, hits_const hd y y0]
    have hH : h.HitsMatch 0 (some (u, 0)) := ⟨hq, fun y _ => by
      have : pop (Nat.land (h.enc y) 0) = 0 := by rw [land_eq, Nat.and_zero]; rfl
      rw [hits, this, add_zero, min_eq_right hu2]⟩
    have hnet :=
      h.rootNet_eq hL hx h0 a (by rw [← ev]; rfl) hH (h.slotsMatch_one hL hn a (by rw [← ev]; rfl)
      (by rw [← ev]; exact not_quiet hv) fun j _ w1 w2 a1 a2 e1 e2 =>
        hL.single_one (by rw [← ev]; exact hv) a1 a2 (e1.trans e2.symm))
    simp only [mul_zero, zero_add] at hnet
    have hs : checkSpare atomQ S S.fills a.val u = true := by
      unfold checkRoot at hck
      simp only [forceP_eq, Bool.and_eq_true] at hck
      obtain ⟨-, c0, c1, c2, -⟩ := hck
      interval_cases u
      · exact c0
      · exact c1
      · exact c2
    have hok := checkSpare_spec hs hro cond
    have hsp : spareNet S.fills a.val u (role G (row 0)) =
        RR * ∑ y ∈ fiber G (insert (L.lab (row 0) 3).1 (L.star (L.lab (row 0) 3))) x,
          L.extraAt (glue _ x y) (row 0) := by
      unfold spareNet
      congr 1
      symm
      refine h.sum_fiber_eq_sumF hx (fun z => L.extraAt z (row 0)) _ fun y hy => ?_
      have ea := h.st_eq_stat hy h0 a
      simp only [mul_zero, zero_add] at ea
      unfold Layout.extraAt
      rw [h.pop4_freeMask hy h0, ea, hits, show stat G (glue _ x y) (L.lab (row 0) 3) =
        _ from congrArg (stat G _) ev]
    rw [h.card_fiber_eq_length hx]
    refine (okNet_iff.mp hok).trans_eq ?_
    congr 1
    rw [hnet, hsp, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by rw [hL.score_spare hq, ← ev]
  simpa using main

end DegreeTwo.Entropy
