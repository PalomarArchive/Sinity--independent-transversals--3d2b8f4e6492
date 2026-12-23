module

public import DegreeTwo.Count12.CreditOne
public import DegreeTwo.Count12.ClassRows

@[expose] public section

/-!
# The families I, II, III of credits in a layout

`class_credit_one`: for the class of a vacant row `A` and a family `i < 9`,
`∑ (λ R + ∑ credits) ≥ 0` over the class. The targets are, in every *exposed* row `B` of `U` (its
chosen label is the only chosen neighbour of some label of `A`), the unselected labels except the
one meeting the same label of `A` as the chosen label (`tgOne`); family III keeps only the rows
whose targets cannot be donors (`zOf = 0`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The targets of the exposed rows `B` of `U` with `keep B`. -/
def tgOne (lay : Layout G) (X0 : PT R) (A : R) (keep : R → Prop) : Finset (Vertex R) :=
  Finset.univ.filter fun t => t.1 ∈ Uset lay X0 A ∧ keep t.1 ∧
    soleAt G X0 A (t.1, cur X0 t.1) ∧ t.2 ≠ cur X0 t.1 ∧
    ¬ ∃ a, G.adj (A, a) t ∧ G.adj (A, a) (t.1, cur X0 t.1)

/-- In a row `B` of `U`, the free and the singly blocked targets are counted by the report:
`b - 1` and `2 (4 - b) - h`, corrected by the excluded label if `A` sends a donor to `B`. -/
theorem row_targets (lay : Layout G) {X0 X : PT R} (_hX0 : PLegal G X0) {A : R} (hA : X0 A = none)
    (hX : X ∈ cls G X0 A (Vset lay X0 A)) {B : R} (hB : B ∈ Uset lay X0 A) :
    (((Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, cur X0 B)) ∧
          (hitters G X B y).card = 0).card : ℤ) =
        ((freeAt G X B).card : ℤ) - 1 -
          (if sendsTo G A B then (availCnt G X A B : ℤ) - 1 else 0)) ∧
      (((Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, cur X0 B)) ∧
          (hitters G X B y).card = 1).card : ℤ) =
        2 * (4 - ((freeAt G X B).card : ℤ)) - (hitsOn G X B : ℤ) -
          (if sendsTo G A B then 2 - (availCnt G X A B : ℤ) else 0)) := by
  have hXl : PLegal G X := (mem_cls.mp hX).1
  have hXA : X A = none := vacant_cls lay hA hX
  have hXB : X B = some (cur X0 B) := (cur_cls lay hX hB).2
  have hBA : B ∉ lay.blk A := ((mem_Uset lay).mp hB).1
  obtain ⟨a1, ha1⟩ : ∃ a, G.adj (A, a) (B, cur X0 B) := by
    obtain ⟨-, y, hy, a, ha⟩ := (mem_Uset lay).mp hB
    exact ⟨a, by rw [cur_spec hy]; exact ha⟩
  generalize cur X0 B = x at hXB ha1 ⊢
  have hx0 : (hitters G X B x).card = 0 := by
    rw [Finset.card_eq_zero, ← mem_freeAt_iff_hitters, mem_freeAt]
    intro j b hj hadj
    exact hXl B j x b hXB hj hadj
  have hxF : x ∈ freeAt G X B := by
    rw [mem_freeAt_iff_hitters, ← Finset.card_eq_zero]; exact hx0
  have hF4 : (freeAt G X B).card ≤ 4 := by
    simpa using Finset.card_le_univ (freeAt G X B)
  have hFpos := Finset.card_pos.mpr ⟨x, hxF⟩
  have hFe := Finset.card_erase_of_mem hxF
  have hsc := singly_card G X B
  by_cases hs : sendsTo G A B
  · obtain ⟨a0, ha0⟩ := hs
    obtain ⟨y1, y2, hlt, h1, h2, -⟩ := DegreeTwo.donor_hits ha0
    have hne : y1 ≠ y2 := ne_of_lt hlt
    have hsub : ({(a0, y1), (a0, y2)} : Finset (Label × Label)) ⊆ DegreeTwo.link G A B := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [DegreeTwo.mem_link]
      rcases hp with rfl | rfl
      · exact h1
      · exact h2
    have hcard2 : ({(a0, y1), (a0, y2)} : Finset (Label × Label)).card = 2 :=
      Finset.card_pair (fun h => hne (congrArg Prod.snd h))
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; exact lay.link_card_le hBA)
    have hN : ∀ a y, G.adj (A, a) (B, y) → a = a0 ∧ (y = y1 ∨ y = y2) := by
      intro a y h
      have hm : (a, y) ∈ DegreeTwo.link G A B := by rw [DegreeTwo.mem_link]; exact h
      rw [← heq, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨ha, hy⟩ | ⟨ha, hy⟩
      · exact ⟨ha, Or.inl hy⟩
      · exact ⟨ha, Or.inr hy⟩
    have ha10 : a1 = a0 := (hN a1 x ha1).1
    rw [ha10] at ha1
    clear ha10 a1
    obtain ⟨y', hy'x, hpair, hA'⟩ : ∃ y', y' ≠ x ∧ (∀ y, (y = y1 ∨ y = y2) ↔ (y = x ∨ y = y')) ∧
        G.adj (A, a0) (B, y') := by
      rcases (hN a0 x ha1).2 with h | h
      · subst h; exact ⟨y2, hne.symm, fun y => Iff.rfl, h2⟩
      · subst h; exact ⟨y1, hne, fun y => Or.comm, h1⟩
    have hE' : ∀ y, y ≠ x → ((∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x)) ↔ y = y') := by
      intro y hyx
      constructor
      · rintro ⟨a, h, -⟩
        rcases (hpair y).mp (hN a y h).2 with h' | h'
        · exact absurd h' hyx
        · exact h'
      · rintro rfl
        exact ⟨a0, hA', ha1⟩
    have havail : ∀ y, (∃ a, G.adj (A, a) (B, y)) ↔ (y = x ∨ y = y') := by
      intro y
      constructor
      · rintro ⟨a, h⟩; exact (hpair y).mp (hN a y h).2
      · rintro (rfl | rfl)
        · exact ⟨a0, ha1⟩
        · exact ⟨a0, hA'⟩
    have hy'le : (hitters G X B y').card ≤ 1 := by
      have hsub' : hitters G X B y' ⊆
          (Finset.univ.filter fun v => G.adj (B, y') v).erase (A, a0) := by
        intro v hv
        rw [hitters, Finset.mem_filter] at hv
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨?_, Finset.mem_univ _, hv.2.2⟩
        rintro rfl
        have h' : X A = some a0 := hv.2.1
        rw [hXA] at h'
        cases h'
      have hc1 := Finset.card_erase_of_mem (show (A, a0) ∈
          Finset.univ.filter (fun v => G.adj (B, y') v) from by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, G.symm hA'⟩)
      have hc2 := OneRow.card_adj_le G (B, y')
      have := Finset.card_le_card hsub'
      omega
    rw [ite_eq_left ⟨a0, ha0⟩, ite_eq_left ⟨a0, ha0⟩]
    by_cases hyF : (hitters G X B y').card = 0
    · have hy'F : y' ∈ freeAt G X B := by
        rw [mem_freeAt_iff_hitters, ← Finset.card_eq_zero]; exact hyF
      have hav : (freeAt G X B).filter (fun y => ∃ a, G.adj (A, a) (B, y)) = {x, y'} := by
        ext y
        rw [Finset.mem_filter, havail, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro (rfl | rfl)
          · exact ⟨hxF, Or.inl rfl⟩
          · exact ⟨hy'F, Or.inr rfl⟩
      have hav2 : availCnt G X A B = 2 := by
        rw [availCnt, hav, Finset.card_pair hy'x.symm]
      have e0 : (Finset.univ.filter fun y : Label => y ≠ x ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x)) ∧
          (hitters G X B y).card = 0) = ((freeAt G X B).erase x).erase y' := by
        ext y
        rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, freeAt_eq_card',
          Finset.mem_filter]
        constructor
        · rintro ⟨-, hyx, hnE, h⟩
          exact ⟨fun h' => hnE ((hE' y hyx).mpr h'), hyx, Finset.mem_univ _, h⟩
        · rintro ⟨hyy', hyx, -, h⟩
          exact ⟨Finset.mem_univ _, hyx, fun h' => hyy' ((hE' y hyx).mp h'), h⟩
      have e1 : (Finset.univ.filter fun y : Label => y ≠ x ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x)) ∧
          (hitters G X B y).card = 1) = singly G X B := by
        ext y
        rw [Finset.mem_filter, singly, Finset.mem_filter]
        constructor
        · rintro ⟨-, -, -, h⟩; exact ⟨Finset.mem_univ _, h⟩
        · rintro ⟨-, h⟩
          have hyx : y ≠ x := by rintro rfl; omega
          have hyy' : y ≠ y' := by rintro rfl; omega
          exact ⟨Finset.mem_univ _, hyx, fun h' => hyy' ((hE' y hyx).mp h'), h⟩
      have hm : y' ∈ (freeAt G X B).erase x := Finset.mem_erase.mpr ⟨hy'x, hy'F⟩
      have hc := Finset.card_erase_of_mem hm
      have hp2 := Finset.card_pos.mpr ⟨y', hm⟩
      rw [e0, e1, hav2]
      constructor <;> push_cast <;> omega
    · have hy1 : (hitters G X B y').card = 1 := by omega
      have hy'F : y' ∉ freeAt G X B := by
        rw [mem_freeAt_iff_hitters, ← Finset.card_eq_zero]; exact hyF
      have hav : (freeAt G X B).filter (fun y => ∃ a, G.adj (A, a) (B, y)) = {x} := by
        ext y
        rw [Finset.mem_filter, havail, Finset.mem_singleton]
        constructor
        · rintro ⟨hyF', rfl | rfl⟩
          · rfl
          · exact absurd hyF' hy'F
        · rintro rfl
          exact ⟨hxF, Or.inl rfl⟩
      have hav1 : availCnt G X A B = 1 := by
        rw [availCnt, hav, Finset.card_singleton]
      have e0 : (Finset.univ.filter fun y : Label => y ≠ x ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x)) ∧
          (hitters G X B y).card = 0) = (freeAt G X B).erase x := by
        ext y
        rw [Finset.mem_filter, Finset.mem_erase, freeAt_eq_card', Finset.mem_filter]
        constructor
        · rintro ⟨-, hyx, -, h⟩
          exact ⟨hyx, Finset.mem_univ _, h⟩
        · rintro ⟨hyx, -, h⟩
          have hyy' : y ≠ y' := by rintro rfl; omega
          exact ⟨Finset.mem_univ _, hyx, fun h' => hyy' ((hE' y hyx).mp h'), h⟩
      have e1 : (Finset.univ.filter fun y : Label => y ≠ x ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x)) ∧
          (hitters G X B y).card = 1) = (singly G X B).erase y' := by
        ext y
        rw [Finset.mem_filter, Finset.mem_erase, singly, Finset.mem_filter]
        constructor
        · rintro ⟨-, hyx, hnE, h⟩
          exact ⟨fun h' => hnE ((hE' y hyx).mpr h'), Finset.mem_univ _, h⟩
        · rintro ⟨hyy', -, h⟩
          have hyx : y ≠ x := by rintro rfl; omega
          exact ⟨Finset.mem_univ _, hyx, fun h' => hyy' ((hE' y hyx).mp h'), h⟩
      have hm : y' ∈ singly G X B := by
        rw [singly, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hy1⟩
      have hc := Finset.card_erase_of_mem hm
      have hp2 := Finset.card_pos.mpr ⟨y', hm⟩
      rw [e0, e1, hav1]
      constructor <;> push_cast <;> omega
  · have hE : ∀ y, y ≠ x → ¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x) := by
      rintro y hyx ⟨a, h1, h2⟩
      exact hs ⟨a, DegreeTwo.mem_donors_of_two hyx h1 h2⟩
    have e0 : (Finset.univ.filter fun y : Label => y ≠ x ∧
        (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x)) ∧
        (hitters G X B y).card = 0) = (freeAt G X B).erase x := by
      ext y
      rw [Finset.mem_filter, Finset.mem_erase, freeAt_eq_card', Finset.mem_filter]
      constructor
      · rintro ⟨-, hyx, -, h⟩; exact ⟨hyx, Finset.mem_univ _, h⟩
      · rintro ⟨hyx, -, h⟩; exact ⟨Finset.mem_univ _, hyx, hE y hyx, h⟩
    have e1 : (Finset.univ.filter fun y : Label => y ≠ x ∧
        (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, x)) ∧
        (hitters G X B y).card = 1) = singly G X B := by
      ext y
      rw [Finset.mem_filter, singly, Finset.mem_filter]
      constructor
      · rintro ⟨-, -, -, h⟩; exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨-, h⟩
        have hyx : y ≠ x := by rintro rfl; omega
        exact ⟨Finset.mem_univ _, hyx, hE y hyx, h⟩
    rw [e0, e1, ite_eq_right hs, ite_eq_right hs]
    constructor <;> omega

/-- The targets of a row of `U` that are donors number at most `zOf`. -/
theorem row_donors (lay : Layout G) (hone : OneDonor G) {X0 : PT R} {A B : R}
    (hB : B ∈ Uset lay X0 A) :
    (((Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧ y ∈ donorLab G B).card : ℤ)) ≤
      zOf (lay.q B) (meetCnt G A (B, cur X0 B)) := by
  have hBA : B ∉ lay.blk A := ((mem_Uset lay).mp hB).1
  have hm1 : 1 ≤ meetCnt G A (B, cur X0 B) := by
    obtain ⟨-, y, hy, a, ha⟩ := (mem_Uset lay).mp hB
    have hmem : a ∈ Finset.univ.filter fun a : Label => G.adj (A, a) (B, cur X0 B) := by
      rw [Finset.mem_filter, cur_spec hy]; exact ⟨Finset.mem_univ _, ha⟩
    exact Finset.card_pos.mpr ⟨a, hmem⟩
  have hm2 := meetCnt_le G A (B, cur X0 B)
  have hsub : (Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧ y ∈ donorLab G B) ⊆
      donorLab G B := fun y hy => (Finset.mem_filter.mp hy).2.2
  rcases (by omega : meetCnt G A (B, cur X0 B) = 1 ∨ meetCnt G A (B, cur X0 B) = 2) with h | h
  · rw [h]
    have hz : zOf (lay.q B) 1 = zOf (lay.q B) 0 := by simp [zOf]
    rw [hz]
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (donorLab_card lay hone B)
  · have hd := donor_double lay hone hBA h
    have he : (Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧ y ∈ donorLab G B) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro y - ⟨hyx, hy⟩
      exact hyx (Finset.mem_singleton.mp (hd hy))
    rw [h, he]
    simp [zOf]

/-- Counting targets by rows. -/
private theorem tg_count (lay : Layout G) (X0 : PT R) (A : R) (keep : R → Prop)
    [DecidablePred keep] (Q : R → Label → Prop) [∀ B y, Decidable (Q B y)] :
    ((tgOne lay X0 A keep).filter fun t => Q t.1 t.2).card =
      ∑ B ∈ Uset lay X0 A, if keep B ∧ soleAt G X0 A (B, cur X0 B) then
        (Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, cur X0 B)) ∧ Q B y).card
      else 0 := by
  rw [tgOne, Finset.filter_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine (Finset.sum_subset (Finset.subset_univ (Uset lay X0 A)) ?_).symm.trans ?_
  · intro B _ hB
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h1
    · exact (hB h1.1.1).elim
    · rfl
  · refine Finset.sum_congr rfl fun B hB => ?_
    by_cases h : keep B ∧ soleAt G X0 A (B, cur X0 B)
    · rw [ite_eq_left h, Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 ⟨h1.1.2.2.2.1, h1.1.2.2.2.2, h1.2⟩).elim
      · exact (h1 ⟨⟨hB, h.1, h.2, h2.1, h2.2.1⟩, h2.2.2⟩).elim
      · rfl
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with h1
      · exact (h ⟨h1.1.2.1, h1.1.2.2.1⟩).elim
      · rfl

/-- The targets that are donors, by rows. -/
private theorem donorT_le (lay : Layout G) (hone : OneDonor G) (X0 : PT R) (A : R)
    (keep : R → Prop) [DecidablePred keep] :
    ((donorT G (Vset lay X0 A) (tgOne lay X0 A keep)).card : ℤ) ≤
      ∑ B ∈ Uset lay X0 A, if keep B ∧ soleAt G X0 A (B, cur X0 B) then
        zOf (lay.q B) (meetCnt G A (B, cur X0 B)) else 0 := by
  have h1 : donorT G (Vset lay X0 A) (tgOne lay X0 A keep) ⊆
      (tgOne lay X0 A keep).filter fun t => t.2 ∈ donorLab G t.1 := by
    intro t ht
    rw [donorT, Finset.mem_filter] at ht
    obtain ⟨htT, C, -, y, y', hne, h1, h2⟩ := ht
    rw [Finset.mem_filter]
    refine ⟨htT, ?_⟩
    rw [donorLab, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, C, DegreeTwo.mem_donors_of_two hne h1 h2⟩
  calc ((donorT G (Vset lay X0 A) (tgOne lay X0 A keep)).card : ℤ)
      ≤ (((tgOne lay X0 A keep).filter fun t => t.2 ∈ donorLab G t.1).card : ℤ) := by
        exact_mod_cast Finset.card_le_card h1
    _ = ∑ B ∈ Uset lay X0 A, if keep B ∧ soleAt G X0 A (B, cur X0 B) then
        (((Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, cur X0 B)) ∧
            y ∈ donorLab G B).card : ℕ) : ℤ) else 0 := by
        rw [tg_count lay X0 A keep (fun B y => y ∈ donorLab G B)]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun B hB => ?_
        by_cases h : keep B ∧ soleAt G X0 A (B, cur X0 B)
        · rw [ite_eq_left h, ite_eq_left h]
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (row_donors lay hone hB)
          intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, hy.2.1, hy.2.2.2⟩
        · simp only [ite_eq_right h, le_refl]

/-- `creditU` of the families I, II, III with the conditions as propositions. -/
private theorem creditU_fam {i : ℕ} (hi : i < 9) (ch : ℕ) (s cp : Prop) [Decidable s]
    [Decidable cp] (ct b av dq opp : ℕ) :
    creditU i ch (decide s) (decide cp) ct b av dq opp =
      if s ∧ (i < 6 ∨ zOf dq ch = 0) then
        2 * ((b : ℤ) - 1 - (if cp then (av : ℤ) - 1 else 0)) -
          ((i % 3 + 1 : ℕ) : ℤ) * (2 * (4 - (b : ℤ)) - opp - (if cp then 2 - (av : ℤ) else 0)) +
          (if 3 ≤ i ∧ i < 6 then zOf dq ch else 0)
      else 0 := by
  unfold creditU
  rw [ite_eq_left hi]
  by_cases hs : s <;> by_cases h6 : i < 6 <;> by_cases hz : zOf dq ch = 0 <;>
    by_cases h3 : 3 ≤ i <;> by_cases hc : cp <;> simp [hs, h6, hz, h3, hc]

/-- The credit of a row of `U`, read with the data of `X0` where they are constant. -/
private def cU (lay : Layout G) (i : ℕ) (X0 X : PT R) (A B : R) : ℤ :=
  creditU i (meetCnt G A (B, cur X0 B)) (decide (soleAt G X0 A (B, cur X0 B)))
    (decide (sendsTo G A B)) (DegreeTwo.link G A B).card (freeAt G X B).card (availCnt G X A B)
    (lay.q B) (hitsOn G X B)

private theorem cU_eq (lay : Layout G) {X0 X : PT R} (hX0 : PLegal G X0) {A : R}
    (hA : X0 A = none) (hX : X ∈ cls G X0 A (Vset lay X0 A)) {B : R} (hB : B ∈ Uset lay X0 A)
    {i : ℕ} (hi : i < 9) :
    cU lay i X0 X A B =
      if soleAt G X0 A (B, cur X0 B) ∧ (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)
      then
        2 * (((Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, cur X0 B)) ∧
          (hitters G X B y).card = 0).card : ℕ) : ℤ) -
        ((i % 3 + 1 : ℕ) : ℤ) * (((Finset.univ.filter fun y : Label => y ≠ cur X0 B ∧
          (¬ ∃ a, G.adj (A, a) (B, y) ∧ G.adj (A, a) (B, cur X0 B)) ∧
          (hitters G X B y).card = 1).card : ℕ) : ℤ) +
        (if 3 ≤ i ∧ i < 6 then zOf (lay.q B) (meetCnt G A (B, cur X0 B)) else 0)
      else 0 := by
  obtain ⟨h0, h1⟩ := row_targets lay hX0 hA hX hB
  rw [cU, creditU_fam hi, h0, h1]

/-- **Families I, II, III.** -/
theorem class_credit_one (lay : Layout G) (hone : OneDonor G) {X0 : PT R} (hX0 : PLegal G X0)
    {A : R} (hA : X0 A = none) (i : ℕ) (hi : i < 9) :
    0 ≤ ∑ X ∈ cls G X0 A (Vset lay X0 A), (lamOf i * roomAt lay X A +
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk A), credAt lay i X A j) := by
  have hV : VOK G X0 A (Vset lay X0 A) := vset_ok lay hA
  have hUV : ∀ B ∈ Uset lay X0 A, B ∉ Vset lay X0 A := by
    intro B hB hBV
    obtain ⟨-, y, hy, a, ha⟩ := (mem_Uset lay).mp hB
    obtain ⟨-, y', hy', hn⟩ := (mem_Vset lay).mp hBV
    have hyy : y = y' := Option.some.inj (hy.symm.trans hy')
    subst hyy
    exact hn a ha
  have hUA : ∀ B ∈ Uset lay X0 A, B ≠ A := by
    intro B hB hBA
    obtain ⟨-, y, hy, -⟩ := (mem_Uset lay).mp hB
    rw [hBA, hA] at hy
    cases hy
  have hTg : ∀ keep, ∀ t ∈ tgOne lay X0 A keep, t.1 ∈ Uset lay X0 A := by
    intro keep t ht
    rw [tgOne, Finset.mem_filter] at ht
    exact ht.2.1
  have hT : ∀ keep, ∀ t ∈ tgOne lay X0 A keep, t.1 ∉ Vset lay X0 A :=
    fun keep t ht => hUV _ (hTg keep t ht)
  have hR : ∀ keep,
      (fixedHits G X0 (Vset lay X0 A) (tgOne lay X0 A keep) : ℤ) ≤ roomAt lay X0 A :=
    fun keep => fixedHits_le_room lay hX0 hA _ fun t ht => hUA _ (hTg keep t ht)
  have hsplit : ∀ X ∈ cls G X0 A (Vset lay X0 A),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ lay.blk A), credAt lay i X A j =
        ∑ B ∈ Uset lay X0 A, cU lay i X0 X A B +
          ∑ C ∈ Vset lay X0 A, creditV i ((alt G A X C).card : ℤ)
            (if lay.q C = 0 then 0 else 1) := by
    intro X hX
    rw [out_split lay X A (credAt lay i X A) (fun B hB => by simp only [credAt, hB]),
      uset_cls lay hX, vset_cls lay hX]
    congr 1
    · refine Finset.sum_congr rfl fun B hB => ?_
      have hB' : B ∈ Uset lay X A := by rw [uset_cls lay hX]; exact hB
      have hc : cur X B = cur X0 B := cur_spec (cur_cls lay hX hB).2
      rw [cred_U lay hB' i, hc, cU]
      congr 1
      exact decide_eq_decide.mpr (sole_cls lay hX _)
    · refine Finset.sum_congr rfl fun C hC => ?_
      have hC' : C ∈ Vset lay X A := by rw [vset_cls lay hX]; exact hC
      rw [cred_V lay hC' i]
  have hlam : lamOf i = ((i % 3 + 1 : ℕ) : ℤ) := by
    rw [lamOf, Nat.cast_add, Nat.cast_one]
  rcases (by omega : i < 3 ∨ (3 ≤ i ∧ i < 6) ∨ 6 ≤ i) with h3 | ⟨h3, h6⟩ | h6
  · -- family I
    refine le_of_le_of_eq (credit_abs_one hX0 hV (tgOne lay X0 A (fun _ => True)) (hT _)
      (i % 3 + 1) (fun C => if lay.q C = 0 then 0 else 1) ?_ (roomAt lay X0 A) (hR _)) ?_
    · intro C _ hδ t _ y y' h1 h2
      have hq : lay.q C = 0 := by
        by_contra hq
        simp [hq] at hδ
      exact no_double_q0 lay hq t y y' h1 h2
    · refine Finset.sum_congr rfl fun X hX => ?_
      have hU : ∑ B ∈ Uset lay X0 A, cU lay i X0 X A B =
          2 * (freeT G X (tgOne lay X0 A (fun _ => True)) : ℤ) -
            ((i % 3 + 1 : ℕ) : ℤ) * (singT G X (tgOne lay X0 A (fun _ => True)) : ℤ) := by
        rw [freeT, singT, tg_count lay X0 A _ (fun B y => (hitters G X B y).card = 0),
          tg_count lay X0 A _ (fun B y => (hitters G X B y).card = 1)]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [cU_eq lay hX0 hA hX hB hi]
        by_cases hs : soleAt G X0 A (B, cur X0 B)
        · have c1 : soleAt G X0 A (B, cur X0 B) ∧
            (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0) := ⟨hs, Or.inl (by omega)⟩
          have c2 : ¬ (3 ≤ i ∧ i < 6) := by omega
          have c3 : True ∧ soleAt G X0 A (B, cur X0 B) := ⟨trivial, hs⟩
          rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c3, ite_eq_left c3]
          ring
        · have c1 :
            ¬ (soleAt G X0 A (B, cur X0 B) ∧
            (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)) := fun h => hs h.1
          have c3 : ¬ (True ∧ soleAt G X0 A (B, cur X0 B)) := fun h => hs h.2
          rw [ite_eq_right c1, ite_eq_right c3, ite_eq_right c3]
          ring
      have hVs : ∑ C ∈ Vset lay X0 A, creditV i ((alt G A X C).card : ℤ)
            (if lay.q C = 0 then 0 else 1) =
          ∑ C ∈ Vset lay X0 A, 2 * pos (((i % 3 + 1 : ℕ) : ℤ) -
            pos (((alt G A X C).card : ℤ) - 1 - ((if lay.q C = 0 then 0 else 1 : ℕ) : ℤ))) := by
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [creditV, ite_eq_left h3]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ite, Nat.cast_zero]
      rw [hsplit X hX, roomAt_cls lay hX, hU, hVs, hlam]
      ring
  · -- family II
    refine le_of_le_of_eq (credit_abs_two hX0 hV (tgOne lay X0 A (fun _ => True)) (hT _)
      (i % 3 + 1) _ (donorT_le lay hone X0 A (fun _ => True)) (roomAt lay X0 A) (hR _)) ?_
    refine Finset.sum_congr rfl fun X hX => ?_
    have hU : ∑ B ∈ Uset lay X0 A, cU lay i X0 X A B =
        2 * (freeT G X (tgOne lay X0 A (fun _ => True)) : ℤ) -
          ((i % 3 + 1 : ℕ) : ℤ) * (singT G X (tgOne lay X0 A (fun _ => True)) : ℤ) +
          ∑ B ∈ Uset lay X0 A, (if True ∧ soleAt G X0 A (B, cur X0 B) then
            zOf (lay.q B) (meetCnt G A (B, cur X0 B)) else 0) := by
      rw [freeT, singT, tg_count lay X0 A _ (fun B y => (hitters G X B y).card = 0),
        tg_count lay X0 A _ (fun B y => (hitters G X B y).card = 1)]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [cU_eq lay hX0 hA hX hB hi]
      by_cases hs : soleAt G X0 A (B, cur X0 B)
      · have c1 : soleAt G X0 A (B, cur X0 B) ∧
          (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0) := ⟨hs, Or.inl h6⟩
        have c2 : 3 ≤ i ∧ i < 6 := ⟨h3, h6⟩
        have c3 : True ∧ soleAt G X0 A (B, cur X0 B) := ⟨trivial, hs⟩
        rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, ite_eq_left c3, ite_eq_left c3]
      · have c1 :
          ¬ (soleAt G X0 A (B, cur X0 B) ∧
          (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)) := fun h => hs h.1
        have c3 : ¬ (True ∧ soleAt G X0 A (B, cur X0 B)) := fun h => hs h.2
        rw [ite_eq_right c1, ite_eq_right c3, ite_eq_right c3, ite_eq_right c3]
        ring
    have hVs : ∑ C ∈ Vset lay X0 A, creditV i ((alt G A X C).card : ℤ)
          (if lay.q C = 0 then 0 else 1) =
        ∑ C ∈ Vset lay X0 A, 2 * pos (((i % 3 + 1 : ℕ) : ℤ) -
          (((alt G A X C).card : ℤ) - 1)) := by
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [creditV, ite_eq_right (show ¬ i < 3 by omega)]
      congr 2
      push_cast
      ring
    rw [hsplit X hX, roomAt_cls lay hX, hU, hVs, hlam]
    ring
  · -- family III
    have hZ3 : ((donorT G (Vset lay X0 A)
        (tgOne lay X0 A (fun B => zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0))).card : ℤ) ≤
          0 := by
      refine le_trans (donorT_le lay hone X0 A _) (le_of_eq (Finset.sum_eq_zero ?_))
      intro B _
      split_ifs with h
      · exact h.1
      · rfl
    refine le_of_le_of_eq (credit_abs_two hX0 hV
      (tgOne lay X0 A (fun B => zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)) (hT _)
      (i % 3 + 1) 0 hZ3 (roomAt lay X0 A) (hR _)) ?_
    refine Finset.sum_congr rfl fun X hX => ?_
    have hU : ∑ B ∈ Uset lay X0 A, cU lay i X0 X A B =
        2 * (freeT G X (tgOne lay X0 A
            (fun B => zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)) : ℤ) -
          ((i % 3 + 1 : ℕ) : ℤ) * (singT G X (tgOne lay X0 A
            (fun B => zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)) : ℤ) := by
      rw [freeT, singT, tg_count lay X0 A _ (fun B y => (hitters G X B y).card = 0),
        tg_count lay X0 A _ (fun B y => (hitters G X B y).card = 1)]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [cU_eq lay hX0 hA hX hB hi]
      by_cases hs : soleAt G X0 A (B, cur X0 B)
      · by_cases hz : zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0
        · have c1 : soleAt G X0 A (B, cur X0 B) ∧
            (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0) := ⟨hs, Or.inr hz⟩
          have c2 : ¬ (3 ≤ i ∧ i < 6) := by omega
          have c3 : zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0 ∧ soleAt G X0 A (B, cur X0 B) :=
            ⟨hz, hs⟩
          rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c3, ite_eq_left c3]
          ring
        · have c1 :
            ¬ (soleAt G X0 A (B, cur X0 B) ∧
            (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)) := fun h =>
            h.2.elim (fun h' => by omega) hz
          have c3 :
              ¬ (zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0 ∧ soleAt G X0 A (B, cur X0 B)) :=
              fun h => hz h.1
          rw [ite_eq_right c1, ite_eq_right c3, ite_eq_right c3]
          ring
      · have c1 :
          ¬ (soleAt G X0 A (B, cur X0 B) ∧
          (i < 6 ∨ zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0)) := fun h => hs h.1
        have c3 : ¬ (zOf (lay.q B) (meetCnt G A (B, cur X0 B)) = 0 ∧ soleAt G X0 A (B, cur X0 B)) :=
          fun h => hs h.2
        rw [ite_eq_right c1, ite_eq_right c3, ite_eq_right c3]
        ring
    have hVs : ∑ C ∈ Vset lay X0 A, creditV i ((alt G A X C).card : ℤ)
          (if lay.q C = 0 then 0 else 1) =
        ∑ C ∈ Vset lay X0 A, 2 * pos (((i % 3 + 1 : ℕ) : ℤ) -
          (((alt G A X C).card : ℤ) - 1)) := by
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [creditV, ite_eq_right (show ¬ i < 3 by omega)]
      congr 2
      push_cast
      ring
    rw [hsplit X hX, roomAt_cls lay hX, hU, hVs, hlam]
    ring

end DegreeTwo.Count12
