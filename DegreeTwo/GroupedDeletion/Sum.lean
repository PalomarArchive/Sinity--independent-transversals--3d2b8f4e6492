module

public import DegreeTwo.GroupedDeletion.Sound

@[expose] public section

/-!
# Sums of margins over the choices in outside rows

For a set `Q` of outside rows, `LegalOff`, `FreeAt`, `SelOff` describe an outside choice with
the rows of `Q` ignored. They say how independence, availability of a label and the selected
indices change when the label of one row is replaced (`Function.update`). `updSum_donorRow`
evaluates the sum of the abstract margins over the four labels of a row that holds two donors
and no other label at a boundary index: it is `G(S, u)`.
-/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-- The chosen labels of the rows outside `Q` span no conflict. -/
def LegalOff (G : Graph R) (D : Finset R) (Q : Finset ↥(Dᶜ)) (x : Choice ↥(Dᶜ)) : Prop :=
  ∀ i j, i ∉ Q → j ∉ Q → ¬ G.adj (includeV (i, x i)) (includeV (j, x j))

/-- The outside label `v` conflicts with no chosen label of a row outside `Q`. -/
def FreeAt (G : Graph R) (D : Finset R) (Q : Finset ↥(Dᶜ)) (x : Choice ↥(Dᶜ))
    (v : Vertex ↥(Dᶜ)) : Prop :=
  ∀ j, j ∉ Q → ¬ G.adj (includeV v) (includeV (j, x j))

/-- Index `i` carries a chosen label of a row outside `Q`. -/
def SelOff {D : Finset R} (f : ℕ → Option (Vertex ↥(Dᶜ))) (Q : Finset ↥(Dᶜ))
    (x : Choice ↥(Dᶜ)) (i : ℕ) : Prop :=
  ∃ u, f i = some u ∧ u.1 ∉ Q ∧ x u.1 = u.2

variable {G : Graph R} {D : Finset R} {f : ℕ → Option (Vertex ↥(Dᶜ))}

theorem outLegal_iff (x : Choice ↥(Dᶜ)) : OutLegal G D x ↔ LegalOff G D ∅ x :=
  ⟨fun h i j _ _ => h i j, fun h i j => h i j (Finset.notMem_empty i) (Finset.notMem_empty j)⟩

theorem sel_iff (x : Choice ↥(Dᶜ)) (i : ℕ) : Sel f x i ↔ SelOff f ∅ x i :=
  ⟨fun ⟨u, h1, h2⟩ => ⟨u, h1, Finset.notMem_empty _, h2⟩, fun ⟨u, h1, _, h2⟩ => ⟨u, h1, h2⟩⟩

private lemma ne_of_notMem_insert {Q : Finset ↥(Dᶜ)} {r i : ↥(Dᶜ)} (h : i ∉ insert r Q) :
    i ≠ r ∧ i ∉ Q := by
  rw [Finset.mem_insert, not_or] at h
  exact h

private lemma notMem_insert_of {Q : Finset ↥(Dᶜ)} {r i : ↥(Dᶜ)} (h1 : i ≠ r) (h2 : i ∉ Q) :
    i ∉ insert r Q := by
  rw [Finset.mem_insert, not_or]
  exact ⟨h1, h2⟩

private lemma ne_of_notMem_mem {Q : Finset ↥(Dᶜ)} {r i : ↥(Dᶜ)} (hi : i ∉ Q) (hr : r ∈ Q) :
    i ≠ r := by
  rintro rfl
  exact hi hr

theorem legalOff_update {Q : Finset ↥(Dᶜ)} {r : ↥(Dᶜ)} (hr : r ∉ Q) (x : Choice ↥(Dᶜ))
    (m : Label) :
    LegalOff G D Q (Function.update x r m) ↔
      LegalOff G D (insert r Q) x ∧ FreeAt G D (insert r Q) x (r, m) := by
  constructor
  · intro h
    refine ⟨fun i j hi hj => ?_, fun j hj => ?_⟩
    · have := h i j (ne_of_notMem_insert hi).2 (ne_of_notMem_insert hj).2
      rwa [Function.update_of_ne (ne_of_notMem_insert hi).1,
        Function.update_of_ne (ne_of_notMem_insert hj).1] at this
    · have := h r j hr (ne_of_notMem_insert hj).2
      rwa [Function.update_self, Function.update_of_ne (ne_of_notMem_insert hj).1] at this
  · rintro ⟨hl, hf⟩ i j hi hj
    by_cases hir : i = r
    · by_cases hjr : j = r
      · rw [hir, hjr]
        intro hadj
        exact G.cross hadj rfl
      · rw [hir, Function.update_self, Function.update_of_ne hjr]
        exact hf j (notMem_insert_of hjr hj)
    · by_cases hjr : j = r
      · rw [hjr, Function.update_self, Function.update_of_ne hir]
        intro hadj
        exact hf i (notMem_insert_of hir hi) (G.symm hadj)
      · rw [Function.update_of_ne hir, Function.update_of_ne hjr]
        exact hl i j (notMem_insert_of hir hi) (notMem_insert_of hjr hj)

theorem freeAt_update {Q : Finset ↥(Dᶜ)} {r : ↥(Dᶜ)} (hr : r ∉ Q) (x : Choice ↥(Dᶜ))
    (m : Label) (v : Vertex ↥(Dᶜ)) :
    FreeAt G D Q (Function.update x r m) v ↔
      FreeAt G D (insert r Q) x v ∧ ¬ G.adj (includeV v) (includeV (r, m)) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have := h j (ne_of_notMem_insert hj).2
      rwa [Function.update_of_ne (ne_of_notMem_insert hj).1] at this
    · have := h r hr
      rwa [Function.update_self] at this
  · rintro ⟨hf, hn⟩ j hj
    by_cases hjr : j = r
    · rw [hjr, Function.update_self]
      exact hn
    · rw [Function.update_of_ne hjr]
      exact hf j (notMem_insert_of hjr hj)

private lemma selOff_update_iff {Q : Finset ↥(Dᶜ)} {r : ↥(Dᶜ)} (hr : r ∉ Q) (x : Choice ↥(Dᶜ))
    (m : Label) (i : ℕ) :
    SelOff f Q (Function.update x r m) i ↔ SelOff f (insert r Q) x i ∨ f i = some (r, m) := by
  constructor
  · rintro ⟨u, hf, hQ, hx⟩
    by_cases hu : u.1 = r
    · right
      rw [hu, Function.update_self] at hx
      rw [hf]
      congr 1
      exact Prod.ext hu hx.symm
    · left
      rw [Function.update_of_ne hu] at hx
      exact ⟨u, hf, notMem_insert_of hu hQ, hx⟩
  · rintro (⟨u, hf, hQ, hx⟩ | h)
    · refine ⟨u, hf, (ne_of_notMem_insert hQ).2, ?_⟩
      rw [Function.update_of_ne (ne_of_notMem_insert hQ).1]
      exact hx
    · exact ⟨(r, m), h, hr, Function.update_self _ _ _⟩

private lemma selOff_excl {Q : Finset ↥(Dᶜ)} {r : ↥(Dᶜ)} (x : Choice ↥(Dᶜ)) (m : Label) (i : ℕ)
    (h1 : SelOff f (insert r Q) x i) (h2 : f i = some (r, m)) : False := by
  obtain ⟨u, hf, hQ, _⟩ := h1
  rw [hf] at h2
  have hu := Option.some_inj.1 h2
  apply hQ
  rw [hu]
  exact Finset.mem_insert_self r Q

/-- The bit set of the selected indices after replacing the label of row `r`. -/
theorem selMask_update {Q : Finset ↥(Dᶜ)} {r : ↥(Dᶜ)} (hr : r ∉ Q) (x : Choice ↥(Dᶜ))
    (m : Label) (n : ℕ) :
    selMask (SelOff f Q (Function.update x r m)) n =
      selMask (SelOff f (insert r Q) x) n + selMask (fun i => f i = some (r, m)) n := by
  simp only [selMask]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hiff := selOff_update_iff (f := f) hr x m i
  by_cases h1 : SelOff f (insert r Q) x i
  · have h2 : ¬ f i = some (r, m) := fun h2 => selOff_excl x m i h1 h2
    rw [ite_eq_left (hiff.2 (Or.inl h1)), ite_eq_left h1, ite_eq_right h2, add_zero]
  · by_cases h2 : f i = some (r, m)
    · rw [ite_eq_left (hiff.2 (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (fun h => (hiff.1 h).elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]

/-- The bit set of the indices carrying one given label, when it sits at exactly one index. -/
theorem selMask_single {n i : ℕ} (hi : i < n) {v : Vertex ↥(Dᶜ)} (hv : f i = some v)
    (huniq : ∀ j, f j = some v → j = i) : selMask (fun j => f j = some v) n = 2 ^ i := by
  simp only [selMask]
  rw [Finset.sum_eq_single i, ite_eq_left hv]
  · intro j _ hji
    exact ite_eq_right (fun h => hji (huniq j h))
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

/-- … and when it sits at no index. -/
theorem selMask_none {n : ℕ} {v : Vertex ↥(Dᶜ)} (hv : ∀ j, f j ≠ some v) :
    selMask (fun j => f j = some v) n = 0 := by
  simp only [selMask]
  exact Finset.sum_eq_zero (fun j _ => ite_eq_right (hv j))

/-- The number of labels of row `b` other than `αl`, `δl` that conflict with no chosen label
outside `Q`. -/
def uFree (G : Graph R) (D : Finset R) (Q : Finset ↥(Dᶜ)) (x : Choice ↥(Dᶜ)) (b : ↥(Dᶜ))
    (αl δl : Label) : ℕ :=
  (Finset.univ.filter fun l : Label => l ≠ αl ∧ l ≠ δl ∧ FreeAt G D Q x (b, l)).card

theorem uFree_le {Q : Finset ↥(Dᶜ)} {x : Choice ↥(Dᶜ)} {b : ↥(Dᶜ)} {αl δl : Label}
    (hne : αl ≠ δl) : uFree G D Q x b αl δl ≤ 2 := by
  unfold uFree
  calc _ ≤ ((Finset.univ.erase αl).erase δl).card := by
        apply Finset.card_le_card
        intro l hl
        rw [Finset.mem_filter] at hl
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨hl.2.2.1, hl.2.1, Finset.mem_univ l⟩
    _ = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ δl⟩),
          Finset.card_erase_of_mem (Finset.mem_univ αl), Finset.card_univ, Fintype.card_fin]

/-- **The sum over a row holding two donors.** Row `b` has the labels `αl`, `δl` at the
indices `i0`, `i6` and no label at any other index; these two labels have no outside
neighbour. Then the abstract margins of the four choices in row `b` sum to `G(S, u)`, where
`S` is the selection of the other rows and `u` the number of further available labels of `b`;
the sum is `0` when the other rows are not independent. -/
theorem updSum_donorRow {b : ↥(Dᶜ)} {αl δl : Label} (hne : αl ≠ δl) {i0 i6 n : ℕ}
    (h0 : i0 < n) (h6 : i6 < n) (_hi : i0 ≠ i6)
    (hα : f i0 = some (b, αl)) (hδ : f i6 = some (b, δl))
    (honly : ∀ i u, f i = some u → u.1 = b → i = i0 ∨ i = i6)
    (hαf : ∀ v : Vertex ↥(Dᶜ), ¬ G.adj (includeV (b, αl)) (includeV v))
    (hδf : ∀ v : Vertex ↥(Dᶜ), ¬ G.adj (includeV (b, δl)) (includeV v))
    (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (x : Choice ↥(Dᶜ)) :
    updSum b (am G D f n k W opts mm) x =
      if LegalOff G D {b} x then
        gz k W opts mm i0 i6 (selMask (SelOff f {b} x) n) (uFree G D {b} x b αl δl)
      else 0 := by
  have hb0 : b ∉ (∅ : Finset ↥(Dᶜ)) := Finset.notMem_empty b
  have hOL : ∀ l, OutLegal G D (Function.update x b l) ↔
      LegalOff G D {b} x ∧ FreeAt G D {b} x (b, l) := by
    intro l
    rw [outLegal_iff, legalOff_update hb0, Finset.insert_empty]
  have hsel : ∀ l, selMask (Sel f (Function.update x b l)) n =
      selMask (SelOff f {b} x) n + selMask (fun i => f i = some (b, l)) n := by
    intro l
    have : Sel f (Function.update x b l) = SelOff f ∅ (Function.update x b l) :=
      funext fun i => propext (sel_iff _ i)
    rw [this, selMask_update hb0, Finset.insert_empty]
  have tα : selMask (fun i => f i = some (b, αl)) n = 2 ^ i0 := by
    refine selMask_single h0 hα (fun j hj => ?_)
    rcases honly j _ hj rfl with h | h
    · exact h
    · rw [h, hδ] at hj
      exact absurd (congrArg Prod.snd (Option.some_inj.1 hj)) hne.symm
  have tδ : selMask (fun i => f i = some (b, δl)) n = 2 ^ i6 := by
    refine selMask_single h6 hδ (fun j hj => ?_)
    rcases honly j _ hj rfl with h | h
    · rw [h, hα] at hj
      exact absurd (congrArg Prod.snd (Option.some_inj.1 hj)) hne
    · exact h
  have tz : ∀ l, l ≠ αl → l ≠ δl → selMask (fun i => f i = some (b, l)) n = 0 := by
    intro l h1 h2
    refine selMask_none (fun j hj => ?_)
    rcases honly j _ hj rfl with h | h
    · rw [h, hα] at hj
      exact h1 (congrArg Prod.snd (Option.some_inj.1 hj)).symm
    · rw [h, hδ] at hj
      exact h2 (congrArg Prod.snd (Option.some_inj.1 hj)).symm
  have fα : FreeAt G D {b} x (b, αl) := fun j _ => hαf _
  have fδ : FreeAt G D {b} x (b, δl) := fun j _ => hδf _
  unfold updSum
  by_cases hL : LegalOff G D {b} x
  · rw [ite_eq_left hL]
    set S := selMask (SelOff f {b} x) n with hS
    have key : ∀ l, am G D f n k W opts mm (Function.update x b l) =
        (if l = αl then marg k W opts mm (S + 2 ^ i0) else 0) +
        (if l = δl then marg k W opts mm (S + 2 ^ i6) else 0) +
        (if l ≠ αl ∧ l ≠ δl ∧ FreeAt G D {b} x (b, l) then marg k W opts mm S else 0) := by
      intro l
      unfold am
      rw [hsel l]
      by_cases h1 : l = αl
      · rw [h1, ite_eq_left ((hOL αl).2 ⟨hL, fα⟩), tα]
        simp [hne]
      · by_cases h2 : l = δl
        · rw [h2, ite_eq_left ((hOL δl).2 ⟨hL, fδ⟩), tδ]
          simp [hne.symm]
        · rw [tz l h1 h2, add_zero, ite_eq_right h1, ite_eq_right h2, zero_add, zero_add]
          by_cases h3 : FreeAt G D {b} x (b, l)
          · rw [ite_eq_left ((hOL l).2 ⟨hL, h3⟩), ite_eq_left ⟨h1, h2, h3⟩]
          · rw [ite_eq_right (fun h => h3 ((hOL l).1 h).2), ite_eq_right (fun h => h3 h.2.2)]
    rw [Finset.sum_congr rfl (fun l _ => key l), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  · rw [ite_eq_right hL]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    unfold am
    rw [ite_eq_right (fun h => hL ((hOL l).1 h).1)]

end DegreeTwo.GroupedDeletion
