module

public import DegreeTwo.ReceivingRows.Normalize

@[expose] public section

/-!
# Normal form of several deleted rows

`FNormal G k rows qs`: the deleted rows `rows 0 … rows (k-1)` are receiving rows of the types
`qs` in normal form, their donors lie outside the deleted rows, and in every deleted row the
donor in the first slot of label `0` is the one that also hits label `1`. The last condition
halves the kernel search for each row; it is arranged by exchanging the labels `1`, `2` of a row,
which changes neither the neighbours of its label `0` nor their order in the slots.
-/

noncomputable section
open Classical
namespace DegreeTwo.ReceivingRows
open Cover Cert

variable {R : Type} [Fintype R] {G : Graph R} {k : ℕ} {rows : ℕ → R}

/-- The deleted rows are in normal form. -/
structure FNormal (G : Graph R) (k : ℕ) (rows : ℕ → R) (qs : List ℕ) : Prop where
  inj : RowsInj k rows
  normal : ∀ i < k, Normal G (rows i) (qs.getD i 0)
  /-- the donors of the deleted rows are outside the deleted rows -/
  out : ∀ i < k, ∀ u ∈ donors G (rows i), u.1 ∉ Dset k rows
  /-- the first slot of label `0` of each deleted row holds the donor on `01` -/
  first : ∀ i < k, ∀ v, N G k rows (8 * i) = some v → G.adj v (rows i, 1)

/-! ## Helpers -/

/-- A family of permutations indexed by the deleted rows, spread over `R` (identity elsewhere). -/
private def onRows (k : ℕ) (rows : ℕ → R) (f : ℕ → Equiv.Perm Label) (x : R) : Equiv.Perm Label :=
  if h : ∃ i, i < k ∧ rows i = x then f h.choose else 1

omit [Fintype R] in
private theorem onRows_rows {f : ℕ → Equiv.Perm Label} (hinj : RowsInj k rows) {i : ℕ}
    (hi : i < k) : onRows k rows f (rows i) = f i := by
  have h : ∃ j, j < k ∧ rows j = rows i := ⟨i, hi, rfl⟩
  unfold onRows
  rw [dite_eq_left h]
  have hs := h.choose_spec
  rw [hinj _ hs.1 _ hi hs.2]

omit [Fintype R] in
private theorem onRows_out {f : ℕ → Equiv.Perm Label} {x : R} (hx : x ∉ Dset k rows) :
    onRows k rows f x = 1 := by
  unfold onRows
  rw [dite_eq_right]
  rintro ⟨i, hi, rfl⟩
  exact hx (by unfold Dset; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

omit [Fintype R] in
private theorem adj_relabel_zero (G : Graph R) {π : R → Equiv.Perm Label} {r : R}
    (h0 : π r 0 = 0) {y : Vertex R} (hy : π y.1 = 1) :
    (G.relabel π).adj (r, 0) y ↔ G.adj (r, 0) y := by
  show G.adj (r, π r 0) (y.1, π y.1 y.2) ↔ _
  rw [h0, hy]
  rfl

omit [Fintype R] in
private theorem lab_eight (rows : ℕ → R) (i : ℕ) : lab rows (8 * i / 2) = (rows i, 0) := by
  have h1 : 8 * i / 2 / 4 = i := by omega
  have h2 : 8 * i / 2 % 4 = 0 := by omega
  unfold lab
  rw [h1]
  congr 1
  exact Fin.ext h2

/-- The slots of label `0` of row `r` are not changed by a relabeling that fixes label `0` of
`r` and does not touch the rows of the neighbours of `(r, 0)` in either graph. -/
theorem nb_relabel_zero (κ : Vertex R → ℕ) (G : Graph R) (π : R → Equiv.Perm Label) (r : R)
    (h0 : π r 0 = 0) (hG : ∀ y, G.adj (r, 0) y → π y.1 = 1)
    (hG' : ∀ y, (G.relabel π).adj (r, 0) y → π y.1 = 1) {s : ℕ} (hs : s < 2) :
    OneRow.nb κ (G.relabel π) r s = OneRow.nb κ G r s := by
  have hsl : OneRow.slotLab s = 0 := by
    interval_cases s <;> rfl
  have hn : OneRow.nbrs (G.relabel π) r 0 = OneRow.nbrs G r 0 := by
    ext u
    simp only [OneRow.nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact (adj_relabel_zero G h0 (hG' _ h)).mp h
    · intro h
      exact (adj_relabel_zero G h0 (hG _ h)).mpr h
  unfold OneRow.nb
  rw [hsl, hn]

/-- **Normalization.** Receiving rows whose donors lie outside them can be relabeled to normal
form simultaneously. -/
theorem exists_fnormal (hinj : RowsInj k rows) (hall : ∀ i < k, AllowedDonors G (rows i))
    (hout : ∀ i < k, ∀ u ∈ donors G (rows i), u.1 ∉ Dset k rows) (qs : List ℕ)
    (hqs : ∀ i < k, qs.getD i 0 = qtype G (rows i)) (hq : ∀ i < k, qtype G (rows i) ≠ 0) :
    ∃ π : R → Equiv.Perm Label, FNormal (G.relabel π) k rows qs := by
  -- Step 1: every deleted row to normal form.
  have hex : ∀ i, ∃ σ : Equiv.Perm Label, i < k → ∀ π : R → Equiv.Perm Label,
      π (rows i) = σ → Normal (G.relabel π) (rows i) (qtype G (rows i)) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨σ, hσ⟩ := exists_normal (hall i hi) (hq i hi)
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose σ hσ using hex
  let π0 : R → Equiv.Perm Label := onRows k rows σ
  let G0 : Graph R := G.relabel π0
  have normal0 : ∀ i < k, Normal G0 (rows i) (qs.getD i 0) := by
    intro i hi
    rw [hqs i hi]
    exact hσ i hi π0 (onRows_rows (f := σ) hinj hi)
  have out0 : ∀ i < k, ∀ u ∈ donors G0 (rows i), u.1 ∉ Dset k rows := by
    intro i hi u hu
    exact hout i hi (u.1, π0 u.1 u.2) ((donors_relabel G π0 (rows i) u).mp hu)
  -- Step 2: exchange the labels `1`, `2` where the first slot of label `0` holds the donor on `02`.
  let τ : ℕ → Equiv.Perm Label := fun i =>
    if ∃ v, N G0 k rows (8 * i) = some v ∧ ¬ G0.adj v (rows i, 1) then Equiv.swap 1 2 else 1
  let π1 : R → Equiv.Perm Label := onRows k rows τ
  have hπ1r : ∀ i < k, π1 (rows i) = τ i := fun i hi => onRows_rows (f := τ) hinj hi
  have hπ1o : ∀ x, x ∉ Dset k rows → π1 x = 1 := fun x hx => onRows_out (f := τ) hx
  have hτ : ∀ i, τ i = 1 ∨ τ i = Equiv.swap 1 2 := by
    intro i
    by_cases h : ∃ v, N G0 k rows (8 * i) = some v ∧ ¬ G0.adj v (rows i, 1)
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  have normal1 : ∀ i < k, Normal (G0.relabel π1) (rows i) (qs.getD i 0) := by
    intro i hi
    exact (normal0 i hi).swap π1 (by rw [hπ1r i hi]; exact hτ i)
  have out1 : ∀ i < k, ∀ u ∈ donors (G0.relabel π1) (rows i), u.1 ∉ Dset k rows := by
    intro i hi u hu
    exact out0 i hi (u.1, π1 u.1 u.2) ((donors_relabel G0 π1 (rows i) u).mp hu)
  have hexh0 : ∀ q, exh q (0 : Label).val = true := by
    intro q
    simp [exh]
  have hN : ∀ i < k, N (G0.relabel π1) k rows (8 * i) = N G0 k rows (8 * i) := by
    intro i hi
    have e1 := N_row (G := G0.relabel π1) (k := k) (rows := rows) hi (s := 0) (by norm_num)
    have e0 := N_row (G := G0) (k := k) (rows := rows) hi (s := 0) (by norm_num)
    rw [Nat.add_zero] at e1 e0
    have h0 : π1 (rows i) 0 = 0 := by
      rw [hπ1r i hi]
      rcases hτ i with h | h <;> rw [h]
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hG : ∀ y, G0.adj (rows i, 0) y → π1 y.1 = 1 := fun y hy =>
      hπ1o _ (out0 i hi y ((normal0 i hi).donor_of_exh (a := 0) (hexh0 _) hy))
    have hG' : ∀ y, (G0.relabel π1).adj (rows i, 0) y → π1 y.1 = 1 := fun y hy =>
      hπ1o _ (out1 i hi y ((normal1 i hi).donor_of_exh (a := 0) (hexh0 _) hy))
    rw [e1, e0, nb_relabel_zero (kap k rows) G0 π1 (rows i) h0 hG hG' (s := 0) (by norm_num)]
  have key : FNormal (G0.relabel π1) k rows qs := by
    refine ⟨hinj, normal1, out1, ?_⟩
    intro i hi v hv
    rw [hN i hi] at hv
    have hadj : G0.adj (rows i, 0) v := by
      have := (N_adj hv).2
      rwa [lab_eight] at this
    have hvd : v ∈ donors G0 (rows i) := (normal0 i hi).donor_of_exh (a := 0) (hexh0 _) hadj
    have hv1 : π1 v.1 = 1 := hπ1o _ (out0 i hi v hvd)
    show G0.adj (v.1, π1 v.1 v.2) (rows i, π1 (rows i) 1)
    rw [hv1, hπ1r i hi]
    change G0.adj v (rows i, τ i 1)
    by_cases h : ∃ v, N G0 k rows (8 * i) = some v ∧ ¬ G0.adj v (rows i, 1)
    · have hτi : τ i = Equiv.swap 1 2 := ite_eq_left h
      rw [hτi, Equiv.swap_apply_left]
      obtain ⟨w, hw, hnw⟩ := h
      rw [hv] at hw
      have hvw : v = w := Option.some.inj hw
      rw [← hvw] at hnw
      obtain ⟨a, b, hab, -, hb, -⟩ := (normal0 i hi).donor_cases hvd
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact absurd hb hnw
      · exact hb
      · exact hb
    · have hτi : τ i = 1 := ite_eq_right h
      rw [hτi]
      by_contra hc
      exact h ⟨v, hv, hc⟩
  refine ⟨fun x => π0 x * π1 x, ?_⟩
  rw [← relabel_relabel G π0 π1]
  exact key

end DegreeTwo.ReceivingRows
