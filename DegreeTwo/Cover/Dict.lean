module

public import DegreeTwo.Cover.Enum

@[expose] public section

/-!
# Two and three numbered rows: small facts used by the coverage proofs
-/

noncomputable section
open Classical
namespace DegreeTwo.Cover
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-! ## Two rows, three rows -/

omit [Fintype R] in
theorem rowsInj2 {r s : R} (hrs : r ≠ s) : RowsInj 2 (rows2 r s) := by
  intro i hi j hj h
  interval_cases i <;> interval_cases j
  all_goals first
    | rfl
    | (exfalso; simp only [rows2] at h; simp at h
       first | exact hrs h | exact hrs h.symm)

omit [Fintype R] in
theorem Dset_rows2 (r s : R) : Dset 2 (rows2 r s) = {r, s} := by
  unfold Dset
  rw [show Finset.range 2 = {0, 1} by decide, Finset.image_insert, Finset.image_singleton]
  simp [rows2]

omit [Fintype R] in
theorem lab_rows2_lt4 (r s : R) {a : ℕ} (ha : a < 4) : lab (rows2 r s) a = (r, ⟨a, ha⟩) := by
  apply Prod.ext
  · show (if a / 4 = 0 then r else s) = r
    rw [ite_eq_left (by omega)]
  · apply Fin.ext
    show a % 4 = a
    omega

omit [Fintype R] in
theorem lab_rows2_ge4 (r s : R) {a : ℕ} (h4 : 4 ≤ a) (h8 : a < 8) :
    lab (rows2 r s) a = (s, ⟨a - 4, by omega⟩) := by
  apply Prod.ext
  · show (if a / 4 = 0 then r else s) = s
    rw [ite_eq_right (by omega)]
  · apply Fin.ext
    show a % 4 = a - 4
    omega

/-- Rows `r`, `s` and then `t`. -/
def rows3 (r s t : R) : ℕ → R := fun i => if i = 0 then r else if i = 1 then s else t

omit [Fintype R] in
theorem rowsInj3 {r s t : R} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    RowsInj 3 (rows3 r s t) := by
  intro i hi j hj h
  interval_cases i <;> interval_cases j
  all_goals first
    | rfl
    | (exfalso; simp only [rows3] at h; simp at h
       first | exact hrs h | exact hrs h.symm | exact hrt h | exact hrt h.symm | exact hst h |
         exact hst h.symm)

omit [Fintype R] in
theorem Dset_rows3 (r s t : R) : Dset 3 (rows3 r s t) = {r, s, t} := by
  unfold Dset
  rw [show Finset.range 3 = {0, 1, 2} by decide, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton]
  simp [rows3]

omit [Fintype R] in
theorem lab_rows3_lt8 (r s t : R) {a : ℕ} (ha : a < 8) :
    lab (rows3 r s t) a = lab (rows2 r s) a := by
  apply Prod.ext
  · show (if a / 4 = 0 then r else if a / 4 = 1 then s else t) = (if a / 4 = 0 then r else s)
    by_cases h : a / 4 = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]
  · rfl

omit [Fintype R] in
theorem lab_rows3_ge8 (r s t : R) {a : ℕ} (h8 : 8 ≤ a) (h12 : a < 12) :
    lab (rows3 r s t) a = (t, ⟨a - 8, by omega⟩) := by
  apply Prod.ext
  · show (if a / 4 = 0 then r else if a / 4 = 1 then s else t) = t
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · apply Fin.ext
    show a % 4 = a - 8
    omega

/-! ## Relabeling one row -/

/-- Rename the labels of row `t` by `σ` and leave the other rows alone. -/
def relabelRow (t : R) (σ : Equiv.Perm Label) : R → Equiv.Perm Label :=
  Function.update (fun _ => 1) t σ

omit [Fintype R] in
theorem relabelRow_self (t : R) (σ : Equiv.Perm Label) : relabelRow t σ t = σ :=
  Function.update_self _ _ _

omit [Fintype R] in
theorem relabelRow_of_ne {t r : R} (σ : Equiv.Perm Label) (h : r ≠ t) : relabelRow t σ r = 1 :=
  Function.update_of_ne h _ _

omit [Fintype R] in
theorem relabelRow_adj_of_ne (G : Graph R) (t : R) (σ : Equiv.Perm Label) {x y : Vertex R}
    (hx : x.1 ≠ t) (hy : y.1 ≠ t) : (G.relabel (relabelRow t σ)).adj x y ↔ G.adj x y := by
  rw [relabel_adj, relabelRow_of_ne σ hx, relabelRow_of_ne σ hy]
  exact Iff.rfl

omit [Fintype R] in
theorem relabelRow_adj_right (G : Graph R) (t : R) (σ : Equiv.Perm Label) {a : Label} {y : Vertex R}
    (hy : y.1 ≠ t) : (G.relabel (relabelRow t σ)).adj y (t, a) ↔ G.adj y (t, σ a) := by
  rw [relabel_adj, relabelRow_of_ne σ hy]
  show G.adj _ (t, relabelRow t σ t a) ↔ _
  rw [relabelRow_self]
  exact Iff.rfl

/-! ## Reading the boundary -/

variable {G : Graph R} {k : ℕ} {rows : ℕ → R}

/-- A pair `[x, y]` in the boundary is an outside label whose deleted neighbours are exactly
the labels `x` and `y`. -/
theorem outside_of_pair (hinj : RowsInj k rows) (hk4 : k ≤ 4) {E : List (ℕ × ℕ)}
    (hE : Describes G k rows E) {x y : ℕ}
    (h : [x, y] ∈ normD k (intTab k E) (cfg G k rows)) :
    ∃ u : Vertex R, u.1 ∉ Dset k rows ∧ ∀ a < 4 * k, (G.adj u (lab rows a) ↔ a = x ∨ a = y) := by
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem h
  have hD : (normD k (intTab k E) (cfg G k rows)).getD j [] = [x, y] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjx, Option.getD_some]
  obtain ⟨u, hu⟩ := normF_pair hinj hk4 hE (j := j) (by rw [hD]; rfl)
  have hreal := realizes_norm (G := G) hinj hk4 hE
  refine ⟨includeV u, Finset.mem_compl.mp u.1.2, fun a ha => ?_⟩
  have hf := hreal.f_adj j u hu a ha
  rw [← hf]
  show a ∈ (normD k (intTab k E) (cfg G k rows)).getD j [] ↔ _
  rw [hD, List.mem_cons, List.mem_singleton]

end DegreeTwo.Cover
