module

public import DegreeTwo.Entropy.LayoutRows

@[expose] public section

/-!
# A layout exists

`exists_good`: a reduced graph with at least thirteen rows has a layout with the properties
`Layout.Good`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Cover DegreeTwo.Nine
variable {R : Type} [Fintype R] {G : Graph R}

/-- The local numbering of one row. -/
structure RowOK (G : Graph R) (A : R) (σ : Equiv.Perm Label) (d : ℕ → Vertex R) : Prop where
  two : qtype G A = 2 → donors G A = {d 1, d 2} ∧ d 1 ≠ d 2 ∧
    (∀ a, G.adj (d 1) (A, σ a) ↔ a = 0 ∨ a = 1) ∧
    (∀ a, G.adj (d 2) (A, σ a) ↔ a = 0 ∨ a = 2) ∧ (NineCycle G A (d 2).1 → NineCycle G A (d 1).1)
  three : qtype G A = 3 → donors G A = {d 1, d 2, d 3} ∧ d 1 ≠ d 2 ∧ d 1 ≠ d 3 ∧ d 2 ≠ d 3 ∧
    (∀ a, G.adj (d 1) (A, σ a) ↔ a = 1 ∨ a = 2) ∧ (∀ a, G.adj (d 2) (A, σ a) ↔ a = 0 ∨ a = 2) ∧
    (∀ a, G.adj (d 3) (A, σ a) ↔ a = 0 ∨ a = 1)

theorem exists_row (hr : Reduced G) (A : R) : ∃ (σ : Equiv.Perm Label) (d : ℕ → Vertex R),
    RowOK G A σ d := by
  rcases hr.receiving.types A with h | h | h
  · exact ⟨1, fun _ => (A, 0), ⟨fun e => by omega, fun e => by omega⟩⟩
  · obtain ⟨σ, u1, u2, h1, h2, h3, h4, h5⟩ := shape_two hr h
    exact ⟨σ, fun j => if j = 1 then u1 else u2,
      ⟨fun _ => by simpa using ⟨h1, h2, h3, h4, h5⟩, fun e => by omega⟩⟩
  · obtain ⟨σ, u1, u2, u3, h1, h2, h3, h4, h5, h6, h7⟩ := shape_three hr h
    exact ⟨σ, fun j => if j = 1 then u1 else if j = 2 then u2 else u3,
      ⟨fun e => by omega, fun _ => by simpa using ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩⟩

/-- The numbering of all rows. -/
structure Numbering (G : Graph R) where
  σ : R → Equiv.Perm Label
  d : R → ℕ → Vertex R
  ok : ∀ A, RowOK G A (σ A) (d A)

theorem exists_numbering (hr : Reduced G) : Nonempty (Numbering G) := by
  choose σ d h using exists_row hr
  exact ⟨⟨σ, d, h⟩⟩

namespace Numbering
variable (N : Numbering G)

theorem mem1 {A : R} (h : qtype G A = 2) : N.d A 1 ∈ donors G A := by rw [((N.ok A).two h).1]; simp
theorem mem2 {A : R} (h : qtype G A = 2) : N.d A 2 ∈ donors G A := by rw [((N.ok A).two h).1]; simp

theorem rows_ne (hr : Reduced G) {A : R} (h : qtype G A = 2) : (N.d A 1).1 ≠ (N.d A 2).1 :=
  fun e => ((N.ok A).two h).2.1 (donor_rows hr (N.mem1 h) (N.mem2 h) e)

/-- The three-edge links of a row of type 2 go to the rows of its donors. -/
theorem nine_row {A B : R} (h : qtype G A = 2) (h9 : NineCycle G A B) :
    B = (N.d A 1).1 ∨ B = (N.d A 2).1 := by
  obtain ⟨u, hu, rfl⟩ := nine_partner h9
  rw [((N.ok A).two h).1] at hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl <;> simp

theorem role_eq (hr : Reduced G) {A : R} (h : qtype G A = 2) :
    role G A = (if NineCycle G A (N.d A 1).1 then 1 else 0) +
      (if NineCycle G A (N.d A 2).1 then 1 else 0) := by
  have e : (univ.filter fun s => NineCycle G A s) =
      ({(N.d A 1).1, (N.d A 2).1} : Finset R).filter fun s => NineCycle G A s := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨fun h9 => ⟨N.nine_row h h9, h9⟩, fun h9 => h9.2⟩
  unfold role
  rw [ite_eq_right (by omega), e, card_filter, sum_pair (N.rows_ne hr h)]

include N in
theorem role_le (hr : Reduced G) {A : R} (h : qtype G A = 2) : role G A ≤ 2 := by
  rw [N.role_eq hr h]
  split_ifs <;> omega

theorem role_one (hr : Reduced G) {A : R} (h : qtype G A = 2) : 1 ≤ role G A ↔
    NineCycle G A (N.d A 1).1 := by
  have := ((N.ok A).two h).2.2.2.2
  rw [N.role_eq hr h]
  split_ifs <;> simp_all

theorem role_two (hr : Reduced G) {A : R} (h : qtype G A = 2) : 2 ≤ role G A ↔
    NineCycle G A (N.d A 2).1 := by
  have := ((N.ok A).two h).2.2.2.2
  rw [N.role_eq hr h]
  split_ifs <;> simp_all

/-- The numbering of a row in terms of a three-edge link: `a1` is the centre; the wing `a0` belongs
to the donor in the other row, the wing `a2` to `u`. -/
theorem at_nine (hr : Reduced G) {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (h : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) :
    a1 = N.σ r 0 ∧ ((N.d r 1 = (s, b0) ∧ N.d r 2 = u ∧ a0 = N.σ r 1 ∧ a2 = N.σ r 2) ∨
      (N.d r 2 = (s, b0) ∧ N.d r 1 = u ∧ a0 = N.σ r 2 ∧ a2 = N.σ r 1)) := by
  have hq := (nine_types hr (nineCycle_iff.mpr ⟨a0, a1, a2, b0, b1, b2, u, v, w, h⟩)).1
  obtain ⟨hd, hne, t1, t2, -⟩ := (N.ok r).two hq
  obtain ⟨m1, m2, -, -⟩ := nine_donors h
  obtain ⟨h01, h20, h21, g01, g20, g21, hl, n1, n2, -, -, -, -, -, -, -, e1, e2, -⟩ := h
  have k1 : G.adj (s, b0) (r, a0) :=
    G.symm (mem_link.mp (show (a0, b0) ∈ link G r s by rw [hl]; simp))
  have k2 : G.adj (s, b0) (r, a1) :=
    G.symm (mem_link.mp (show (a1, b0) ∈ link G r s by rw [hl]; simp))
  have k3 : G.adj u (r, a1) := G.symm e1
  have hu : (s, b0) ≠ u := fun e => n2 (by rw [← e])
  have s0 := (N.σ r).apply_symm_apply a0
  have s1 := (N.σ r).apply_symm_apply a1
  have s2 := (N.σ r).apply_symm_apply a2
  set c0 := (N.σ r).symm a0
  set c1 := (N.σ r).symm a1
  set c2 := (N.σ r).symm a2
  have d01 : c0 ≠ c1 := fun e => h01 (by rw [← s0, ← s1, e])
  have d21 : c2 ≠ c1 := fun e => h21 (by rw [← s2, ← s1, e])
  rw [← s0] at k1
  rw [← s1] at k2 k3
  rw [← s2] at e2
  rw [hd] at m1 m2
  simp only [mem_insert, mem_singleton] at m1 m2
  have fin : ∀ x y z : Label, x ≠ y → z ≠ y → (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (y = 0 ∨ y = 2) →
      (z = 0 ∨ z = 2) →
      y = 0 ∧ x = 1 ∧ z = 2 := by decide
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
  · exact absurd (m1.trans m2.symm) hu
  · rw [m1, t1] at k1 k2
    rw [m2, t2] at k3 e2
    obtain ⟨f1, f0, f2⟩ := fin c0 c1 c2 d01 d21 k1 k2 k3 e2
    exact ⟨by rw [← s1, f1], .inl ⟨m1.symm, m2.symm, by rw [← s0, f0], by rw [← s2, f2]⟩⟩
  · rw [m1, t2] at k1 k2
    rw [m2, t1] at k3 e2
    obtain ⟨f1, f2, f0⟩ := fin c2 c1 c0 d21 d01 e2 k3 k2 k1
    exact ⟨by rw [← s1, f1], .inr ⟨m1.symm, m2.symm, by rw [← s0, f0], by rw [← s2, f2]⟩⟩
  · exact absurd (m1.trans m2.symm) hu

/-- The two rows of a three-edge link: the donors in each other's row are wings with their own
numbers, and the roles agree. -/
theorem mate (hr : Reduced G) {A : R} (h : qtype G A = 2) {j : ℕ} {a : Label}
    (hj : (j = 1 ∧ a = 1) ∨ (j = 2 ∧ a = 2))
    (h9 : NineCycle G A (N.d A j).1) :
    ∃ (j' : ℕ) (a' : Label), ((j' = 1 ∧ a' = 1) ∨ (j' = 2 ∧ a' = 2)) ∧
      N.d A j = ((N.d A j).1, N.σ (N.d A j).1 a') ∧
      N.d (N.d A j).1 j' = (A, N.σ A a) ∧ role G (N.d A j).1 = role G A := by
  set B := (N.d A j).1 with hB
  have hqB := (nine_types hr h9).2
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hN⟩ := nineCycle_iff.mp h9
  have hne := N.rows_ne hr h
  have hneB := N.rows_ne hr hqB
  obtain ⟨-, cA⟩ := N.at_nine hr hN
  obtain ⟨-, cB⟩ := N.at_nine hr (NineAt.swap hN)
  -- the donor `j` is the one in the row `B`
  have kA : N.d A j = (B, b0) ∧ a0 = N.σ A a := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases cA with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · exact ⟨c1, c3⟩
    · exact absurd (hB.symm.trans (congrArg Prod.fst c1).symm) hne
    · exact absurd ((congrArg Prod.fst c1).trans hB) hne
    · exact ⟨c1, c3⟩
  have role : role G B = role G A := by
    have rA := N.role_eq hr h
    have rB := N.role_eq hr hqB
    have hBA := NineCycle.swap h9
    rcases nine_cases hr hN with ⟨huw, t1, t2⟩ | ⟨-, ⟨z1, -, z3⟩, -⟩
    · rw [huw] at t2
      have p1 : NineCycle G A (N.d A 1).1 ∧ NineCycle G A (N.d A 2).1 := by
        rcases cA with ⟨c1, c2, -, -⟩ | ⟨c1, c2, -, -⟩ <;> rw [c1, c2]
        · exact ⟨h9, t1⟩
        · exact ⟨t1, h9⟩
      have p2 : NineCycle G B (N.d B 1).1 ∧ NineCycle G B (N.d B 2).1 := by
        rcases cB with ⟨c1, c2, -, -⟩ | ⟨c1, c2, -, -⟩ <;> rw [c1, c2]
        · exact ⟨hBA, t2⟩
        · exact ⟨t2, hBA⟩
      rw [rA, rB, ite_eq_left p1.1, ite_eq_left p1.2, ite_eq_left p2.1, ite_eq_left p2.2]
    · have nu : ¬ NineCycle G A u.1 := fun c => by have := (nine_types hr c).2; omega
      have nw : ¬ NineCycle G B w.1 := fun c => by have := (nine_types hr c).2; omega
      have e1 : DegreeTwo.Entropy.role G A = 1 := by
        rw [rA]
        rcases cA with ⟨c1, c2, -, -⟩ | ⟨c1, c2, -, -⟩ <;> rw [c1, c2] <;> simp [h9, nu]
      have e2 : DegreeTwo.Entropy.role G B = 1 := by
        rw [rB]
        rcases cB with ⟨c1, c2, -, -⟩ | ⟨c1, c2, -, -⟩ <;> rw [c1, c2] <;> simp [hBA, nw]
      rw [e1, e2]
  rcases cB with ⟨c1, -, c3, -⟩ | ⟨c1, -, c3, -⟩
  · exact ⟨1, 1, .inl ⟨rfl, rfl⟩, by rw [kA.1, c3], by rw [c1, kA.2], role⟩
  · exact ⟨2, 2, .inr ⟨rfl, rfl⟩, by rw [kA.1, c3], by rw [c1, kA.2], role⟩

/-- A row of role 1: the separate nine-cycle in the numberings of its two rows. -/
theorem separate (hr : Reduced G) {A : R} (h : qtype G A = 2) (h1 : role G A = 1) :
    ∃ v : Vertex R, (N.d (N.d A 1).1 1).1 = A ∧
      (∀ x, G.adj x (A, N.σ A 2) ∧ G.adj x ((N.d A 1).1, N.σ (N.d A 1).1 2) ↔ x = v) ∧
      nbrs G v = {(A, N.σ A 2), ((N.d A 1).1, N.σ (N.d A 1).1 2)} ∧ qtype G v.1 = 0 ∧
      v.1 ≠ (N.d A 2).1 ∧ v.1 ≠ (N.d (N.d A 1).1 2).1 ∧ (N.d A 2).1 ≠ (N.d (N.d A 1).1 2).1 ∧
      OnlyAt G A (N.d A 1).1 v ∧ OnlyAt G A (N.d A 1).1 (N.d A 2) := by
  have h9 := (N.role_one hr h).mp h1.ge
  have hn2 : ¬ NineCycle G A (N.d A 2).1 := fun c => by have := (N.role_two hr h).mpr c; omega
  set B := (N.d A 1).1 with hB
  have hqB := (nine_types hr h9).2
  have hAB : A ≠ B := by
    obtain ⟨x, _, _, e, _⟩ := exists_two_of_mem_donors (N.mem1 h)
    exact fun c => G.cross e (hB.symm.trans c.symm)
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hN⟩ := nineCycle_iff.mp h9
  have hne := N.rows_ne hr h
  obtain ⟨-, cA⟩ := N.at_nine hr hN
  obtain ⟨-, cB⟩ := N.at_nine hr (NineAt.swap hN)
  obtain ⟨c1, c2, -, c4⟩ : N.d A 1 = (B, b0) ∧ N.d A 2 = u ∧ a0 = N.σ A 1 ∧ a2 = N.σ A 2 :=
    cA.resolve_right fun c => hne (hB.symm.trans (congrArg Prod.fst c.1).symm)
  rcases nine_cases hr hN with ⟨huw, t1, t2⟩ | ⟨⟨r1, r2, r3⟩, ⟨z1, z2, z3⟩, o1, o2, o3⟩
  · exact absurd (by rw [c2]; exact t1) hn2
  · have nw : ¬ NineCycle G B w.1 := fun c => by have := (nine_types hr c).2; omega
    obtain ⟨f1, f2, -, f4⟩ : N.d B 1 = (A, a0) ∧ N.d B 2 = w ∧ b0 = N.σ B 1 ∧ b2 = N.σ B 2 :=
      cB.resolve_right fun c => nw (by
        rw [← c.2.1]
        exact ((N.ok B).two hqB).2.2.2.2 (by rw [c.1]; exact NineCycle.swap h9))
    obtain ⟨-, -, h21, -, -, -, -, -, -, -, -, -, -, huv, -, -, e1, e2, e3, e4, -, -⟩ := hN
    rw [c4] at e2 e3
    rw [f4] at e4
    refine ⟨v, by rw [f1], fun x => ⟨fun hx => ?_, ?_⟩, ?_, z2, ?_, ?_, ?_, o2, by
      rw [c2]; exact o1⟩
    · rcases nbr_cases G (G.symm e2) e3 huv (G.symm hx.1) with rfl | rfl
      · -- `u` has both neighbours in the row `A`
        have hc :=
          nbr_cases G (G.symm e1) e2
          (fun e => h21 (by rw [c4]; exact (congrArg Prod.snd e).symm)) hx.2
        rcases hc with e | e <;> exact absurd (congrArg Prod.fst e).symm hAB
      · rfl
    · rintro rfl
      exact ⟨G.symm e3, e4⟩
    · ext x
      simp only [nbrs, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · exact nbr_cases G (G.symm e3) e4 (fun e => hAB (congrArg Prod.fst e))
      · rintro (rfl | rfl)
        · exact G.symm e3
        · exact e4
    · rw [c2]; exact r1.symm
    · rw [f2]; exact r2
    · rw [c2, f2]; exact r3

/-- Three rows of role 2 are pairwise joined by three-edge links. -/
theorem folded (hr : Reduced G) {A : R} (h : qtype G A = 2) (h2 : role G A = 2) :
    NineCycle G (N.d A 1).1 (N.d A 2).1 := by
  have k1 := (N.role_one hr h).mp (by omega)
  have k2 := (N.role_two hr h).mp h2.ge
  obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, hN⟩ := nineCycle_iff.mp k1
  obtain ⟨-, cA⟩ := N.at_nine hr hN
  obtain ⟨c1, c2, -, -⟩ := cA.resolve_right fun c => N.rows_ne hr h (congrArg Prod.fst c.1).symm
  rcases nine_cases hr hN with ⟨-, -, t2⟩ | ⟨-, ⟨z1, -⟩, -⟩
  · rw [c2]; exact t2
  · rw [c2] at k2
    have := (nine_types hr k2).2
    omega

/-! ## The hubs -/

/-- The layout without padding and twelve rows; `roots` does not depend on them. -/
def base0 : Layout G where
  σ := N.σ
  d := N.d
  br A := if h : ∃ v, G.adj v (A, N.σ A 2) ∧
    G.adj v ((N.d A 1).1, N.σ (N.d A 1).1 2) then h.choose else (A, 0)
  hub _ := none
  pad _ := ∅
  T _ := ∅

theorem donors_eq (hr : Reduced G) (A : R) : donors G A = (N.base0.dix A).image (N.base0.d A) := by
  unfold Layout.dix
  rcases hr.receiving.types A with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), image_empty]
    exact card_eq_zero.mp h
  · rw [ite_eq_right (by omega), ite_eq_left h, ((N.ok A).two h).1]
    simp [base0, image_insert]
  · rw [ite_eq_left h, ((N.ok A).three h).1]
    simp [base0, image_insert]

/-- A root of `A` is a donor to `A`, or a label of `A` hit by two donors. -/
theorem root_cases (hr : Reduced G) {A : R} {v : Vertex R} (h : v ∈ N.base0.roots A) :
    v ∈ donors G A ∨
      (v.1 = A ∧ ∃ u ∈ donors G A, ∃ u' ∈ donors G A, u ≠ u' ∧ G.adj v u ∧ G.adj v u') := by
  unfold Layout.roots at h
  rw [← N.donors_eq hr, mem_union] at h
  rcases h with h | h
  · right
    rcases hr.receiving.types A with h0 | h2 | h3
    · simp [h0] at h
    · obtain ⟨hd, hne, t1, t2, -⟩ := (N.ok A).two h2
      rw [ite_eq_right (by omega), ite_eq_left h2, mem_singleton] at h
      subst h
      exact ⟨rfl, N.d A 1, by rw [hd]; simp, N.d A 2, by rw [hd]; simp, hne,
        G.symm ((t1 0).mpr (by simp)),
        G.symm ((t2 0).mpr (by simp))⟩
    · obtain ⟨hd, h12, h13, h23, t1, t2, t3⟩ := (N.ok A).three h3
      rw [ite_eq_left h3] at h
      simp only [mem_insert, mem_singleton] at h
      have m1 : N.d A 1 ∈ donors G A := by rw [hd]; simp
      have m2 : N.d A 2 ∈ donors G A := by rw [hd]; simp
      have m3 : N.d A 3 ∈ donors G A := by rw [hd]; simp
      rcases h with rfl | rfl | rfl
      · exact ⟨rfl, _, m2, _, m3, h23, G.symm ((t2 0).mpr (by simp)), G.symm ((t3 0).mpr (by simp))⟩
      · exact ⟨rfl, _, m1, _, m3, h13, G.symm ((t1 1).mpr (by simp)), G.symm ((t3 1).mpr (by simp))⟩
      · exact ⟨rfl, _, m1, _, m2, h12, G.symm ((t1 2).mpr (by simp)), G.symm ((t2 2).mpr (by simp))⟩
  · exact .inl h

theorem roots_unique (hr : Reduced G) {A B : R} {v : Vertex R} (hA : v ∈ N.base0.roots A)
    (hB : v ∈ N.base0.roots B) :
    A = B := by
  -- a donor to `A` has all neighbours in the row `A`
  have key : ∀ {A : R} {v x : Vertex R}, v ∈ donors G A → G.adj v x → x.1 = A := by
    intro A v x hv hx
    obtain ⟨a, a', ha, e, e'⟩ := exists_two_of_mem_donors hv
    rcases nbr_cases G e e' (by simpa using ha) hx with rfl | rfl <;> rfl
  have mix : ∀ {A B : R} {v : Vertex R}, v ∈ donors G A →
      (v.1 = B ∧ ∃ u ∈ donors G B, ∃ u' ∈ donors G B, u ≠ u' ∧ G.adj v u ∧ G.adj v u') → False := by
    rintro A B v hv ⟨-, u, hu, u', hu', hne, e, e'⟩
    exact hne (donor_rows hr hu hu' ((key hv e).trans (key hv e').symm))
  rcases N.root_cases hr hA with a | a <;> rcases N.root_cases hr hB with b | b
  · obtain ⟨x, _, _, e, _⟩ := exists_two_of_mem_donors b
    exact (key a e).symm
  · exact (mix a b).elim
  · exact (mix b a).elim
  · exact a.1.symm.trans b.1

/-! ## Hubs, padding, twelve rows -/

/-- The layout with its hubs. -/
def base1 : Layout G :=
  { N.base0 with hub := fun v => if h : ∃ A, v ∈ N.base0.roots A then some h.choose else none }

theorem hub1 (hr : Reduced G) (v : Vertex R) (A : R) : N.base1.hub v = some A ↔
    v ∈ N.base0.roots A := by
  show (if h : ∃ A, v ∈ N.base0.roots A then some h.choose else none) = some A ↔ _
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hA => N.roots_unique hr h.choose_spec hA⟩
  · exact ⟨fun e => by simp at e, fun hA => absurd ⟨A, hA⟩ h⟩

theorem exists_pad (hn : 13 ≤ Fintype.card R) (v : Vertex R) :
    ∃ t : Finset R, (N.base1.hub v ≠ none → t = ∅) ∧ Disjoint ((nbrs G v).image Prod.fst) t ∧
      (∀ j ∈ t, j ≠ v.1 ∧ ∀ a b, ¬ G.adj (v.1, a) (j, b)) ∧
      (N.base1.hub v = none → ((nbrs G v).image Prod.fst ∪ t).card = 2) := by
  by_cases hh : N.base1.hub v = none
  · -- the rows joined to the row of `v`
    set S : Finset R := univ.biUnion fun a : Label => (nbrs G (v.1, a)).image Prod.fst with hS
    have hSc : S.card ≤ 8 := by
      refine le_trans card_biUnion_le ?_
      refine le_trans (sum_le_sum fun a _ => card_image_le.trans (nbrs_card (G := G) (v.1, a))) ?_
      simp
    set I := (nbrs G v).image Prod.fst with hI
    have hIc : I.card ≤ 2 := card_image_le.trans (nbrs_card (G := G) v)
    have hIS : I ⊆ S := fun x hx => mem_biUnion.mpr ⟨v.2, mem_univ _, hx⟩
    have hav : 2 - I.card ≤ ((insert v.1 S)ᶜ).card := by
      have := card_insert_le v.1 S
      rw [card_compl]
      omega
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hav
    have hd : Disjoint I t := disjoint_left.mpr fun x hx hxt =>
      mem_compl.mp (ht hxt) (mem_insert_of_mem (hIS hx))
    refine ⟨t, fun c => absurd hh c, hd, fun j hj => ?_, fun _ => ?_⟩
    · have hj' := mem_compl.mp (ht hj)
      rw [mem_insert, not_or] at hj'
      refine ⟨hj'.1, fun a b e => hj'.2 ?_⟩
      exact mem_biUnion.mpr
        ⟨a, mem_univ _, mem_image.mpr ⟨(j, b), mem_filter.mpr ⟨mem_univ _, e⟩, rfl⟩⟩
    · rw [card_union_of_disjoint hd, htc]
      omega
  · exact ⟨∅, fun _ => rfl, disjoint_empty_right _, by simp, fun c => absurd c hh⟩

/-- The layout with its padding. -/
def base2 (hn : 13 ≤ Fintype.card R) : Layout G :=
  { N.base1 with pad := fun v => (N.exists_pad hn v).choose }

theorem star_le (hr : Reduced G) (hn : 13 ≤ Fintype.card R) (v : Vertex R) :
    ((N.base2 hn).star v).card ≤ 3 ∧ v.1 ∉ (N.base2 hn).star v := by
  obtain ⟨-, -, p3, p4⟩ := (N.exists_pad hn v).choose_spec
  unfold Layout.star
  split
  · rename_i A hA
    have hv := (N.hub1 hr v A).mp hA
    refine ⟨?_, notMem_erase _ _⟩
    set D := ((N.base2 hn).dix A).image fun j => ((N.base2 hn).d A j).1 with hD
    have hDe : D = (donors G A).image Prod.fst := by
      rw [N.donors_eq hr A, image_image]
      rfl
    have hDc : D.card ≤ 3 := by
      rw [hDe]
      refine card_image_le.trans ?_
      rcases hr.receiving.types A with h | h | h <;> unfold qtype at h <;> omega
    have hmem : v.1 ∈ insert A D := by
      rcases N.root_cases hr hv with h | h
      · rw [hDe]
        exact mem_insert_of_mem (mem_image_of_mem _ h)
      · rw [h.1]
        exact mem_insert_self _ _
    rw [card_erase_of_mem hmem]
    have := card_insert_le A D
    omega
  · rename_i hh
    refine ⟨le_of_eq_of_le (p4 hh) (by norm_num), fun hm => ?_⟩
    rcases mem_union.mp hm with h | h
    · obtain ⟨w, hw, e⟩ := mem_image.mp h
      exact G.cross (mem_filter.mp hw).2 e.symm
    · exact (p3 _ h).1 rfl

theorem exists_twelve (hr : Reduced G) (hn : 13 ≤ Fintype.card R) (A : R) :
    ∃ T : Finset R, T.card = 12 ∧ A ∉ T ∧ ∀ a, (N.base2 hn).star (A, a) ⊆ T := by
  set U : Finset R := univ.biUnion fun a : Label => (N.base2 hn).star (A, a) with hU
  have hUc : U.card ≤ 12 := by
    refine le_trans card_biUnion_le ?_
    refine le_trans (sum_le_sum fun a _ => (N.star_le hr hn (A, a)).1) ?_
    simp
  have hsub : U ⊆ univ.erase A := by
    intro x hx
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hx
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    rintro rfl
    exact (N.star_le hr hn (x, a)).2 ha
  have hc : 12 ≤ (univ.erase A).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨T, h1, h2, h3⟩ := exists_subsuperset_card_eq hsub hUc hc
  exact ⟨T, h3, fun c => (mem_erase.mp (h2 c)).1 rfl, fun a =>
    (subset_biUnion_of_mem _ (mem_univ a)).trans h1⟩

/-- The layout. -/
def layout (hr : Reduced G) (hn : 13 ≤ Fintype.card R) : Layout G :=
  { N.base2 hn with T := fun A => (N.exists_twelve hr hn A).choose }

/-- The bridge of a row of role 1. -/
theorem br_spec (hr : Reduced G) {A : R} (h : qtype G A = 2) (h1 : role G A = 1) :
    G.adj (N.base0.br A) (A, N.σ A 2) ∧ G.adj (N.base0.br A) ((N.d A 1).1, N.σ (N.d A 1).1 2) := by
  obtain ⟨v, -, hv, -⟩ := N.separate hr h h1
  have hex : ∃ v, G.adj v (A, N.σ A 2) ∧ G.adj v ((N.d A 1).1, N.σ (N.d A 1).1 2) :=
    ⟨v, (hv v).mpr rfl⟩
  have e : N.base0.br A = hex.choose := dite_eq_left hex
  rw [e]
  exact hex.choose_spec

theorem good (hr : Reduced G) (hn : 13 ≤ Fintype.card R) : (N.layout hr hn).Good := by
  have hdix2 : ∀ {A : R}, qtype G A = 2 → ∀ j, j ∈ (N.layout hr hn).dix A ↔ j = 1 ∨ j = 2 := by
    intro A h j
    unfold Layout.dix
    rw [ite_eq_right (by omega), ite_eq_left h]
    simp
  have hdix3 :
      ∀ {A : R}, qtype G A = 3 → ∀ j, j ∈ (N.layout hr hn).dix A ↔ j = 1 ∨ j = 2 ∨ j = 3 := by
    intro A h j
    unfold Layout.dix
    rw [ite_eq_left h]
    simp
  have hdix : ∀ {A : R} {j : ℕ}, j ∈ (N.layout hr hn).dix A → N.d A j ∈ donors G A := by
    intro A j hj
    rw [N.donors_eq hr A]
    exact mem_image_of_mem (N.base0.d A) hj
  have hw : ∀ {p : ℕ × Label}, p ∈ Layout.wings → (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 2) := by
    intro p hp
    simp only [Layout.wings, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  have hmut : ∀ {A : R}, qtype G A = 2 → ∀ {p : ℕ × Label}, p ∈ Layout.wings →
      ((N.layout hr hn).Mutual A p.1 ↔ NineCycle G A (N.d A p.1).1) := by
    intro A h p hp
    unfold Layout.Mutual
    rcases hw hp with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (and_iff_right h).trans (N.role_one hr h)
    · exact (and_iff_right h).trans (N.role_two hr h)
  have hhub : ∀ v A, (N.layout hr hn).hub v = some A ↔ v ∈ (N.layout hr hn).roots A := N.hub1 hr
  have hpad := fun v => (N.exists_pad hn v).choose_spec
  have hT := fun A => (N.exists_twelve hr hn A).choose_spec
  refine
    { red := hr
      donors_eq := N.donors_eq hr
      d_row := ?_
      d_two := ?_
      d_three := ?_
      three_zero := ?_
      role_le := fun A h => N.role_le hr h
      mate := ?_
      nonmutual := ?_
      bridge := ?_
      apart := ?_
      folded := fun A h h2 => N.folded hr h h2
      hub_iff := hhub
      pad_hub := fun v => (hpad v).1
      pad_disj := fun v => (hpad v).2.1
      pad_apart := fun v => (hpad v).2.2.1
      star_card := ?_
      T_card := fun A => (hT A).1
      T_not := fun A => (hT A).2.1
      star_T := fun A => (hT A).2.2 }
  · intro A i hi j hj e
    have hij := donor_rows hr (hdix hi) (hdix hj) e
    rcases hr.receiving.types A with h | h | h
    · simp [Layout.dix, h] at hi
    · have := ((N.ok A).two h).2.1
      rcases (hdix2 h i).mp hi with rfl | rfl <;> rcases (hdix2 h j).mp hj with rfl | rfl <;>
        first | rfl | exact absurd hij this | exact absurd hij.symm this
    · obtain ⟨-, h1, h2, h3, -⟩ := (N.ok A).three h
      rcases (hdix3 h i).mp hi with rfl | rfl | rfl
        <;> rcases (hdix3 h j).mp hj with rfl | rfl | rfl <;>
        first
        | rfl | exact absurd hij h1 | exact absurd hij h2 | exact absurd hij h3
        | exact absurd hij.symm h1 | exact absurd hij.symm h2 | exact absurd hij.symm h3
  · intro A h j hj a
    obtain ⟨-, -, t1, t2, -⟩ := (N.ok A).two h
    rcases (hdix2 h j).mp hj with rfl | rfl
    · exact (t1 a).trans (or_congr Iff.rfl Fin.ext_iff)
    · exact (t2 a).trans (or_congr Iff.rfl Fin.ext_iff)
  · intro A h j hj a
    obtain ⟨-, -, -, -, t1, t2, t3⟩ := (N.ok A).three h
    have f : ∀ a : Label, ((a = 1 ∨ a = 2) ↔ a ≠ 3 ∧ a.val + 1 ≠ 1) ∧
        ((a = 0 ∨ a = 2) ↔ a ≠ 3 ∧ a.val + 1 ≠ 2) ∧
        ((a = 0 ∨ a = 1) ↔ a ≠ 3 ∧ a.val + 1 ≠ 3) := by decide
    rcases (hdix3 h j).mp hj with rfl | rfl | rfl
    · exact (t1 a).trans (f a).1
    · exact (t2 a).trans (f a).2.1
    · exact (t3 a).trans (f a).2.2
  · intro A h j hj
    obtain ⟨a, _, _, e, _⟩ := exists_two_of_mem_donors (hdix hj)
    exact hr.receiving.q3_nbrs A a _ h (G.symm e)
  · intro A p hp hM
    have h9 := (hmut hM.1 hp).mp hM
    obtain ⟨j', a', hj', e1, e2, e3⟩ := N.mate hr hM.1 (hw hp) h9
    have hp' : ((j', a') : ℕ × Label) ∈ Layout.wings := by
      rcases hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Layout.wings]
    have hqB := (nine_types hr h9).2
    refine ⟨(j', a'), hp', (hmut hqB hp').mpr ?_, e1, e2, e3, h9⟩
    show NineCycle G _ (N.d (N.d A p.1).1 j').1
    rw [e2]
    exact NineCycle.swap h9
  · intro A h p hp hM
    have hd : N.d A p.1 ∈ donors G A := by
      rcases hw hp with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact N.mem1 h
      · exact N.mem2 h
    exact donor_zero hr hd fun h9 => hM ((hmut h hp).mpr h9)
  · intro A h h1
    obtain ⟨v, hBA, hv, hnb, hz, r1, r2, r3, -, -⟩ := N.separate hr h h1
    have hbr : N.base0.br A = v := (hv _).mp (N.br_spec hr h h1)
    have h9 := (N.role_one hr h).mp h1.ge
    have hqB := (nine_types hr h9).2
    obtain ⟨_, _, _, _, _, hrole⟩ := N.mate hr h (.inl ⟨rfl, rfl⟩) h9
    have hbrB := N.br_spec hr hqB (hrole.trans h1)
    rw [hBA] at hbrB
    have e2 : N.base0.br (N.d A 1).1 = v := (hv _).mp ⟨hbrB.2, hbrB.1⟩
    have hAB : A ≠ (N.d A 1).1 := by
      obtain ⟨x, _, _, e, _⟩ := exists_two_of_mem_donors (N.mem1 h)
      exact fun c => G.cross e c.symm
    have hhn : (N.layout hr hn).hub v = none := by
      by_contra hc
      obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.mp hc
      rcases N.root_cases hr ((hhub v C).mp hC) with hd | ⟨e, u, hu, -⟩
      · obtain ⟨x, x', hx, f1, f2⟩ := exists_two_of_mem_donors hd
        have g1 : G.adj v (A, N.σ A 2) := ((hv v).mpr rfl).1
        have g2 := ((hv v).mpr rfl).2
        have c1 := nbr_cases G f1 f2 (by simpa using hx) g1
        have c2 := nbr_cases G f1 f2 (by simpa using hx) g2
        have k1 : A = C := by rcases c1 with e | e <;> exact congrArg Prod.fst e
        have k2 : (N.d A 1).1 = C := by rcases c2 with e | e <;> exact congrArg Prod.fst e
        exact hAB (k1.trans k2.symm)
      · rw [e] at hz
        exact qtype_ne_zero hu hz
    show N.base0.br (N.d A 1).1 = N.base0.br A ∧ nbrs G (N.base0.br A) = _ ∧
      qtype G (N.base0.br A).1 = 0 ∧
      (N.layout hr hn).hub (N.base0.br A) = none ∧ (N.base0.br A).1 ≠ _ ∧ (N.base0.br A).1 ≠ _ ∧ _
    rw [hbr, e2]
    exact ⟨rfl, hnb, hz, hhn, r1, r2, r3⟩
  · intro A h h1 a
    obtain ⟨v, -, hv, -, -, -, -, -, o1, o2⟩ := N.separate hr h h1
    have hbr : N.base0.br A = v := (hv _).mp (N.br_spec hr h h1)
    show (∀ x : Vertex R, x.1 = A ∨ x.1 = (N.d A 1).1 → G.adj ((N.base0.br A).1, a) x →
      ((N.base0.br A).1, a) = N.base0.br A) ∧ _
    rw [hbr]
    exact ⟨fun x hx e => o1 x (v.1, a) hx rfl (G.symm e), fun x hx e =>
      o2 x ((N.d A 2).1, a) hx rfl (G.symm e)⟩
  · intro v hv
    have h2 := (hpad v).2.2.2 hv
    unfold Layout.star
    rw [hv]
    exact h2

end Numbering

/-- **A layout exists.** -/
theorem exists_good (hr : Reduced G) (hn : 13 ≤ Fintype.card R) : ∃ L : Layout G, L.Good := by
  obtain ⟨N⟩ := exists_numbering hr
  exact ⟨N.layout hr hn, N.good hr hn⟩

end DegreeTwo.Entropy
