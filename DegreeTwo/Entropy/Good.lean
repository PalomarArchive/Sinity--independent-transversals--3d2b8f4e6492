module

public import DegreeTwo.Entropy.Assembly

@[expose] public section

/-!
# The properties of a layout

`Good L` is the interface between the construction of a layout (from `Reduced G` and `13 ≤ n`) and
the parts of `Layout.Checks`. The other parts use a layout only through these fields and the fields
of `Reduced`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
variable {R : Type} [Fintype R] {G : Graph R}

theorem mem_nbrs {v w : Vertex R} : w ∈ nbrs G v ↔ G.adj v w := by simp [nbrs]

theorem nbrs_card (v : Vertex R) : (nbrs G v).card ≤ 2 := by
  have h := G.cap v
  have e : {y | G.adj v y} = ((nbrs G v : Finset (Vertex R)) : Set (Vertex R)) := by
    ext w; simp [nbrs]
  rwa [e, Set.ncard_coe_finset] at h

theorem free_card_le (x : Choice R) (r : R) : (free G x r).card ≤ 4 :=
  (card_le_univ _).trans (by simp)

theorem self_free {x : Choice R} (hx : Legal G x) (r : R) : x r ∈ free G x r := by
  simpa [free, freeOn] using fun j => hx r j

/-- The properties of a layout that the argument uses. -/
structure Layout.Good (L : Layout G) : Prop where
  red : Reduced G
  /-- the donors of a row that receives any -/
  donors_eq : ∀ A, donors G A = (L.dix A).image (L.d A)
  /-- distinct donors lie in distinct rows -/
  d_row : ∀ A, ∀ i ∈ L.dix A, ∀ j ∈ L.dix A, (L.d A i).1 = (L.d A j).1 → i = j
  /-- type 2: the donor `j` hits the centre and the wing `j` -/
  d_two : ∀ A, qtype G A = 2 → ∀ j ∈ L.dix A, ∀ a, G.adj (L.d A j) (L.lab A a) ↔ a = 0 ∨ a.val = j
  /-- type 3: the donor `j` misses the spare and the core label `j - 1` -/
  d_three : ∀ A, qtype G A = 3 → ∀ j ∈ L.dix A, ∀ a, G.adj (L.d A j) (L.lab A a) ↔
    a ≠ 3 ∧ a.val + 1 ≠ j
  /-- type 3: the donors lie in rows of type 0 -/
  three_zero : ∀ A, qtype G A = 3 → ∀ j ∈ L.dix A, qtype G (L.d A j).1 = 0
  role_le : ∀ A, qtype G A = 2 → role G A ≤ 2
  /-- the donor of a mutual wing is a mutual wing of its own row, and conversely -/
  mate : ∀ A, ∀ p ∈ Layout.wings, L.Mutual A p.1 → ∃ p' ∈ Layout.wings,
    L.Mutual (L.d A p.1).1 p'.1 ∧
    L.d A p.1 = L.lab (L.d A p.1).1 p'.2 ∧ L.d (L.d A p.1).1 p'.1 = L.lab A p.2 ∧
    role G (L.d A p.1).1 = role G A ∧ NineCycle G A (L.d A p.1).1
  /-- the donor of a nonmutual wing lies in a row of type 0 -/
  nonmutual : ∀ A, qtype G A = 2 → ∀ p ∈ Layout.wings, ¬ L.Mutual A p.1 → qtype G (L.d A p.1).1 = 0
  /-- the bridge of a separate nine-cycle: the second neighbour of the nonmutual wing in both
  rows -/
  bridge : ∀ A, qtype G A = 2 → role G A = 1 →
    L.br (L.d A 1).1 = L.br A ∧ nbrs G (L.br A) = {L.lab A 2, L.lab (L.d A 1).1 2} ∧
      qtype G (L.br A).1 = 0 ∧
    L.hub (L.br A) = none ∧ (L.br A).1 ≠ (L.d A 2).1 ∧ (L.br A).1 ≠ (L.d (L.d A 1).1 2).1 ∧
    (L.d A 2).1 ≠ (L.d (L.d A 1).1 2).1
  /-- the rows of the outside labels of a separate nine-cycle have no further contact with its two
  rows -/
  apart : ∀ A, qtype G A = 2 → role G A = 1 → ∀ a,
    (∀ v : Vertex R, v.1 = A ∨ v.1 = (L.d A 1).1 → G.adj ((L.br A).1, a) v →
      ((L.br A).1, a) = L.br A) ∧
    (∀ v : Vertex R, v.1 = A ∨ v.1 = (L.d A 1).1 → G.adj ((L.d A 2).1, a) v →
      ((L.d A 2).1, a) = L.d A 2)
  /-- the folded case: three rows of role 2, pairwise joined by three-edge links -/
  folded : ∀ A, qtype G A = 2 → role G A = 2 → NineCycle G (L.d A 1).1 (L.d A 2).1
  hub_iff : ∀ v A, L.hub v = some A ↔ v ∈ L.roots A
  pad_hub : ∀ v, L.hub v ≠ none → L.pad v = ∅
  pad_disj : ∀ v, Disjoint ((nbrs G v).image Prod.fst) (L.pad v)
  pad_apart : ∀ v, ∀ j ∈ L.pad v, j ≠ v.1 ∧ ∀ a b, ¬ G.adj (v.1, a) (j, b)
  star_card : ∀ v, L.hub v = none → (L.star v).card = 2
  T_card : ∀ A, (L.T A).card = 12
  T_not : ∀ A, A ∉ L.T A
  star_T : ∀ A a, L.star (A, a) ⊆ L.T A

namespace Layout
variable {L : Layout G}

omit [Fintype R] in
theorem lab_cancel (L : Layout G) {A : R} {a b : Label} (h : L.lab A a = L.lab A b) : a = b :=
  (L.σ A).injective (congrArg Prod.snd h)

theorem Good.qtype_cases (h : L.Good) (A : R) : qtype G A = 0 ∨ qtype G A = 2 ∨ qtype G A = 3 :=
  h.red.receiving.types A

theorem Good.d_ne (h : L.Good) {A : R} {i j : ℕ} (hi : i ∈ L.dix A) (hj : j ∈ L.dix A)
    (hij : i ≠ j) : L.d A i ≠ L.d A j :=
  fun e => hij (h.d_row A i hi j hj (congrArg Prod.fst e))

theorem Good.partition (h : L.Good) (f : Vertex R → ℤ) :
    ∑ v, f v = ∑ A ∈ hubs L, ∑ v ∈ L.roots A, f v + ∑ v ∈ L.single, f v := by
  have hdis : ∀ A ∈ hubs L, ∀ B ∈ hubs L, A ≠ B → Disjoint (L.roots A) (L.roots B) := by
    intro A _ B _ hAB
    rw [disjoint_left]
    intro v hA hB
    have h1 := (h.hub_iff v A).mpr hA
    have h2 := (h.hub_iff v B).mpr hB
    exact hAB (Option.some.inj (h1.symm.trans h2))
  rw [← sum_biUnion hdis]
  have e : (hubs L).biUnion L.roots = univ.filter fun v => ¬ L.hub v = none := by
    ext v
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, _, hA⟩ hn
      rw [(h.hub_iff v A).mpr hA] at hn
      exact Option.some_ne_none _ hn
    · intro hn
      obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp hn
      have hv := (h.hub_iff v A).mp hA
      refine ⟨A, ?_, hv⟩
      simp only [hubs, mem_filter, mem_univ, true_and]
      intro h0
      simp [roots, dix, h0] at hv
  rw [e, add_comm]
  exact (sum_filter_add_sum_filter_not univ (fun v => L.hub v = none) f).symm

theorem mem_dix {A : R} {j : ℕ} :
    j ∈ L.dix A ↔ (qtype G A = 3 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
      (qtype G A = 2 ∧ (j = 1 ∨ j = 2)) := by
  unfold dix
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

theorem Good.mem_donors_iff (h : L.Good) {A : R} {u : Vertex R} :
    u ∈ donors G A ↔ ∃ j ∈ L.dix A, L.d A j = u := by
  rw [h.donors_eq A, mem_image]

/-- Every neighbour of a label lies in its star. -/
theorem Good.adj_star (h : L.Good) {v w : Vertex R} (hvw : G.adj v w) : w.1 ∈ L.star v := by
  have hne := G.cross hvw
  cases hh : L.hub v with
  | none =>
    simp only [star, hh]
    exact mem_union_left _ (mem_image.mpr ⟨w, mem_nbrs.mpr hvw, rfl⟩)
  | some B =>
    simp only [star, hh]
    refine mem_erase.mpr ⟨fun e => hne e.symm, ?_⟩
    have hv := (h.hub_iff v B).mp hh
    rw [roots, mem_union] at hv
    rcases hv with hv | hv
    · -- two donors are the neighbours
      have key : ∀ i j, i ∈ L.dix B → j ∈ L.dix B → i ≠ j → G.adj (L.d B i) v → G.adj (L.d B j) v →
          w.1 ∈ insert B ((L.dix B).image fun j => (L.d B j).1) := by
        intro i j hi hj hij h1 h2
        rcases nbr_cases G (G.symm h1) (G.symm h2) (h.d_ne hi hj hij) hvw with e | e
        · exact mem_insert_of_mem (mem_image.mpr ⟨i, hi, by rw [e]⟩)
        · exact mem_insert_of_mem (mem_image.mpr ⟨j, hj, by rw [e]⟩)
      split_ifs at hv with h3 h2
      · have m1 : 1 ∈ L.dix B := mem_dix.mpr (.inl ⟨h3, by simp⟩)
        have m2 : 2 ∈ L.dix B := mem_dix.mpr (.inl ⟨h3, by simp⟩)
        have m3 : 3 ∈ L.dix B := mem_dix.mpr (.inl ⟨h3, by simp⟩)
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact key 2 3 m2 m3 (by decide) ((h.d_three B h3 2 m2 0).mpr (by decide))
            ((h.d_three B h3 3 m3 0).mpr (by decide))
        · exact key 1 3 m1 m3 (by decide) ((h.d_three B h3 1 m1 1).mpr (by decide))
            ((h.d_three B h3 3 m3 1).mpr (by decide))
        · exact key 1 2 m1 m2 (by decide) ((h.d_three B h3 1 m1 2).mpr (by decide))
            ((h.d_three B h3 2 m2 2).mpr (by decide))
      · have m1 : 1 ∈ L.dix B := mem_dix.mpr (.inr ⟨h2, by simp⟩)
        have m2 : 2 ∈ L.dix B := mem_dix.mpr (.inr ⟨h2, by simp⟩)
        rw [mem_singleton] at hv
        subst hv
        exact key 1 2 m1 m2 (by decide) ((h.d_two B h2 1 m1 0).mpr (.inl rfl))
          ((h.d_two B h2 2 m2 0).mpr (.inl rfl))
      · simp at hv
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      obtain ⟨p, q, hpq, hp, hq⟩ := exists_two_of_mem_donors ((h.mem_donors_iff).mpr ⟨j, hj, rfl⟩)
      rcases nbr_cases G hp hq (fun e => hpq (congrArg Prod.snd e)) hvw with e | e <;>
      · rw [e]; exact mem_insert_self _ _

theorem Good.adj_T (h : L.Good) {A : R} {a : Label} {w : Vertex R} (hw : G.adj (A, a) w) :
    w.1 ∈ L.T A :=
  h.star_T A a (h.adj_star hw)

end Layout
end DegreeTwo.Entropy
