module

public import DegreeTwo.Nine.Statement
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The nine-cycle exception: relabeling and reflection

The predicates of `DegreeTwo.Nine.Statement` are invariant under relabeling the rows
(`Graph.relabel`), and the nine-cycle configuration can be read from the other row
(`NineAt.swap`, the reflection of the note). `nine_of_canon` reduces the Proposition to the labels
`a0, a1, a2, a3 = 0, 1, 2, 3` and `b0, b1, b2, b3 = 0, 1, 2, 3`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Nine
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R}

/-- The vertex of `G` that the vertex `x` of `G.relabel π` stands for. -/
def relV (π : R → Equiv.Perm Label) (x : Vertex R) : Vertex R := (x.1, π x.1 x.2)

omit [Fintype R] in
theorem relV_injective (π : R → Equiv.Perm Label) : Function.Injective (relV π) := by
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ hxy
  simp only [relV, Prod.mk.injEq] at hxy
  obtain ⟨rfl, h2⟩ := hxy
  rw [(π x1).injective h2]

omit [Fintype R] in
theorem relV_surjective (π : R → Equiv.Perm Label) : Function.Surjective (relV π) := by
  intro x
  refine ⟨(x.1, (π x.1).symm x.2), ?_⟩
  show (x.1, π x.1 ((π x.1).symm x.2)) = x
  rw [Equiv.apply_symm_apply]

omit [Fintype R] in
theorem relabel_adj_relV (G : Graph R) (π : R → Equiv.Perm Label) (x y : Vertex R) :
    (G.relabel π).adj x y ↔ G.adj (relV π x) (relV π y) := Iff.rfl

omit [Fintype R] in
theorem relV_relabelRow_self (t : R) (σ : Equiv.Perm Label) (a : Label) :
    relV (relabelRow t σ) (t, a) = (t, σ a) := by
  show (t, relabelRow t σ t a) = (t, σ a)
  rw [relabelRow_self]

omit [Fintype R] in
theorem relV_relabelRow_of_ne {t : R} (σ : Equiv.Perm Label) {x : Vertex R} (h : x.1 ≠ t) :
    relV (relabelRow t σ) x = x := by
  show (x.1, relabelRow t σ x.1 x.2) = x
  rw [relabelRow_of_ne σ h]
  rfl

omit [Fintype R] in
theorem relV_ne {π : R → Equiv.Perm Label} {x y : Vertex R} (h : relV π x ≠ relV π y) : x ≠ y :=
  fun e => h (congrArg (relV π) e)

omit [Fintype R] in
theorem hits_card_relV (G : Graph R) (π : R → Equiv.Perm Label) (t : R) (x : Vertex R) :
    (hits G t (relV π x)).card = (hits (G.relabel π) t x).card := by
  rw [hits_relabel G π t (relV π x), Finset.card_map]
  congr 2
  show (x.1, (π x.1).symm (π x.1 x.2)) = x
  rw [Equiv.symm_apply_apply]

theorem mem_donors_relV (G : Graph R) (π : R → Equiv.Perm Label) (t : R) (x : Vertex R) :
    relV π x ∈ donors G t ↔ x ∈ donors (G.relabel π) t := by
  simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hits_card_relV]

/-! ## Invariance of the predicates -/

theorem donors_card_relabel (G : Graph R) (π : R → Equiv.Perm Label) (t : R) :
    (donors (G.relabel π) t).card = (donors G t).card := by
  have e : donors G t = (donors (G.relabel π) t).map ⟨relV π, relV_injective π⟩ := by
    ext u
    obtain ⟨x, rfl⟩ := relV_surjective π u
    rw [Finset.mem_map, mem_donors_relV]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rw [← relV_injective π hyx]
      exact hy
  rw [e, Finset.card_map]

omit [Fintype R] in
theorem FullRow.of_relabel (π : R → Equiv.Perm Label) {t : R} (h : FullRow (G.relabel π) t) :
    FullRow G t := by
  intro a
  obtain ⟨x, y, hxy, hx, hy⟩ := h ((π t).symm a)
  have e : relV π (t, (π t).symm a) = (t, a) := by
    show (t, π t ((π t).symm a)) = (t, a)
    rw [Equiv.apply_symm_apply]
  rw [relabel_adj_relV, e] at hx hy
  exact ⟨relV π x, relV π y, fun e' => hxy (relV_injective π e'), hx, hy⟩

omit [Fintype R] in
theorem OnlyAt.of_relabel (π : R → Equiv.Perm Label) {r s : R} {p : Vertex R}
    (h : OnlyAt (G.relabel π) r s p) : OnlyAt G r s (relV π p) := by
  intro x y
  obtain ⟨x, rfl⟩ := relV_surjective π x
  obtain ⟨y, rfl⟩ := relV_surjective π y
  intro hx hy hxy
  rw [h x y hx hy hxy]

omit [Fintype R] in
theorem NoEdges.of_relabel (π : R → Equiv.Perm Label) {t t' : R} (h : NoEdges (G.relabel π) t t') :
    NoEdges G t t' := by
  intro x y
  obtain ⟨x, rfl⟩ := relV_surjective π x
  obtain ⟨y, rfl⟩ := relV_surjective π y
  intro hx hy hxy
  exact h x y hx hy hxy

omit [Fintype R] in
theorem Scattered.of_relabel (π : R → Equiv.Perm Label) {t : R} (h : Scattered (G.relabel π) t) :
    Scattered G t := by
  intro q q' y
  obtain ⟨q, rfl⟩ := relV_surjective π q
  obtain ⟨q', rfl⟩ := relV_surjective π q'
  obtain ⟨y, rfl⟩ := relV_surjective π y
  intro hq hq' hne hqy
  exact h q q' y hq hq' (relV_ne hne) hqy

omit [Fintype R] in
theorem SharedPair.of_relabel (π : R → Equiv.Perm Label) {r s t : R} {p q o : Vertex R}
    (h : SharedPair (G.relabel π) r s t p q o) :
    SharedPair G r s t (relV π p) (relV π q) (relV π o) := by
  obtain ⟨⟨z1, z2, h1, h2, h3, h4, h5, h6, h7, a1, a2, a3, a4⟩, ho⟩ := h
  refine ⟨⟨relV π z1, relV π z2, h1, h2, h3, h4, h5, h6, h7, a1, a2, a3, a4⟩, ?_⟩
  intro y
  obtain ⟨y, rfl⟩ := relV_surjective π y
  exact ho y

theorem CycleRow.of_relabel (π : R → Equiv.Perm Label) {r s : R} {p : Vertex R}
    (h : CycleRow (G.relabel π) r s p) : CycleRow G r s (relV π p) :=
  ⟨FullRow.of_relabel π h.full, donors_of_relabel π h.noDonor, OnlyAt.of_relabel π h.only,
    Scattered.of_relabel π h.scattered⟩

theorem MidRow.of_relabel (π : R → Equiv.Perm Label) {r s : R} {p : Vertex R}
    (h : MidRow (G.relabel π) r s p) : MidRow G r s (relV π p) := by
  refine ⟨CycleRow.of_relabel π h.toCycleRow, ?_⟩
  intro q y x
  obtain ⟨q, rfl⟩ := relV_surjective π q
  obtain ⟨y, rfl⟩ := relV_surjective π y
  obtain ⟨x, rfl⟩ := relV_surjective π x
  intro hq hne hqy hx
  exact h.apart q y x hq (relV_ne hne) hqy hx

theorem SideRow.of_relabel (π : R → Equiv.Perm Label) {r s : R} {p e : Vertex R}
    (h : SideRow (G.relabel π) r s p e) : SideRow G r s (relV π p) (relV π e) := by
  refine ⟨CycleRow.of_relabel π h.toCycleRow, ?_, ?_⟩
  · intro q y x
    obtain ⟨q, rfl⟩ := relV_surjective π q
    obtain ⟨y, rfl⟩ := relV_surjective π y
    obtain ⟨x, rfl⟩ := relV_surjective π x
    intro hq hne hqy hx hyx
    rw [h.meets q y x hq (relV_ne hne) hqy hx hyx]
  · intro q y q' y'
    obtain ⟨q, rfl⟩ := relV_surjective π q
    obtain ⟨y, rfl⟩ := relV_surjective π y
    obtain ⟨q', rfl⟩ := relV_surjective π q'
    obtain ⟨y', rfl⟩ := relV_surjective π y'
    intro hq hne hqy hye hq' hne' hqy' hye'
    rw [h.once q y q' y' hq (relV_ne hne) hqy hye hq' (relV_ne hne') hqy' hye']

theorem ZRow.of_relabel (π : R → Equiv.Perm Label) {r s : R} {a3 b3 : Label} {u v w z : Vertex R}
    (h : ZRow (G.relabel π) r s a3 b3 u v w z) :
    ZRow G r s (π r a3) (π s b3) (relV π u) (relV π v) (relV π w) (relV π z) := by
  refine ⟨h.outside, donors_of_relabel π h.noDonor, OnlyAt.of_relabel π h.only, ?_⟩
  intro hu
  obtain ⟨h1, h2, h3, h4⟩ := h.single (fun z' ha hb => relV_injective π (hu (relV π z') ha hb))
  exact ⟨FullRow.of_relabel π h1, NoEdges.of_relabel π h2, NoEdges.of_relabel π h3,
    NoEdges.of_relabel π h4⟩

theorem NineTogether.of_relabel (π : R → Equiv.Perm Label) {r s : R} {a3 b3 : Label}
    {u v w : Vertex R} (h : NineTogether (G.relabel π) r s a3 b3 u v w) :
    NineTogether G r s (π r a3) (π s b3) (relV π u) (relV π v) (relV π w) := by
  refine ⟨h.rows, ?_, ?_, ?_, ?_⟩
  · rw [← donors_card_relabel G π r]; exact h.hitsA
  · rw [← donors_card_relabel G π s]; exact h.hitsB
  · show (donors G u.1).card = 2
    rw [← donors_card_relabel G π u.1]; exact h.hitsC
  · intro c3 h1 h2 h3
    obtain ⟨c, rfl⟩ : ∃ c, π u.1 c = c3 := ⟨(π u.1).symm c3, Equiv.apply_symm_apply _ _⟩
    have hne : ∀ x : Vertex R, ((relV π u).1, π u.1 c) ≠ relV π x → (u.1, c) ≠ x :=
      fun x hx e => hx (congrArg (relV π) e)
    obtain ⟨n1, n2, n3, hsp⟩ := h.off c (hne u h1) (hne v h2) (hne w h3)
    refine ⟨n1, n2, n3, ?_⟩
    rcases hsp with hh | hh | hh
    · exact Or.inl (SharedPair.of_relabel π hh)
    · exact Or.inr (Or.inl (SharedPair.of_relabel π hh))
    · exact Or.inr (Or.inr (SharedPair.of_relabel π hh))

theorem NineSeparate.of_relabel (π : R → Equiv.Perm Label) {r s : R} {a3 b3 : Label}
    {u v w : Vertex R} (h : NineSeparate (G.relabel π) r s a3 b3 u v w) :
    NineSeparate G r s (π r a3) (π s b3) (relV π u) (relV π v) (relV π w) := by
  refine ⟨h.rows, SideRow.of_relabel π h.rowA, MidRow.of_relabel π h.rowB,
    SideRow.of_relabel π h.rowC, ?_, ?_⟩
  · intro z
    obtain ⟨z, rfl⟩ := relV_surjective π z
    intro ha hb
    exact ZRow.of_relabel π (h.common z ha hb)
  · intro z z'
    obtain ⟨z, rfl⟩ := relV_surjective π z
    obtain ⟨z', rfl⟩ := relV_surjective π z'
    intro h1 h2 h3 h4 hne
    exact h.apart z z' h1 h2 h3 h4 (relV_ne hne)

omit [Fintype R] in
/-- The configuration in the relabeled graph. -/
theorem NineAt.to_relabel (π : R → Equiv.Perm Label) {r s : R} {a0 a1 a2 b0 b1 b2 : Label}
    {u v w : Vertex R}
    (h : NineAt G r s (π r a0) (π r a1) (π r a2) (π s b0) (π s b1) (π s b2)
      (relV π u) (relV π v) (relV π w)) :
    NineAt (G.relabel π) r s a0 a1 a2 b0 b1 b2 u v w := by
  obtain ⟨h01, h20, h21, g01, g20, g21, hl, hu1, hu2, hv1, hv2, hw1, hw2, huv, hvw, huw,
    e1, e2, e3, e4, e5, e6⟩ := h
  refine ⟨fun e => h01 (congrArg (π r) e), fun e => h20 (congrArg (π r) e),
    fun e => h21 (congrArg (π r) e), fun e => g01 (congrArg (π s) e),
    fun e => g20 (congrArg (π s) e), fun e => g21 (congrArg (π s) e), ?_,
    hu1, hu2, hv1, hv2, hw1, hw2, relV_ne huv, relV_ne hvw, relV_ne huw, e1, e2, e3, e4, e5, e6⟩
  ext ⟨a, b⟩
  have := Finset.ext_iff.mp hl (π r a, π s b)
  simp only [mem_link, relabel_adj, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Equiv.apply_eq_iff_eq] at this ⊢
  exact this

/-! ## The reflection -/

omit [Fintype R] in
/-- The reflection of the note: exchange the two rows and `a`, `c`. -/
theorem NineAt.swap {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (h : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) : NineAt G s r b0 b1 b2 a0 a1 a2 w v u := by
  obtain ⟨h01, h20, h21, g01, g20, g21, hl, hu1, hu2, hv1, hv2, hw1, hw2, huv, hvw, huw,
    e1, e2, e3, e4, e5, e6⟩ := h
  refine ⟨g01, g20, g21, h01, h20, h21, ?_, hw2, hw1, hv2, hv1, hu2, hu1,
    fun e => hvw e.symm, fun e => huv e.symm, fun e => huw e.symm,
    G.symm e6, G.symm e5, G.symm e4, G.symm e3, G.symm e2, G.symm e1⟩
  ext ⟨x, y⟩
  have := Finset.ext_iff.mp hl (y, x)
  simp only [mem_link, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this ⊢
  rw [show G.adj (s, x) (r, y) ↔ G.adj (r, y) (s, x) from ⟨G.symm, G.symm⟩, this]
  tauto

omit [Fintype R] in
theorem OnlyAt.comm {r s : R} {p : Vertex R} (h : OnlyAt G s r p) : OnlyAt G r s p :=
  fun x y hx hy hxy => h x y hx.symm hy hxy

theorem SideRow.comm {r s : R} {p e : Vertex R} (h : SideRow G s r p e) : SideRow G r s p e :=
  ⟨⟨h.full, h.noDonor, OnlyAt.comm h.only, h.scattered⟩,
    fun q y x hq hne hqy hx hyx => h.meets q y x hq hne hqy hx.symm hyx, h.once⟩

/-! ## Canonical labels -/

theorem exists_perm_four {a0 a1 a2 a3 : Label} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (h3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) :
    ∃ σ : Equiv.Perm Label, σ 0 = a0 ∧ σ 1 = a1 ∧ σ 2 = a2 ∧ σ 3 = a3 := by
  obtain ⟨h30, h31, h32⟩ := h3
  have hinj : Function.Injective ![a0, a1, a2, a3] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

/-- **Reduction to canonical labels.** It suffices to prove the Proposition when the labels of
the cycle in the two rows are `0, 1, 2` and the labels off the cycle are `3`. -/
theorem nine_of_canon
    (hcanon : ∀ (G : Graph R) (r s : R) (u v w : Vertex R), Crit G →
      NineAt G r s 0 1 2 0 1 2 u v w →
      NineTogether G r s 3 3 u v w ∨ NineSeparate G r s 3 3 u v w)
    {G : Graph R} (hmin : Crit G) {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R}
    (h : NineAt G r s a0 a1 a2 b0 b1 b2 u v w)
    (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) :
    NineTogether G r s a3 b3 u v w ∨ NineSeparate G r s a3 b3 u v w := by
  obtain ⟨h01, h20, h21, g01, g20, g21, hl, hu1, hu2, hv1, hv2, hw1, hw2, -⟩ := id h
  have hrs : r ≠ s := by
    have hm : (a0, b0) ∈ link G r s := by rw [hl]; simp
    exact G.cross (mem_link.mp hm)
  obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := exists_perm_four h01 h20.symm h21.symm ha3
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ := exists_perm_four g01 g20.symm g21.symm hb3
  obtain ⟨π, hπr, hπs, hπo⟩ : ∃ π : R → Equiv.Perm Label, π r = σ ∧ π s = τ ∧
      ∀ t, t ≠ r → t ≠ s → π t = 1 :=
    ⟨Function.update (Function.update (fun _ => 1) r σ) s τ,
      by rw [Function.update_of_ne hrs, Function.update_self],
      Function.update_self _ _ _,
      fun t htr hts => by rw [Function.update_of_ne hts, Function.update_of_ne htr]⟩
  have hfix : ∀ x : Vertex R, x.1 ≠ r → x.1 ≠ s → relV π x = x := by
    intro x hr hs
    show (x.1, π x.1 x.2) = x
    rw [hπo x.1 hr hs]
    rfl
  have hN : NineAt G r s (π r 0) (π r 1) (π r 2) (π s 0) (π s 1) (π s 2)
      (relV π u) (relV π v) (relV π w) := by
    rw [hfix u hu1 hu2, hfix v hv1 hv2, hfix w hw1 hw2, hπr, hπs, hσ0, hσ1, hσ2, hτ0, hτ1, hτ2]
    exact h
  rcases hcanon _ r s u v w (hmin.relabel π) (NineAt.to_relabel π hN) with hT | hS
  · have := NineTogether.of_relabel π hT
    rw [hfix u hu1 hu2, hfix v hv1 hv2, hfix w hw1 hw2, hπr, hπs, hσ3, hτ3] at this
    exact Or.inl this
  · have := NineSeparate.of_relabel π hS
    rw [hfix u hu1 hu2, hfix v hv1 hv2, hfix w hw1 hw2, hπr, hπs, hσ3, hτ3] at this
    exact Or.inr this

end DegreeTwo.Nine
