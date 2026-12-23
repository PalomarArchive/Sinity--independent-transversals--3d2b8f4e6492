module

public import DegreeTwo.Main
public import DegreeTwo.Ring
public import RingExamples.RowSizes

@[expose] public section

/-!
# The bound for simple graphs, and list colourings

`crossGraph` turns a simple graph on labelled rows whose vertices have at most two neighbours in the
other rows into a `Graph`. With it, `MainBound` gives `RingExamples.DegreeTwoBound`
(`degreeTwoBound_of_mainBound`), and for list colourings with four colours per vertex, where each
colour of a vertex occurs in the lists of at most two of its neighbours:

* `listColouring_bound`: there are at least `2 ^ (n + 1)` proper colourings;
* `listColouring_strict`: there are more if `n ≥ 3`, given the equality case. A ring does not come
  from lists, since there two labels of one row have a common neighbour.
-/

noncomputable section
open Classical
namespace DegreeTwo

variable {R : Type} [Fintype R]

/-- The conflicts between different rows of a simple graph. -/
def crossGraph (H : SimpleGraph (Σ _ : R, Label)) (hd : ∀ v, RingExamples.crossDegree H v ≤ 2) :
    Graph R where
  adj x y := x.1 ≠ y.1 ∧ H.Adj ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  cross h := h.1
  cap x := by
    refine le_trans ?_ (hd ⟨x.1, x.2⟩)
    refine Set.ncard_le_ncard_of_injOn (fun y => (⟨y.1, y.2⟩ : Σ _ : R, Label)) ?_ ?_
      (Set.toFinite _)
    · exact fun y hy => ⟨hy.1.symm, hy.2⟩
    · rintro ⟨i, a⟩ _ ⟨j, b⟩ _ h
      simpa using h

theorem count_crossGraph (H : SimpleGraph (Σ _ : R, Label))
    (hd : ∀ v, RingExamples.crossDegree H v ≤ 2) :
    count (crossGraph H hd) = RingExamples.count H := by
  unfold count RingExamples.count
  rw [Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun x =>
    ⟨fun h r s hrs e => h r s ⟨hrs, e⟩, fun h r s e => h r s e.1 e.2⟩

/-- The bound for simple graphs with `n ≥ 1` rows of four labels. -/
theorem degreeTwoBound_of_mainBound (H : MainBound) : RingExamples.DegreeTwoBound := by
  intro n hn G hd
  have h := H n hn (Fin n) (crossGraph G hd) (Fintype.card_fin n)
  unfold Bound at h
  rwa [count_crossGraph, Fintype.card_fin] at h

/-! ## List colourings -/

variable {C : Type}

/-- The proper colourings of `G` with a colour from the list `L v` for every vertex `v`. -/
def ListColouring (G : SimpleGraph R) (L : R → Finset C) : Type :=
  {f : R → C // (∀ v, f v ∈ L v) ∧ ∀ v w, G.Adj v w → f v ≠ f w}

/-- The conflicts of a list colouring: `l v` numbers the four colours of `v`. -/
def listGraph (G : SimpleGraph R) (l : R → Label → C) (hl : ∀ v, Function.Injective (l v))
    (hd : ∀ v a, {w | G.Adj v w ∧ l v a ∈ Set.range (l w)}.ncard ≤ 2) : Graph R where
  adj x y := G.Adj x.1 y.1 ∧ l x.1 x.2 = l y.1 y.2
  symm h := ⟨h.1.symm, h.2.symm⟩
  cross h := h.1.ne
  cap x := by
    refine le_trans ?_ (hd x.1 x.2)
    refine Set.ncard_le_ncard_of_injOn Prod.fst ?_ ?_ (Set.toFinite _)
    · exact fun y hy => ⟨hy.1, y.2, hy.2.symm⟩
    · rintro ⟨i, a⟩ h1 ⟨j, b⟩ h2 h
      obtain rfl : i = j := h
      exact Prod.ext rfl (hl i (h1.2.symm.trans h2.2))

theorem count_listGraph (G : SimpleGraph R) (l : R → Label → C)
    (hl : ∀ v, Function.Injective (l v))
    (hd : ∀ v a, {w | G.Adj v w ∧ l v a ∈ Set.range (l w)}.ncard ≤ 2) (L : R → Finset C)
    (hL : ∀ v c, c ∈ L v ↔ c ∈ Set.range (l v)) :
    count (listGraph G l hl hd) = Nat.card (ListColouring G L) := by
  unfold count
  rw [Fintype.card_eq_nat_card]
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨fun v => l v (x.1 v),
    fun v => (hL v _).mpr ⟨_, rfl⟩, fun v w e h => x.2 v w ⟨e, h⟩⟩) ⟨?_, ?_⟩)
  · intro x y h
    exact Subtype.ext (funext fun v => hl v (congrFun (congrArg Subtype.val h) v))
  · rintro ⟨f, h1, h2⟩
    choose x hx using fun v => (hL v _).mp (h1 v)
    refine ⟨⟨x, fun v w e => h2 v w e.1 ?_⟩, Subtype.ext (funext hx)⟩
    rw [← hx v, ← hx w]
    exact e.2

omit [Fintype R] in
/-- Lists of four colours, numbered. -/
theorem exists_numbering (L : R → Finset C) (h4 : ∀ v, (L v).card = 4) :
    ∃ l : R → Label → C, (∀ v, Function.Injective (l v)) ∧ ∀ v c, c ∈ L v ↔
      c ∈ Set.range (l v) := by
  refine ⟨fun v a => ((L v).equivFinOfCardEq (h4 v)).symm a, fun v a b h => ?_, fun v c => ?_⟩
  · exact ((L v).equivFinOfCardEq (h4 v)).symm.injective (Subtype.ext h)
  · constructor
    · exact fun h => ⟨(L v).equivFinOfCardEq (h4 v) ⟨c, h⟩, by simp⟩
    · rintro ⟨a, rfl⟩
      exact (((L v).equivFinOfCardEq (h4 v)).symm a).2

variable (G : SimpleGraph R) (L : R → Finset C)

/-- The conflicts between lists of four colours, if each colour of a vertex occurs in the lists of
at most two neighbours: a graph in which two labels of one row have no common neighbour. -/
theorem exists_listGraph (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    ∃ K : Graph R, count K = Nat.card (ListColouring G L) ∧
      ∀ x x' y, K.adj x y → K.adj x' y → x.1 = x'.1 → x = x' := by
  obtain ⟨l, hl, hL⟩ := exists_numbering L h4
  have hd' : ∀ v a, {w | G.Adj v w ∧ l v a ∈ Set.range (l w)}.ncard ≤ 2 := fun v a => by
    have h := hd v (l v a) ((hL v _).mpr ⟨a, rfl⟩)
    simpa only [hL] using h
  refine ⟨listGraph G l hl hd', count_listGraph G l hl hd' L hL, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ y h1 h2 h
  obtain rfl : i = j := h
  exact Prod.ext rfl (hl i (h1.2.trans h2.2.symm))

/-- **List colourings.** With lists of four colours, each colour of a vertex in the lists of at most
two neighbours, there are at least `2 ^ (n + 1)` proper colourings. -/
theorem listColouring_bound (H : MainBound) [Nonempty R] (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) ≤ Nat.card (ListColouring G L) := by
  obtain ⟨K, hK, -⟩ := exists_listGraph G L h4 hd
  exact hK ▸ H _ Fintype.card_pos R K rfl

/-- For at least three vertices the bound for list colourings is strict. -/
theorem listColouring_strict (H : MainBound)
    (hs : ∀ K : Graph R, Sharp K → Ring K) (h3 : 3 ≤ Fintype.card R)
    (h4 : ∀ v, (L v).card = 4) (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) < Nat.card (ListColouring G L) := by
  obtain ⟨K, hK, hinj⟩ := exists_listGraph G L h4 hd
  rw [← hK]
  refine lt_of_le_of_ne (H _ (by omega) R K rfl) fun e => ?_
  obtain ⟨σ, p, -, hp⟩ := hs K e.symm
  obtain ⟨i⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have key (b : Fin 2) : K.adj (i, (p i).symm (true, b)) (σ i, (p (σ i)).symm (false, 0)) :=
    (hp _ _ _ _).mpr (.inl ⟨rfl, by simp, by simp⟩)
  simpa using hinj _ _ _ (key 0) (key 1) rfl

end DegreeTwo
