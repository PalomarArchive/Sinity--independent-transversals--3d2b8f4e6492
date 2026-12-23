module

public import DegreeTwo.Count.Struct

@[expose] public section

/-!
# The blocks of a nine-cycle

In the notation of `NineAt G r s a0 a1 a2 b0 b1 b2 u v w` (the note writes `A = 0123`,
`B = 4567`, cycle `0 - 4 - 1 - a - 2 - b - 6 - c - 5 - 0`; here `a0 a1 a2 a3 = 0 1 2 3`,
`b0 b1 b2 b3 = 4 5 6 7`, `u v w = a b c`):

* `block_pair` (separate case): rows `0, 1 = r, s`; local labels of `r`: `a1, a0, a2, a3`; of `s`:
  `b1, b0, b2, b3`. Slots of `r`: `(s, b0)`, `u`, `(s, b1)`, `v`, and the two neighbours of
  `(r, a3)`; slots of `s`: `(r, a0)`, `w`, `(r, a1)`, `v`, and the two neighbours of `(s, b3)`.
  External variables `0 … 6`: `u, v, w`, the neighbours of `(r, a3)`, the neighbours of `(s, b3)`.
* `block_triple` (together case, `C = u.1 = v.1 = w.1`): rows `0, 1, 2 = r, s, C`; local labels of
  `C`: `v.2, u.2, w.2, c3`. Slots `0 … 3` of `r`: `(s, b0)`, `u`, `(s, b1)`, `v`; of `s`: `(r, a0)`,
  `w`, `(r, a1)`, `v`; of `C`: `(r, a2)`, `(s, b2)`, `(r, a1)`, `(s, b1)`. Slots `4`, `5` hold the
  neighbours of the spare. Two spares have the same two neighbours (external variables `0`, `1`,
  in the same order in both rows); the spare of row `j` has no neighbour in common with them
  (variables `2`, `3`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Toolkit -/

/-- Two optional labels that are not the same label. -/
private def Dis {α : Type} (a b : Option α) : Prop := ∀ x, a = some x → b = some x → False

private theorem dis_symm {α : Type} {a b : Option α} (h : Dis a b) : Dis b a :=
  fun x hb ha => h x ha hb

private theorem dis_some {α : Type} {a b : α} (h : a ≠ b) : Dis (some a) (some b) :=
  fun _ ha hb => h ((Option.some.inj ha).trans (Option.some.inj hb).symm)

private theorem mem_of_getD {α : Type} :
    ∀ (L : List (Option α)) (j : ℕ) (x : α), L.getD j none = some x → some x ∈ L
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
    simp only [List.getD_cons_zero] at h
    rw [h]; exact List.mem_cons_self
  | _ :: L, j + 1, x, h => by
    simp only [List.getD_cons_succ] at h
    exact List.mem_cons_of_mem _ (mem_of_getD L j x h)

private theorem getD_lt {α : Type} :
    ∀ (L : List (Option α)) (k : ℕ) (x : α), L.getD k none = some x → k < L.length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp
  | _ :: L, k + 1, x, h => by
    simp only [List.getD_cons_succ] at h
    have := getD_lt L k x h
    simp only [List.length_cons]
    omega

/-- In a list of pairwise different optional labels, a label sits at one position only. -/
private theorem getD_inj {α : Type} : ∀ (L : List (Option α)), L.Pairwise Dis →
    ∀ i j x, L.getD i none = some x → L.getD j none = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | a :: L, hp, i, j, x, hi, hj => by
    rw [List.pairwise_cons] at hp
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [List.getD_cons_zero, List.getD_cons_succ] at hi hj
      exact (hp.1 _ (mem_of_getD L j x hj) x hi rfl).elim
    · simp only [List.getD_cons_zero, List.getD_cons_succ] at hi hj
      exact (hp.1 _ (mem_of_getD L i x hi) x hj rfl).elim
    · simp only [List.getD_cons_succ] at hi hj
      rw [getD_inj L hp.2 i j x hi hj]

private theorem pw_forall {α : Type} {Rl : α → α → Prop} (hR : ∀ a b, Rl a b → Rl b a) :
    ∀ {l : List α}, l.Pairwise Rl → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Rl a b
  | [], _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | _ :: _, hp, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hp.1 b hb'
    · exact hR _ _ (hp.1 a ha')
    · exact pw_forall hR hp.2 a ha' b hb' hne

/-- The variables of a group hold pairwise different labels. -/
private theorem grp_inj {α : Type} (f : ℕ → Option α) {g : List ℕ} (h : (g.map f).Pairwise Dis) :
    ∀ e e' x, e ∈ g → e' ∈ g → f e = some x → f e' = some x → e = e' := by
  intro e e' x he he' hx hx'
  by_contra hne
  exact pw_forall (Rl := fun a b => Dis (f a) (f b)) (fun _ _ hab => dis_symm hab)
    (List.pairwise_map.mp h) e he e' he' hne x hx hx'

/-- Proves `List.Pairwise Dis [..]` from the facts `Dis a b` in the context. -/
local macro "pw_tac" : tactic => `(tactic|
  ((repeat' (first | exact List.Pairwise.nil | refine List.Pairwise.cons ?_ ?_)) <;>
   (intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb;
    repeat' (first | assumption | subst hb | (obtain h | hb := hb) | subst h))))

private theorem pw4 {α : Type} {a0 a1 a2 a3 : Option α} (h01 : Dis a0 a1) (h02 : Dis a0 a2)
    (h03 : Dis a0 a3) (h12 : Dis a1 a2) (h13 : Dis a1 a3) (h23 : Dis a2 a3) :
    [a0, a1, a2, a3].Pairwise Dis := by
  pw_tac

private theorem pw5 {α : Type} {a0 a1 a2 a3 a4 : Option α} (h01 : Dis a0 a1) (h02 : Dis a0 a2)
    (h03 : Dis a0 a3) (h04 : Dis a0 a4) (h12 : Dis a1 a2) (h13 : Dis a1 a3) (h14 : Dis a1 a4)
    (h23 : Dis a2 a3) (h24 : Dis a2 a4) (h34 : Dis a3 a4) :
    [a0, a1, a2, a3, a4].Pairwise Dis := by
  pw_tac

private theorem pw6 {α : Type} {a0 a1 a2 a3 a4 a5 : Option α} (h01 : Dis a0 a1)
    (h02 : Dis a0 a2) (h03 : Dis a0 a3) (h04 : Dis a0 a4) (h05 : Dis a0 a5) (h12 : Dis a1 a2)
    (h13 : Dis a1 a3) (h14 : Dis a1 a4) (h15 : Dis a1 a5) (h23 : Dis a2 a3) (h24 : Dis a2 a4)
    (h25 : Dis a2 a5) (h34 : Dis a3 a4) (h35 : Dis a3 a5) (h45 : Dis a4 a5) :
    [a0, a1, a2, a3, a4, a5].Pairwise Dis := by
  pw_tac

omit [Fintype R] in
private theorem ne_fst {x y : Vertex R} (h : x.1 ≠ y.1) : x ≠ y := fun e => h (congrArg Prod.fst e)

omit [Fintype R] in
private theorem ne_snd {x y : Vertex R} (h : x.2 ≠ y.2) : x ≠ y := fun e => h (congrArg Prod.snd e)

private theorem all4 {a0 a1 a2 a3 : Label} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) (x : Label) :
    x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 := by
  rcases a0 with ⟨a0, _⟩
  rcases a1 with ⟨a1, _⟩
  rcases a2 with ⟨a2, _⟩
  rcases a3 with ⟨a3, _⟩
  rcases x with ⟨x, _⟩
  simp only [ne_eq, Fin.mk.injEq] at *
  omega

private theorem fourth : ∀ x y z : Label, ∃ c : Label, c ≠ x ∧ c ≠ y ∧ c ≠ z := by decide

/-- The exact neighbour list of a vertex with two known neighbours. -/
private theorem nbr_iff {x y1 y2 : Vertex R} (h1 : G.adj x y1) (h2 : G.adj x y2) (hne : y1 ≠ y2) :
    ∀ z, G.adj x z ↔ z = y1 ∨ z = y2 := fun _ =>
  ⟨nbr_cases G h1 h2 hne, by rintro (rfl | rfl) <;> assumption⟩

private theorem shared_iff {X z1 z2 : Vertex R} (h1 : G.adj X z1) (h2 : G.adj X z2)
    (hne : z1 ≠ z2) : ∀ y, G.adj X y ↔ some z1 = some y ∨ some z2 = some y := by
  intro y
  rw [nbr_iff h1 h2 hne y, Option.some.injEq, Option.some.injEq]
  exact or_congr eq_comm eq_comm

omit [Fintype R] in
/-- `X` is not adjacent to `Y` when `X` is not on the neighbour list of `Y`. -/
private theorem not_adj {X Y y1 y2 : Vertex R} (hY : ∀ y, G.adj Y y ↔ y = y1 ∨ y = y2)
    (h1 : X ≠ y1) (h2 : X ≠ y2) : ¬ G.adj X Y := fun h =>
  ((hY X).mp (G.symm h)).elim h1 h2

/-- A vertex has no third neighbour on a row whose three labels already have theirs. -/
private theorem three {x : Vertex R} {t : R} {a b c : Label} (ha : G.adj x (t, a))
    (hb : G.adj x (t, b)) (hc : G.adj x (t, c)) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    False := by
  rcases nbr_cases G ha hb (ne_snd hab) hc with h | h
  · exact hca (congrArg Prod.snd h)
  · exact hcb (congrArg Prod.snd h)

omit [Fintype R] in
/-- The neighbours of `o` avoid the row `t` when `o` is adjacent to none of its labels. -/
private theorem row_avoid {t : R} {l0 l1 l2 l3 : Label}
    (hall : ∀ x : Label, x = l0 ∨ x = l1 ∨ x = l2 ∨ x = l3) {o : Vertex R}
    (h0 : ¬ G.adj o (t, l0)) (h1 : ¬ G.adj o (t, l1)) (h2 : ¬ G.adj o (t, l2))
    (h3 : ¬ G.adj o (t, l3)) : ∀ y, G.adj o y → y.1 ≠ t := by
  rintro ⟨yt, yl⟩ hy hyt
  change yt = t at hyt
  subst hyt
  rcases hall yl with rfl | rfl | rfl | rfl
  exacts [h0 hy, h1 hy, h2 hy, h3 hy]

/-- The (at most two) neighbours of a vertex as two optional labels. -/
private theorem two_nbrs (x : Vertex R) : ∃ n1 n2 : Option (Vertex R),
    (∀ y, G.adj x y ↔ n1 = some y ∨ n2 = some y) ∧ Dis n1 n2 := by
  obtain ⟨F, hF, hc⟩ : ∃ F : Finset (Vertex R), (∀ y, y ∈ F ↔ G.adj x y) ∧ F.card ≤ 2 :=
    ⟨_, fun y => by simp, OneRow.card_adj_le G x⟩
  rcases (by omega : F.card = 0 ∨ F.card = 1 ∨ F.card = 2) with h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    refine ⟨none, none, fun y => ?_, fun y h _ => by cases h⟩
    rw [← hF]; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨some a, none, fun y => ?_, fun y _ h => by cases h⟩
    rw [← hF, Finset.mem_singleton]
    constructor
    · rintro rfl; exact Or.inl rfl
    · rintro (h | h)
      · exact (Option.some.inj h).symm
      · cases h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    refine ⟨some a, some b, fun y => ?_, fun y h h' =>
      hab ((Option.some.inj h).trans (Option.some.inj h').symm)⟩
    rw [← hF, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl (Option.some.inj h).symm
      · exact Or.inr (Option.some.inj h).symm

omit [Fintype R] in
private theorem dis_nb {X a : Vertex R} {n1 n2 : Option (Vertex R)}
    (h3 : ∀ y, G.adj X y ↔ n1 = some y ∨ n2 = some y) (hx : ¬ G.adj X a) :
    Dis (some a) n1 ∧ Dis (some a) n2 := by
  constructor
  · intro y h h'
    obtain rfl := Option.some.inj h
    exact hx ((h3 _).mpr (Or.inl h'))
  · intro y h h'
    obtain rfl := Option.some.inj h
    exact hx ((h3 _).mpr (Or.inr h'))

/-! ### Frames of the slot list of type `2` (used by the type codes `4`, `5`) -/

private def locF (l0 l1 l2 l3 : Label) (n : ℕ) : Label := [l0, l1, l2, l3].getD n l3

private def occF (o0 o1 o2 o3 : Vertex R) (o4 o5 : Option (Vertex R)) (n : ℕ) :
    Option (Vertex R) :=
  [some o0, some o1, some o2, some o3, o4, o5].getD n none

omit [Fintype R] in
private theorem slot_iff {q : ℕ} (hq : q = 4 ∨ q = 5) (occ : ℕ → Option (Vertex R))
    (y : Vertex R) (l a b : ℕ) (hab : ∀ k, k < 6 → (slotHas 4 k l = true ↔ k = a ∨ k = b))
    (ha : a < 6) (hb : b < 6) :
    (∃ k, k < nslots q ∧ slotHas q k l = true ∧ occ k = some y) ↔
      occ a = some y ∨ occ b = some y := by
  have e1 : nslots q = 6 := by rcases hq with rfl | rfl <;> rfl
  have e2 : ∀ k, slotHas q k l = slotHas 4 k l := by
    rcases hq with rfl | rfl <;> intro k <;> rfl
  simp only [e1, e2]
  constructor
  · rintro ⟨k, hk, hh, ho⟩
    rcases (hab k hk).mp hh with rfl | rfl
    · exact Or.inl ho
    · exact Or.inr ho
  · rintro (h | h)
    · exact ⟨a, ha, (hab a ha).mpr (Or.inl rfl), h⟩
    · exact ⟨b, hb, (hab b hb).mpr (Or.inr rfl), h⟩

/-- **A frame of type `4` or `5`** from the local labels, the six occupants and their
adjacencies. -/
private theorem frame_mk {q : ℕ} (hq : q = 4 ∨ q = 5) {t : R} {l0 l1 l2 l3 : Label}
    (d01 : l0 ≠ l1) (d02 : l0 ≠ l2) (d03 : l0 ≠ l3) (d12 : l1 ≠ l2) (d13 : l1 ≠ l3)
    (d23 : l2 ≠ l3) {o0 o1 o2 o3 : Vertex R} {o4 o5 : Option (Vertex R)}
    (h0 : ∀ y, G.adj (t, l0) y ↔ y = o0 ∨ y = o1)
    (h1 : ∀ y, G.adj (t, l1) y ↔ y = o0 ∨ y = o2)
    (h2 : ∀ y, G.adj (t, l2) y ↔ y = o1 ∨ y = o3)
    (h3 : ∀ y, G.adj (t, l3) y ↔ o4 = some y ∨ o5 = some y)
    (e02 : o0 ≠ o2) (e13 : o1 ≠ o3) (e23 : o2 ≠ o3)
    (n2 : ¬ G.adj (t, l3) o2) (n3 : ¬ G.adj (t, l3) o3) (h45 : Dis o4 o5) :
    RowFrame G t q (locF l0 l1 l2 l3) (occF o0 o1 o2 o3 o4 o5) := by
  have a00 : G.adj o0 (t, l0) := G.symm ((h0 o0).mpr (Or.inl rfl))
  have a01 : G.adj o1 (t, l0) := G.symm ((h0 o1).mpr (Or.inr rfl))
  have a10 : G.adj o0 (t, l1) := G.symm ((h1 o0).mpr (Or.inl rfl))
  have a12 : G.adj o2 (t, l1) := G.symm ((h1 o2).mpr (Or.inr rfl))
  have a21 : G.adj o1 (t, l2) := G.symm ((h2 o1).mpr (Or.inl rfl))
  have a23 : G.adj o3 (t, l2) := G.symm ((h2 o3).mpr (Or.inr rfl))
  have e01 : o0 ≠ o1 := fun h => by
    subst h; exact three a00 a10 a21 d01 d02.symm d12.symm
  have e03 : o0 ≠ o3 := fun h => by
    subst h; exact three a00 a10 a23 d01 d02.symm d12.symm
  have e12 : o1 ≠ o2 := fun h => by
    subst h; exact three a01 a21 a12 d02 d01.symm d12
  have n0 : ¬ G.adj (t, l3) o0 := fun h => three a00 a10 (G.symm h) d01 d03.symm d13.symm
  have n1 : ¬ G.adj (t, l3) o1 := fun h => three a01 a21 (G.symm h) d02 d03.symm d23.symm
  have f0 := dis_nb h3 n0
  have f1 := dis_nb h3 n1
  have f2 := dis_nb h3 n2
  have f3 := dis_nb h3 n3
  have e6 : nslots q = 6 := by rcases hq with rfl | rfl <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l l' hl hl' h
    interval_cases l <;> interval_cases l' <;> first
      | rfl
      | (simp only [locF, List.getD_cons_zero, List.getD_cons_succ] at h
         first | exact absurd h ‹_› | exact absurd h.symm ‹_›)
  · intro l y hl
    interval_cases l
    · rw [slot_iff hq (occF o0 o1 o2 o3 o4 o5) y 0 0 1 (by decide) (by decide) (by decide)]
      show G.adj (t, l0) y ↔ some o0 = some y ∨ some o1 = some y
      rw [h0, Option.some.injEq, Option.some.injEq]
      exact or_congr eq_comm eq_comm
    · rw [slot_iff hq (occF o0 o1 o2 o3 o4 o5) y 1 0 2 (by decide) (by decide) (by decide)]
      show G.adj (t, l1) y ↔ some o0 = some y ∨ some o2 = some y
      rw [h1, Option.some.injEq, Option.some.injEq]
      exact or_congr eq_comm eq_comm
    · rw [slot_iff hq (occF o0 o1 o2 o3 o4 o5) y 2 1 3 (by decide) (by decide) (by decide)]
      show G.adj (t, l2) y ↔ some o1 = some y ∨ some o3 = some y
      rw [h2, Option.some.injEq, Option.some.injEq]
      exact or_congr eq_comm eq_comm
    · rw [slot_iff hq (occF o0 o1 o2 o3 o4 o5) y 3 4 5 (by decide) (by decide) (by decide)]
      exact h3 y
  · exact getD_inj _ (pw6 (dis_some e01) (dis_some e02) (dis_some e03) f0.1 f0.2 (dis_some e12)
      (dis_some e13) f1.1 f1.2 (dis_some e23) f2.1 f2.2 f3.1 f3.2 h45)
  · intro k y h
    rw [e6]
    exact getD_lt _ k y h

private theorem dm4 : ∀ k, k < 6 → 4 ≤ k → k ∈ extSlots 4 ∧ isSingle (lmask 4 k) = true := by
  decide

private theorem dm5 : ∀ k, k < 6 → 4 ≤ k → k ∈ extSlots 5 ∧ isSingle (lmask 5 k) = true := by
  decide

/-- The neighbour lists of the nine labels of the cycle. -/
private theorem nine_nbrs {r s : R} {a0 a1 a2 b0 b1 b2 : Label} {u v w : Vertex R}
    (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) :
    r ≠ s ∧
    (∀ x y, G.adj (r, x) (s, y) ↔ (x = a0 ∧ y = b0) ∨ (x = a0 ∧ y = b1) ∨ (x = a1 ∧ y = b0)) ∧
    (∀ y, G.adj (r, a0) y ↔ y = (s, b0) ∨ y = (s, b1)) ∧
    (∀ y, G.adj (r, a1) y ↔ y = (s, b0) ∨ y = u) ∧
    (∀ y, G.adj (r, a2) y ↔ y = u ∨ y = v) ∧
    (∀ y, G.adj (s, b0) y ↔ y = (r, a0) ∨ y = (r, a1)) ∧
    (∀ y, G.adj (s, b1) y ↔ y = (r, a0) ∨ y = w) ∧
    (∀ y, G.adj (s, b2) y ↔ y = w ∨ y = v) ∧
    (∀ y, G.adj u y ↔ y = (r, a2) ∨ y = (r, a1)) ∧
    (∀ y, G.adj v y ↔ y = (r, a2) ∨ y = (s, b2)) ∧
    (∀ y, G.adj w y ↔ y = (s, b2) ∨ y = (s, b1)) := by
  obtain ⟨hA01, -, hA21, hB01, -, hB21, hlink, -, hus, -, -, hwr, -, huv, hvw, -,
    e1, e2, e3, e4, e5, e6⟩ := hn
  have hL : ∀ x y, G.adj (r, x) (s, y) ↔
      (x = a0 ∧ y = b0) ∨ (x = a0 ∧ y = b1) ∨ (x = a1 ∧ y = b0) := by
    intro x y
    refine (mem_link (G := G) (r := r) (s := s) (p := (x, y))).symm.trans ?_
    rw [hlink]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have L1 : G.adj (r, a0) (s, b0) := (hL _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have L2 : G.adj (r, a0) (s, b1) := (hL _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have L3 : G.adj (r, a1) (s, b0) := (hL _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hrs : r ≠ s := G.cross L1
  exact ⟨hrs, hL, nbr_iff L1 L2 (ne_snd hB01), nbr_iff L3 e1 (ne_fst hus.symm),
    nbr_iff (G.symm e2) e3 huv, nbr_iff (G.symm L1) (G.symm L3) (ne_snd hA01),
    nbr_iff (G.symm L2) (G.symm e6) (ne_fst hwr.symm), nbr_iff e5 (G.symm e4) hvw.symm,
    nbr_iff e2 (G.symm e1) (ne_snd hA21), nbr_iff (G.symm e3) e4 (ne_fst hrs),
    nbr_iff (G.symm e5) e6 (ne_snd hB21)⟩

/-- **The two rows of a separate nine-cycle form a block.** -/
theorem block_pair {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R}
    (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2)
    (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) (hs : NineSeparate G r s a3 b3 u v w) :
    ∃ B : BlockData G, B.OK ∧ B.d = descPair ∧ B.rows 0 = r ∧ B.rows 1 = s := by
  obtain ⟨hrs, hL, Nra0, Nra1, Nra2, Nsb0, Nsb1, Nsb2, Nu, Nv, Nw⟩ := nine_nbrs hn
  obtain ⟨hA01, hA20, hA21, hB01, hB20, hB21, -, hur, hus, hvr, hvs, hwr, hws, huv, hvw, huw,
    -⟩ := hn
  have nAB : ¬ G.adj (r, a3) (s, b3) := fun h => by
    rcases (hL a3 b3).mp h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [ha3.1 h1, ha3.1 h1, ha3.2.1 h1]
  have nA_u : ¬ G.adj (r, a3) u := not_adj Nu (ne_snd ha3.2.2) (ne_snd ha3.2.1)
  have nA_v : ¬ G.adj (r, a3) v := not_adj Nv (ne_snd ha3.2.2) (ne_fst hrs)
  have nA_w : ¬ G.adj (r, a3) w := not_adj Nw (ne_fst hrs) (ne_fst hrs)
  have nA_sb0 : ¬ G.adj (r, a3) (s, b0) := not_adj Nsb0 (ne_snd ha3.1) (ne_snd ha3.2.1)
  have nA_sb1 : ¬ G.adj (r, a3) (s, b1) := not_adj Nsb1 (ne_snd ha3.1) (ne_fst hwr.symm)
  have nA_sb2 : ¬ G.adj (r, a3) (s, b2) := not_adj Nsb2 (ne_fst hwr.symm) (ne_fst hvr.symm)
  have nB_u : ¬ G.adj (s, b3) u := not_adj Nu (ne_fst hrs.symm) (ne_fst hrs.symm)
  have nB_v : ¬ G.adj (s, b3) v := not_adj Nv (ne_fst hrs.symm) (ne_snd hb3.2.2)
  have nB_w : ¬ G.adj (s, b3) w := not_adj Nw (ne_snd hb3.2.2) (ne_snd hb3.2.1)
  have nB_ra0 : ¬ G.adj (s, b3) (r, a0) := not_adj Nra0 (ne_snd hb3.1) (ne_snd hb3.2.1)
  have nB_ra1 : ¬ G.adj (s, b3) (r, a1) := not_adj Nra1 (ne_snd hb3.1) (ne_fst hus.symm)
  have nB_ra2 : ¬ G.adj (s, b3) (r, a2) := not_adj Nra2 (ne_fst hus.symm) (ne_fst hvs.symm)
  have hallA := all4 hA01 hA20.symm ha3.1.symm hA21.symm ha3.2.1.symm ha3.2.2.symm
  have hallB := all4 hB01 hB20.symm hb3.1.symm hB21.symm hb3.2.1.symm hb3.2.2.symm
  have outA : ∀ y, G.adj (r, a3) y → y.1 ≠ r ∧ y.1 ≠ s := fun y hy =>
    ⟨(G.cross hy).symm, row_avoid hallB nA_sb0 nA_sb1 nA_sb2 nAB y hy⟩
  have outB : ∀ y, G.adj (s, b3) y → y.1 ≠ r ∧ y.1 ≠ s := fun y hy =>
    ⟨row_avoid hallA nB_ra0 nB_ra1 nB_ra2 (fun h => nAB (G.symm h)) y hy, (G.cross hy).symm⟩
  obtain ⟨p4, p5, Hp, Dp⟩ := two_nbrs (G := G) (r, a3)
  obtain ⟨q4, q5, Hq, Dq⟩ := two_nbrs (G := G) (s, b3)
  have fr : RowFrame G r 4 (locF a1 a0 a2 a3) (occF (s, b0) u (s, b1) v p4 p5) :=
    frame_mk (Or.inl rfl) hA01.symm hA21.symm ha3.2.1.symm hA20.symm ha3.1.symm ha3.2.2.symm
      Nra1 Nra0 Nra2 Hp (ne_snd hB01) huv (ne_fst hvs.symm) nA_sb1 nA_v Dp
  have fs : RowFrame G s 4 (locF b1 b0 b2 b3) (occF (r, a0) w (r, a1) v q4 q5) :=
    frame_mk (Or.inl rfl) hB01.symm hB21.symm hb3.2.1.symm hB20.symm hb3.1.symm hb3.2.2.symm
      Nsb1 Nsb0 Nsb2 Hq (ne_snd hA01) hvw.symm (ne_fst hvr.symm) nB_ra1 nB_v Dq
  refine ⟨{ d := descPair
            rows := fun i => if i = 0 then r else s
            loc := fun i => if i = 0 then locF a1 a0 a2 a3 else locF b1 b0 b2 b3
            occ := fun i => if i = 0 then occF (s, b0) u (s, b1) v p4 p5
              else occF (r, a0) w (r, a1) v q4 q5
            ev := fun e => [some u, some v, some w, p4, p5, q4, q5].getD e none },
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · simp [descs]
  · intro i j hi hj h
    change i < 2 at hi
    change j < 2 at hj
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | exact absurd h hrs
      | exact absurd h hrs.symm
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact fr
    · exact fs
  · intro i k hi hk
    change i < 2 at hi
    change k < 6 at hk
    interval_cases i <;> interval_cases k <;> rfl
  · intro e x hx i hi
    change i < 2 at hi
    change [some u, some v, some w, p4, p5, q4, q5].getD e none = some x at hx
    have hx' : x.1 ≠ r ∧ x.1 ≠ s := by
      have he := getD_lt _ e x hx
      change e < 7 at he
      interval_cases e <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hx
      · subst hx; exact ⟨hur, hus⟩
      · subst hx; exact ⟨hvr, hvs⟩
      · subst hx; exact ⟨hwr, hws⟩
      · exact outA x ((Hp x).mpr (Or.inl hx))
      · exact outA x ((Hp x).mpr (Or.inr hx))
      · exact outB x ((Hq x).mpr (Or.inl hx))
      · exact outB x ((Hq x).mpr (Or.inr hx))
    interval_cases i
    · exact hx'.1
    · exact hx'.2
  · intro g hg e e' x he he' hx hx'
    have hg' : g = [0, 1, 2, 3, 4] ∨ g = [0, 1, 2, 5, 6] := by simpa [descPair] using hg
    rcases hg' with rfl | rfl
    · exact grp_inj (g := [0, 1, 2, 3, 4])
        (fun e => [some u, some v, some w, p4, p5, q4, q5].getD e none)
        (pw5 (dis_some huv) (dis_some huw) (dis_nb Hp nA_u).1 (dis_nb Hp nA_u).2 (dis_some hvw)
          (dis_nb Hp nA_v).1 (dis_nb Hp nA_v).2 (dis_nb Hp nA_w).1 (dis_nb Hp nA_w).2 Dp)
        e e' x he he' hx hx'
    · exact grp_inj (g := [0, 1, 2, 5, 6])
        (fun e => [some u, some v, some w, p4, p5, q4, q5].getD e none)
        (pw5 (dis_some huv) (dis_some huw) (dis_nb Hq nB_u).1 (dis_nb Hq nB_u).2 (dis_some hvw)
          (dis_nb Hq nB_v).1 (dis_nb Hq nB_v).2 (dis_nb Hq nB_w).1 (dis_nb Hq nB_w).2 Dq)
        e e' x he he' hx hx'
  · intro i k hi hk h
    change i < 2 at hi
    change k < 6 at hk
    refine dm4 k hk ?_
    by_contra hlt
    replace hlt : k < 4 := by omega
    interval_cases i <;> interval_cases k <;>
      simp [occF] at h
  · intro _ i y z hi hy hz
    change i < 2 at hi
    interval_cases i
    · have hy' : v = y := by simpa [occF, List.getD_cons_succ] using hy
      have hz' : G.adj (r, a3) z := by
        rcases hz with hz | hz
        · exact (Hp z).mpr (Or.inl (by simpa [occF, List.getD_cons_succ] using hz))
        · exact (Hp z).mpr (Or.inr (by simpa [occF, List.getD_cons_succ] using hz))
      subst hy'
      intro hvz
      have hzv := hs.rowB.only (r, a3) z (Or.inl rfl) hvz.symm hz'
      subst hzv
      exact nA_v hz'
    · have hy' : v = y := by simpa [occF, List.getD_cons_succ] using hy
      have hz' : G.adj (s, b3) z := by
        rcases hz with hz | hz
        · exact (Hq z).mpr (Or.inl (by simpa [occF, List.getD_cons_succ] using hz))
        · exact (Hq z).mpr (Or.inr (by simpa [occF, List.getD_cons_succ] using hz))
      subst hy'
      intro hvz
      have hzv := hs.rowB.only (s, b3) z (Or.inr rfl) hvz.symm hz'
      subst hzv
      exact nB_v hz'

/-- **The three rows of a folded nine-cycle form a block.** -/
theorem block_triple {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R}
    (hn : NineAt G r s a0 a1 a2 b0 b1 b2 u v w) (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2)
    (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) (ht : NineTogether G r s a3 b3 u v w) :
    ∃ (B : BlockData G) (j : ℕ), j < 3 ∧ B.OK ∧ B.d = descTriple j ∧ B.rows 0 = r ∧ B.rows 1 = s ∧
      B.rows 2 = u.1 := by
  obtain ⟨C, cu⟩ := u
  obtain ⟨C', cv⟩ := v
  obtain ⟨C'', cw⟩ := w
  obtain ⟨h1, h2⟩ := ht.rows
  change C = C' at h1
  change C' = C'' at h2
  subst h1
  subst h2
  obtain ⟨hrs, hL, Nra0, Nra1, Nra2, Nsb0, Nsb1, Nsb2, Nu, Nv, Nw⟩ := nine_nbrs hn
  obtain ⟨hA01, hA20, hA21, hB01, hB20, hB21, -, hCr, hCs, -, -, -, -, huv, hvw, huw, -⟩ := hn
  change C ≠ r at hCr
  change C ≠ s at hCs
  have hcuv : cu ≠ cv := fun h => huv (by rw [h])
  have hcvw : cv ≠ cw := fun h => hvw (by rw [h])
  have hcuw : cu ≠ cw := fun h => huw (by rw [h])
  obtain ⟨c3, hc3u, hc3v, hc3w⟩ := fourth cu cv cw
  obtain ⟨nAB, nAC, nBC, hcase⟩ := ht.off c3 (ne_snd hc3u) (ne_snd hc3v) (ne_snd hc3w)
  change ¬ G.adj (r, a3) (C, c3) at nAC
  change ¬ G.adj (s, b3) (C, c3) at nBC
  have nA_sb0 : ¬ G.adj (r, a3) (s, b0) := not_adj Nsb0 (ne_snd ha3.1) (ne_snd ha3.2.1)
  have nA_sb1 : ¬ G.adj (r, a3) (s, b1) := not_adj Nsb1 (ne_snd ha3.1) (ne_fst hCr.symm)
  have nA_sb2 : ¬ G.adj (r, a3) (s, b2) := not_adj Nsb2 (ne_fst hCr.symm) (ne_fst hCr.symm)
  have nA_cv : ¬ G.adj (r, a3) (C, cv) := not_adj Nv (ne_snd ha3.2.2) (ne_fst hrs)
  have nA_cu : ¬ G.adj (r, a3) (C, cu) := not_adj Nu (ne_snd ha3.2.2) (ne_snd ha3.2.1)
  have nA_cw : ¬ G.adj (r, a3) (C, cw) := not_adj Nw (ne_fst hrs) (ne_fst hrs)
  have nB_ra0 : ¬ G.adj (s, b3) (r, a0) := not_adj Nra0 (ne_snd hb3.1) (ne_snd hb3.2.1)
  have nB_ra1 : ¬ G.adj (s, b3) (r, a1) := not_adj Nra1 (ne_snd hb3.1) (ne_fst hCs.symm)
  have nB_ra2 : ¬ G.adj (s, b3) (r, a2) := not_adj Nra2 (ne_fst hCs.symm) (ne_fst hCs.symm)
  have nB_cv : ¬ G.adj (s, b3) (C, cv) := not_adj Nv (ne_fst hrs.symm) (ne_snd hb3.2.2)
  have nB_cu : ¬ G.adj (s, b3) (C, cu) := not_adj Nu (ne_fst hrs.symm) (ne_fst hrs.symm)
  have nB_cw : ¬ G.adj (s, b3) (C, cw) := not_adj Nw (ne_snd hb3.2.2) (ne_snd hb3.2.1)
  have nC_ra0 : ¬ G.adj (C, c3) (r, a0) := not_adj Nra0 (ne_fst hCs) (ne_fst hCs)
  have nC_ra1 : ¬ G.adj (C, c3) (r, a1) := not_adj Nra1 (ne_fst hCs) (ne_snd hc3u)
  have nC_ra2 : ¬ G.adj (C, c3) (r, a2) := not_adj Nra2 (ne_snd hc3u) (ne_snd hc3v)
  have nC_sb0 : ¬ G.adj (C, c3) (s, b0) := not_adj Nsb0 (ne_fst hCr) (ne_fst hCr)
  have nC_sb1 : ¬ G.adj (C, c3) (s, b1) := not_adj Nsb1 (ne_fst hCr) (ne_snd hc3w)
  have nC_sb2 : ¬ G.adj (C, c3) (s, b2) := not_adj Nsb2 (ne_snd hc3w) (ne_snd hc3v)
  have hallA := all4 hA01 hA20.symm ha3.1.symm hA21.symm ha3.2.1.symm ha3.2.2.symm
  have hallB := all4 hB01 hB20.symm hb3.1.symm hB21.symm hb3.2.1.symm hb3.2.2.symm
  have hallC := all4 hcuv.symm hcvw hc3v.symm hcuw hc3u.symm hc3w.symm
  have outA : ∀ y, G.adj (r, a3) y → y.1 ≠ r ∧ y.1 ≠ s ∧ y.1 ≠ C := fun y hy =>
    ⟨(G.cross hy).symm, row_avoid hallB nA_sb0 nA_sb1 nA_sb2 nAB y hy,
      row_avoid hallC nA_cv nA_cu nA_cw nAC y hy⟩
  have outB : ∀ y, G.adj (s, b3) y → y.1 ≠ r ∧ y.1 ≠ s ∧ y.1 ≠ C := fun y hy =>
    ⟨row_avoid hallA nB_ra0 nB_ra1 nB_ra2 (fun h => nAB (G.symm h)) y hy, (G.cross hy).symm,
      row_avoid hallC nB_cv nB_cu nB_cw nBC y hy⟩
  have outC : ∀ y, G.adj (C, c3) y → y.1 ≠ r ∧ y.1 ≠ s ∧ y.1 ≠ C := fun y hy =>
    ⟨row_avoid hallA nC_ra0 nC_ra1 nC_ra2 (fun h => nAC (G.symm h)) y hy,
      row_avoid hallB nC_sb0 nC_sb1 nC_sb2 (fun h => nBC (G.symm h)) y hy, (G.cross hy).symm⟩
  -- the block, for the row `j` of the third spare and the external labels `E`
  have key : ∀ (j : ℕ) (E : List (Option (Vertex R))), j < 3 → E.Pairwise Dis →
      (∀ e y, E.getD e none = some y → y.1 ≠ r ∧ y.1 ≠ s ∧ y.1 ≠ C) →
      (∀ y, G.adj (r, a3) y ↔ E.getD (if j = 0 then 2 else 0) none = some y ∨
        E.getD (if j = 0 then 3 else 1) none = some y) →
      (∀ y, G.adj (s, b3) y ↔ E.getD (if j = 1 then 2 else 0) none = some y ∨
        E.getD (if j = 1 then 3 else 1) none = some y) →
      (∀ y, G.adj (C, c3) y ↔ E.getD (if j = 2 then 2 else 0) none = some y ∨
        E.getD (if j = 2 then 3 else 1) none = some y) →
      ∃ (B : BlockData G) (j : ℕ), j < 3 ∧ B.OK ∧ B.d = descTriple j ∧ B.rows 0 = r ∧
        B.rows 1 = s ∧ B.rows 2 = C := by
    intro j E hj hP hO H0 H1 H2
    have hD : ∀ i, Dis (E.getD (if j = i then 2 else 0) none)
        (E.getD (if j = i then 3 else 1) none) := by
      intro i y h h'
      have := getD_inj E hP _ _ y h h'
      split_ifs at this
      omega
    have f0 : RowFrame G r 5 (locF a1 a0 a2 a3) (occF (s, b0) (C, cu) (s, b1) (C, cv)
        (E.getD (if j = 0 then 2 else 0) none) (E.getD (if j = 0 then 3 else 1) none)) :=
      frame_mk (Or.inr rfl) hA01.symm hA21.symm ha3.2.1.symm hA20.symm ha3.1.symm ha3.2.2.symm
        Nra1 Nra0 Nra2 H0 (ne_snd hB01) huv (ne_fst hCs.symm) nA_sb1 nA_cv (hD 0)
    have f1 : RowFrame G s 5 (locF b1 b0 b2 b3) (occF (r, a0) (C, cw) (r, a1) (C, cv)
        (E.getD (if j = 1 then 2 else 0) none) (E.getD (if j = 1 then 3 else 1) none)) :=
      frame_mk (Or.inr rfl) hB01.symm hB21.symm hb3.2.1.symm hB20.symm hb3.1.symm hb3.2.2.symm
        Nsb1 Nsb0 Nsb2 H1 (ne_snd hA01) hvw.symm (ne_fst hCr.symm) nB_ra1 nB_cv (hD 1)
    have f2 : RowFrame G C 5 (locF cv cu cw c3) (occF (r, a2) (s, b2) (r, a1) (s, b1)
        (E.getD (if j = 2 then 2 else 0) none) (E.getD (if j = 2 then 3 else 1) none)) :=
      frame_mk (Or.inr rfl) hcuv.symm hcvw hc3v.symm hcuw hc3u.symm hc3w.symm
        Nv Nu Nw H2 (ne_snd hA21) (ne_snd hB21) (ne_fst hrs) nC_ra1 nC_sb1 (hD 2)
    refine ⟨{ d := descTriple j
              rows := fun i => if i = 0 then r else if i = 1 then s else C
              loc := fun i => if i = 0 then locF a1 a0 a2 a3
                else if i = 1 then locF b1 b0 b2 b3 else locF cv cu cw c3
              occ := fun i => if i = 0 then occF (s, b0) (C, cu) (s, b1) (C, cv)
                  (E.getD (if j = 0 then 2 else 0) none) (E.getD (if j = 0 then 3 else 1) none)
                else if i = 1 then occF (r, a0) (C, cw) (r, a1) (C, cv)
                  (E.getD (if j = 1 then 2 else 0) none) (E.getD (if j = 1 then 3 else 1) none)
                else occF (r, a2) (s, b2) (r, a1) (s, b1)
                  (E.getD (if j = 2 then 2 else 0) none) (E.getD (if j = 2 then 3 else 1) none)
              ev := fun e => E.getD e none },
      j, hj, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · interval_cases j <;> simp [descs]
    · intro i i' hi hi' h
      change i < 3 at hi
      change i' < 3 at hi'
      interval_cases i <;> interval_cases i' <;> first
        | rfl
        | exact absurd h hrs
        | exact absurd h hrs.symm
        | exact absurd h hCr
        | exact absurd h hCr.symm
        | exact absurd h hCs
        | exact absurd h hCs.symm
    · intro i hi
      change i < 3 at hi
      interval_cases i
      · exact f0
      · exact f1
      · exact f2
    · intro i k hi hk
      change i < 3 at hi
      change k < 6 at hk
      interval_cases j <;> interval_cases i <;> interval_cases k <;> rfl
    · intro e y hy i hi
      change i < 3 at hi
      have := hO e y hy
      interval_cases i
      · exact this.1
      · exact this.2.1
      · exact this.2.2
    · intro g _ e e' x _ _ hx hx'
      exact getD_inj E hP e e' x hx hx'
    · intro i k hi hk h
      change i < 3 at hi
      change k < 6 at hk
      refine dm5 k hk ?_
      by_contra hlt
      replace hlt : k < 4 := by omega
      interval_cases i <;> interval_cases k <;>
        simp [occF] at h
    · intro h
      exact absurd h (by decide : ¬ (5 : ℕ) = 4)
  rcases hcase with hsp | hsp | hsp
  · -- the spares of `r`, `s` share their neighbours; the spare of `C` is the third
    obtain ⟨⟨z1, z2, hz12, hz1r, hz1s, hz1C, hz2r, hz2s, hz2C, hp1, hp2, hq1, hq2⟩, hoff⟩ := hsp
    obtain ⟨n1, n2, Hn, Dn⟩ := two_nbrs (G := G) (C, c3)
    have o1 : ¬ G.adj (C, c3) z1 := fun h => (hoff z1 h).1 hp1
    have o2 : ¬ G.adj (C, c3) z2 := fun h => (hoff z2 h).1 hp2
    refine key 2 [some z1, some z2, n1, n2] (by norm_num)
      (pw4 (dis_some (ne_fst hz12)) (dis_nb Hn o1).1 (dis_nb Hn o1).2 (dis_nb Hn o2).1
        (dis_nb Hn o2).2 Dn) ?_ (shared_iff hp1 hp2 (ne_fst hz12))
      (shared_iff hq1 hq2 (ne_fst hz12)) Hn
    intro e y hy
    have he := getD_lt _ e y hy
    change e < 4 at he
    interval_cases e <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hy
    · subst hy; exact ⟨hz1r, hz1s, hz1C⟩
    · subst hy; exact ⟨hz2r, hz2s, hz2C⟩
    · exact outC y ((Hn y).mpr (Or.inl hy))
    · exact outC y ((Hn y).mpr (Or.inr hy))
  · -- the spares of `r`, `C` share their neighbours; the spare of `s` is the third
    obtain ⟨⟨z1, z2, hz12, hz1r, hz1s, hz1C, hz2r, hz2s, hz2C, hp1, hp2, hq1, hq2⟩, hoff⟩ := hsp
    obtain ⟨n1, n2, Hn, Dn⟩ := two_nbrs (G := G) (s, b3)
    have o1 : ¬ G.adj (s, b3) z1 := fun h => (hoff z1 h).1 hp1
    have o2 : ¬ G.adj (s, b3) z2 := fun h => (hoff z2 h).1 hp2
    refine key 1 [some z1, some z2, n1, n2] (by norm_num)
      (pw4 (dis_some (ne_fst hz12)) (dis_nb Hn o1).1 (dis_nb Hn o1).2 (dis_nb Hn o2).1
        (dis_nb Hn o2).2 Dn) ?_ (shared_iff hp1 hp2 (ne_fst hz12)) Hn
      (shared_iff hq1 hq2 (ne_fst hz12))
    intro e y hy
    have he := getD_lt _ e y hy
    change e < 4 at he
    interval_cases e <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hy
    · subst hy; exact ⟨hz1r, hz1s, hz1C⟩
    · subst hy; exact ⟨hz2r, hz2s, hz2C⟩
    · exact outB y ((Hn y).mpr (Or.inl hy))
    · exact outB y ((Hn y).mpr (Or.inr hy))
  · -- the spares of `s`, `C` share their neighbours; the spare of `r` is the third
    obtain ⟨⟨z1, z2, hz12, hz1r, hz1s, hz1C, hz2r, hz2s, hz2C, hp1, hp2, hq1, hq2⟩, hoff⟩ := hsp
    obtain ⟨n1, n2, Hn, Dn⟩ := two_nbrs (G := G) (r, a3)
    have o1 : ¬ G.adj (r, a3) z1 := fun h => (hoff z1 h).1 hp1
    have o2 : ¬ G.adj (r, a3) z2 := fun h => (hoff z2 h).1 hp2
    refine key 0 [some z1, some z2, n1, n2] (by norm_num)
      (pw4 (dis_some (ne_fst hz12)) (dis_nb Hn o1).1 (dis_nb Hn o1).2 (dis_nb Hn o2).1
        (dis_nb Hn o2).2 Dn) ?_ Hn (shared_iff hp1 hp2 (ne_fst hz12))
      (shared_iff hq1 hq2 (ne_fst hz12))
    intro e y hy
    have he := getD_lt _ e y hy
    change e < 4 at he
    interval_cases e <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hy
    · subst hy; exact ⟨hz1r, hz1s, hz1C⟩
    · subst hy; exact ⟨hz2r, hz2s, hz2C⟩
    · exact outA y ((Hn y).mpr (Or.inl hy))
    · exact outA y ((Hn y).mpr (Or.inr hy))

end DegreeTwo.Count
