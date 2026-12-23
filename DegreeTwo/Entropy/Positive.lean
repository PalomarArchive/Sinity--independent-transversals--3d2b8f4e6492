module

public import DegreeTwo.Basic

@[expose] public section

/-! Haxell's theorem: classes of size at least `2d` in a graph of maximum degree `d` have an
independent transversal. For four labels per row and degree two this is `count_pos`, for every
number of rows.

The proof merges classes. Suppose the classes `I` have no transversal but `I \ {a}` has one, `t`.
Take a live vertex `v` of class `a`; it conflicts with some `m = t b`. If the conflict `vm` can be
deleted without creating a transversal, delete it. Otherwise there is a transversal whose only
conflict is `vm`. Remove the neighbours of `v` and `m`, merge class `b` into `a`, and repeat. This
ends with a set `S` of classes dominated by `2(|S|-1)` vertices, which is impossible when each class
has `2d` vertices. -/
noncomputable section
open Classical Finset
namespace DegreeTwo.Positive

variable {V ι : Type}

/-- `t` picks a live vertex from each class in `I`, without conflicts. -/
def Trans (E : V → V → Prop) (U : V → Prop) (c : V → ι) (I : Finset ι) (t : ι → V) : Prop :=
  (∀ i ∈ I, U (t i) ∧ c (t i) = i) ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ E (t i) (t j)

/-- Adding a vertex of a new class that has no conflict with the others. -/
theorem Trans.insert {E : V → V → Prop} {U : V → Prop} {c : V → ι} {I : Finset ι} {t : ι → V}
    (symm : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x) (ht : Trans E U c I t) {a : ι} (ha : a ∉ I)
    {v : V} (hU : U v) (hc : c v = a) (hv : ∀ i ∈ I, ¬ E v (t i)) :
    Trans E U c (insert a I) (Function.update t a v) := by
  have e : ∀ i ∈ I, Function.update t a v i = t i := fun i hi =>
    Function.update_of_ne (fun h => ha (by rw [← h]; exact hi)) _ _
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · simpa using ⟨hU, hc⟩
    · rw [e i hi]; exact ht.1 i hi
  · rcases mem_insert.1 hi with hi' | hi' <;> rcases mem_insert.1 hj with hj' | hj'
    · rw [hi', hj']; simpa using irr v
    · rw [hi', e j hj']; simpa using hv j hj'
    · rw [hj', e i hi']; simpa using fun h => hv i hi' (symm _ _ h)
    · rw [e i hi', e j hj']; exact ht.2 i hi' j hj'

/-- If `I` has no transversal but `I \ {a}` has one, some set of classes containing `a` is dominated
by few vertices. -/
theorem dominated [Fintype V] (k : ℕ) : ∀ (E : V → V → Prop) (U : V → Prop) (c : V → ι)
    (I : Finset ι) (a : ι)
    (t : ι → V), I.card + {p : V × V | E p.1 p.2}.ncard ≤ k →
    (∀ x y, E x y → E y x) → (∀ x, ¬ E x x) → a ∈ I → (∀ s, ¬ Trans E U c I s) →
    Trans E U c (I.erase a) t →
    ∃ (S : Finset ι) (D : Finset V), a ∈ S ∧ S ⊆ I ∧ D.card + 2 ≤ 2 * S.card ∧
      ∀ x, U x → c x ∈ S → ∃ y ∈ D, E y x := by
  induction k with
  | zero =>
    intro E U c I a t hk _ _ ha
    have := card_pos.2 ⟨a, ha⟩
    omega
  | succ k ih =>
    intro E U c I a t hk symm irr ha no ht
    by_cases hv : ∃ v, U v ∧ c v = a
    swap
    · exact ⟨{a}, ∅, by simp, by simpa using ha, by simp, fun x hx hc =>
        absurd ⟨x, hx, by simpa using hc⟩ hv⟩
    obtain ⟨v, hvU, hva⟩ := hv
    -- the conflict between `v` and `m = t b`
    obtain ⟨b, hb, hvm⟩ : ∃ b ∈ I.erase a, E v (t b) := by
      by_contra h
      push Not at h
      have := ht.insert symm irr (notMem_erase a I) hvU hva h
      rw [insert_erase ha] at this
      exact no _ this
    obtain ⟨hba, hbI⟩ := mem_erase.1 hb
    obtain ⟨hmU, hmb⟩ := ht.1 b hb
    generalize t b = m at hvm hmU hmb
    -- delete that conflict
    let E' : V → V → Prop := fun x y => E x y ∧ ¬ (x = v ∧ y = m) ∧ ¬ (x = m ∧ y = v)
    by_cases h' : ∀ s, ¬ Trans E' U c I s
    · have lt : {p : V × V | E' p.1 p.2}.ncard < {p : V × V | E p.1 p.2}.ncard := by
        refine Set.ncard_lt_ncard ⟨fun p hp => hp.1, fun h => ?_⟩ (Set.toFinite _)
        exact (h (show (v, m) ∈ {p : V × V | E p.1 p.2} from hvm)).2.1 ⟨rfl, rfl⟩
      obtain ⟨S, D, h1, h2, h3, h4⟩ := ih E' U c I a t (by omega)
        (fun x y h => ⟨symm _ _ h.1, fun e => h.2.2 ⟨e.2, e.1⟩, fun e => h.2.1 ⟨e.2, e.1⟩⟩)
        (fun x h => irr x h.1) ha h' ⟨ht.1, fun i hi j hj h => ht.2 i hi j hj h.1⟩
      exact ⟨S, D, h1, h2, h3, fun x hx hc => (h4 x hx hc).imp fun y hy => ⟨hy.1, hy.2.1⟩⟩
    -- a transversal `s` whose only conflict is `v m`
    push Not at h'
    obtain ⟨s, hs⟩ := h'
    have key : s a = v ∧ s b = m := by
      by_contra hne
      refine no s ⟨hs.1, fun i hi j hj h => hs.2 i hi j hj ⟨h, ?_, ?_⟩⟩
      · rintro ⟨e1, e2⟩
        have hi' := (hs.1 i hi).2; have hj' := (hs.1 j hj).2
        rw [e1, hva] at hi'; rw [e2, hmb] at hj'
        subst hi' hj'; exact hne ⟨e1, e2⟩
      · rintro ⟨e1, e2⟩
        have hi' := (hs.1 i hi).2; have hj' := (hs.1 j hj).2
        rw [e1, hmb] at hi'; rw [e2, hva] at hj'
        subst hi' hj'; exact hne ⟨e2, e1⟩
    obtain ⟨sa, sb⟩ := key
    -- merge `b` into `a` and drop the neighbours of `v` and `m`
    let U' : V → Prop := fun x => U x ∧ ¬ E v x ∧ ¬ E m x
    let c' : V → ι := fun x => if c x = b then a else c x
    have cne : ∀ x i, c' x = i → i ≠ a → c x = i := by
      intro x i h hi
      by_cases hx : c x = b
      · simp only [c', hx, ite_true] at h; exact absurd h.symm hi
      · simpa [c', hx] using h
    have cardI := card_erase_add_one hbI
    obtain ⟨S, D, h1, h2, h3, h4⟩ := ih E U' c' (I.erase b) a s (by omega) symm irr
      (mem_erase.2 ⟨hba.symm, ha⟩) (by
        intro r hr
        have haJ : a ∈ I.erase b := mem_erase.2 ⟨hba.symm, ha⟩
        -- the classes other than `a` and `b`
        have rest : Trans E U c ((I.erase b).erase a) r :=
          ⟨fun i hi => ⟨(hr.1 i (mem_of_mem_erase hi)).1.1,
            cne _ _ (hr.1 i (mem_of_mem_erase hi)).2 (ne_of_mem_erase hi)⟩,
            fun i hi j hj => hr.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩
        obtain ⟨⟨hU, nv, nm⟩, hc⟩ := hr.1 a haJ
        by_cases hx : c (r a) = b
        · -- `r a` lies in class `b`: put `v` in class `a`
          have q1 := rest.insert symm irr (notMem_erase a _) hvU hva
            fun i hi => (hr.1 i (mem_of_mem_erase hi)).1.2.1
          rw [insert_erase haJ] at q1
          have q2 := q1.insert symm irr (notMem_erase b I) hU hx (by
            intro i hi
            by_cases hia : i = a
            · subst hia; simpa using fun h => nv (symm _ _ h)
            · rw [Function.update_of_ne hia]; exact hr.2 a haJ i hi)
          rw [insert_erase hbI] at q2
          exact no _ q2
        · -- `r a` lies in class `a`: put `m` in class `b`
          have q1 : Trans E U c (I.erase b) r := by
            refine ⟨fun i hi => ⟨(hr.1 i hi).1.1, ?_⟩, hr.2⟩
            have := (hr.1 i hi).2
            by_cases hia : i = a
            · subst hia; simpa [c', hx] using this
            · exact cne _ _ this hia
          have q2 := q1.insert symm irr (notMem_erase b I) hmU hmb fun i hi => (hr.1 i hi).1.2.2
          rw [insert_erase hbI] at q2
          exact no _ q2)
      (by
        have e' : ∀ i ∈ (I.erase b).erase a, i ∈ I ∧ i ≠ a ∧ i ≠ b := fun i hi =>
          ⟨mem_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi,
            ne_of_mem_erase (mem_of_mem_erase hi)⟩
        have nv : ∀ i ∈ I, i ≠ a → s i ≠ v := fun i hi h e => h (by
          rw [← (hs.1 i hi).2, e, hva])
        have nm : ∀ i ∈ I, i ≠ b → s i ≠ m := fun i hi h e => h (by
          rw [← (hs.1 i hi).2, e, hmb])
        refine ⟨fun i hi => ?_, fun i hi j hj h => ?_⟩
        · obtain ⟨hi, ia, ib⟩ := e' i hi
          refine ⟨⟨(hs.1 i hi).1, fun h => ?_, fun h => ?_⟩, ?_⟩
          · exact hs.2 a ha i hi ⟨sa ▸ h, fun e => nm i hi ib e.2, fun e => nv i hi ia e.2⟩
          · exact hs.2 b hbI i hi ⟨sb ▸ h, fun e => nm i hi ib e.2, fun e => nv i hi ia e.2⟩
          · simp only [c', (hs.1 i hi).2, ib, ite_false]
        · obtain ⟨hi, ia, ib⟩ := e' i hi
          obtain ⟨hj, ja, jb⟩ := e' j hj
          exact hs.2 i hi j hj ⟨h, fun e => nv i hi ia e.1, fun e => nm i hi ib e.1⟩)
    have hbS : b ∉ S := fun h => notMem_erase b I (h2 h)
    refine ⟨insert b S, insert v (insert m D), mem_insert_of_mem h1,
      insert_subset hbI (h2.trans (erase_subset _ _)), ?_, fun x hx hc => ?_⟩
    · have := card_insert_le v (insert m D)
      have := card_insert_le m D
      rw [card_insert_of_notMem hbS]
      omega
    · by_cases xv : E v x
      · exact ⟨v, by simp, xv⟩
      by_cases xm : E m x
      · exact ⟨m, by simp, xm⟩
      have : c' x ∈ S := by
        by_cases hxb : c x = b
        · simpa [c', hxb] using h1
        · simpa [c', hxb] using (mem_insert.1 hc).resolve_left hxb
      obtain ⟨y, hy, hyx⟩ := h4 x ⟨hx, xv, xm⟩ this
      exact ⟨y, by simp [hy], hyx⟩

/-- **Haxell's theorem.** If every vertex has at most `d ≥ 1` neighbours and every class has at
least `2d` vertices, there is an independent transversal. -/
theorem haxell [Fintype V] [Fintype ι] (E : V → V → Prop) (c : V → ι) (d : ℕ) (hd : 0 < d)
    (symm : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (deg : ∀ x, (univ.filter fun y => E x y).card ≤ d)
    (big : ∀ i, 2 * d ≤ (univ.filter fun x => c x = i).card) :
    ∃ t : ι → V, (∀ i, c (t i) = i) ∧ ∀ i j, ¬ E (t i) (t j) := by
  have main : ∀ I : Finset ι, ∃ t, Trans E (fun _ => True) c I t := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      have (i : ι) : ∃ x, c x = i := by
        obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (by omega : 0 < 2 * d) (big i))
        exact ⟨x, by simpa using hx⟩
      choose t _ using this
      exact ⟨t, by simp [Trans]⟩
    | insert a I ha ih =>
      obtain ⟨t, ht⟩ := ih
      by_contra no
      push Not at no
      obtain ⟨S, D, -, -, h3, h4⟩ :=
        dominated _ E (fun _ => True) c (insert a I) a t le_rfl symm irr
        (mem_insert_self a I) no (by rwa [erase_insert ha])
      have lower : S.card * (2 * d) ≤ (univ.filter fun x => c x ∈ S).card := by
        rw [card_eq_sum_card_fiberwise (f := c) (t := S) (fun x hx => by simpa using hx)]
        rw [← Nat.nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun i hi => (big i).trans (card_le_card fun x hx => ?_)
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx ▸ hi, hx⟩
      have upper : (univ.filter fun x => c x ∈ S).card ≤ D.card * d := by
        refine (card_le_card (t := D.biUnion fun y => univ.filter fun x => E y x) fun x hx =>
          ?_).trans
          (card_biUnion_le_card_mul _ _ _ fun y _ => deg y)
        obtain ⟨y, hy, h⟩ := h4 x trivial (by simpa using hx)
        exact mem_biUnion.2 ⟨y, hy, by simpa using h⟩
      nlinarith
  obtain ⟨t, ht⟩ := main univ
  exact ⟨t, fun i => (ht.1 i (mem_univ i)).2, fun i j => ht.2 i (mem_univ i) j (mem_univ j)⟩

end DegreeTwo.Positive

namespace DegreeTwo

/-- Every degree-two graph with rows of four labels has an independent transversal. -/
theorem exists_legal {R : Type} [Fintype R] (G : Graph R) : ∃ x : Choice R, Legal G x := by
  obtain ⟨t, h1, h2⟩ := Positive.haxell G.adj (fun v : Vertex R => v.1) 2 (by norm_num)
    (fun _ _ => G.symm) (fun x h => G.cross h rfl)
    (fun x => by
      have := G.cap x
      rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this)
    (fun i => by
      have : (univ.image fun a : Label => (i, a)) ⊆ univ.filter fun v : Vertex R => v.1 = i := by
        intro v hv
        obtain ⟨a, -, rfl⟩ := mem_image.1 hv
        simp
      refine le_trans ?_ (card_le_card this)
      rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).2]
      simp)
  refine ⟨fun i => (t i).2, fun i j h => h2 i j ?_⟩
  have e (i : R) : (i, (t i).2) = t i := Prod.ext (h1 i).symm rfl
  rwa [e, e] at h

theorem count_pos {R : Type} [Fintype R] (G : Graph R) : 0 < count G :=
  let ⟨x, hx⟩ := exists_legal G
  Fintype.card_pos_iff.2 ⟨⟨x, hx⟩⟩

end DegreeTwo
