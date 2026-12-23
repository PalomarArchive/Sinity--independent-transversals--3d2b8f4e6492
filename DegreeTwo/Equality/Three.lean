module

public import DegreeTwo.Equality.Insert

@[expose] public section

/-!
# Three rows

`ring_three`: a graph with three rows and at most sixteen independent transversals is a
ring. -/

noncomputable section
open Classical
namespace DegreeTwo.Equality
open DegreeTwo.Delete

variable {R : Type} [Fintype R] {G : Graph R}

/-- Neighbours of `v` in row `s`. -/
def nb (G : Graph R) (v : Vertex R) (s : R) : ℕ :=
  ∑ c : Label, if G.adj v (s, c) then 1 else 0

theorem nb_sum_le (v : Vertex R) {s t : R} (hst : s ≠ t) : nb G v s + nb G v t ≤ 2 := by
  have h := G.cap v
  rw [ncard_eq_sum, Fintype.sum_prod_type] at h
  refine le_trans ?_ h
  rw [← Finset.sum_pair (f := fun s => nb G v s) hst]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [Fintype R] in
theorem nb_comm (r s : R) : ∑ a, nb G (r, a) s = ∑ b, nb G (s, b) r := by
  unfold nb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show G.adj (r, b) (s, a) ↔ G.adj (s, a) (r, b) from ⟨G.symm, G.symm⟩]

/-- Choices on three rows. -/
def three (r s t : R) (hall : ∀ i, i = r ∨ i = s ∨ i = t) (hrs : r ≠ s) (hrt : r ≠ t)
    (hst : s ≠ t) : Choice R ≃ Label × Label × Label where
  toFun x := (x r, x s, x t)
  invFun q i := if i = r then q.1 else if i = s then q.2.1 else q.2.2
  left_inv x := by
    funext i
    rcases hall i with rfl | rfl | rfl
    · simp
    · simp [hrs.symm]
    · simp [hrt.symm, hst.symm]
  right_inv q := by simp [hrs.symm, hrt.symm, hst.symm]

theorem three_count {r s t : R} (hall : ∀ i, i = r ∨ i = s ∨ i = t) (hrs : r ≠ s) (hrt : r ≠ t)
    (hst : s ≠ t) : count G = ∑ a : Label, ∑ b : Label, ∑ c : Label,
      if G.adj (r, a) (s, b) ∨ G.adj (r, a) (t, c) ∨ G.adj (s, b) (t, c) then 0 else 1 := by
  rw [count_eq_card, Finset.card_filter, ← (three r s t hall hrs hrt hst).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  let x : Choice R := (three r s t hall hrs hrt hst).symm (a, b, c)
  have hr : x r = a := by simp [x, three]
  have hs : x s = b := by simp [x, three, hrs.symm]
  have ht : x t = c := by simp [x, three, hrt.symm, hst.symm]
  have hiff : Legal G x ↔
      ¬ (G.adj (r, a) (s, b) ∨ G.adj (r, a) (t, c) ∨ G.adj (s, b) (t, c)) := by
    constructor
    · rintro h (e | e | e)
      · exact h r s (by rw [hr, hs]; exact e)
      · exact h r t (by rw [hr, ht]; exact e)
      · exact h s t (by rw [hs, ht]; exact e)
    · intro h i j e
      push Not at h
      obtain ⟨h1, h2, h3⟩ := h
      rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
        simp only [hr, hs, ht] at e
      · exact G.cross e rfl
      · exact h1 e
      · exact h2 e
      · exact h1 (G.symm e)
      · exact G.cross e rfl
      · exact h3 e
      · exact h2 (G.symm e)
      · exact h3 (G.symm e)
      · exact G.cross e rfl
  change (if Legal G x then 1 else 0) = _
  by_cases h : Legal G x
  · rw [ite_eq_left h, ite_eq_right (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_left (not_not.mp fun h' => h (hiff.mpr h'))]

omit [Fintype R] in
/-- Inclusion and exclusion, dropping one of the three wedge terms against the triangles. -/
theorem three_ineq (r s t : R) :
    64 + ∑ a, nb G (r, a) s * nb G (r, a) t + ∑ b, nb G (s, b) r * nb G (s, b) t ≤
      (∑ a : Label, ∑ b : Label, ∑ c : Label,
        if G.adj (r, a) (s, b) ∨ G.adj (r, a) (t, c) ∨ G.adj (s, b) (t, c) then 0 else 1) +
      4 * ∑ a, nb G (r, a) s + 4 * ∑ a, nb G (r, a) t + 4 * ∑ b, nb G (s, b) t := by
  let A : Label → Label → ℕ := fun a b => if G.adj (r, a) (s, b) then 1 else 0
  let B : Label → Label → ℕ := fun a c => if G.adj (r, a) (t, c) then 1 else 0
  let C : Label → Label → ℕ := fun b c => if G.adj (s, b) (t, c) then 1 else 0
  have e1 : ∑ a, nb G (r, a) s * nb G (r, a) t = ∑ a, ∑ b, ∑ c, A a b * B a c := by
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold nb
    rw [Finset.sum_mul_sum]
  have e2 : ∑ b, nb G (s, b) r * nb G (s, b) t = ∑ a, ∑ b, ∑ c, A a b * C b c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold nb
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [A, C, show G.adj (s, b) (r, a) ↔ G.adj (r, a) (s, b) from ⟨G.symm, G.symm⟩]
  have e3 : 4 * ∑ a, nb G (r, a) s = ∑ a : Label, ∑ b : Label, ∑ _c : Label, A a b := by
    simp only [Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, smul_eq_mul, nb, A,
      Finset.mul_sum]
  have e4 : 4 * ∑ a, nb G (r, a) t = ∑ a : Label, ∑ _b : Label, ∑ c : Label, B a c := by
    simp only [Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, smul_eq_mul, nb, B,
      Finset.mul_sum]
  have e5 : 4 * ∑ b, nb G (s, b) t = ∑ _a : Label, ∑ b : Label, ∑ c : Label, C b c := by
    simp only [Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, smul_eq_mul, nb, C]
  have e6 : (64 : ℕ) = ∑ _a : Label, ∑ _b : Label, ∑ _c : Label, 1 := by simp [Label]
  rw [e1, e2, e3, e4, e5]
  conv_lhs => rw [e6]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  simp only [A, B, C]
  by_cases h1 : G.adj (r, a) (s, b) <;> by_cases h2 : G.adj (r, a) (t, c) <;>
    by_cases h3 : G.adj (s, b) (t, c) <;> simp [h1, h2, h3]

/-- At most sixteen transversals: every label of `r` and `s` has two neighbours, in one row. -/
theorem three_split {r s t : R} (hall : ∀ i, i = r ∨ i = s ∨ i = t) (hrs : r ≠ s) (hrt : r ≠ t)
    (hst : s ≠ t) (hN : count G ≤ 16) :
    (∀ a, (nb G (r, a) s = 2 ∧ nb G (r, a) t = 0) ∨ (nb G (r, a) s = 0 ∧ nb G (r, a) t = 2)) ∧
    (∀ b, (nb G (s, b) r = 2 ∧ nb G (s, b) t = 0) ∨ (nb G (s, b) r = 0 ∧ nb G (s, b) t = 2)) := by
  have hL : Fintype.card Label = 4 := rfl
  have h := three_ineq (G := G) r s t
  rw [← three_count hall hrs hrt hst] at h
  have c1 := nb_comm (G := G) r s
  have c2 := nb_comm (G := G) r t
  have c3 := nb_comm (G := G) s t
  have l1 := fun a => nb_sum_le (G := G) (r, a) hst
  have l2 := fun b => nb_sum_le (G := G) (s, b) hrt
  have l3 := fun c => nb_sum_le (G := G) (t, c) hrs
  have k1 : ∑ a : Label, (nb G (r, a) s + nb G (r, a) t) ≤ ∑ _a : Label, 2 :=
    Finset.sum_le_sum fun a _ => l1 a
  have k2 : ∑ a : Label, (nb G (s, a) r + nb G (s, a) t) ≤ ∑ _a : Label, 2 :=
    Finset.sum_le_sum fun a _ => l2 a
  have k3 : ∑ a : Label, (nb G (t, a) r + nb G (t, a) s) ≤ ∑ _a : Label, 2 :=
    Finset.sum_le_sum fun a _ => l3 a
  rw [Finset.sum_add_distrib] at k1 k2 k3
  simp only [Finset.sum_const, Finset.card_univ, hL, smul_eq_mul] at k1 k2 k3
  have hz1 : ∑ a, nb G (r, a) s * nb G (r, a) t = 0 := by omega
  have hz2 : ∑ b, nb G (s, b) r * nb G (s, b) t = 0 := by omega
  have f1 : ∑ a : Label, (nb G (r, a) s + nb G (r, a) t) = ∑ _a : Label, 2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, hL, smul_eq_mul]
    omega
  have f2 : ∑ a : Label, (nb G (s, a) r + nb G (s, a) t) = ∑ _a : Label, 2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, hL, smul_eq_mul]
    omega
  constructor
  · intro a
    have g1 := (Finset.sum_eq_sum_iff_of_le fun a _ => l1 a).mp f1 a (Finset.mem_univ _)
    have g2 := Finset.sum_eq_zero_iff.mp hz1 a (Finset.mem_univ _)
    rcases Nat.mul_eq_zero.mp g2 with g | g <;> omega
  · intro b
    have g1 := (Finset.sum_eq_sum_iff_of_le fun a _ => l2 a).mp f2 b (Finset.mem_univ _)
    have g2 := Finset.sum_eq_zero_iff.mp hz2 b (Finset.mem_univ _)
    rcases Nat.mul_eq_zero.mp g2 with g | g <;> omega

omit [Fintype R] in
theorem adj_of_nb {v : Vertex R} {s : R} {c : Label} (h : nb G v s = 0) : ¬ G.adj v (s, c) := by
  intro e
  have := Finset.sum_eq_zero_iff.mp h c (Finset.mem_univ _)
  simp [e] at this

/-- A ring presentation as a graph. -/
def ringGraph {S : Type} [Fintype S] (σ : Equiv.Perm S) (p : S → (Label ≃ Bool × Fin 2))
    (hσ : ∀ i, σ i ≠ i) : Graph S where
  adj x y := (σ x.1 = y.1 ∧ (p x.1 x.2).1 = true ∧ (p y.1 y.2).1 = false) ∨
    (σ y.1 = x.1 ∧ (p y.1 y.2).1 = true ∧ (p x.1 x.2).1 = false)
  symm := Or.symm
  cross := by
    rintro x y (⟨h, -⟩ | ⟨h, -⟩) e
    · exact hσ x.1 (h.trans e.symm)
    · exact hσ y.1 (h.trans e)
  cap := by
    rintro ⟨i, a⟩
    cases h : (p i a).1 with
    | true =>
      refine le_trans (Set.ncard_le_ncard (t := ↑({(σ i, (p (σ i)).symm (false, 0)),
        (σ i, (p (σ i)).symm (false, 1))} : Finset (Vertex S))) ?_ (Set.toFinite _)) ?_
      · rintro ⟨j, b⟩ (⟨h1, -, h2⟩ | ⟨-, -, h2⟩)
        · simp only at h1 h2
          subst h1
          have hb : b = (p (σ i)).symm (false, (p (σ i) b).2) := by
            rw [Equiv.eq_symm_apply]; exact Prod.ext h2 rfl
          rw [hb]
          generalize (p (σ i) b).2 = e
          fin_cases e <;> simp
        · cases h2
      · rw [Set.ncard_coe_finset]; exact Finset.card_le_two
    | false =>
      refine le_trans (Set.ncard_le_ncard (t := ↑({(σ.symm i, (p (σ.symm i)).symm (true, 0)),
        (σ.symm i, (p (σ.symm i)).symm (true, 1))} : Finset (Vertex S))) ?_ (Set.toFinite _)) ?_
      · rintro ⟨j, b⟩ (⟨-, h2, -⟩ | ⟨h1, h2, -⟩)
        · cases h2
        · simp only at h1 h2
          subst h1
          rw [Equiv.symm_apply_apply]
          have hb : b = (p j).symm (true, (p j b).2) := by
            rw [Equiv.eq_symm_apply]; exact Prod.ext h2 rfl
          rw [hb]
          generalize (p j b).2 = e
          fin_cases e <;> simp
      · rw [Set.ncard_coe_finset]; exact Finset.card_le_two

theorem card_half (f : Label → ℕ) (h : ∀ b, f b = 0 ∨ f b = 2) (hs : ∑ b, f b = 4) :
    (Finset.univ.filter fun b => decide (f b = 2) = true).card = 2 := by
  have h1 : ∑ b, f b = 2 * (Finset.univ.filter fun b => decide (f b = 2) = true).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases h b with h | h <;> simp [h]
  omega

/-- **Three rows.** -/
theorem ring_three (h3 : Fintype.card R = 3) (hN : count G ≤ 16) : Ring G := by
  obtain ⟨r, s, t, hrs, hrt, hst, hu⟩ :=
    Finset.card_eq_three.mp (show (Finset.univ : Finset R).card = 3 from h3)
  have hall : ∀ i, i = r ∨ i = s ∨ i = t := by
    intro i
    have := Finset.mem_univ i
    rw [hu] at this
    simpa using this
  obtain ⟨hr, hs⟩ := three_split hall hrs hrt hst hN
  obtain ⟨-, ht⟩ := three_split (r := r) (s := t) (t := s)
    (fun i => by rcases hall i with h | h | h <;> simp [h]) hrt hrs hst.symm hN
  have c1 := nb_comm (G := G) r s
  have c2 := nb_comm (G := G) r t
  have c3 := nb_comm (G := G) s t
  have hrow : ∀ (v u w : R), (∀ a, (nb G (v, a) u = 2 ∧ nb G (v, a) w = 0) ∨
      (nb G (v, a) u = 0 ∧ nb G (v, a) w = 2)) →
      ∑ a : Label, nb G (v, a) u + ∑ a : Label, nb G (v, a) w = 8 := by
    intro v u w h
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 2)
      (fun a _ => by rcases h a with h | h <;> omega)]
    rfl
  have s1 := hrow r s t hr
  have s2 := hrow s r t hs
  have s3 := hrow t r s ht
  -- half of each row faces either of the other two
  have hcs := card_half (fun b => nb G (s, b) t) (fun b => by rcases hs b with h | h <;> omega)
    (by omega)
  have hct := card_half (fun b => nb G (t, b) r) (fun b => by rcases ht b with h | h <;> omega)
    (by omega)
  obtain ⟨ps, hps⟩ := exists_port _ hcs
  obtain ⟨pt, hpt⟩ := exists_port _ hct
  let S := ↥(({r} : Finset R)ᶜ)
  let s' : S := ⟨s, by simpa using hrs.symm⟩
  let t' : S := ⟨t, by simpa using hrt.symm⟩
  have hne : s' ≠ t' := fun e => hst (congrArg Subtype.val e)
  have hall' : ∀ i : S, i = s' ∨ i = t' := by
    intro i
    rcases hall i.val with h | h | h
    · exact (out_ne i h).elim
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  let σ : Equiv.Perm S := Equiv.swap s' t'
  have hσs : σ s' = t' := Equiv.swap_apply_left _ _
  have hσt : σ t' = s' := Equiv.swap_apply_right _ _
  have hσ : ∀ i, σ i ≠ i := by
    intro i
    rcases hall' i with rfl | rfl
    · rw [hσs]; exact hne.symm
    · rw [hσt]; exact hne
  have hcyc : Cyclic σ := by
    intro i j
    rcases hall' i with rfl | rfl <;> rcases hall' j with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, hσs⟩
    · exact ⟨1, hσt⟩
    · exact ⟨0, rfl⟩
  let p : S → (Label ≃ Bool × Fin 2) := fun i => if i = s' then ps else pt
  have hp1 : p s' = ps := by simp [p]
  have hp2 : p t' = pt := by simp [p, hne.symm]
  have key : ∀ a b, G.adj (s, a) (t, b) → (ps a).1 = true ∧ (pt b).1 = false := by
    intro a b e
    rw [hps, hpt]
    constructor
    · rcases hs a with h | h
      · exact (adj_of_nb h.2 e).elim
      · simp [h.2]
    · rcases ht b with h | h
      · exact (adj_of_nb h.2 (G.symm e)).elim
      · simp [h.1]
  refine ring_of_delete (r := r) (C := ringGraph σ p hσ) (σ := σ) (p := p) hcyc
    (fun i j a b => Iff.rfl) s' ?_ (by rw [h3]; exact hN)
  rintro ⟨i, a⟩ ⟨j, b⟩ e
  rcases hall' i with rfl | rfl <;> rcases hall' j with rfl | rfl
  · exact (G.cross e rfl).elim
  · obtain ⟨h1, h2⟩ := key a b e
    exact .inl ⟨hσs, by simp only [hp1]; exact h1, by simp only [hp2]; exact h2⟩
  · obtain ⟨h1, h2⟩ := key b a (G.symm e)
    exact .inr ⟨hσs, by simp only [hp1]; exact h1, by simp only [hp2]; exact h2⟩
  · exact (G.cross e rfl).elim

end DegreeTwo.Equality
