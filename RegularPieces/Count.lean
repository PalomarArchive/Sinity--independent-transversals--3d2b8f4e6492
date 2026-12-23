module

public import RegularPieces.Pairs
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-!
# From pairs of rows to labels

`pc` maps every label to its piece. `X j k l` is a symmetric table for piece `j` whose row sums are
`d` times the numbers of labels of the piece in the rows, and whose entry for two different rows is
at most the number of pairs of labels without conflict. Then there are at least `2 d ^ n`
independent transversals (`count`): both sides split into a sum over the maps from rows to pieces
and a product over the pieces.
-/

noncomputable section
open Classical Finset
namespace RegularPieces

variable {R K : Type} [Fintype R] [Fintype K] {L : R → Type} [∀ r, Fintype (L r)]

/-- The number of labels of piece `j` in row `i`. -/
def part (pc : (Σ r, L r) → K) (i : R) (j : K) : ℕ :=
  (univ.filter fun a : L i => pc ⟨i, a⟩ = j).card

/-- The number of pairs from rows `k` and `l` in piece `j` without conflict. -/
def free (G : SimpleGraph (Σ r, L r)) (pc : (Σ r, L r) → K) (j : K) (k l : R) : ℕ :=
  (univ.filter fun c : L k × L l => pc ⟨k, c.1⟩ = j ∧ pc ⟨l, c.2⟩ = j ∧
    ¬G.Adj ⟨k, c.1⟩ ⟨l, c.2⟩).card

variable (G : SimpleGraph (Σ r, L r)) (pc : (Σ r, L r) → K)

/-- A good choice in the rows assigned to piece `j`. -/
def good (π : R → K) (j : K) (y : ∀ t : {i // π i = j}, L t) : Prop :=
  (∀ t : {i // π i = j}, pc ⟨t, y t⟩ = j) ∧ ∀ t t' : {i // π i = j}, t ≠ t' →
    ¬G.Adj ⟨t, y t⟩ ⟨t', y t'⟩

/-- Choices split over the pieces. -/
def split (π : R → K) : (∀ i, L i) ≃ ∀ j, ∀ t : {i // π i = j}, L t where
  toFun x _ t := x t
  invFun y i := y (π i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j ⟨i, h⟩
    subst h
    rfl

variable {G pc}

/-- The transversals, by the pieces of their labels. -/
theorem split_count (inside : ∀ u v : Σ r, L r, u.1 ≠ v.1 → G.Adj u v → pc u = pc v) :
    ∑ π : R → K, ∏ j, ((univ.filter (good G pc π j)).card : ℝ) ≤
      (univ.filter fun x : ∀ r, L r => ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩).card := by
  have h1 : ∀ π : R → K, ∏ j, ((univ.filter (good G pc π j)).card : ℝ) =
      ∑ x : ∀ r, L r, if ∀ j, good G pc π j (split π x j) then 1 else 0 := by
    intro π
    have : ∀ j, ((univ.filter (good G pc π j)).card : ℝ) = ∑ y, if good G pc π j y then 1 else 0 :=
      fun j => by rw [card_filter]; push_cast; rfl
    simp only [this]
    rw [prod_univ_sum, Fintype.piFinset_univ, ← Equiv.sum_comp (split π)]
    exact sum_congr rfl fun x _ => by rw [prod_boole]; simp
  simp only [h1]
  rw [sum_comm, card_filter]
  push_cast
  refine sum_le_sum fun x _ => ?_
  have h2 : ∀ π : R → K, (∀ j, good G pc π j (split π x j)) →
      π = (fun i => pc ⟨i, x i⟩) ∧ ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ := by
    intro π h
    have h3 : ∀ i, pc ⟨i, x i⟩ = π i := fun i => (h (π i)).1 ⟨i, rfl⟩
    refine ⟨funext fun i => (h3 i).symm, fun r s hrs ha => ?_⟩
    have h4 : π r = π s := by rw [← h3, ← h3]; exact inside _ _ hrs ha
    exact (h (π s)).2 ⟨r, h4⟩ ⟨s, rfl⟩ (fun e => hrs (congrArg Subtype.val e)) ha
  by_cases hv : ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩
  · rw [ite_eq_left hv]
    refine (sum_le_sum (g := fun π => if π = (fun i => pc ⟨i, x i⟩) then (1 : ℝ) else 0)
      fun π _ => ?_).trans_eq (by simp)
    by_cases h : ∀ j, good G pc π j (split π x j)
    · rw [ite_eq_left h, ite_eq_left (h2 π h).1]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  · rw [ite_eq_right hv]
    exact (sum_eq_zero fun π _ => ite_eq_right fun h => hv (h2 π h).2).le

/-- How often `i` occurs in a pair of rows. -/
def two (c : R × R) (i : R) : ℝ := (if c.1 = i then 1 else 0) + if c.2 = i then 1 else 0

omit [Fintype R] in
theorem two_ne {c : R × R} {i : R} (h : two c i ≠ 0) : c.1 = i ∨ c.2 = i := by
  by_contra hn
  push Not at hn
  exact h (by simp [two, hn.1, hn.2])

omit [Fintype K] in
/-- One piece. -/
theorem one_piece [∀ r, Nonempty (L r)] {d : ℕ} (hd : 0 < d) {j : K} {X : R → R → ℝ}
    (Xs : ∀ k l, X k l = X l k) (Xm : ∀ k, ∑ l, X k l = d * part pc k j)
    (Xt : ∑ k, ∑ l, X k l = 2 * d * d) (Xf : ∀ k l, k ≠ l → X k l ≤ free G pc j k l) (π : R → K) :
    d ^ (univ.filter fun i => π i = j).card *
      ∑ c : R × R, X c.1 c.2 / (2 * d * d) * ∏ i ∈ univ.filter (fun i => π i = j), two c i ≤
        (univ.filter (good G pc π j)).card := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set I := univ.filter fun i => π i = j with hI
  let b : ∀ t : {i // π i = j}, L t := fun t => Classical.arbitrary _
  rcases Nat.lt_or_ge I.card 3 with hc | hc
  · interval_cases hk : I.card
    · -- no row
      rw [card_eq_zero.mp hk]
      simp only [prod_empty, mul_one, pow_zero, one_mul]
      rw [← sum_div, Fintype.sum_prod_type, Xt, div_self (by positivity)]
      have : 0 < (univ.filter (good G pc π j)).card := by
        have hno : ∀ t : {i // π i = j}, False := fun t => by
          have : t.1 ∈ I := mem_filter.mpr ⟨mem_univ _, t.2⟩
          rw [card_eq_zero.mp hk] at this
          exact absurd this (notMem_empty _)
        exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, fun t => (hno t).elim,
          fun t => (hno t).elim⟩⟩
      exact_mod_cast this
    · -- one row
      obtain ⟨i, hi⟩ := card_eq_one.mp hk
      have hij : π i = j := (mem_filter.mp (hi ▸ mem_singleton_self i : i ∈ I)).2
      have hall : ∀ t : {i // π i = j}, t = ⟨i, hij⟩ := fun t => Subtype.ext (by
        have : t.1 ∈ I := mem_filter.mpr ⟨mem_univ _, t.2⟩
        rw [hi] at this
        exact mem_singleton.mp this)
      rw [hi]
      simp only [prod_singleton, pow_one]
      have e : ∑ c : R × R, X c.1 c.2 / (2 * d * d) * two c i = part pc i j / d := by
        unfold two
        simp only [mul_add, sum_add_distrib, Fintype.sum_prod_type]
        have e1 : ∑ k, ∑ l, X k l / (2 * d * d) * (if k = i then (1 : ℝ) else 0) =
            d * part pc i j / (2 * d * d) := by
          rw [sum_eq_single i (fun k _ h => by simp [h]) (by simp)]
          simp only [ite_true, mul_one]
          rw [← sum_div, Xm]
        have e2 : ∑ k, ∑ l, X k l / (2 * d * d) * (if l = i then (1 : ℝ) else 0) =
            d * part pc i j / (2 * d * d) := by
          rw [sum_comm, sum_eq_single i (fun k _ h => by simp [h]) (by simp)]
          simp only [ite_true, mul_one, Xs _ i]
          rw [← sum_div, Xm]
        rw [e1, e2]
        field_simp
        ring
      rw [e, mul_div_cancel₀ _ hd'.ne']
      unfold part
      norm_cast
      refine card_le_card_of_injOn (fun a => Function.update b ⟨i, hij⟩ a) ?_ ?_
      · intro a ha
        have ha' : pc ⟨i, a⟩ = j := by simpa using ha
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun t => ?_, fun t t' h => ?_⟩)
        · obtain rfl := hall t
          simpa using ha'
        · exact absurd ((hall t).trans (hall t').symm) h
      · intro a _ a' _ h
        have := congrFun h ⟨i, hij⟩
        simpa using this
    · -- two rows
      obtain ⟨i, k, hik, hi⟩ := card_eq_two.mp hk
      have hij : π i = j := (mem_filter.mp (hi ▸ mem_insert_self i _ : i ∈ I)).2
      have hkj : π k = j :=
        (mem_filter.mp (hi ▸ mem_insert_of_mem (mem_singleton_self k) : k ∈ I)).2
      have hall : ∀ t : {i // π i = j}, t = ⟨i, hij⟩ ∨ t = ⟨k, hkj⟩ := fun t => by
        have : t.1 ∈ I := mem_filter.mpr ⟨mem_univ _, t.2⟩
        rw [hi, mem_insert, mem_singleton] at this
        exact this.imp Subtype.ext Subtype.ext
      rw [hi]
      simp only [prod_pair hik]
      have e : ∑ c : R × R, X c.1 c.2 / (2 * d * d) * (two c i * two c k) = X i k / (d * d) := by
        have h1 : ∀ c : R × R, X c.1 c.2 / (2 * d * d) * (two c i * two c k) =
            (if c = (i, k) then X i k / (2 * d * d) else 0) +
              if c = (k, i) then X i k / (2 * d * d) else 0 := by
          rintro ⟨u, v⟩
          have hki := hik.symm
          simp only [two, Prod.mk.injEq]
          by_cases a1 : u = i
          · subst a1
            by_cases a2 : v = u
            · subst a2; simp [hik]
            · by_cases a3 : v = k
              · subst a3; simp [hik, hki]
              · simp [a2, a3, hik]
          · by_cases a2 : v = i
            · subst a2
              by_cases a3 : u = k
              · subst a3; simp [hik, hki, Xs u v]
              · simp [a1, a3, hik]
            · simp [a1, a2]
        rw [sum_congr rfl fun c _ => h1 c, sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp only [mem_univ, ite_true]
        field_simp
        ring
      rw [e, pow_two, mul_div_cancel₀ _ (by positivity)]
      refine (Xf i k hik).trans ?_
      unfold free
      norm_cast
      have hne : (⟨k, hkj⟩ : {i // π i = j}) ≠ ⟨i, hij⟩ := fun e =>
        hik (congrArg Subtype.val e).symm
      have v1 : ∀ c : L i × L k, Function.update (Function.update b ⟨i, hij⟩ c.1) ⟨k, hkj⟩ c.2
          ⟨i, hij⟩ = c.1 := fun c => by rw [Function.update_of_ne hne.symm, Function.update_self]
      have v2 : ∀ c : L i × L k, Function.update (Function.update b ⟨i, hij⟩ c.1) ⟨k, hkj⟩ c.2
          ⟨k, hkj⟩ = c.2 := fun c => Function.update_self _ _ _
      refine card_le_card_of_injOn
        (fun c => Function.update (Function.update b ⟨i, hij⟩ c.1) ⟨k, hkj⟩ c.2) ?_ ?_
      · intro c hc
        obtain ⟨c1, c2, c3⟩ := (mem_filter.mp (mem_coe.mp hc)).2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun t => ?_, fun t t' h => ?_⟩)
        · rcases hall t with rfl | rfl
          · beta_reduce; rw [v1]; exact c1
          · beta_reduce; rw [v2]; exact c2
        · rcases hall t with rfl | rfl <;> rcases hall t' with rfl | rfl
          · exact absurd rfl h
          · beta_reduce; rw [v1, v2]; exact c3
          · beta_reduce; rw [v1, v2]; exact fun h => c3 h.symm
          · exact absurd rfl h
      · intro c _ c' _ h
        have h1 := congrFun h ⟨i, hij⟩
        have h2 := congrFun h ⟨k, hkj⟩
        simp only [v1, v2] at h1 h2
        exact Prod.ext h1 h2
  · -- three rows
    obtain ⟨i1, h1, i2, h2, i3, h3, h12, h13, h23⟩ := two_lt_card.mp hc
    rw [sum_eq_zero, mul_zero]
    · exact Nat.cast_nonneg _
    intro c _
    by_contra hn
    have hp := prod_ne_zero_iff.mp (right_ne_zero_of_mul hn)
    have a1 := two_ne (hp i1 h1)
    have a2 := two_ne (hp i2 h2)
    have a3 := two_ne (hp i3 h3)
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;>
      first
      | exact h12 (a1.symm.trans a2)
      | exact h13 (a1.symm.trans a3)
      | exact h23 (a2.symm.trans a3)

/-- **The count.** -/
theorem count [Nonempty R] {d : ℕ} (hd : 0 < d) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (size : ∀ j, (univ.filter fun v => pc v = j).card = 2 * d)
    (inside : ∀ u v : Σ r, L r, u.1 ≠ v.1 → G.Adj u v → pc u = pc v)
    (hX : ∀ j, ∃ X : R → R → ℝ, (∀ k l, 0 ≤ X k l) ∧ (∀ k l, X k l = X l k) ∧
      (∀ k, ∑ l, X k l = d * part pc k j) ∧ (∀ k l, X k l ≤ part pc k j * part pc l j) ∧
        ∀ k l, k ≠ l → X k l ≤ free G pc j k l) :
    2 * d ^ Fintype.card R ≤ (univ.filter fun x : ∀ r, L r =>
      ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩).card := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have : ∀ r, Nonempty (L r) := fun r => Fintype.card_pos_iff.mp (by rw [rows]; omega)
  choose X X0 Xs Xm Xp Xf using hX
  have hpart : ∀ i j, (part pc i j : ℝ) = ∑ x : L i, if pc ⟨i, x⟩ = j then 1 else 0 := fun i j => by
    unfold part; rw [card_filter]; push_cast; rfl
  have col : ∀ j, ∑ i, (part pc i j : ℝ) = 2 * d := fun j => by
    have := size j
    rw [card_filter, Fintype.sum_sigma] at this
    simp only [hpart]
    exact_mod_cast this
  have row : ∀ i, ∑ j, (part pc i j : ℝ) = 2 * d := fun i => by
    simp only [hpart]
    rw [sum_comm]
    simp [rows]
  have hcard : Fintype.card R = Fintype.card K := by
    have h : ∑ i, ∑ j, (part pc i j : ℝ) = ∑ j, ∑ i, (part pc i j : ℝ) := sum_comm
    simp only [row, col, sum_const, nsmul_eq_mul, card_univ] at h
    have := mul_right_cancel₀ (by positivity : (2 * (d : ℝ)) ≠ 0) h
    exact_mod_cast this
  have key := pairs (a := fun i j => (part pc i j : ℝ) / (2 * d))
    (W := fun j k l => X j k l / (2 * d * d)) hcard (fun i j => by positivity)
    (fun i => by rw [← sum_div, row, div_self (by positivity)])
    (fun j => by rw [← sum_div, col, div_self (by positivity)])
    (fun j k l => div_nonneg (X0 j k l) (by positivity))
    (fun j k l => by rw [Xs])
    (fun j k => by rw [← sum_div, Xm]; field_simp)
    (fun j k l => (div_le_div_of_nonneg_right (Xp j k l) (by positivity)).trans_eq
      (by field_simp))
  have Xt : ∀ j, ∑ k, ∑ l, X j k l = 2 * d * d := fun j => by
    simp only [Xm]
    rw [← mul_sum, col]
    ring
  -- both sides by maps from rows to pieces
  have hsum : ∑ M : K → R × R, (∏ j, X j (M j).1 (M j).2 / (2 * d * d)) *
      ∏ i, (deg M univ i : ℝ) = ∑ π : R → K, ∏ j, ∑ c : R × R, X j c.1 c.2 / (2 * d * d) *
        ∏ i ∈ univ.filter (fun i => π i = j), two c i := by
    have h1 : ∀ M : K → R × R, ∏ i, (deg M univ i : ℝ) = ∑ π : R → K, ∏ i, two (M (π i)) i := by
      intro M
      have : ∀ i, (deg M univ i : ℝ) = ∑ j, two (M j) i := fun i => by
        unfold deg mult two; push_cast; rfl
      simp only [this]
      rw [prod_univ_sum, Fintype.piFinset_univ]
    simp only [h1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun M _ => ?_
    rw [prod_mul_distrib, ← prod_fiberwise univ π (fun i => two (M (π i)) i)]
    congr 1
    refine prod_congr rfl fun j _ => prod_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  have h2 : ∀ π : R → K, d ^ Fintype.card R * ∏ j, ∑ c : R × R, X j c.1 c.2 / (2 * d * d) *
      ∏ i ∈ univ.filter (fun i => π i = j), two c i ≤
        ∏ j, ((univ.filter (good G pc π j)).card : ℝ) := by
    intro π
    have : (d : ℝ) ^ Fintype.card R = ∏ j, (d : ℝ) ^ (univ.filter fun i => π i = j).card := by
      have h : (univ : Finset R).card = ∑ j, (univ.filter fun i => π i = j).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      rw [prod_pow_eq_pow_sum, ← h, card_univ]
    rw [this, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (sum_nonneg fun c _ =>
      mul_nonneg (div_nonneg (X0 _ _ _) (by positivity)) (prod_nonneg fun i _ => ?_)))
      fun j _ => one_piece hd (Xs j) (Xm j) (Xt j) (Xf j) π
    unfold two
    split_ifs <;> norm_num
  have h3 := (sum_le_sum fun π (_ : π ∈ univ) => h2 π).trans (split_count inside)
  rw [← mul_sum, ← hsum] at h3
  have h4 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ d ^ Fintype.card R)
  have h5 := h4.trans h3
  rw [mul_comm] at h5
  exact_mod_cast h5

end RegularPieces
