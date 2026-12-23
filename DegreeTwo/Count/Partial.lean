module

public import DegreeTwo.Count.Struct

@[expose] public section

/-!
# Counting partial transversals (abstract part)

No scores and no blocks here: only the double counting behind Section 2 of the paper.

* `sum_ext`: the legal extensions of the partial transversals of size `j`, over all vacant rows,
  are the partial transversals of size `j + 1`, each counted `j + 1` times.
* `telescope`: weighted extension inequalities telescope from `P_0 = 1` to `P_n = count G`.
* `pair_sum`: directed payments between rows are grouped by the unordered pair of rows and the
  partial transversal avoiding both.
* `block_sum`: terms of vacant rows are grouped by the block of the row and the part of the
  partial transversal outside the block.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

theorem mem_legalPT {X : PT R} : X ∈ legalPT G ↔ PLegal G X := by
  simp [legalPT]

theorem mem_vacant {X : PT R} {i : R} : i ∈ vacant X ↔ X i = none := by
  simp [vacant]

theorem mem_freeAt {X : PT R} {i : R} {a : Label} :
    a ∈ freeAt G X i ↔ ∀ j b, X j = some b → ¬ G.adj (i, a) (j, b) := by
  simp [freeAt]

omit [Fintype R] in
theorem ext_same (X : PT R) (i : R) (a : Label) : ext X i a i = some a := by
  simp [ext]

omit [Fintype R] in
theorem ext_ne (X : PT R) {i j : R} (a : Label) (h : j ≠ i) : ext X i a j = X j := by
  simp [ext, h]

/-- Extending a legal partial transversal at a vacant row is legal exactly for the free labels. -/
theorem plegal_ext {X : PT R} (hX : PLegal G X) {i : R} (hi : X i = none) (a : Label) :
    PLegal G (ext X i a) ↔ a ∈ freeAt G X i := by
  rw [mem_freeAt]
  constructor
  · intro h j b hjb hadj
    have hji : j ≠ i := by
      intro hji
      rw [hji, hi] at hjb
      exact absurd hjb (by simp)
    exact h i j a b (ext_same X i a) (by rw [ext_ne X a hji]; exact hjb) hadj
  · intro h k l c d hk hl hadj
    by_cases hki : k = i
    · rw [hki] at hk hadj
      rw [ext_same] at hk
      have hac : a = c := Option.some.inj hk
      rw [← hac] at hadj
      by_cases hli : l = i
      · rw [hli] at hadj
        exact G.cross hadj rfl
      · rw [ext_ne X a hli] at hl
        exact h l d hl hadj
    · rw [ext_ne X a hki] at hk
      by_cases hli : l = i
      · rw [hli] at hl hadj
        rw [ext_same] at hl
        have had : a = d := Option.some.inj hl
        rw [← had] at hadj
        exact h k c hk (G.symm hadj)
      · rw [ext_ne X a hli] at hl
        exact hX k l c d hk hl hadj

theorem psize_ext {X : PT R} {i : R} (hi : X i = none) (a : Label) :
    psize (ext X i a) = psize X + 1 := by
  unfold psize
  have : (Finset.univ.filter fun k => ext X i a k ≠ none) =
      insert i (Finset.univ.filter fun k => X k ≠ none) := by
    ext k
    by_cases hk : k = i
    · rw [hk]
      simp [ext_same]
    · simp [ext_ne X a hk, hk]
  rw [this, Finset.card_insert_of_notMem (by simp [hi])]

theorem card_vacant (X : PT R) : (vacant X).card + psize X = Fintype.card R := by
  rw [vacant, psize, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not _

omit [Fintype R] in
/-- Erasing a row from a legal partial transversal leaves a legal one. -/
theorem plegal_update_none {X : PT R} (hX : PLegal G X) (i : R) :
    PLegal G (Function.update X i none) := by
  have key : ∀ k c, Function.update X i none k = some c → X k = some c := by
    intro k c hk
    by_cases hki : k = i
    · rw [hki, Function.update_self] at hk
      exact absurd hk (by simp)
    · rwa [Function.update_of_ne hki] at hk
  intro j k a b hj hk
  exact hX j k a b (key j a hj) (key k b hk)

omit [Fintype R] in
private theorem ext_update {X : PT R} {j : R} {c : Label} (hc : X j = some c) :
    ext (Function.update X j none) j c = X := by
  funext k
  by_cases hk : k = j
  · rw [hk, ext_same, hc]
  · rw [ext_ne _ _ hk, Function.update_of_ne hk]

omit [Fintype R] in
private theorem update_ext {Y : PT R} {j : R} (hY : Y j = none) (b : Label) :
    Function.update (ext Y j b) j none = Y := by
  funext k
  by_cases hk : k = j
  · rw [hk, Function.update_self, hY]
  · rw [Function.update_of_ne hk, ext_ne _ _ hk]

/-- **The extension identity.** For any `f`, summing `f (ext Y j b) ` over legal `Y` vacant at
`j` and legal extensions `b` is summing `f X` over legal `X` occupied at `j`. -/
theorem sum_ext_row (j : R) (f : PT R → ℤ) :
    ∑ Y ∈ (legalPT G).filter (fun Y => Y j = none), ∑ b ∈ freeAt G Y j, f (ext Y j b) =
      ∑ X ∈ (legalPT G).filter (fun X => X j ≠ none), f X := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ext p.1 j p.2)
    (fun X => (⟨Function.update X j none, (X j).getD 0⟩ : Σ _ : PT R, Label)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Y, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_legalPT] at hp ⊢
    obtain ⟨⟨hY, hYj⟩, hb⟩ := hp
    exact ⟨(plegal_ext hY hYj b).mpr hb, by rw [ext_same]; exact Option.some_ne_none b⟩
  · intro X hX
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_legalPT] at hX ⊢
    obtain ⟨hX, hXj⟩ := hX
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hXj
    refine ⟨⟨plegal_update_none hX j, Function.update_self _ _ _⟩, ?_⟩
    rw [hc, Option.getD_some,
      ← plegal_ext (plegal_update_none hX j) (Function.update_self _ _ _), ext_update hc]
    exact hX
  · rintro ⟨Y, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_legalPT] at hp
    obtain ⟨⟨_, hYj⟩, _⟩ := hp
    simp only [ext_same, Option.getD_some, update_ext hYj]
  · intro X hX
    simp only [Finset.mem_filter] at hX
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hX.2
    simp only [hc, Option.getD_some, ext_update hc]
  · intro _ _
    rfl

/-! ### Telescoping -/

private theorem psize_le (X : PT R) : psize X ≤ Fintype.card R := by
  have := card_vacant X
  omega

private theorem psize_eq_zero {X : PT R} : psize X = 0 ↔ ∀ i, X i = none := by
  rw [psize, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

private theorem psize_eq_card {X : PT R} : psize X = Fintype.card R ↔ ∀ i, X i ≠ none := by
  have h := card_vacant X
  have : psize X = Fintype.card R ↔ (vacant X).card = 0 :=
    ⟨fun _ => by omega, fun _ => by omega⟩
  rw [this, Finset.card_eq_zero, vacant, Finset.filter_eq_empty_iff]
  simp

omit [Fintype R] in
private theorem sum_ite_const (S : Finset (PT R)) (p : PT R → Prop) [DecidablePred p] (c : ℤ) :
    ∑ X ∈ S, (if p X then c else 0) = ((S.filter p).card : ℤ) * c := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]

private theorem card_empty (G : Graph R) :
    ((legalPT G).filter (fun X => psize X = 0)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun _ => none, ?_⟩
  ext X
  rw [Finset.mem_filter, mem_legalPT, psize_eq_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    funext i
    exact h i
  · rintro rfl
    exact ⟨fun i j a b ha _ => by simp at ha, fun _ => rfl⟩

private theorem card_full (G : Graph R) :
    ((legalPT G).filter (fun X => psize X = Fintype.card R)).card = count G := by
  have hc : count G = (Finset.univ.filter (Legal G)).card := by
    unfold count
    convert Fintype.card_of_subtype (p := Legal G) (Finset.univ.filter (Legal G)) (fun x => by simp)
  rw [hc]
  symm
  refine Finset.card_bij' (fun x _ => fun r => some (x r)) (fun X _ => fun r => (X r).getD 0)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_filter, mem_legalPT, psize_eq_card]
    refine ⟨fun i j a b ha hb => ?_, fun r => Option.some_ne_none _⟩
    rw [← Option.some.inj ha, ← Option.some.inj hb]
    exact hx i j
  · intro X hX
    rw [Finset.mem_filter, mem_legalPT, psize_eq_card] at hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Legal]
    intro i j
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hX.2 i)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hX.2 j)
    simp only [ha, hb, Option.getD_some]
    exact hX.1 i j a b ha hb
  · intro x _
    rfl
  · intro X hX
    rw [Finset.mem_filter, psize_eq_card] at hX
    funext r
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hX.2 r)
    show some ((X r).getD 0) = X r
    simp [ha]

/-- **Telescoping.** If `(j + 1) be j = (n - j - 1) al (j + 1)` and the terms
`be |X| · (free labels at i) - al |X| - H X i`, over all legal partial transversals `X` and their
vacant rows `i`, have a nonnegative sum, and so do the `H X i`, then `al 0 ≤ be (n - 1) · count
G`. -/
theorem telescope (G : Graph R) (n : ℕ) (hn : Fintype.card R = n) (hn1 : 1 ≤ n) (al be : ℕ → ℤ)
    (H : PT R → R → ℤ)
    (hrel : ∀ j, j + 1 < n → ((j : ℤ) + 1) * be j = ((n : ℤ) - j - 1) * al (j + 1))
    (hsum : 0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
      (be (psize X) * ((freeAt G X i).card : ℤ) - al (psize X) - H X i))
    (hH : 0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, H X i) :
    al 0 ≤ be (n - 1) * (count G : ℤ) := by
  have hA : ∑ X ∈ legalPT G, ∑ i ∈ vacant X, be (psize X) * ((freeAt G X i).card : ℤ) =
      ∑ X ∈ legalPT G, (psize X : ℤ) * be (psize X - 1) := by
    have e1 : ∀ X ∈ legalPT G, ∑ i ∈ vacant X, be (psize X) * ((freeAt G X i).card : ℤ) =
        ∑ i, if X i = none then ∑ b ∈ freeAt G X i, be (psize (ext X i b) - 1) else 0 := by
      intro X _
      rw [vacant, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : X i = none
      · rw [ite_eq_left hi, ite_eq_left hi]
        have : ∀ b ∈ freeAt G X i, be (psize (ext X i b) - 1) = be (psize X) := fun b _ => by
          rw [psize_ext hi, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have e2 : ∀ X ∈ legalPT G, (psize X : ℤ) * be (psize X - 1) =
        ∑ i, if X i ≠ none then be (psize X - 1) else 0 := by
      intro X _
      have : (psize X : ℤ) * be (psize X - 1) =
          ∑ i ∈ Finset.univ.filter (fun i => X i ≠ none), be (psize X - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [this, Finset.sum_filter]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := sum_ext_row (G := G) i (fun X => be (psize X - 1))
    rw [Finset.sum_filter, Finset.sum_filter] at this
    exact this
  have hB : ∑ X ∈ legalPT G, ∑ i ∈ vacant X, al (psize X) =
      ∑ X ∈ legalPT G, ((n : ℤ) - psize X) * al (psize X) := by
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have := card_vacant X
    rw [show ((vacant X).card : ℤ) = (n : ℤ) - psize X by omega]
  have h0 : 0 ≤ ∑ X ∈ legalPT G,
      ((psize X : ℤ) * be (psize X - 1) - ((n : ℤ) - psize X) * al (psize X)) := by
    have e : ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
        (be (psize X) * ((freeAt G X i).card : ℤ) - al (psize X)) =
        (∑ X ∈ legalPT G, ∑ i ∈ vacant X,
          (be (psize X) * ((freeAt G X i).card : ℤ) - al (psize X) - H X i)) +
        ∑ X ∈ legalPT G, ∑ i ∈ vacant X, H X i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have e2 : ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
        (be (psize X) * ((freeAt G X i).card : ℤ) - al (psize X)) =
        ∑ X ∈ legalPT G,
          ((psize X : ℤ) * be (psize X - 1) - ((n : ℤ) - psize X) * al (psize X)) := by
      simp only [Finset.sum_sub_distrib]
      rw [hA, hB]
    rw [← e2, e]
    exact add_nonneg hsum hH
  have hT : ∀ X ∈ legalPT G,
      ((psize X : ℤ) * be (psize X - 1) - ((n : ℤ) - psize X) * al (psize X)) =
      (if psize X = 0 then -(n : ℤ) * al 0 else 0) +
        (if psize X = n then (n : ℤ) * be (n - 1) else 0) := by
    intro X _
    have hle := psize_le X
    by_cases h0 : psize X = 0
    · have hne : psize X ≠ n := by omega
      rw [ite_eq_left h0, ite_eq_right hne, h0]
      simp only [Nat.cast_zero]
      ring
    · by_cases hN : psize X = n
      · rw [ite_eq_right h0, ite_eq_left hN, hN]
        ring
      · rw [ite_eq_right h0, ite_eq_right hN]
        have := hrel (psize X - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ psize X)] at this
        have e1 : ((psize X - 1 : ℕ) : ℤ) = (psize X : ℤ) - 1 := by omega
        have e3 : ((psize X : ℤ) - 1 + 1) = psize X := by ring
        have e4 : (n : ℤ) - ((psize X : ℤ) - 1) - 1 = n - psize X := by ring
        rw [e1, e3, e4] at this
        rw [this]
        ring
  have hc := card_full G
  rw [hn] at hc
  rw [Finset.sum_congr rfl hT, Finset.sum_add_distrib, sum_ite_const, sum_ite_const, card_empty,
    hc] at h0
  have hnpos : (0 : ℤ) < n := by omega
  have key : (n : ℤ) * al 0 ≤ (n : ℤ) * (be (n - 1) * count G) := by
    push_cast at h0
    linarith
  exact le_of_mul_le_mul_left key hnpos

/-! ### Pair groups -/

private def pairD (G : Graph R) (pay : PT R → R → R → ℤ) (i j : R) : ℤ :=
  ∑ Y ∈ legalPT G, if Y i = none ∧ Y j = none then
    (pay Y i j + ∑ b ∈ freeAt G Y j, pay (ext Y j b) i j) else 0

/-- **Pair groups.** `sep` is a symmetric irreflexive relation on rows. Fix `i`, `j` with
`sep i j` and a legal `Y` vacant at both. The group consists of the two payments at `Y` and of
the payment of the row left vacant for each legal way to occupy exactly one of the two rows. If
every group has a nonnegative sum, so has the sum of all payments. -/
theorem pair_sum (G : Graph R) (sep : R → R → Prop) (hsymm : ∀ i j, sep i j → sep j i)
    (hirr : ∀ i, ¬ sep i i) (pay : PT R → R → R → ℤ)
    (h : ∀ i j, sep i j → ∀ Y, PLegal G Y → Y i = none → Y j = none →
      0 ≤ (pay Y i j + ∑ b ∈ freeAt G Y j, pay (ext Y j b) i j) +
        (pay Y j i + ∑ a ∈ freeAt G Y i, pay (ext Y i a) j i)) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, ∑ j ∈ Finset.univ.filter (fun j => sep i j),
      pay X i j := by
  have hD : ∀ i j, sep i j →
      ∑ X ∈ legalPT G, (if X i = none then pay X i j else 0) = pairD G pay i j := by
    intro i j hij
    have hne : i ≠ j := fun h' => hirr i (h' ▸ hij)
    have hext : ∀ (Y : PT R) (b : Label), ext Y j b i = Y i := fun Y b => ext_ne Y b hne
    have e1 := sum_ext_row (G := G) j (fun X => if X i = none then pay X i j else 0)
    rw [Finset.sum_filter, Finset.sum_filter] at e1
    have e2 : ∑ X ∈ legalPT G, (if X i = none then pay X i j else 0) =
        ∑ X ∈ legalPT G, (if X i = none ∧ X j = none then pay X i j else 0) +
        ∑ X ∈ legalPT G, (if X j ≠ none then (if X i = none then pay X i j else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases h1 : X i = none <;> by_cases h2 : X j = none <;> simp [h1, h2]
    rw [e2, ← e1, ← Finset.sum_add_distrib, pairD]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h1 : Y i = none <;> by_cases h2 : Y j = none <;> simp [h1, h2, hext]
  have e0 : ∑ X ∈ legalPT G, ∑ i ∈ vacant X, ∑ j ∈ Finset.univ.filter (fun j => sep i j),
      pay X i j = ∑ i, ∑ j, if sep i j then pairD G pay i j else 0 := by
    have : ∀ X ∈ legalPT G, ∑ i ∈ vacant X, ∑ j ∈ Finset.univ.filter (fun j => sep i j),
        pay X i j = ∑ i, ∑ j, if sep i j then (if X i = none then pay X i j else 0) else 0 := by
      intro X _
      rw [vacant, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      by_cases h1 : X i = none
      · simp [h1]
      · simp [h1]
    rw [Finset.sum_congr rfl this]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : sep i j
    · simp only [ite_eq_left hij]
      exact hD i j hij
    · simp [hij]
  rw [e0]
  have hswap : ∑ i, ∑ j, (if sep i j then pairD G pay i j else 0) =
      ∑ i, ∑ j, (if sep i j then pairD G pay j i else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : sep i j
    · rw [ite_eq_left (hsymm i j hs), ite_eq_left hs]
    · rw [ite_eq_right (fun h' => hs (hsymm j i h')), ite_eq_right hs]
  have h2 : 0 ≤ ∑ i, ∑ j, (if sep i j then pairD G pay i j else 0) +
      ∑ i, ∑ j, (if sep i j then pairD G pay j i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hij : sep i j
    · rw [ite_eq_left hij, ite_eq_left hij, pairD, pairD, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun Y hY => ?_
      rw [mem_legalPT] at hY
      by_cases h1 : Y i = none
      · by_cases h2 : Y j = none
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h2, h1⟩]
          exact h i j hij Y hY h1 h2
        · simp [h2]
      · simp [h1]
    · simp [hij]
  rw [← hswap] at h2
  linarith

/-! ### Block groups -/

/-- Erase the rows of `T`. -/
private def restr (T : Finset R) (X : PT R) : PT R := fun i => if i ∈ T then none else X i

/-- **Block groups.** `blk` assigns to every row its block. Fix a block and a legal `Y` vacant on
it. The group consists of the terms `g X i` for the legal `X` agreeing with `Y` outside the block
and the rows `i` of the block vacant in `X`. If every group has a nonnegative sum, so has the sum
of all terms. -/
theorem block_sum (G : Graph R) (blk : R → Finset R) (hmem : ∀ r, r ∈ blk r)
    (heq : ∀ r s, s ∈ blk r → blk s = blk r) (g : PT R → R → ℤ)
    (h : ∀ r Y, PLegal G Y → (∀ i, i ∈ blk r → Y i = none) →
      0 ≤ ∑ X ∈ (legalPT G).filter (fun X => ∀ i, i ∉ blk r → X i = Y i),
        ∑ i ∈ (blk r).filter (fun i => X i = none), g X i) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X, g X i := by
  have hfib : ∀ X : PT R, ∑ i ∈ vacant X, g X i =
      ∑ T ∈ Finset.univ.image blk, ∑ i ∈ T.filter (fun i => X i = none), g X i := by
    intro X
    have hT : ∀ T ∈ Finset.univ.image blk, T.filter (fun i => X i = none) =
        (vacant X).filter (fun i => blk i = T) := by
      intro T hT
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hT
      ext i
      simp only [Finset.mem_filter, mem_vacant]
      constructor
      · rintro ⟨hi, hX⟩
        exact ⟨hX, heq r i hi⟩
      · rintro ⟨hX, hb⟩
        exact ⟨hb ▸ hmem i, hX⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ.image blk)
      (fun i _ => Finset.mem_image_of_mem blk (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun T hT' => ?_
    rw [hT T hT']
  rw [Finset.sum_congr rfl fun X _ => hfib X, Finset.sum_comm]
  refine Finset.sum_nonneg fun T hT => ?_
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hT
  rw [← Finset.sum_fiberwise_of_maps_to (g := restr (blk r))
    (t := (legalPT G).filter (fun Y => ∀ i, i ∈ blk r → Y i = none)) ?_]
  · refine Finset.sum_nonneg fun Y hY => ?_
    rw [Finset.mem_filter, mem_legalPT] at hY
    have hset : (legalPT G).filter (fun X => restr (blk r) X = Y) =
        (legalPT G).filter (fun X => ∀ i, i ∉ blk r → X i = Y i) := by
      refine Finset.filter_congr fun X _ => ?_
      constructor
      · rintro rfl i hi
        simp [restr, hi]
      · intro hX
        funext i
        by_cases hi : i ∈ blk r
        · simp [restr, hi, hY.2 i hi]
        · simp [restr, hi, hX i hi]
    rw [hset]
    exact h r Y hY.1 hY.2
  · intro X hX
    rw [mem_legalPT] at hX
    rw [Finset.mem_filter, mem_legalPT]
    have key : ∀ k c, restr (blk r) X k = some c → X k = some c := by
      intro k c hk
      simp only [restr] at hk
      by_cases hkr : k ∈ blk r
      · simp [hkr] at hk
      · simpa [hkr] using hk
    refine ⟨fun j k a b hj hk => hX j k a b (key j a hj) (key k b hk), fun i hi => ?_⟩
    simp [restr, hi]

end DegreeTwo.Count
