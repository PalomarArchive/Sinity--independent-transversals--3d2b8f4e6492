module

public import DegreeTwo.Count12.Struct

@[expose] public section

/-!
# The one-row deletion terms have a nonnegative sum

`qpfull/bivar/README.md`, "Deleting a row", with `n` rows and the bound for `n - 1` rows. For a
row `r` of type `q` and a listed pairing with coefficient `c` and images `π_1, …, π_m` (valid
pairings by `DelOK`): the empty assignment contributes `- 2 ^ n · c`, and the assignments `X` with
`r` the only vacant row contribute `⌈c · #{i : X survives π_i} / m⌉`. By `Count.deletion_count`
at least `2 ^ n` such `X` survive each `π_i`, so the contributions add up to at least
`(c / m) · m · 2 ^ n - 2 ^ n · c = 0`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

private theorem ceil_ge (a len : ℕ) (hlen : 0 < len) : a ≤ len * ((a + len - 1) / len) := by
  have h1 := Nat.div_add_mod (a + len - 1) len
  have h2 := Nat.mod_lt (a + len - 1) hlen
  generalize (a + len - 1) / len = q at h1 ⊢
  generalize (a + len - 1) % len = r0 at h1 h2
  generalize len * q = p at h1 ⊢
  omega

private theorem imgs_count {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (hq : typeOK q = true)
    (hb : BoundAt (Fintype.card R - 1)) (h2 : 2 ≤ Fintype.card R) :
    ∀ imgs : List (List (ℕ × ℕ)), (∀ π ∈ imgs, pairingOK q π = true) →
      imgs.length * 2 ^ Fintype.card R ≤
        ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
          imgs.countP (fun π => survM π (bmask occ q X)) := by
  intro imgs
  induction imgs with
  | nil => intro _; simp
  | cons π l ih =>
    intro hall
    have hl := ih (fun π' h => hall π' (List.mem_cons_of_mem _ h))
    have hd := deletion_count F hq π (hall π List.mem_cons_self) hb h2
    have e : ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
        (if survM π (bmask occ q X) = true then 1 else 0) =
        ((legalPT G).filter fun X =>
          X r = none ∧ (∀ i, i ≠ r → X i ≠ none) ∧ survM π (bmask occ q X) = true).card := by
      rw [← Finset.card_filter, Finset.filter_filter]
      simp only [and_assoc]
    simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons]
    rw [e, Nat.add_mul, Nat.one_mul]
    omega

/-- The top-level deletion terms of one row over all assignments in which it is the only vacant
row make up for `2 ^ n · Σ c`. -/
theorem delTop_sum (lay : Layout G) {S : Sc12} (hd : DelOK S)
    (hb : BoundAt (Fintype.card R - 1)) (h2 : 2 ≤ Fintype.card R) (r : R) :
    ((2 ^ Fintype.card R * ((S.mv (lay.q r)).map fun m => m.1).sum : ℕ) : ℤ) ≤
      ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
        delTop (S.mv (lay.q r)) (rmask lay X r) := by
  have hq := lay.q_ok r
  have F := lay.frame r
  have key : ∀ mv : List (ℕ × List (List (ℕ × ℕ))), (∀ m ∈ mv, m ∈ S.mv (lay.q r)) →
      ((2 ^ Fintype.card R * (mv.map fun m => m.1).sum : ℕ) : ℤ) ≤
        ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
          delTop mv (rmask lay X r) := by
    intro mv
    induction mv with
    | nil => intro _; simp [delTop]
    | cons m l ih =>
      intro hall
      have hl := ih (fun m' h => hall m' (List.mem_cons_of_mem _ h))
      obtain ⟨hne, hπ⟩ := hd _ hq m (hall m List.mem_cons_self)
      have hlen : 0 < m.2.length := List.length_pos_iff.mpr hne
      have hc := imgs_count F hq hb h2 m.2 hπ
      have hm : 2 ^ Fintype.card R * m.1 ≤
          ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
            (m.1 * m.2.countP (fun π => survM π (rmask lay X r)) + m.2.length - 1) /
              m.2.length := by
        refine Nat.le_of_mul_le_mul_left ?_ hlen
        calc m.2.length * (2 ^ Fintype.card R * m.1)
            = m.1 * (m.2.length * 2 ^ Fintype.card R) := by ring
          _ ≤ m.1 * ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
                m.2.countP (fun π => survM π (rmask lay X r)) := Nat.mul_le_mul_left _ hc
          _ = ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
                m.1 * m.2.countP (fun π => survM π (rmask lay X r)) := Finset.mul_sum _ _ _
          _ ≤ ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
                m.2.length * ((m.1 * m.2.countP (fun π => survM π (rmask lay X r)) +
                  m.2.length - 1) / m.2.length) :=
              Finset.sum_le_sum (fun X _ => ceil_ge _ _ hlen)
          _ = _ := (Finset.mul_sum _ _ _).symm
      have hm' : ((2 ^ Fintype.card R * m.1 : ℕ) : ℤ) ≤
          ∑ X ∈ (legalPT G).filter (fun X => X r = none ∧ ∀ i, i ≠ r → X i ≠ none),
            (((m.1 * m.2.countP (fun π => survM π (rmask lay X r)) + m.2.length - 1) /
              m.2.length : ℕ) : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hm
      have hX : ∀ X, delTop (m :: l) (rmask lay X r) =
          (((m.1 * (m.2.countP fun π => survM π (rmask lay X r)) + m.2.length - 1) /
            m.2.length : ℕ) : ℤ) + delTop l (rmask lay X r) := by
        intro X; simp only [delTop, List.map_cons, List.sum_cons]
      simp only [hX, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
      rw [Nat.mul_add, Nat.cast_add]
      exact add_le_add hm' hl
  exact key _ (fun m h => h)

/-- **The deletion terms have a nonnegative sum.** -/
theorem del_nonneg (lay : Layout G) {S : Sc12} {P : Prm} (hg : Good12 S P)
    (hcard : Fintype.card R = P.n) (hb : BoundAt (P.n - 1)) :
    0 ≤ ∑ X ∈ legalPT G, ∑ r ∈ vacant X,
      delAt P.n (S.mv (lay.q r)) (psize X) (rmask lay X r) := by
  have hfix : ∀ r : R, 0 ≤ ∑ X ∈ legalPT G,
      if X r = none then delAt P.n (S.mv (lay.q r)) (psize X) (rmask lay X r) else 0 := by
    intro r
    have h2 : 2 ≤ Fintype.card R := hcard ▸ hg.n_pos
    have hb' : BoundAt (Fintype.card R - 1) := hcard ▸ hb
    have hT := delTop_sum lay hg.del hb' h2 r
    rw [hcard] at hT
    have split : ∀ X : PT R,
        (if X r = none then delAt P.n (S.mv (lay.q r)) (psize X) (rmask lay X r) else 0) =
        (if X = (fun _ => none) then
          -((2 ^ P.n * ((S.mv (lay.q r)).map fun m => m.1).sum : ℕ) : ℤ) else 0) +
        (if X r = none ∧ ∀ i, i ≠ r → X i ≠ none then
          delTop (S.mv (lay.q r)) (rmask lay X r) else 0) := by
      intro X
      by_cases hX : X r = none
      · have hc := card_vacant X
        have hrv : r ∈ vacant X := mem_vacant.mpr hX
        have e1 : (psize X = 0) ↔ X = fun _ => none := by
          constructor
          · intro h0
            funext i
            by_contra hi
            have : 0 < psize X := Finset.card_pos.mpr ⟨i, by simp [hi]⟩
            omega
          · rintro rfl
            simp [psize]
        have e2 : (psize X + 1 = P.n) ↔ ∀ i, i ≠ r → X i ≠ none := by
          rw [← hcard]
          constructor
          · intro h1 i hi hXi
            have hle : (vacant X).card ≤ 1 := by omega
            exact hi (Finset.card_le_one.mp hle i (mem_vacant.mpr hXi) r hrv)
          · intro h1
            have hle : (vacant X).card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
              rw [mem_vacant] at ha hb
              by_contra hab
              by_cases har : a = r
              · subst har
                exact h1 b (Ne.symm hab) hb
              · exact h1 a har ha)
            have hpos : 0 < (vacant X).card := Finset.card_pos.mpr ⟨r, hrv⟩
            omega
        simp only [hX, ite_true, delAt, beq_iff_eq, e1, e2, true_and]
      · have hne : X ≠ fun _ => none := fun h => hX (by rw [h])
        simp [hX, hne]
    have hmem : (fun _ : R => (none : Option Label)) ∈ legalPT G :=
      mem_legalPT.mpr (by intro i j a b h; simp at h)
    rw [Finset.sum_congr rfl (fun X _ => split X), Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left hmem, ← Finset.sum_filter]
    linarith
  simp only [vacant, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg (fun r _ => hfix r)

end DegreeTwo.Count12
