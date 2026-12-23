module

public import DegreeTwo.Count.Block
public import DegreeTwo.Count.DeleteRow
public import DegreeTwo.Count11.Defs

@[expose] public section

/-!
# Counting row types and deleting a row (`qpfull/bivar/README.md`, second and third addition)

* `types_nonneg`: the terms `L_j(q) + f L_{j+1}(q)` of the vacant rows. Extending every
  assignment at a vacant row in all legal ways (`sum_ext_row`) turns the second terms into
  `L_j(q)` for the occupied rows, so the total is `∑ X, ∑ over all rows i, L_{|X|}(q_i)`, and
  `∑ i, L_j(q_i) = u_j (n_0 - 2 n_2 - n_4) + v_j (n - n n_3) ≥ 0`.
* `del_nonneg`: for every row `i` and every listed deletion term `(c, imgs)` of its type, the
  transversals `X` of the other rows give `∑ X, ⌈c · #{π ∈ imgs surviving X} / #imgs⌉ ≥ 2 ^ n c`,
  because every image `π` is a valid pairing and at least `2 ^ n` of the `X` survive it
  (`deletion_count`, from the bound for `n - 1` rows).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count11
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

private theorem sum_vacant_comm (L : Finset (PT R)) (g : PT R → R → ℤ) :
    ∑ X ∈ L, ∑ i ∈ vacant X, g X i = ∑ i, ∑ X ∈ L.filter (fun X => X i = none), g X i := by
  simp only [vacant, Finset.sum_filter]
  exact Finset.sum_comm

private theorem psize_le' (X : PT R) : psize X ≤ Fintype.card R := by
  have := card_vacant X
  omega

private theorem psize_eq_zero' {X : PT R} : psize X = 0 ↔ ∀ i, X i = none := by
  rw [psize, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

private theorem aq_eq (q : ℕ) : aq q = (if q = 0 then 1 else 0) - 2 * (if q = 2 then 1 else 0) -
    (if q = 4 then 1 else 0) := by
  simp only [aq, beq_iff_eq]
  split_ifs <;> omega

private theorem bq_eq (n q : ℕ) : bq n q = 1 - (n : ℤ) * (if q = 3 then 1 else 0) := by
  simp only [bq, beq_iff_eq]
  split_ifs <;> omega

private theorem cdiv_ge (a : ℤ) {b : ℕ} (hb : 0 < b) : a ≤ (b : ℤ) * cdiv a b := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_add_ediv_mul (a + (b : ℤ) - 1) (b : ℤ)
  have h2 := Int.emod_lt_of_pos (a + (b : ℤ) - 1) hb'
  unfold cdiv
  linarith

omit [Fintype R] in
private theorem countP_ge (D : Finset (PT R)) (mask : PT R → ℕ) (N : ℕ) :
    ∀ imgs : List (List (ℕ × ℕ)),
    (∀ π ∈ imgs, (2 : ℤ) ^ N ≤ ((D.filter fun X => survM π (mask X) = true).card : ℤ)) →
    (imgs.length : ℤ) * 2 ^ N ≤ ∑ X ∈ D, ((imgs.countP fun π => survM π (mask X) : ℕ) : ℤ)
  | [], _ => by simp
  | π :: l, h => by
    have h1 := countP_ge D mask N l (fun π' hπ' => h π' (List.mem_cons_of_mem _ hπ'))
    have h2 := h π (by simp)
    simp only [List.countP_cons, List.length_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_add_distrib, Finset.sum_boole]
    linarith

omit [Fintype R] in
private theorem term_ge (D : Finset (PT R)) (mask : PT R → ℕ) (N : ℕ) (c : ℤ)
    (imgs : List (List (ℕ × ℕ))) (hc : 0 ≤ c) (hne : imgs ≠ [])
    (h : ∀ π ∈ imgs, (2 : ℤ) ^ N ≤ ((D.filter fun X => survM π (mask X) = true).card : ℤ)) :
    2 ^ N * c ≤ ∑ X ∈ D,
      cdiv (c * ((imgs.countP fun π => survM π (mask X) : ℕ) : ℤ)) imgs.length := by
  have hb : 0 < imgs.length := List.length_pos_iff.mpr hne
  have hb' : (0 : ℤ) < imgs.length := by exact_mod_cast hb
  have hcnt := countP_ge D mask N imgs h
  have h1 : ∑ X ∈ D, c * ((imgs.countP fun π => survM π (mask X) : ℕ) : ℤ) ≤
      ∑ X ∈ D, (imgs.length : ℤ) *
        cdiv (c * ((imgs.countP fun π => survM π (mask X) : ℕ) : ℤ)) imgs.length :=
    Finset.sum_le_sum fun X _ => cdiv_ge _ hb
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left hcnt hc
  refine le_of_mul_le_mul_left ?_ hb'
  calc (imgs.length : ℤ) * (2 ^ N * c) = c * ((imgs.length : ℤ) * 2 ^ N) := by ring
    _ ≤ _ := h2
    _ ≤ _ := h1

omit [Fintype R] in
private theorem dl_ge (D : Finset (PT R)) (mask : PT R → ℕ) (N : ℕ) :
    ∀ mv : List (ℤ × List (List (ℕ × ℕ))),
    (∀ m ∈ mv, 0 ≤ m.1 ∧ m.2 ≠ [] ∧
      ∀ π ∈ m.2, (2 : ℤ) ^ N ≤ ((D.filter fun X => survM π (mask X) = true).card : ℤ)) →
    2 ^ N * (mv.map fun m => m.1).sum ≤ ∑ X ∈ D, dlDef mv (mask X)
  | [], _ => by simp [dlDef]
  | m :: l, h => by
    have h1 := dl_ge D mask N l (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    obtain ⟨hc, hne, hπ⟩ := h m (by simp)
    have h2 := term_ge D mask N m.1 m.2 hc hne hπ
    simp only [dlDef, List.map_cons, List.sum_cons] at h1 ⊢
    rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add h2 h1

/-- **Counting row types.** -/
theorem types_nonneg (lay : Layout G) (E : Extra) (n : ℕ) (hcard : Fintype.card R = n)
    (huv : ∀ j, j ≤ n → 0 ≤ E.u j ∧ 0 ≤ E.v j)
    (h0 : 2 * (Finset.univ.filter fun r => lay.q r = 2).card +
        (Finset.univ.filter fun r => lay.q r = 4).card ≤
      (Finset.univ.filter fun r => lay.q r = 0).card)
    (h3 : (Finset.univ.filter fun r => lay.q r = 3).card ≤ 1) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
      (Lw E n (psize X) (lay.q i) +
        ((freeAt G X i).card : ℤ) * Lw E n (psize X + 1) (lay.q i)) := by
  subst hcard
  rw [sum_vacant_comm]
  have key : ∀ i, ∑ X ∈ (legalPT G).filter (fun X => X i = none),
      (Lw E (Fintype.card R) (psize X) (lay.q i) +
        ((freeAt G X i).card : ℤ) * Lw E (Fintype.card R) (psize X + 1) (lay.q i)) =
      ∑ X ∈ legalPT G, Lw E (Fintype.card R) (psize X) (lay.q i) := by
    intro i
    rw [Finset.sum_add_distrib]
    have h2 : ∑ X ∈ (legalPT G).filter (fun X => X i = none),
        ((freeAt G X i).card : ℤ) * Lw E (Fintype.card R) (psize X + 1) (lay.q i) =
        ∑ X ∈ (legalPT G).filter (fun X => X i = none), ∑ b ∈ freeAt G X i,
          (fun Y => Lw E (Fintype.card R) (psize Y) (lay.q i)) (ext X i b) := by
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXi : X i = none := (Finset.mem_filter.mp hX).2
      simp only [psize_ext hXi, Finset.sum_const, nsmul_eq_mul]
    rw [h2, sum_ext_row i (fun Y => Lw E (Fintype.card R) (psize Y) (lay.q i))]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_comm]
  refine Finset.sum_nonneg fun X _ => ?_
  have hj := psize_le' X
  obtain ⟨hu, hv⟩ := huv (psize X) hj
  have hA : 0 ≤ ∑ i, aq (lay.q i) := by
    simp only [aq_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    have := h0
    omega
  have hB : 0 ≤ ∑ i, bq (Fintype.card R) (lay.q i) := by
    simp only [bq_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h | h <;> rw [h] <;> simp
  have : ∑ i, Lw E (Fintype.card R) (psize X) (lay.q i) =
      E.u (psize X) * ∑ i, aq (lay.q i) + E.v (psize X) * ∑ i, bq (Fintype.card R) (lay.q i) := by
    simp only [Lw, Finset.sum_add_distrib, Finset.mul_sum]
  rw [this]
  exact add_nonneg (mul_nonneg hu hA) (mul_nonneg hv hB)

/-- **Deleting a row.** -/
theorem del_nonneg (lay : Layout G) (E : Extra) (n : ℕ) (hcard : Fintype.card R = n) (h2 : 2 ≤ n)
    (hb : BoundAt (n - 1))
    (hmv : ∀ q, typeOK q = true → ∀ m ∈ E.mv q,
      0 ≤ m.1 ∧ m.2 ≠ [] ∧ ∀ π ∈ m.2, pairingOK q π = true) :
    0 ≤ ∑ X ∈ legalPT G, ∑ i ∈ vacant X,
      ((if psize X + 1 == n then dlDef (E.mv (lay.q i)) (rmask lay X i) else 0) -
        (if psize X == 0 then c0Def n (E.mv (lay.q i)) else 0)) := by
  subst hcard
  rw [sum_vacant_comm]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finset.sum_sub_distrib, sub_nonneg]
  simp only [beq_iff_eq]
  set L := (legalPT G).filter (fun X => X i = none) with hL
  have hB : ∑ X ∈ L, (if psize X = 0 then c0Def (Fintype.card R) (E.mv (lay.q i)) else 0) =
      c0Def (Fintype.card R) (E.mv (lay.q i)) := by
    rw [Finset.sum_eq_single (fun _ => none)]
    · rw [ite_eq_left (psize_eq_zero'.mpr fun _ => rfl)]
    · intro X _ hX
      rw [ite_eq_right]
      intro h
      exact hX (funext (psize_eq_zero'.mp h))
    · intro h
      exfalso
      apply h
      rw [hL, Finset.mem_filter, mem_legalPT]
      exact ⟨fun i j a b ha _ => by simp at ha, rfl⟩
  rw [hB]
  set D := (legalPT G).filter (fun X => X i = none ∧ ∀ i', i' ≠ i → X i' ≠ none) with hD
  have hset : L.filter (fun X => psize X + 1 = Fintype.card R) = D := by
    ext X
    rw [hL, hD, Finset.filter_filter, Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have hv := card_vacant X
    constructor
    · rintro ⟨hXi, hs⟩
      refine ⟨hXi, fun i' hi' hX' => hi' ?_⟩
      have h1 : (vacant X).card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have e1 : i ∈ vacant X := mem_vacant.mpr hXi
      have e2 : i' ∈ vacant X := mem_vacant.mpr hX'
      rw [ha, Finset.mem_singleton] at e1 e2
      rw [e1, e2]
    · rintro ⟨hXi, hall⟩
      refine ⟨hXi, ?_⟩
      have h1 : vacant X = {i} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨mem_vacant.mpr hXi, fun x hx => ?_⟩
        by_contra hne
        exact hall x hne (mem_vacant.mp hx)
      rw [h1, Finset.card_singleton] at hv
      omega
  rw [← Finset.sum_filter, hset]
  unfold c0Def
  refine dl_ge D (fun X => rmask lay X i) (Fintype.card R) _ fun m hm => ?_
  obtain ⟨hc, hne, hπ⟩ := hmv (lay.q i) (Layout.q_ok lay i) m hm
  refine ⟨hc, hne, fun π hπm => ?_⟩
  have hdel := deletion_count (Layout.frame lay i) (Layout.q_ok lay i) π (hπ π hπm) hb h2
  have hs : (D.filter fun X => survM π (rmask lay X i) = true) =
      (legalPT G).filter (fun X => X i = none ∧ (∀ i', i' ≠ i → X i' ≠ none) ∧
        survM π (bmask (lay.occ i) (lay.q i) X) = true) := by
    rw [hD, Finset.filter_filter]
    simp only [rmask, and_assoc]
  rw [hs]
  exact_mod_cast hdel

end DegreeTwo.Count11
