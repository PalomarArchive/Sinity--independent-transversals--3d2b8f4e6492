module

public import DegreeTwo.Entropy.CoverRealize
public import DegreeTwo.Entropy.Cancel

@[expose] public section

/-!
# The net score of a root is its sum over the fiber

Let `S` be the residual star with `Realizes G D x S row lab` and `v = (row i, lab i a)` a root with
`D = insert v.1 (L.star v)`.

* `mass_eq_massOf`, `movers_eq_moversOf`, `expo_eq_expoOf`, `cellW_eq_cellOf`: the parts of an atom.
* `selTerm_eq_atomSum`, `moveTerm_eq_moveSum`: the sums of atoms.
* `edgeSum_tri_eq_nil`, `edgeSum_tri_eq_one`, `edgeSum_tri_eq_donor`: the charges of the links.
* `rootNet_eq`: `rootNet atomQ` is the sum over the fiber of
  `atomSum + moveSum - RR * (baseCh + twiceCh + edgeCh + dummyCh + triCh)`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R}

theorem beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [beq_eq_op]; exact beq_false_of_ne h

theorem Layout.Good.not_mem_star {L : Layout G} (h : L.Good) (v : Vertex R) : v.1 ∉ L.star v :=
  fun c =>
  h.T_not _ (h.star_T v.1 v.2 c)

theorem mem_of_fst {α : Type} {D : Finset α} {r s : α} (e : r = s) (h : s ∈ D) : r ∈ D := e ▸ h

theorem nbr_cases (G : Graph R) {v w1 w2 u : Vertex R} (e1 : G.adj v w1) (e2 : G.adj v w2)
    (hne : w1 ≠ w2)
    (e : G.adj v u) : u = w1 ∨ u = w2 := by
  by_contra hc
  push Not at hc
  have h3 : ({w1, w2, u} : Finset (Vertex R)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hne, Ne.symm hc.1]), card_pair (Ne.symm hc.2)]
  have h2 := G.cap v
  have hsub : (({w1, w2, u} : Finset (Vertex R)) : Set (Vertex R)) ⊆ {y | G.adj v y} := by
    intro y hy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, h3] at this
  omega

/-- Sums over a set of labels, by the preimages under a permutation. -/
theorem sum_lab {M : Type} [AddCommMonoid M] (e : Equiv.Perm Label) (T : Finset Label)
    (f : Label → M) :
    ∑ w ∈ T, f w = ∑ b : Label, if e b ∈ T then f (e b) else 0 := by
  rw [Equiv.sum_comp e fun w => if w ∈ T then f w else 0]
  simp

theorem firstIn_cases (m j : ℕ) : firstIn m j = 16 ∨ firstIn m j / 4 = j := by
  unfold firstIn
  simp only [Bool.cond_eq_ite]
  split_ifs <;> first | exact .inl rfl | exact .inr (by omega)

theorem land_land_lt {a b c : ℕ} (hb : b < 2 ^ 16) : Nat.land (Nat.land a b) c < 2 ^ 16 :=
  lt_of_le_of_lt ((Nat.and_le_left).trans Nat.and_le_right) hb

namespace Realizes

variable {L : Layout G} {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star}
  {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-! ## `mass`, `masses`, `movers`, `laterMass` -/

theorem mass_eq_massOf (h : Realizes G D x S row lab)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) {hh : Hits} (hH : h.HitsMatch i hh)
    {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    mass S hh i (h.enc y) (h.freeMask y) (free G (glue D x y) (row i)).card j =
      L.massOf (glue D x y) (row i) (row j) := by
  unfold mass Layout.massOf
  rw [force_eq, force_eq, h.pop_options_eq L hy hj, sumRow_eq]
  rw [sum_lab (lab j) (L.alts (glue D x y) (row j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hba : lab j b ∈ L.alts (glue D x y) (row j)
  swap
  · rw [ite_eq_right (mt (h.tb_options_iff L hy hj b).mp hba), ite_eq_right hba]
  · rw [ite_eq_left ((h.tb_options_iff L hy hj b).mpr hba), ite_eq_left hba]
    obtain ⟨hy', hgl, henc'⟩ := h.sw_enc L hy hj b hba
    rw [force_eq, h.pop4_freeAfter L hy hi hj hba]
    have hidx : idx hh (switch (h.enc y) j (4 * j + b.val))
        (free G (L.sw (glue D x y) (row j) (lab j b)) (row i)).card =
        state G (L.sw (glue D x y) (row j) (lab j b)) (row i) := by
      rw [← henc', ← hgl, ← h.pop4_freeMask hy' hi]
      exact h.idx_eq_state hi hH hy'
    rw [hidx]
    set m1 := (free G (glue D x y) (row i)).card
    set m2 := (free G (L.sw (glue D x y) (row j) (lab j b)) (row i)).card
    by_cases h1 : m1 = 1 <;> by_cases h2 : m2 = 1
    · simp [h1, h2]
    · simp [h1, h2, beq_ne h2]
    · simp [h1, h2, beq_ne h1]
    · simp [h1, h2, beq_ne h1, beq_ne h2]

theorem laterMass_masses {S : Star} {hh : Hits} {i xm Fm m : ℕ} :
    ∀ k ≤ 4, ∀ Q : Finset ℕ, (∀ r ∈ Q, r < 4) →
      laterMass (maskOfSet Q) (masses S hh i xm Fm m k) =
        ∑ j ∈ (Finset.range k).erase i \ Q, mass S hh i xm Fm m j
  | 0, _, Q, _ => by simp [masses, laterMass]
  | k + 1, hk, Q, hQ => by
    unfold masses
    by_cases hki : k = i
    · subst hki
      have hb : Nat.beq k k = true := by simp
      rw [hb, Bool.cond_true, laterMass_masses k (by omega) Q hQ]
      congr 1; ext r; simp only [mem_sdiff, mem_erase, mem_range]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, h3⟩
    · have hb : Nat.beq k i = false := beq_ne hki
      rw [hb, Bool.cond_false, laterMass, laterMass_masses k (by omega) Q hQ]
      have hland : Nat.beq (Nat.land (maskOfSet Q) (rowM k)) 0 = decide (k ∉ Q) := by
        have hlt : Nat.land (maskOfSet Q) (rowM k) < 2 ^ 16 := by
          rw [land_eq, Nat.and_comm]; exact Nat.and_lt_two_pow _ (maskOfSet_lt hQ)
        rw [Bool.eq_iff_iff, beq_eq_op, beq_iff_eq, mask_eq_zero_iff hlt, decide_eq_true_eq]
        constructor
        · intro h0 hkQ
          have h1 := h0 (4 * k) (by omega)
          rw [tb_land, tb_maskOfSet hQ (by omega), tb_rowM, show 4 * k / 4 = k by omega,
            decide_eq_true hkQ, decide_eq_true rfl] at h1
          exact Bool.noConfusion h1
        · intro hkQ u hu
          rw [tb_land, tb_maskOfSet hQ hu, tb_rowM]
          by_cases hu4 : u / 4 = k
          · rw [hu4, decide_eq_false hkQ]; rfl
          · rw [decide_eq_false hu4, Bool.and_false]
      rw [hland]
      have hnot : k ∉ (Finset.range k).erase i \ Q := by simp
      by_cases hkQ : k ∈ Q
      · simp only [hkQ, not_true_eq_false, decide_false, Bool.cond_false, zero_add]
        congr 1; ext r; simp only [mem_sdiff, mem_erase, mem_range]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have : r ≠ k := fun c => h3 (c ▸ hkQ)
          exact ⟨⟨h1, by omega⟩, h3⟩
      · simp only [hkQ, not_false_eq_true, decide_true, Bool.cond_true]
        have heq : (Finset.range (k + 1)).erase i \ Q =
            insert k ((Finset.range k).erase i \ Q) := by
          ext r; simp only [mem_sdiff, mem_erase, mem_range, mem_insert]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            by_cases hrk : r = k
            · exact .inl hrk
            · exact .inr ⟨⟨h1, by omega⟩, h3⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨⟨hki, by omega⟩, hkQ⟩
            · exact ⟨⟨h1, by omega⟩, h3⟩
        rw [heq, sum_insert hnot]

theorem movers_masses {S : Star} {hh : Hits} {i xm Fm m : ℕ} :
    ∀ k, movers (masses S hh i xm Fm m k) =
      (((Finset.range k).erase i).filter fun j => mass S hh i xm Fm m j ≠ 0).card
  | 0 => by simp [masses, movers]
  | k + 1 => by
    unfold masses
    by_cases hki : k = i
    · subst hki
      have hb : Nat.beq k k = true := by simp
      rw [hb, Bool.cond_true, movers_masses k]
      congr 1; ext r; simp only [mem_filter, mem_erase, mem_range]; omega
    · have hb : Nat.beq k i = false := beq_ne hki
      rw [hb, Bool.cond_false, movers, movers_masses k, bn_eq]
      have heq : ((Finset.range (k + 1)).erase i).filter (fun j => mass S hh i xm Fm m j ≠ 0) =
          if mass S hh i xm Fm m k ≠ 0 then
            insert k (((Finset.range k).erase i).filter fun j => mass S hh i xm Fm m j ≠ 0)
          else ((Finset.range k).erase i).filter fun j => mass S hh i xm Fm m j ≠ 0 := by
        split_ifs with hm
        · ext r; simp only [mem_filter, mem_erase, mem_range, mem_insert]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            by_cases hrk : r = k
            · exact .inl hrk
            · exact .inr ⟨⟨h1, by omega⟩, h3⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨⟨hki, by omega⟩, hm⟩
            · exact ⟨⟨h1, by omega⟩, h3⟩
        · ext r; simp only [mem_filter, mem_erase, mem_range]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have : r ≠ k := fun c => hm (c ▸ h3)
            exact ⟨⟨h1, by omega⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      rw [heq]
      by_cases hm : mass S hh i xm Fm m k = 0
      · simp [hm]
      · have hnot : k ∉ ((Finset.range k).erase i).filter fun j =>
          mass S hh i xm Fm m j ≠ 0 := by simp
        rw [ite_eq_left hm, beq_ne hm, card_insert_of_notMem hnot]
        simp [Nat.add_comm]

/-! ## `subs`, `capSum`, `cellW`, `selTerm`, `expo` -/

theorem sum_subs (i : ℕ) (f : ℕ → ℕ → ℤ) :
    ∀ k ≤ 4, ((subs i k).map fun p => f p.1 p.2).sum =
      ∑ Q ∈ ((Finset.range k).erase i).powerset, f (maskOfSet Q) Q.card
  | 0, _ => by
    simp [subs, maskOfSet]
  | k + 1, hk => by
    unfold subs
    by_cases hki : k = i
    · subst hki
      have hb : Nat.beq k k = true := by simp
      rw [hb, Bool.cond_true, sum_subs k f k (by omega)]
      congr 1; congr 1; ext r; simp only [mem_erase, mem_range]; omega
    · have hb : Nat.beq k i = false := beq_ne hki
      rw [hb, Bool.cond_false, List.map_append, List.sum_append, List.map_map,
        sum_subs i f k (by omega)]
      have he : (Finset.range (k + 1)).erase i = insert k ((Finset.range k).erase i) := by
        ext r; simp only [mem_erase, mem_range, mem_insert]; omega
      have hkn : k ∉ (Finset.range k).erase i := by simp
      rw [he, powerset_insert, sum_union (by
        rw [disjoint_left]
        intro Q hQ1 hQ2
        obtain ⟨Q', _, rfl⟩ := mem_image.mp hQ2
        exact hkn (mem_powerset.mp hQ1 (mem_insert_self _ _)))]
      congr 1
      rw [sum_image (fun Q1 hQ1 Q2 hQ2 e => by
        have h1 : k ∉ Q1 := fun c => hkn (mem_powerset.mp (mem_coe.mp hQ1) c)
        have h2 : k ∉ Q2 := fun c => hkn (mem_powerset.mp (mem_coe.mp hQ2) c)
        have := congrArg (fun s => s.erase k) e
        rwa [erase_insert h1, erase_insert h2] at this)]
      have ih2 := sum_subs i (fun M c => f (Nat.lor M (rowM k)) (c + 1)) k (by omega)
      rw [show ((subs i k).map ((fun p : ℕ × ℕ => f p.1 p.2) ∘ fun p =>
        (Nat.lor p.1 (rowM k), p.2 + 1))).sum =
        ((subs i k).map fun p => f (Nat.lor p.1 (rowM k)) (p.2 + 1)).sum from rfl, ih2]
      refine sum_congr rfl fun Q hQ => ?_
      have hkQ : k ∉ Q := fun c => hkn (mem_powerset.mp hQ c)
      have hQ4 : ∀ r ∈ Q, r < 4 := fun r hr => by
        have := (mem_erase.mp (mem_powerset.mp hQ hr)).2
        have := mem_range.mp this
        omega
      have hmask : Nat.lor (maskOfSet Q) (rowM k) = maskOfSet (insert k Q) := by
        have hlt1 : Nat.lor (maskOfSet Q) (rowM k) < 2 ^ 16 := by
          rw [lor_eq]
          refine Nat.or_lt_two_pow (maskOfSet_lt hQ4) ?_
          unfold rowM; rw [shiftLeft_eq_op, Nat.shiftLeft_eq]
          have : 15 * 2 ^ (4 * k) < 16 * 2 ^ (4 * k) :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          refine lt_of_lt_of_le this ?_
          have : (16 : ℕ) * 2 ^ (4 * k) = 2 ^ (4 + 4 * k) := by rw [Nat.pow_add]
          rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hQ4' : ∀ r ∈ insert k Q, r < 4 := fun r hr => by
          rcases mem_insert.mp hr with rfl | hr
          · omega
          · exact hQ4 r hr
        apply tb_ext hlt1 (maskOfSet_lt hQ4')
        intro u hu
        rw [tb_lor, tb_maskOfSet hQ4 hu, tb_rowM, tb_maskOfSet hQ4' hu]
        by_cases h1 : u / 4 ∈ Q <;> by_cases h2 : u / 4 = k <;> simp [h1, h2]
      rw [hmask, card_insert_of_notMem hkQ]

theorem capSum_eq (at_ : ℕ → ℤ) (n u e W k mv : ℕ) :
    ∀ c, capSum at_ n u e W k mv c =
      ∑ l ∈ Finset.range c, (choose3 u l : ℤ) * at_ (akey (n + u) (e + u - l) W k mv l)
  | 0 => rfl
  | c + 1 => by
    rw [capSum, force_eq, capSum_eq at_ n u e W k mv c, sum_range_succ]
    rfl

theorem selSum_eq (at_ : ℕ → ℤ) (S : Star) (ys : List (ℕ × ℕ)) (xm k u : ℕ) (ms : List (ℕ × ℕ)) :
    ∀ l : List (ℕ × ℕ), selSum at_ S ys xm k u ms l =
      (l.map fun p =>
        capSum at_ S.n u p.2 (cellW ys p.1 (Nat.land xm p.1)) k (laterMass p.1 ms) (u + 1)).sum
  | [] => rfl
  | p :: l => by
    rw [selSum, force_eq, force_eq, force_eq, selSum_eq at_ S ys xm k u ms l]
    rfl

theorem cellW_map_eq (g : ℕ → ℕ → ℕ) (M c : ℕ) :
    ∀ {l : List (ℕ × ℕ)}, l.Nodup →
      cellW (l.map fun p => (p.1, g p.1 p.2)) M c =
        ∑ p ∈ l.toFinset.filter (fun p => Nat.land p.1 M = c), g p.1 p.2
  | [], _ => by simp [cellW]
  | (a, b) :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, cellW, cellW_map_eq g M c hnd.2, List.toFinset_cons, filter_insert]
    have hnm : (a, b) ∉ l.toFinset.filter (fun p => Nat.land p.1 M = c) := fun h =>
      hnd.1 (List.mem_toFinset.mp (mem_filter.mp h).1)
    by_cases h : Nat.land a M = c
    · simp only [h, Nat.beq_refl, Bool.cond_true, ↓reduceIte, sum_insert hnm]
    · rw [ite_eq_right h, beq_ne h, Bool.cond_false]

theorem cellW_eq_cellOf (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a)))
    {hh : Hits} (hH : h.HitsMatch i hh) {y : Choice ↥D}
    {Q : Finset ℕ} (hQ : Q ⊆ (Finset.range S.n).erase i) :
    let v : Vertex R := (row i, lab i a)
    cellW (S.fills.map fun p => (p.1, cellWt hh i (4 * i + a.val) p.1 p.2))
        (maskOfSet Q) (Nat.land (h.enc y) (maskOfSet Q)) =
      L.cellOf v (Q.image row) (glue D x y) := by
  intro v
  have hQ4 : ∀ r ∈ Q, r < 4 := fun r hr => by
    have := mem_range.mp (mem_erase.mp (hQ hr)).2; have := h.n_le; omega
  have hQn : ∀ r ∈ Q, r < S.n := fun r hr => mem_range.mp (mem_erase.mp (hQ hr)).2
  rw [cellW_map_eq _ _ _ h.fills_nodup]
  unfold Layout.cellOf Layout.fill
  rw [← hD]
  symm
  refine Finset.sum_bij (fun z _ => (h.enc (fun r => z r.1), h.freeMask (fun r => z r.1))) ?_ ?_ ?_
    ?_
  · intro z hz
    obtain ⟨hz_leg, hz_eq⟩ := mem_cell.mp hz
    let y' : Choice ↥D := fun r => z r.1
    have hgl : glue D x y' = z := by
      funext r
      by_cases hrD : r ∈ D
      · simp [glue, hrD, y']
      · rw [glue, dite_eq_right hrD]
        have h1 := hz_eq r (mem_union_left _ (mem_compl.mpr hrD))
        rw [h1, glue, dite_eq_right hrD]
    have hy' : y' ∈ fiber G D x := by rw [mem_fiber, hgl]; exact hz_leg
    rw [mem_filter, List.mem_toFinset]
    refine ⟨(h.mem_fills_iff hx _ _).mpr ⟨y', hy', rfl, rfl⟩, ?_⟩
    have hlt1 : Nat.land (h.enc y') (maskOfSet Q) < 2 ^ 16 := by
      rw [land_eq, Nat.and_comm]; exact Nat.and_lt_two_pow _ (h.enc_lt y')
    have hlt2 : Nat.land (h.enc y) (maskOfSet Q) < 2 ^ 16 := by
      rw [land_eq, Nat.and_comm]; exact Nat.and_lt_two_pow _ (h.enc_lt y)
    apply tb_ext hlt1 hlt2
    intro u hu
    rw [tb_land, tb_land, tb_maskOfSet hQ4 hu]
    by_cases huQ : u / 4 ∈ Q
    · simp only [huQ, decide_true, Bool.and_true]
      have hdiv := hQn (u / 4) huQ
      have eu : 4 * (u / 4) + u % 4 = u := by omega
      have t1 := h.tb_enc_iff y' hdiv ⟨u % 4, by omega⟩
      have t2 := h.tb_enc_iff y hdiv ⟨u % 4, by omega⟩
      dsimp only at t1 t2
      rw [eu] at t1 t2
      rw [Bool.eq_iff_iff, t1, t2, hgl]
      have hzr := hz_eq (row (u / 4)) (mem_union_right _ (mem_image_of_mem row huQ))
      unfold Sel
      rw [hzr]
    · simp [huQ]
  · intro z1 hz1 z2 hz2 he
    have he0 : h.enc (fun r => z1 r.1) = h.enc (fun r => z2 r.1) := congrArg Prod.fst he
    have he1 := h.enc_inj he0
    obtain ⟨_, h1⟩ := mem_cell.mp hz1
    obtain ⟨_, h2⟩ := mem_cell.mp hz2
    funext r
    by_cases hrD : r ∈ D
    · exact congrFun he1 ⟨r, hrD⟩
    · rw [h1 r (mem_union_left _ (mem_compl.mpr hrD)), h2 r (mem_union_left _ (mem_compl.mpr hrD))]
  · intro ⟨xm, Fm⟩ hp
    obtain ⟨hm, hland⟩ := mem_filter.mp hp
    rw [List.mem_toFinset] at hm
    obtain ⟨y', hy', rfl, rfl⟩ := (h.mem_fills_iff hx xm Fm).mp hm
    refine ⟨glue D x y', ?_, ?_⟩
    · rw [mem_cell]
      refine ⟨mem_fiber.mp hy', fun r hr => ?_⟩
      rcases mem_union.mp hr with hr | hr
      · have hnr : r ∉ D := mem_compl.mp hr
        rw [glue, dite_eq_right hnr, glue, dite_eq_right hnr]
      · obtain ⟨j, hjQ, rfl⟩ := mem_image.mp hr
        have hj := hQn j hjQ
        let b := (lab j).symm (y' ⟨row j, h.row_mem j hj⟩)
        have htb1 : tb (Nat.land (h.enc y') (maskOfSet Q)) (4 * j + b.val) = true := by
          rw [tb_land, Bool.and_eq_true]
          refine ⟨(h.tb_enc_iff y' hj b).mpr ?_, ?_⟩
          · unfold Sel; rw [glue, dite_eq_left (h.row_mem j hj), Equiv.apply_symm_apply]
          · rw [tb_maskOfSet hQ4 (by have := h.n_le; have := b.isLt; omega),
              show (4 * j + b.val) / 4 = j by have := b.isLt; omega, decide_eq_true hjQ]
        rw [hland, tb_land, Bool.and_eq_true, h.tb_enc_iff y hj b] at htb1
        unfold Sel at htb1
        rw [htb1.1, glue, dite_eq_left (h.row_mem j hj), Equiv.apply_symm_apply]
    · have hy'_eq : (fun r : ↥D => glue D x y' r.1) = y' := by funext r; simp [glue, r.2]
      simp only [hy'_eq]
  · intro z hz
    obtain ⟨hz_leg, hz_eq⟩ := mem_cell.mp hz
    let y' : Choice ↥D := fun r => z r.1
    have hgl : glue D x y' = z := by
      funext r
      by_cases hrD : r ∈ D
      · simp [glue, hrD, y']
      · rw [glue, dite_eq_right hrD, hz_eq r (mem_union_left _ (mem_compl.mpr hrD)), glue,
          dite_eq_right hrD]
    have hy' : y' ∈ fiber G D x := by rw [mem_fiber, hgl]; exact hz_leg
    unfold cellWt
    rw [h.idx_eq_state hi hH hy', hgl]
    congr 1
    by_cases hsel : Sel z v
    · rw [ite_eq_left hsel, show tb (h.enc y') (4 * i + a.val) = true from
        (h.tb_enc_iff y' hi a).mpr (hgl.symm ▸ hsel), Bool.cond_true]; rfl
    · rw [ite_eq_right hsel,
        Bool.eq_false_iff.mpr (fun e => hsel (hgl ▸ (h.tb_enc_iff y' hi a).mp e)), Bool.cond_false]

theorem cellOf_lt_pow96 (hL : L.Good) (v : Vertex R) (P : Finset R) (z : Choice R) :
    L.cellOf v P z < 2 ^ 96 := by
  unfold Layout.cellOf
  rw [sum_add_distrib]
  have hlt := hL.fill_lt v P z
  have h1 : ∑ y ∈ L.fill v P z, 256 ^ (state G y v.1 - 1) ≤ (L.fill v P z).card * 256 ^ 10 := by
    calc ∑ y ∈ L.fill v P z, 256 ^ (state G y v.1 - 1)
      _ ≤ ∑ _y ∈ L.fill v P z, 256 ^ 10 := sum_le_sum fun y hy => by
          have : state G y v.1 ≤ 11 := Nat.le_of_lt_succ (Nat.lt_succ_of_le (by
            have := (state_range (mem_cell.mp hy).1 univ v.1).2; unfold state; omega))
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (L.fill v P z).card * 256 ^ 10 := by rw [sum_const, smul_eq_mul]
  have h2 : ∑ y ∈ L.fill v P z, (if Sel y v then 256 ^ 11 else 0) ≤
      (L.fill v P z).card * 256 ^ 11 := by
    calc ∑ y ∈ L.fill v P z, (if Sel y v then 256 ^ 11 else 0)
      _ ≤ ∑ _y ∈ L.fill v P z, 256 ^ 11 := sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = (L.fill v P z).card * 256 ^ 11 := by rw [sum_const, smul_eq_mul]
  have h3 : (L.fill v P z).card ≤ 255 := by omega
  have h4 : 255 * 256 ^ 10 + 255 * 256 ^ 11 < 2 ^ 96 := by decide
  calc ∑ y ∈ L.fill v P z, 256 ^ (state G y v.1 - 1) + ∑ y ∈ L.fill v P z,
    (if Sel y v then 256 ^ 11 else 0)
    _ ≤ (L.fill v P z).card * 256 ^ 10 + (L.fill v P z).card * 256 ^ 11 := add_le_add h1 h2
    _ ≤ 255 * 256 ^ 10 + 255 * 256 ^ 11 :=
      add_le_add (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h3)
    _ < 2 ^ 96 := h4

theorem rdeg_eq_pop_nb (h : Realizes G D x S row lab) {v : Vertex R}
    (hD : D = insert v.1 (L.star v))
    {y : Choice ↥D} {i : ℕ} (hi : i < S.n) (b : Label) (hPb : tb S.P (4 * i + b.val) = true) :
    pop (S.nb (4 * i + b.val)) = L.rdeg v (glue D x y) (row i, lab i b) := by
  rw [pop_eq_card]
  unfold Layout.rdeg
  refine Finset.card_bij (fun u _ => (row (u / 4), lab (u / 4) ⟨u % 4, by omega⟩)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu16, htb⟩ := mem_filter.mp hu
    have h16 := mem_range.mp hu16
    obtain ⟨_, hPu, _⟩ := h.G_wf _ (by have := h.n_le; have := b.isLt; omega) u h16 htb
    have hdiv := h.tb_P_div_lt hPu
    have eu : 4 * (u / 4) + u % 4 = u := by omega
    rw [← eu] at htb hPu
    rw [mem_filter, mem_nbrs, ← hD]
    refine ⟨(h.adj i hi (u / 4) hdiv b ⟨u % 4, by omega⟩ hPb hPu).mp htb, h.row_mem _ hdiv, ?_⟩
    unfold Layout.Alive
    rw [← hD]
    exact (h.alive_iff_freeOn hdiv ⟨u % 4, by omega⟩ y).mp hPu
  · intro u1 hu1 u2 hu2 e
    obtain ⟨_, hP1, _⟩ :=
      h.G_wf _ (by have := h.n_le; have := b.isLt; omega) u1 (mem_range.mp (mem_filter.mp hu1).1)
      (mem_filter.mp hu1).2
    obtain ⟨_, hP2, _⟩ :=
      h.G_wf _ (by have := h.n_le; have := b.isLt; omega) u2 (mem_range.mp (mem_filter.mp hu2).1)
      (mem_filter.mp hu2).2
    have hd : u1 / 4 = u2 / 4 :=
      h.row_inj _ (h.tb_P_div_lt hP1) _ (h.tb_P_div_lt hP2) (congrArg Prod.fst e)
    have hs := congrArg Prod.snd e
    simp only [hd] at hs
    have hm := congrArg Fin.val ((lab (u2 / 4)).injective hs)
    simp only at hm
    omega
  · intro w hw
    rw [mem_filter, mem_nbrs, ← hD] at hw
    obtain ⟨hadj, hwD, halive⟩ := hw
    obtain ⟨j, hj, hjw⟩ := h.row_surj hwD
    let c := (lab j).symm w.2
    have hwe : w = (row j, lab j c) := Prod.ext hjw.symm (Equiv.apply_symm_apply _ _).symm
    have hPc : tb S.P (4 * j + c.val) = true := by
      rw [h.alive_iff_freeOn hj c y]
      unfold Layout.Alive at halive
      rw [← hD, hwe] at halive
      exact halive
    refine ⟨4 * j + c.val,
      mem_filter.mpr ⟨mem_range.mpr (by have := h.n_le; have := c.isLt; omega), ?_⟩, ?_⟩
    · rw [h.adj i hi j hj b c hPb hPc, ← hwe]; exact hadj
    · have hd : (4 * j + c.val) / 4 = j := by have := c.isLt; omega
      have hm : (⟨(4 * j + c.val) % 4, by omega⟩ : Label) = c :=
        Fin.ext (by have := c.isLt; dsimp only; omega)
      rw [hd, hm, ← hwe]

theorem star_eq_image_erase (hL : L.Good) (h : Realizes G D x S row lab)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a))) :
    L.star (row i, lab i a) = ((Finset.range S.n).erase i).image row := by
  have hnot := hL.not_mem_star (row i, lab i a)
  have h1 : D.erase (row i) = L.star (row i, lab i a) := by rw [hD, erase_insert hnot]
  rw [← h1, ← h.image_row]
  ext r
  simp only [mem_erase, mem_image, mem_range]
  constructor
  · rintro ⟨hne, j, hj, rfl⟩
    exact ⟨j, ⟨fun c => hne (c ▸ rfl), hj⟩, rfl⟩
  · rintro ⟨j, ⟨hji, hj⟩, rfl⟩
    exact ⟨fun c => hji (h.row_inj j hj i hi c), j, hj, rfl⟩

theorem expo_eq_expoOf (h : Realizes G D x S row lab)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a)))
    {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    let v : Vertex R := (row i, lab i a)
    let z := glue D x y
    expo S i (4 * i + a.val) (h.freeMask y) (free G z (row i)).card (state G z (row i))
      (L.moversOf v z) =
      L.expoOf v z := by
  intro v z
  have hF_sum : ∀ f : ℕ → ℕ,
      (sumRow (h.freeMask y) i fun w => cond (Nat.beq w (4 * i + a.val)) 0 (f w)) =
        ∑ b ∈ (free G z (row i)).erase (lab i a), f (4 * i + ((lab i).symm b).val) := by
    intro f
    rw [sumRow_eq]
    have e1 : ∀ b : Label, (if tb (h.freeMask y) (4 * i + b.val) = true then
        cond (Nat.beq (4 * i + b.val) (4 * i + a.val)) 0 (f (4 * i + b.val)) else 0) =
        if lab i b ∈ (free G z (row i)).erase (lab i a) then f (4 * i + b.val) else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba; simp
      · have hne : 4 * i + b.val ≠ 4 * i + a.val := by intro e; apply hba; exact Fin.ext (by omega)
        have hne2 : lab i b ≠ lab i a := fun e => hba ((lab i).injective e)
        rw [beq_ne hne, Bool.cond_false]
        by_cases hf : lab i b ∈ free G z (row i)
        · rw [ite_eq_left ((h.tb_freeMask_iff hy hi b).mpr hf),
            ite_eq_left (mem_erase.mpr ⟨hne2, hf⟩)]
        · rw [ite_eq_right (fun e => hf ((h.tb_freeMask_iff hy hi b).mp e)),
            ite_eq_right (fun e => hf (mem_erase.mp e).2)]
    simp only [e1, ← sum_filter]
    refine Finset.sum_bij (fun b _ => lab i b) ?_ ?_ ?_ ?_
    · intro b hb; exact (mem_filter.mp hb).2
    · intro b1 _ b2 _ e; exact (lab i).injective e
    · intro w hw; exact ⟨(lab i).symm w, mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩,
        Equiv.apply_symm_apply _ _⟩
    · intro b _; rw [Equiv.symm_apply_apply]
  have halive : pop4 (nib S.P i) = (univ.filter fun b : Label => L.Alive v z (row i, b)).card := by
    rw [pop4_nib_eq]
    refine Finset.card_bij (fun b _ => lab i b) ?_ ?_ ?_
    · intro b hb
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      unfold Layout.Alive
      rw [← hD]
      exact (h.alive_iff_freeOn hi b y).mp (mem_filter.mp hb).2
    · intro b1 _ b2 _ e; exact (lab i).injective e
    · intro w hw
      refine ⟨(lab i).symm w, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
      have h1 := (mem_filter.mp hw).2
      unfold Layout.Alive at h1
      rw [← hD] at h1
      rw [h.alive_iff_freeOn hi _ y, Equiv.apply_symm_apply]
      exact h1
  have hrdeg_free : ∀ w ∈ (free G z (row i)).erase (lab i a),
      pop (S.nb (4 * i + ((lab i).symm w).val)) = L.rdeg v z (row i, w) := by
    intro w hw
    have hwf := (mem_erase.mp hw).2
    have htb := (h.tb_freeMask_iff hy hi ((lab i).symm w)).mpr (by simpa using hwf)
    unfold freeMask at htb
    rw [tb_diff (by have := h.n_le; have := ((lab i).symm w).isLt; omega), Bool.and_eq_true] at htb
    have := h.rdeg_eq_pop_nb hD (y := y) hi ((lab i).symm w) htb.1
    simpa only [Equiv.apply_symm_apply] using this
  unfold expo Layout.expoOf
  change (match (free G z (row i)).card with
    | 1 => Nat.min (4 - pop4 (nib S.P i)) (maxGet (state G z (row i)) - L.moversOf v z)
    | 2 => 2 - sumRow (h.freeMask y) i fun w => cond (Nat.beq w (4 * i + a.val)) 0 (pop (S.nb w))
    | 3 => cond (Nat.beq (state G z (row i)) 7 && Nat.beq (L.moversOf v z) 0 &&
        Nat.beq 0 (sumRow (h.freeMask y) i fun w =>
          cond (Nat.beq w (4 * i + a.val)) 0 (bn (Nat.ble 2 (pop (S.nb w)))))) 1 0
    | _ => 0) = _
  cases hm : (free G z (row i)).card with
  | zero => rfl
  | succ m1 =>
    cases m1 with
    | zero =>
      simp only [min_eq_op, halive]
      rfl
    | succ m2 =>
      cases m2 with
      | zero =>
        rw [hF_sum (fun w => pop (S.nb w))]
        change 2 - ∑ b ∈ (free G z (row i)).erase (lab i a),
          pop (S.nb (4 * i + ((lab i).symm b).val)) =
          2 - ∑ b ∈ (free G z (row i)).erase (lab i a), L.rdeg v z (row i, b)
        rw [sum_congr rfl hrdeg_free]
      | succ m3 =>
        cases m3 with
        | zero =>
          rw [hF_sum (fun w => bn (Nat.ble 2 (pop (S.nb w))))]
          have hsum0 : (∑ w ∈ (free G z (row i)).erase (lab i a),
              bn (Nat.ble 2 (pop (S.nb (4 * i + ((lab i).symm w).val))))) = 0 ↔
              ∀ w ∈ (free G z (row i)).erase (lab i a), L.rdeg v z (row i, w) < 2 := by
            rw [Finset.sum_eq_zero_iff]
            refine forall₂_congr fun w hw => ?_
            rw [hrdeg_free w hw, bn_eq]
            by_cases h2 : 2 ≤ L.rdeg v z (row i, w)
            · rw [Nat.ble_eq_true_of_le h2]; simp; omega
            · have hb : Nat.ble 2 (L.rdeg v z (row i, w)) = false := by
                cases h : Nat.ble 2 (L.rdeg v z (row i, w))
                · rfl
                · exact absurd (Nat.le_of_ble_eq_true h) h2
              rw [hb]; simp; omega
          change cond (Nat.beq (state G z (row i)) 7 && Nat.beq (L.moversOf v z) 0 &&
              Nat.beq 0 (∑ w ∈ (free G z (row i)).erase (lab i a),
                bn (Nat.ble 2 (pop (S.nb (4 * i + ((lab i).symm w).val)))))) 1 0 =
            if state G z (row i) = 7 ∧ L.moversOf v z = 0 ∧
              ∀ w ∈ (free G z (row i)).erase (lab i a), L.rdeg v z (row i, w) < 2 then 1 else 0
          by_cases hcond : state G z (row i) = 7 ∧ L.moversOf v z = 0 ∧
              ∀ w ∈ (free G z (row i)).erase (lab i a), L.rdeg v z (row i, w) < 2
          · obtain ⟨c1, c2, c3⟩ := hcond
            have c3' := hsum0.mpr c3
            rw [ite_eq_left ⟨c1, c2, c3⟩, c1, c2, c3']
            rfl
          · rw [ite_eq_right hcond]
            have hbf : (Nat.beq (state G z (row i)) 7 && Nat.beq (L.moversOf v z) 0 &&
                Nat.beq 0 (∑ w ∈ (free G z (row i)).erase (lab i a),
                  bn (Nat.ble 2 (pop (S.nb (4 * i + ((lab i).symm w).val)))))) = false := by
              cases hb : (Nat.beq (state G z (row i)) 7 && Nat.beq (L.moversOf v z) 0 &&
                  Nat.beq 0 (∑ w ∈ (free G z (row i)).erase (lab i a),
                    bn (Nat.ble 2 (pop (S.nb (4 * i + ((lab i).symm w).val))))))
              · rfl
              · exfalso
                simp only [Bool.and_eq_true, beq_eq_op, beq_iff_eq] at hb
                exact hcond ⟨hb.1.1, hb.1.2, hsum0.mp hb.2.symm⟩
            rw [hbf]; rfl
        | succ _ => rfl

theorem movers_eq_moversOf (hL : L.Good) (h : Realizes G D x S row lab)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a)))
    {hh : Hits} (hH : h.HitsMatch i hh) {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    movers (masses S hh i (h.enc y) (h.freeMask y) (free G (glue D x y) (row i)).card S.n) =
      L.moversOf (row i, lab i a) (glue D x y) := by
  rw [movers_masses]
  unfold Layout.moversOf
  rw [h.star_eq_image_erase hL hi a hD]
  refine Finset.card_bij (fun j _ => row j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    obtain ⟨hji, hjn⟩ := mem_erase.mp hj1
    have hjn' := mem_range.mp hjn
    rw [mem_filter]
    refine ⟨mem_image_of_mem row hj1, ?_⟩
    rwa [← h.mass_eq_massOf hi hjn' hH hy]
  · intro j1 hj1 j2 hj2 e
    exact h.row_inj j1 (mem_range.mp (mem_erase.mp (mem_filter.mp hj1).1).2)
      j2 (mem_range.mp (mem_erase.mp (mem_filter.mp hj2).1).2) e
  · intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr1
    obtain ⟨hji, hjn⟩ := mem_erase.mp hj
    refine ⟨j, mem_filter.mpr ⟨hj, ?_⟩, rfl⟩
    rwa [h.mass_eq_massOf hi (mem_range.mp hjn) hH hy]

theorem selTerm_eq_atomSum (hL : L.Good) (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a)))
    {hh : Hits} (hH : h.HitsMatch i hh) {y : Choice ↥D} (hy : y ∈ fiber G D x)
    (hsel : Sel (glue D x y) (row i, lab i a)) :
    let v : Vertex R := (row i, lab i a)
    let z := glue D x y
    selTerm atomQ S hh (subs i S.n) (S.fills.map fun p =>
      (p.1, cellWt hh i (4 * i + a.val) p.1 p.2))
        i (4 * i + a.val) (h.enc y) (h.freeMask y) (free G z (row i)).card (state G z (row i)) =
      L.atomSum v z := by
  intro v z
  unfold selTerm
  rw [forceP_eq, force_eq, h.movers_eq_moversOf hL hi a hD hH hy, h.expo_eq_expoOf hi a hD hy,
    selSum_eq, sum_subs i (fun M c => capSum atomQ S.n (L.expoOf v z) c
      (cellW (S.fills.map fun p => (p.1, cellWt hh i (4 * i + a.val) p.1 p.2)) M
        (Nat.land (h.enc y) M))
      (state G z (row i))
        (laterMass M (masses S hh i (h.enc y) (h.freeMask y) (free G z (row i)).card S.n))
      (L.expoOf v z + 1)) S.n h.n_le]
  unfold Layout.atomSum
  have hstar_eq := h.star_eq_image_erase hL hi a hD
  have hinj_row : Set.InjOn row ↑((Finset.range S.n).erase i) := fun j1 hj1 j2 hj2 e =>
    h.row_inj j1 (mem_range.mp (mem_erase.mp (mem_coe.mp hj1)).2)
      j2 (mem_range.mp (mem_erase.mp (mem_coe.mp hj2)).2) e
  have hstar_card : (L.star v).card + 1 = S.n := by
    have hnot := hL.not_mem_star v
    have := h.card_D
    rw [hD, card_insert_of_notMem hnot] at this
    omega
  have hexpo_le : L.expoOf v z ≤ 3 := by
    have hv_eq : v = (row i, z (row i)) := Prod.ext rfl hsel.symm
    rw [hv_eq]
    exact (hL.exterior (mem_fiber.mp hy) (row i)).2.1
  have hk_lt : state G z (row i) < 16 :=
    lt_trans (state_range (mem_fiber.mp hy) univ (row i)).2 (by norm_num)
  symm
  refine Finset.sum_bij (fun P _ => ((Finset.range S.n).erase i).filter fun j =>
    row j ∈ P) ?_ ?_ ?_ ?_
  · intro P _; exact mem_powerset.mpr (filter_subset _ _)
  · intro P1 hP1 P2 hP2 he
    have h1 := mem_powerset.mp hP1
    have h2 := mem_powerset.mp hP2
    ext r
    constructor
    · intro hr
      have hr' : r ∈ L.star v := h1 hr
      rw [hstar_eq] at hr'
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hr'
      have hj1 : j ∈ ((Finset.range S.n).erase i).filter fun j => row j ∈ P1 :=
        mem_filter.mpr ⟨hj, hr⟩
      rw [he] at hj1
      exact (mem_filter.mp hj1).2
    · intro hr
      have hr' : r ∈ L.star v := h2 hr
      rw [hstar_eq] at hr'
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hr'
      have hj2 : j ∈ ((Finset.range S.n).erase i).filter fun j => row j ∈ P2 :=
        mem_filter.mpr ⟨hj, hr⟩
      rw [← he] at hj2
      exact (mem_filter.mp hj2).2
  · intro Q hQ
    have hQsub := mem_powerset.mp hQ
    refine ⟨Q.image row, mem_powerset.mpr (by rw [hstar_eq]; exact image_subset_image hQsub), ?_⟩
    ext j
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hj, k, hkQ, ek⟩
      have := hinj_row (mem_coe.mpr (hQsub hkQ)) (mem_coe.mpr hj) ek
      rwa [← this]
    · intro hjQ; exact ⟨hQsub hjQ, j, hjQ, rfl⟩
  · intro P hP
    set Q := ((Finset.range S.n).erase i).filter fun j => row j ∈ P with hQdef
    have hQsub : Q ⊆ (Finset.range S.n).erase i := filter_subset _ _
    have hQ4 : ∀ r ∈ Q, r < 4 := fun r hr => by
      have := mem_range.mp (mem_erase.mp (hQsub hr)).2; have := h.n_le; omega
    have hQim : Q.image row = P := by
      ext r; simp only [mem_image, hQdef, mem_filter]
      constructor
      · rintro ⟨j, ⟨_, hjP⟩, rfl⟩; exact hjP
      · intro hrP
        have hr' : r ∈ L.star v := mem_powerset.mp hP hrP
        rw [hstar_eq] at hr'
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hr'
        exact ⟨j, ⟨hj, hrP⟩, rfl⟩
    have hQcard : P.card = Q.card := by
      rw [← hQim, card_image_of_injOn (hinj_row.mono (by exact_mod_cast hQsub))]
    rw [capSum_eq, h.cellW_eq_cellOf hx hi a hD hH hQsub, hQim,
      laterMass_masses S.n h.n_le Q hQ4]
    have hmv : ∑ j ∈ L.star v \ P, L.massOf z (row i) j =
        ∑ j ∈ (Finset.range S.n).erase i \ Q,
          mass S hh i (h.enc y) (h.freeMask y) (free G z (row i)).card j := by
      symm
      refine Finset.sum_bij (fun j _ => row j) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj1, hj2⟩ := mem_sdiff.mp hj
        refine mem_sdiff.mpr ⟨by rw [hstar_eq]; exact mem_image_of_mem row hj1, fun hrP =>
          hj2 (mem_filter.mpr ⟨hj1, hrP⟩)⟩
      · intro j1 hj1 j2 hj2 e
        exact hinj_row (mem_coe.mpr (mem_sdiff.mp hj1).1) (mem_coe.mpr (mem_sdiff.mp hj2).1) e
      · intro r hr
        obtain ⟨hr1, hr2⟩ := mem_sdiff.mp hr
        rw [hstar_eq] at hr1
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hr1
        exact ⟨j, mem_sdiff.mpr ⟨hj, fun hQ => hr2 (mem_filter.mp hQ).2⟩, rfl⟩
      · intro j hj
        obtain ⟨hji, hjn⟩ := mem_erase.mp (mem_sdiff.mp hj).1
        exact h.mass_eq_massOf hi (mem_range.mp hjn) hH hy
    rw [hmv, hQcard, hstar_card]
    refine sum_congr rfl fun l hl => ?_
    have hl_le : l ≤ L.expoOf v z := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have hQle : Q.card ≤ 3 := by
      -- Actually `i ∈ range S.n`, so `card_erase_of_mem` gives `S.n - 1 ≤ 3`
      have hcard_er : ((Finset.range S.n).erase i).card = S.n - 1 := by
        rw [card_erase_of_mem (mem_range.mpr hi), card_range]
      have := h.n_le
      have := card_le_card hQsub
      omega
    rw [choose3_eq hexpo_le hl_le,
      atomQ_akey (cellOf_lt_pow96 hL v P z) hk_lt (by omega) (by have := h.n_le; omega) (by omega)]

/-! ## `moveTerm` = `moveSum` -/

theorem moveTerm_eq_sum {S : Star} {hh : Hits} {i sv xm Fm r : ℕ} :
    ∀ k, moveTerm S hh i sv xm Fm r k =
      ∑ j ∈ Finset.range k,
        if Nat.land (Nat.land (S.nb sv) xm) (rowM j) = 0 then 0
        else sumRowI (options xm Fm j) j fun w =>
          let fr := freeAfter S xm i j w
          if tb fr sv = true then
            pMove r (idx hh (switch xm j w) (pop4 (nib fr i))) / Int.ofNat
              (pop (options xm Fm j) * pop (diff fr Fm))
          else 0
  | 0 => rfl
  | k + 1 => by
    unfold moveTerm
    rw [moveTerm_eq_sum k, sum_range_succ, add_comm]
    congr 1
    simp only [force_eq]
    by_cases h0 : Nat.land (Nat.land (S.nb sv) xm) (rowM k) = 0
    · rw [ite_eq_left h0, h0]; rfl
    · rw [ite_eq_right h0, beq_ne h0, Bool.cond_false, sumRowI_eq, sumRowI_eq]
      refine sum_congr rfl fun b _ => ?_
      congr 1
      exact Bool.cond_eq_ite _ _ _

theorem moveTerm_eq_moveSum (hL : L.Good) (h : Realizes G D x S row lab)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a)))
    {hh : Hits} (hH : h.HitsMatch i hh) {y : Choice ↥D} (hy : y ∈ fiber G D x)
    (hm1 : (free G (glue D x y) (row i)).card = 1) (hns : ¬ Sel (glue D x y) (row i, lab i a)) :
    let v : Vertex R := (row i, lab i a)
    let z := glue D x y
    moveTerm S hh i (4 * i + a.val) (h.enc y) (h.freeMask y) (state G z (row i)) S.n =
      L.moveSum v z := by
  intro v z
  have hl := mem_fiber.mp hy
  have hPv : tb S.P (4 * i + a.val) = true := by
    rw [h.alive i hi a]
    intro r e
    have hr := hL.adj_star e
    have hrD : r.1 ∈ D := (Finset.ext_iff.mp hD r.1).mpr (mem_insert_of_mem hr)
    exact mem_compl.mp r.2 hrD
  rw [moveTerm_eq_sum S.n]
  unfold Layout.moveSum
  rw [ite_eq_left ⟨hm1, hns⟩]
  -- Every row `j'` with a switch freeing `v` lies in `L.star v`, hence `j' = row j` for some
  -- `j < S.n` (`j ≠ i`)
  have honly : ∀ j' ∈ univ.erase (row i),
      (∑ w ∈ L.alts z j',
        if lab i a ∈ free G (L.sw z j' w) (row i) then
          pMove (state G z (row i)) (state G (L.sw z j' w) (row i)) /
            (((L.alts z j').card * (free G (L.sw z j' w) (row i) \ free G z (row i)).card : ℕ) : ℤ)
        else 0) ≠ 0 → j' ∈ L.star v := by
    intro j' _ hne
    obtain ⟨w, hw, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hfree : lab i a ∈ free G (L.sw z j' w) (row i) := by
      by_contra hc; simp [hc] at hterm
    -- Since `lab i a ∉ free G z (row i)`, there is some `k` with `G.adj v (k, z k)`
    have hnf : lab i a ∉ free G z (row i) := fun hf =>
      hns (Finset.card_le_one.mp hm1.le (z (row i)) (self_free hl (row i)) (lab i a) hf)
    rw [Layout.mem_free] at hnf
    push Not at hnf
    obtain ⟨k, ek⟩ := hnf
    have hkj : k = j' := by
      by_contra hc
      have := Layout.mem_free.mp hfree k
      rw [Layout.sw_ne z w hc] at this
      exact this ek
    subst hkj
    exact hL.adj_star ek
  have hsub : L.star v ⊆ univ.erase (row i) := fun r hr =>
    mem_erase.mpr ⟨fun e => hL.not_mem_star v (mem_of_fst e.symm hr), mem_univ r⟩
  rw [← Finset.sum_subset hsub (fun j' hj' hns' => by
    by_contra hc; exact hns' (honly j' hj' hc))]
  rw [h.star_eq_image_erase hL hi a hD, Finset.sum_image (fun j1 hj1 j2 hj2 e =>
    h.row_inj j1 (mem_range.mp (mem_erase.mp (mem_coe.mp hj1)).2)
      j2 (mem_range.mp (mem_erase.mp (mem_coe.mp hj2)).2) e)]
  -- Also the `j = i` term in `range S.n` is 0 because `S.nb (4*i+a)` has no bits in row `i`
  have hterm_i : (if Nat.land (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) (rowM i) = 0 then (0 : ℤ)
      else sumRowI (options (h.enc y) (h.freeMask y) i) i fun w =>
        let fr := freeAfter S (h.enc y) i i w
        if tb fr (4 * i + a.val) = true then
          pMove (state G z (row i)) (idx hh (switch (h.enc y) i w) (pop4 (nib fr i))) /
            Int.ofNat (pop (options (h.enc y) (h.freeMask y) i) * pop (diff fr (h.freeMask y)))
        else 0) = 0 := by
    have h0 : Nat.land (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) (rowM i) = 0 := by
      have hlt : Nat.land (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) (rowM i) < 2 ^ 16 :=
        land_land_lt (h.enc_lt y)
      rw [mask_eq_zero_iff hlt]
      intro u hu
      rw [tb_land, tb_land, tb_rowM]
      by_cases hud : u / 4 = i
      · cases hnb : tb (S.nb (4 * i + a.val)) u
        · simp
        · exfalso
          have hwf := (h.G_wf _ (by have := h.n_le; have := a.isLt; omega) u hu hnb).2.2
          have : (4 * i + a.val) / 4 = i := by have := a.isLt; omega
          omega
      · simp [hud]
    rw [ite_eq_left h0]
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hi), hterm_i, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hji, hjn⟩ := mem_erase.mp hj
  have hjn' := mem_range.mp hjn
  have hhit_iff : Nat.land (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) (rowM j) ≠ 0 ↔
      G.adj v (row j, z (row j)) := by
    have hlt : Nat.land (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) (rowM j) < 2 ^ 16 :=
      land_land_lt (h.enc_lt y)
    rw [Ne, mask_eq_zero_iff hlt, not_forall]
    constructor
    · rintro ⟨u, hu⟩
      push Not at hu
      obtain ⟨hu16, htb⟩ := hu
      have htb' : tb (Nat.land (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) (rowM j)) u = true :=
        Bool.eq_true_of_not_eq_false htb
      rw [tb_land, tb_land, tb_rowM, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htb'
      obtain ⟨⟨hnb, henc⟩, hud⟩ := htb'
      have eu : 4 * j + u % 4 = u := by omega
      have hPu := (h.G_wf _ (by have := h.n_le; have := a.isLt; omega) u hu16 hnb).2.1
      rw [← eu] at hnb henc hPu
      have hselj := (h.tb_enc_iff y hjn' ⟨u % 4, by omega⟩).mp henc
      have hadj := (h.adj i hi j hjn' a ⟨u % 4, by omega⟩ hPv hPu).mp hnb
      have hs : z (row j) = lab j ⟨u % 4, by omega⟩ := hselj
      rw [hs]; exact hadj
    · intro hadj
      let b := (lab j).symm (y ⟨row j, h.row_mem j hjn'⟩)
      refine ⟨4 * j + b.val, ?_⟩
      push Not
      have h16 : 4 * j + b.val < 16 := by have := h.n_le; have := b.isLt; omega
      refine ⟨h16, ?_⟩
      have hPb : tb S.P (4 * j + b.val) = true := by
        rw [h.alive j hjn' b, Equiv.apply_symm_apply]
        intro r
        have := hl (row j) r.1
        rwa [glue, dite_eq_left (h.row_mem j hjn'), glue, dite_eq_right (mem_compl.mp r.2)] at this
      have hnb : tb (S.nb (4 * i + a.val)) (4 * j + b.val) = true := by
        rw [h.adj i hi j hjn' a b hPv hPb, Equiv.apply_symm_apply]
        simpa [z, glue, h.row_mem j hjn'] using hadj
      have henc : tb (h.enc y) (4 * j + b.val) = true := by
        rw [h.tb_enc_iff y hjn' b]; unfold Sel; rw [glue, dite_eq_left (h.row_mem j hjn'),
          Equiv.apply_symm_apply]
      rw [tb_land, tb_land, tb_rowM, hnb, henc, show (4 * j + b.val) / 4 = j by
        have := b.isLt; omega]
      simp
  by_cases hhit : Nat.land (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) (rowM j) = 0
  · rw [ite_eq_left hhit]
    have hna : ¬ G.adj v (row j, z (row j)) := fun e => hhit_iff.mpr e hhit
    symm
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnf : lab i a ∉ free G (L.sw z (row j) w) (row i) := by
      have hnf0 : lab i a ∉ free G z (row i) := fun hf =>
        hns (Finset.card_le_one.mp hm1.le (z (row i)) (self_free hl (row i)) (lab i a) hf)
      rw [Layout.mem_free] at hnf0
      push Not at hnf0
      obtain ⟨k, ek⟩ := hnf0
      have hkj : k ≠ row j := fun c => hna (c ▸ ek)
      intro hf
      have := Layout.mem_free.mp hf k
      rw [Layout.sw_ne z w hkj] at this
      exact this ek
    rw [ite_eq_right hnf]
  · rw [ite_eq_right hhit, sumRowI_eq]
    rw [sum_lab (lab j) (L.alts z (row j))]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hba : lab j b ∈ L.alts z (row j)
    swap
    · rw [ite_eq_right (mt (h.tb_options_iff L hy hjn' b).mp hba), ite_eq_right hba]
    · rw [ite_eq_left ((h.tb_options_iff L hy hjn' b).mpr hba), ite_eq_left hba]
      simp only [v]
      obtain ⟨hy', hgl, henc'⟩ := h.sw_enc L hy hjn' b hba
      have htb_iff := h.tb_freeAfter_iff L hy hi hjn' hba a
      by_cases hf : lab i a ∈ free G (L.sw z (row j) (lab j b)) (row i)
      · rw [ite_eq_left (htb_iff.mpr hf), ite_eq_left hf, h.pop_options_eq L hy hjn',
          h.pop_diff_freeAfter L hy hi hjn' hba,
          h.pop4_freeAfter L hy hi hjn' hba]
        have hidx : idx hh (switch (h.enc y) j (4 * j + b.val))
            (free G (L.sw z (row j) (lab j b)) (row i)).card =
            state G (L.sw z (row j) (lab j b)) (row i) := by
          rw [← henc', ← hgl, ← h.pop4_freeMask hy' hi]
          exact h.idx_eq_state hi hH hy'
        rw [hidx]
        rfl
      · rw [ite_eq_right (fun e => hf (htb_iff.mp e)), ite_eq_right hf]

/-! ## `twiceCh` -/

theorem twice_eq_twiceCh (hL : L.Good) (h : Realizes G D x S row lab)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a)))
    {hh : Hits} (hH : h.HitsMatch i hh) {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    let v : Vertex R := (row i, lab i a)
    let z := glue D x y
    cond (Nat.beq (pop (Nat.land (S.nb (4 * i + a.val)) (h.enc y))) 2)
        (pTwice ((free G z (row i)).card + cond hh.isSome 4 0)) 0 =
      L.twiceCh z v := by
  intro v z
  have hPv : tb S.P (4 * i + a.val) = true := by
    rw [h.alive i hi a]; intro r e
    exact mem_compl.mp r.2 ((Finset.ext_iff.mp hD r.1).mpr (mem_insert_of_mem (hL.adj_star e)))
  have hpop : pop (Nat.land (S.nb (4 * i + a.val)) (h.enc y)) =
      ((nbrs G v).filter (Sel z)).card := by
    rw [pop_eq_card]
    refine Finset.card_bij (fun u _ => (row (u / 4), lab (u / 4) ⟨u % 4, by omega⟩)) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu16, htb⟩ := mem_filter.mp hu
      have h16 := mem_range.mp hu16
      rw [tb_land, Bool.and_eq_true] at htb
      obtain ⟨hnb, henc⟩ := htb
      obtain ⟨_, hPu, _⟩ := h.G_wf _ (by have := h.n_le; have := a.isLt; omega) u h16 hnb
      have hdiv := h.tb_P_div_lt hPu
      have eu : 4 * (u / 4) + u % 4 = u := by omega
      rw [← eu] at hnb henc hPu
      rw [mem_filter, mem_nbrs]
      exact ⟨(h.adj i hi (u / 4) hdiv a ⟨u % 4, by omega⟩ hPv hPu).mp hnb,
        (h.tb_enc_iff y hdiv ⟨u % 4, by omega⟩).mp henc⟩
    · intro u1 hu1 u2 hu2 e
      have h1 := (mem_filter.mp hu1).2; rw [tb_land, Bool.and_eq_true] at h1
      have h2 := (mem_filter.mp hu2).2; rw [tb_land, Bool.and_eq_true] at h2
      have hP1 :=
        (h.G_wf _ (by have := h.n_le; have := a.isLt; omega) u1
        (mem_range.mp (mem_filter.mp hu1).1) h1.1).2.1
      have hP2 :=
        (h.G_wf _ (by have := h.n_le; have := a.isLt; omega) u2
        (mem_range.mp (mem_filter.mp hu2).1) h2.1).2.1
      have hd := h.row_inj _ (h.tb_P_div_lt hP1) _ (h.tb_P_div_lt hP2) (congrArg Prod.fst e)
      have hs := congrArg Prod.snd e; simp only [hd] at hs
      have hm := congrArg Fin.val ((lab (u2 / 4)).injective hs); simp only at hm
      omega
    · intro w hw
      rw [mem_filter, mem_nbrs] at hw
      obtain ⟨hadj, hsel⟩ := hw
      have hwD : w.1 ∈ D := (Finset.ext_iff.mp hD w.1).mpr (mem_insert_of_mem (hL.adj_star hadj))
      obtain ⟨j, hj, hjw⟩ := h.row_surj hwD
      let b := (lab j).symm w.2
      have hwe : w = (row j, lab j b) := Prod.ext hjw.symm (Equiv.apply_symm_apply _ _).symm
      have hPb : tb S.P (4 * j + b.val) = true := by
        rw [h.alive j hj b]
        intro r e
        have hl := mem_fiber.mp hy w.1 r.1
        rw [show glue D x y w.1 = w.2 from hsel, glue, dite_eq_right (mem_compl.mp r.2)] at hl
        rw [← hwe] at e
        exact hl e
      refine ⟨4 * j + b.val,
        mem_filter.mpr ⟨mem_range.mpr (by have := h.n_le; have := b.isLt; omega), ?_⟩, ?_⟩
      · rw [tb_land, Bool.and_eq_true]
        exact ⟨(h.adj i hi j hj a b hPv hPb).mpr (hwe ▸ hadj),
          (h.tb_enc_iff y hj b).mpr (hwe ▸ hsel)⟩
      · have hd : (4 * j + b.val) / 4 = j := by have := b.isLt; omega
        have hm : (⟨(4 * j + b.val) % 4, by omega⟩ : Label) = b :=
          Fin.ext (by have := b.isLt; dsimp only; omega)
        rw [hd, hm, ← hwe]
  have hq : cond hh.isSome 4 0 = if qtype G (row i) = 0 then 0 else 4 := by
    cases hh with
    | none => simp [HitsMatch] at hH; simp [hH]
    | some _ => simp [HitsMatch] at hH; simp [hH.1]
  unfold Layout.twiceCh
  rw [hpop, hq]
  by_cases h2 : ((nbrs G v).filter (Sel z)).card = 2
  · rw [ite_eq_left h2, h2]; rfl
  · rw [ite_eq_right h2, beq_ne h2]; rfl

/-! ## `edgeSum` and `triCharge` -/

/-- The matching condition for `sl` against `edgeCh + dummyCh + triCh`. -/
def SlotsMatch (L : Layout G) (h : Realizes G D x S row lab) (i : ℕ) (a : Label)
    (sl : List (ℕ × ℕ)) : Prop :=
  let v : Vertex R := (row i, lab i a)
  ∀ y ∈ fiber G D x,
    let z := glue D x y
    let t := bn (isTri S sl)
    let tri := cond (Nat.beq t 1) (triCharge (report S 0) (report S 1) (report S 2)) 0
    tri + edgeSum S t i (4 * i + a.val) (h.enc y) (h.freeMask y) sl =
      L.triCh z v + L.edgeCh z v + L.dummyCh z v

/-- Case A: `sl = []`, for a quiet root (`qtype = 3` hub). -/
theorem slotsMatch_nil (hL : L.Good) (h : Realizes G D x S row lab)
    {i : ℕ} (a : Label) (hQ : L.Quiet (row i, lab i a)) (hnt : ¬ L.InTri (row i, lab i a)) :
    h.SlotsMatch L i a [] := by
  intro y _
  have hpad : L.pad (row i, lab i a) = ∅ := by
    obtain ⟨A, hA, _⟩ := hQ
    exact hL.pad_hub _ (by rw [hA]; exact Option.some_ne_none _)
  simp [isTri, bn, edgeSum, Layout.triCh, Layout.edgeCh, Layout.dummyCh, hQ, hnt, hpad]

/-- `report S j` matches `L.reportOf z D (row j)` when `S.n = 3`. -/
theorem report_eq_reportOf (L : Layout G) (h : Realizes G D x S row lab)
    {y : Choice ↥D} {j : ℕ} (hj : j < S.n) :
    report S j = L.reportOf (glue D x y) D (row j) := by
  unfold report Layout.reportOf
  rw [sumRow_eq, sum_lab (lab j) (freeOn G Dᶜ (glue D x y) (row j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hPb : tb S.P (4 * j + b.val) = true
  swap
  · rw [ite_eq_right hPb, ite_eq_right (mt (h.alive_iff_freeOn hj b y).mpr hPb)]
  · rw [ite_eq_left hPb, ite_eq_left ((h.alive_iff_freeOn hj b y).mp hPb)]
    have hdeg : pop (S.nb (4 * j + b.val)) =
        ((nbrs G (row j, lab j b)).filter fun w => w.1 ∈ D ∧
          w.2 ∈ freeOn G Dᶜ (glue D x y) w.1).card := by
      have h1 := h.rdeg_eq_pop_nb (L := L) (v := (row j, lab j b))
      -- Direct bijection identical to `rdeg_eq_pop_nb`
      rw [pop_eq_card]
      refine Finset.card_bij (fun u _ => (row (u / 4), lab (u / 4) ⟨u % 4, by omega⟩)) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hu16, htb⟩ := mem_filter.mp hu
        obtain ⟨_, hPu, _⟩ :=
          h.G_wf _ (by have := h.n_le; have := b.isLt; omega) u (mem_range.mp hu16) htb
        have hdiv := h.tb_P_div_lt hPu
        have eu : 4 * (u / 4) + u % 4 = u := by omega
        rw [← eu] at htb hPu
        rw [mem_filter, mem_nbrs]
        exact ⟨(h.adj j hj (u / 4) hdiv b ⟨u % 4, by omega⟩ hPb hPu).mp htb,
          h.row_mem _ hdiv, (h.alive_iff_freeOn hdiv ⟨u % 4, by omega⟩ y).mp hPu⟩
      · intro u1 hu1 u2 hu2 e
        obtain ⟨_, hP1, _⟩ :=
          h.G_wf _ (by have := h.n_le; have := b.isLt; omega) u1
          (mem_range.mp (mem_filter.mp hu1).1) (mem_filter.mp hu1).2
        obtain ⟨_, hP2, _⟩ :=
          h.G_wf _ (by have := h.n_le; have := b.isLt; omega) u2
          (mem_range.mp (mem_filter.mp hu2).1) (mem_filter.mp hu2).2
        have hd := h.row_inj _ (h.tb_P_div_lt hP1) _ (h.tb_P_div_lt hP2) (congrArg Prod.fst e)
        have hs := congrArg Prod.snd e; simp only [hd] at hs
        have hm := congrArg Fin.val ((lab (u2 / 4)).injective hs); simp only at hm
        omega
      · intro w hw
        rw [mem_filter, mem_nbrs] at hw
        obtain ⟨hadj, hwD, hwf⟩ := hw
        obtain ⟨k, hk, hkw⟩ := h.row_surj hwD
        let c := (lab k).symm w.2
        have hwe : w = (row k, lab k c) := Prod.ext hkw.symm (Equiv.apply_symm_apply _ _).symm
        have hPc : tb S.P (4 * k + c.val) = true := by
          rw [h.alive_iff_freeOn hk c y]; rw [hwe] at hwf; exact hwf
        refine ⟨4 * k + c.val,
          mem_filter.mpr ⟨mem_range.mpr (by have := h.n_le; have := c.isLt; omega), ?_⟩, ?_⟩
        · rw [h.adj j hj k hk b c hPb hPc, ← hwe]; exact hadj
        · have hd : (4 * k + c.val) / 4 = k := by have := c.isLt; omega
          have hm : (⟨(4 * k + c.val) % 4, by omega⟩ : Label) = c :=
            Fin.ext (by have := c.isLt; dsimp only; omega)
          rw [hd, hm, ← hwe]
    refine congrArg (fun n : ℕ => match n with | 0 => 1 | 1 => 9 | _ => 65) (hdeg.trans ?_)
    congr!

/-- Case B: `sl = slots S a.val false 1 2` for a root `v = (row 0, lab 0 a)` in a 3-row star with at
most one neighbour in `row 1` and `row 2`. -/
theorem slotsMatch_one (hL : L.Good) (h : Realizes G D x S row lab) (hn : S.n = 3)
    (a : Label) (hD : D = insert (row 0) (L.star (row 0, lab 0 a)))
    (hnq : ¬ L.Quiet (row 0, lab 0 a))
    (h1 : ∀ j, j = 1 ∨ j = 2 → ∀ w1 w2, G.adj (row 0, lab 0 a) w1 → G.adj (row 0, lab 0 a) w2 →
      w1.1 = row j → w2.1 = row j → w1 = w2) :
    h.SlotsMatch L 0 a (slots S a.val false 1 2) := by
  set v : Vertex R := (row 0, lab 0 a)
  have hPv : tb S.P a.val = true := by
    have := h.alive 0 (by omega) a
    simp only [mul_zero, zero_add] at this
    rw [this]; intro r e
    exact mem_compl.mp r.2 ((Finset.ext_iff.mp hD r.1).mpr (mem_insert_of_mem (hL.adj_star e)))
  have hstar : L.star v = {row 1, row 2} := by
    rw [h.star_eq_image_erase hL (by omega) a hD, hn]
    have e : ((Finset.range 3).erase 0) = {1, 2} := by decide
    rw [e, image_insert, image_singleton]
  have h01 : row 0 ≠ row 1 := fun e => by have := h.row_inj 0 (by omega) 1 (by omega) e; omega
  have h02 : row 0 ≠ row 2 := fun e => by have := h.row_inj 0 (by omega) 2 (by omega) e; omega
  have h12 : row 1 ≠ row 2 := fun e => by have := h.row_inj 1 (by omega) 2 (by omega) e; omega
  -- Helper for row `j ∈ {1, 2}`: match `firstIn (S.nb a.val) j` to the neighbour of `v` in `row j`
  -- (or pad)
  have hrow_term : ∀ j, j = 1 ∨ j = 2 →
      (∀ y ∈ fiber G D x, ∀ t : ℕ,
        edge t (ecode S (h.enc y) (h.freeMask y) 0 j a.val)
          (ecode S (h.enc y) (h.freeMask y) j 0 (firstIn (S.nb a.val) j)) =
        if hne : ∃ w, G.adj v w ∧ w.1 = row j then
          edge t (L.code (glue D x y) (row 0) (row j) (some (lab 0 a)))
            (L.code (glue D x y) (row j) (row 0) (some hne.choose.2))
        else
          edge t (L.code (glue D x y) (row 0) (row j) (some (lab 0 a)))
            (L.code (glue D x y) (row j) (row 0) none)) ∧
      (∀ w, G.adj v w ∧ w.1 = row j →
        (tb S.P (4 * j + ((lab j).symm w.2).val) = true →
          firstIn (S.nb a.val) j = 4 * j + ((lab j).symm w.2).val) ∧
        (tb S.P (4 * j + ((lab j).symm w.2).val) = false → firstIn (S.nb a.val) j = 16)) ∧
      ((¬ ∃ w, G.adj v w ∧ w.1 = row j) → firstIn (S.nb a.val) j = 16) := by
    intro j hj
    have hjn : j < S.n := by omega
    have h0j : (0 : ℕ) ≠ j := by omega
    have hfirst_yes : ∀ w, G.adj v w ∧ w.1 = row j →
        (tb S.P (4 * j + ((lab j).symm w.2).val) = true →
          firstIn (S.nb a.val) j = 4 * j + ((lab j).symm w.2).val) ∧
        (tb S.P (4 * j + ((lab j).symm w.2).val) = false → firstIn (S.nb a.val) j = 16) := by
      intro w ⟨hw, hw1⟩
      let b := (lab j).symm w.2
      have hwe : w = (row j, lab j b) := Prod.ext hw1 (Equiv.apply_symm_apply _ _).symm
      constructor
      · intro hPb
        apply firstIn_eq_some
        · have h2 := (h.adj 0 (by omega) j hjn a b (by simpa using hPv) hPb).mpr (hwe ▸ hw)
          simpa using h2
        · intro c hc
          have hPc :=
            (h.G_wf a.val (by have := a.isLt; omega) (4 * j + c.val)
            (by have := c.isLt; omega) hc).2.1
          have hc_adj :=
            (h.adj 0 (by omega) j hjn a c (by simpa using hPv) hPc).mp (by simpa using hc)
          have heq := h1 j hj (row j, lab j c) w hc_adj hw rfl hw1
          exact (lab j).injective ((congrArg Prod.snd heq).trans (Equiv.apply_symm_apply _ _).symm)
      · intro hPb
        apply firstIn_eq_16
        intro c
        cases htb : tb (S.nb a.val) (4 * j + c.val)
        · rfl
        · exfalso
          have hPc :=
            (h.G_wf a.val (by have := a.isLt; omega) (4 * j + c.val)
            (by have := c.isLt; omega) htb).2.1
          have hc_adj :=
            (h.adj 0 (by omega) j hjn a c (by simpa using hPv) hPc).mp (by simpa using htb)
          have heq := h1 j hj (row j, lab j c) w hc_adj hw rfl hw1
          have hcb : c = b :=
            (lab j).injective ((congrArg Prod.snd heq).trans (Equiv.apply_symm_apply _ _).symm)
          rw [hcb, hPb] at hPc
          exact Bool.noConfusion hPc
    have hfirst_no : (¬ ∃ w, G.adj v w ∧ w.1 = row j) → firstIn (S.nb a.val) j = 16 := by
      intro hno
      apply firstIn_eq_16
      intro c
      cases htb : tb (S.nb a.val) (4 * j + c.val)
      · rfl
      · exfalso
        have hPc :=
          (h.G_wf a.val (by have := a.isLt; omega) (4 * j + c.val)
          (by have := c.isLt; omega) htb).2.1
        have hc_adj :=
          (h.adj 0 (by omega) j hjn a c (by simpa using hPv) hPc).mp (by simpa using htb)
        exact hno ⟨(row j, lab j c), hc_adj, rfl⟩
    refine ⟨fun y hy t => ?_, hfirst_yes, hfirst_no⟩
    have hc1 := h.ecode_eq_code (i := 0) L hy (by omega) hjn a
    simp only [mul_zero, zero_add] at hc1
    rw [hc1]
    by_cases hex : ∃ w, G.adj v w ∧ w.1 = row j
    · rw [dite_eq_left hex]
      set w := hex.choose
      obtain ⟨hw, hw1⟩ := hex.choose_spec
      let b := (lab j).symm w.2
      cases hPb : tb S.P (4 * j + b.val)
      · rw [(hfirst_yes w ⟨hw, hw1⟩).2 hPb,
          h.ecode_16_eq_code_dead (j := 0) L hy hjn (by omega) hPb, Equiv.apply_symm_apply]
      · rw [(hfirst_yes w ⟨hw, hw1⟩).1 hPb, h.ecode_eq_code (j := 0) L hy hjn (by omega) b,
          Equiv.apply_symm_apply]
    · rw [dite_eq_right hex, hfirst_no hex, h.ecode_16_eq_code_none (j := 0) L hy hjn (by omega)]
  -- Triangle equivalence: `L.InTri v ↔ isTri S (slots S a.val false 1 2) = true`
  have htri_iff : L.InTri v ↔ isTri S (slots S a.val false 1 2) = true := by
    simp only [slots, force_eq, Bool.cond_false, isTri, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_op, beq_eq_false_iff_ne]
    constructor
    · rintro ⟨w1, w2, e1, e2, e12⟩
      have hw1_st := hL.adj_star e1
      have hw2_st := hL.adj_star e2
      rw [hstar, mem_insert, mem_singleton] at hw1_st hw2_st
      have hw12_r : w1.1 ≠ w2.1 := G.cross e12
      -- Swap so `u1.1 = row 1, u2.1 = row 2`
      obtain ⟨u1, u2, eu1, eu2, eu12, hr1, hr2⟩ :
          ∃ u1 u2, G.adj v u1 ∧ G.adj v u2 ∧ G.adj u1 u2 ∧ u1.1 = row 1 ∧ u2.1 = row 2 := by
        rcases hw1_st with h1s | h1s <;> rcases hw2_st with h2s | h2s
        · exact absurd (h1s.trans h2s.symm) hw12_r
        · exact ⟨w1, w2, e1, e2, e12, h1s, h2s⟩
        · exact ⟨w2, w1, e2, e1, G.symm e12, h2s, h1s⟩
        · exact absurd (h1s.trans h2s.symm) hw12_r
      -- Both `u1` and `u2` have both neighbours inside `D`, so both are alive!
      have hvu2 : v ≠ u2 := fun c => h02 ((congrArg Prod.fst c).trans hr2)
      have hvu1 : v ≠ u1 := fun c => h01 ((congrArg Prod.fst c).trans hr1)
      let b1 := (lab 1).symm u1.2
      let b2 := (lab 2).symm u2.2
      have hP1 : tb S.P (4 * 1 + b1.val) = true := by
        rw [h.alive 1 (by omega) b1, Equiv.apply_symm_apply]
        intro r er
        have er' : G.adj u1 (r.1, x r) := by rwa [← hr1] at er
        rcases nbr_cases G (G.symm eu1) eu12 hvu2 er' with e | e
        · exact mem_compl.mp r.2 (mem_of_fst (congrArg Prod.fst e) (h.row_mem 0 (by omega)))
        · exact mem_compl.mp r.2
            (mem_of_fst ((congrArg Prod.fst e).trans hr2) (h.row_mem 2 (by omega)))
      have hP2 : tb S.P (4 * 2 + b2.val) = true := by
        rw [h.alive 2 (by omega) b2, Equiv.apply_symm_apply]
        intro r er
        have er' : G.adj u2 (r.1, x r) := by rwa [← hr2] at er
        rcases nbr_cases G (G.symm eu2) (G.symm eu12) hvu1 er' with e | e
        · exact mem_compl.mp r.2 (mem_of_fst (congrArg Prod.fst e) (h.row_mem 0 (by omega)))
        · exact mem_compl.mp r.2
            (mem_of_fst ((congrArg Prod.fst e).trans hr1) (h.row_mem 1 (by omega)))
      have hf1 := ((hrow_term 1 (.inl rfl)).2.1 u1 ⟨eu1, hr1⟩).1 hP1
      have hf2 := ((hrow_term 2 (.inr rfl)).2.1 u2 ⟨eu2, hr2⟩).1 hP2
      rw [hf1, hf2]
      have hlt1 := b1.isLt; have hlt2 := b2.isLt
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [h.adj 1 (by omega) 2 (by omega) b1 b2 hP1 hP2, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      simpa only [← hr1, ← hr2] using eu12
    · rintro ⟨⟨hf1, hf2⟩, hadj⟩
      set u1 := firstIn (S.nb a.val) 1
      set u2 := firstIn (S.nb a.val) 2
      have hu1_mem : u1 < 16 ∧ tb (S.nb a.val) u1 = true ∧ u1 / 4 = 1 := by
        by_contra hc
        have : ∀ b : Label, tb (S.nb a.val) (4 * 1 + b.val) = false := by
          intro b; cases htb : tb (S.nb a.val) (4 * 1 + b.val)
          · rfl
          · exfalso
            have hPb :=
              (h.G_wf a.val (by have := a.isLt; omega) (4 * 1 + b.val)
              (by have := b.isLt; omega) htb).2.1
            have hb_adj :=
              (h.adj 0 (by omega) 1 (by omega) a b (by simpa using hPv) hPb).mp (by simpa using htb)
            have hf :=
              ((hrow_term 1 (.inl rfl)).2.1 (row 1, lab 1 b) ⟨hb_adj, rfl⟩).1 (by simpa using hPb)
            have hlt := b.isLt
            apply hc; rw [show u1 = 4 * 1 + b.val by simpa using hf]
            exact ⟨by omega, htb, by omega⟩
        exact hf1 (firstIn_eq_16 this)
      have hu2_mem : u2 < 16 ∧ tb (S.nb a.val) u2 = true ∧ u2 / 4 = 2 := by
        by_contra hc
        have : ∀ b : Label, tb (S.nb a.val) (4 * 2 + b.val) = false := by
          intro b; cases htb : tb (S.nb a.val) (4 * 2 + b.val)
          · rfl
          · exfalso
            have hPb :=
              (h.G_wf a.val (by have := a.isLt; omega) (4 * 2 + b.val)
              (by have := b.isLt; omega) htb).2.1
            have hb_adj :=
              (h.adj 0 (by omega) 2 (by omega) a b (by simpa using hPv) hPb).mp (by simpa using htb)
            have hf :=
              ((hrow_term 2 (.inr rfl)).2.1 (row 2, lab 2 b) ⟨hb_adj, rfl⟩).1 (by simpa using hPb)
            have hlt := b.isLt
            apply hc; rw [show u2 = 4 * 2 + b.val by simpa using hf]
            exact ⟨by omega, htb, by omega⟩
        exact hf2 (firstIn_eq_16 this)
      obtain ⟨_, hPu1, _⟩ := h.G_wf a.val (by have := a.isLt; omega) u1 hu1_mem.1 hu1_mem.2.1
      obtain ⟨_, hPu2, _⟩ := h.G_wf a.val (by have := a.isLt; omega) u2 hu2_mem.1 hu2_mem.2.1
      have eu1 : 4 * 1 + u1 % 4 = u1 := by omega
      have eu2 : 4 * 2 + u2 % 4 = u2 := by omega
      rw [← eu1] at hPu1; rw [← eu2] at hPu2
      have e1 : G.adj v (row 1, lab 1 ⟨u1 % 4, by omega⟩) :=
        (h.adj 0 (by omega) 1 (by omega) a _ (by simpa using hPv) hPu1).mp
          (by simpa [eu1] using hu1_mem.2.1)
      have e2 : G.adj v (row 2, lab 2 ⟨u2 % 4, by omega⟩) :=
        (h.adj 0 (by omega) 2 (by omega) a _ (by simpa using hPv) hPu2).mp
          (by simpa [eu2] using hu2_mem.2.1)
      have e12 : G.adj (row 1, lab 1 ⟨u1 % 4, by omega⟩) (row 2, lab 2 ⟨u2 % 4, by omega⟩) :=
        (h.adj 1 (by omega) 2 (by omega) _ _ hPu1 hPu2).mp (by simpa [eu1, eu2] using hadj)
      exact ⟨_, _, e1, e2, e12⟩
  -- Now prove equality for each `y ∈ fiber G D x`
  intro y hy
  dsimp only
  rw [show 4 * 0 + a.val = a.val by omega]
  change _ = L.triCh (glue D x y) v + L.edgeCh (glue D x y) v + L.dummyCh (glue D x y) v
  set z := glue D x y
  set t := bn (isTri S (slots S a.val false 1 2))
  have ht_eq : t = if L.InTri v then 1 else 0 := by
    simp only [t, bn_eq]
    by_cases hT : L.InTri v
    · rw [ite_eq_left hT, ite_eq_left (htri_iff.mp hT)]
    · rw [ite_eq_right hT, ite_eq_right (fun e => hT (htri_iff.mpr e))]
  -- Triangle charge matches!
  have htri_ch : cond (Nat.beq t 1) (triCharge (report S 0) (report S 1) (report S 2)) 0 =
      L.triCh z v := by
    unfold Layout.triCh triCharge
    rw [ht_eq, force_eq]
    by_cases hT : L.InTri v
    · rw [ite_eq_left hT, ite_eq_left hT]
      simp only [Nat.beq_refl, Bool.cond_true]
      have hS_eq : insert v.1 ((nbrs G v).image Prod.fst) = D := by
        obtain ⟨w1, w2, e1, e2, e12⟩ := hT
        have hne : w1 ≠ w2 := fun c => G.cross e12 (congrArg Prod.fst c)
        have hnb : nbrs G v = {w1, w2} := by
          ext u; simp only [mem_nbrs, mem_insert, mem_singleton]
          exact ⟨nbr_cases G e1 e2 hne, by rintro (rfl | rfl) <;> assumption⟩
        have hsub : (nbrs G v).image Prod.fst ⊆ L.star v := fun r hr => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hr; exact hL.adj_star (mem_nbrs.mp hu)
        have hcard2 : ((nbrs G v).image Prod.fst).card = 2 := by
          rw [hnb, image_insert, image_singleton, card_pair (G.cross e12)]
        have hst2 : (L.star v).card = 2 := by rw [hstar, card_pair h12]
        rw [eq_of_subset_of_card_le hsub (by omega), ← hD]
      have hD_eq : D = {row 0, row 1, row 2} := by rw [hD, hstar]
      rw [hS_eq, hD_eq, sort3sum_triple h01 h02 h12,
        sum_insert (by simp [h01, h02]), sum_pair h12, ← hD_eq,
        ← h.report_eq_reportOf L (y := y) (j := 0) (by omega),
        ← h.report_eq_reportOf L (y := y) (j := 1) (by omega),
        ← h.report_eq_reportOf L (y := y) (j := 2) (by omega)]
      ring
    · rw [ite_eq_right hT, ite_eq_right hT]
      rfl
  rw [htri_ch]
  -- Edge + dummy charges match!
  have hedge_sum : edgeSum S t 0 a.val (h.enc y) (h.freeMask y) (slots S a.val false 1 2) =
      L.edgeCh z v + L.dummyCh z v := by
    simp only [slots, force_eq, Bool.cond_false, edgeSum, add_zero]
    rw [(hrow_term 1 (.inl rfl)).1 y hy t, (hrow_term 2 (.inr rfl)).1 y hy t]
    unfold Layout.edgeCh Layout.dummyCh
    rw [ite_eq_right hnq]
    -- Partition `{row 1, row 2}` into `(nbrs G v).image Prod.fst` and `L.pad v`
    have hsum_nb : ∑ w ∈ nbrs G v, edge (if L.InTri v then 1 else 0) (L.code z v.1 w.1 (some v.2))
        (L.code z w.1 v.1 (some w.2)) =
        (if hne : ∃ w, G.adj v w ∧ w.1 = row 1 then
          edge t (L.code z (row 0) (row 1) (some (lab 0 a)))
            (L.code z (row 1) (row 0) (some hne.choose.2))
        else 0) +
        (if hne : ∃ w, G.adj v w ∧ w.1 = row 2 then
          edge t (L.code z (row 0) (row 2) (some (lab 0 a)))
            (L.code z (row 2) (row 0) (some hne.choose.2))
        else 0) := by
      rw [← ht_eq]
      have hnb_sub : nbrs G v = ((nbrs G v).filter fun w => w.1 = row 1) ∪
          ((nbrs G v).filter fun w => w.1 = row 2) := by
        ext w; simp only [mem_union, mem_filter, mem_nbrs]
        constructor
        · intro hw
          have hs := hL.adj_star hw; rw [hstar, mem_insert, mem_singleton] at hs
          rcases hs with h1' | h2'
          · exact .inl ⟨hw, h1'⟩
          · exact .inr ⟨hw, h2'⟩
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hdis : Disjoint ((nbrs G v).filter fun w => w.1 = row 1) ((nbrs G v).filter fun w =>
        w.1 = row 2) := by
        rw [disjoint_left]; intro w h1' h2'; exact h12
          ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
      rw [hnb_sub, sum_union hdis]
      congr 1
      · by_cases hne : ∃ w, G.adj v w ∧ w.1 = row 1
        · rw [dite_eq_left hne]
          have hsing : (nbrs G v).filter (fun w => w.1 = row 1) = {hne.choose} := by
            ext w; simp only [mem_filter, mem_nbrs, mem_singleton]
            exact ⟨fun ⟨hw, hw1⟩ =>
              h1 1 (.inl rfl) w hne.choose hw hne.choose_spec.1 hw1 hne.choose_spec.2,
              fun e => e ▸ hne.choose_spec⟩
          rw [hsing, sum_singleton, hne.choose_spec.2]
        · rw [dite_eq_right hne]
          have hemp : (nbrs G v).filter (fun w => w.1 = row 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro w hw hw1; exact hne ⟨w, mem_nbrs.mp hw, hw1⟩
          rw [hemp, sum_empty]
      · by_cases hne : ∃ w, G.adj v w ∧ w.1 = row 2
        · rw [dite_eq_left hne]
          have hsing : (nbrs G v).filter (fun w => w.1 = row 2) = {hne.choose} := by
            ext w; simp only [mem_filter, mem_nbrs, mem_singleton]
            exact ⟨fun ⟨hw, hw1⟩ =>
              h1 2 (.inr rfl) w hne.choose hw hne.choose_spec.1 hw1 hne.choose_spec.2,
              fun e => e ▸ hne.choose_spec⟩
          rw [hsing, sum_singleton, hne.choose_spec.2]
        · rw [dite_eq_right hne]
          have hemp : (nbrs G v).filter (fun w => w.1 = row 2) = ∅ := by
            rw [filter_eq_empty_iff]; intro w hw hw1; exact hne ⟨w, mem_nbrs.mp hw, hw1⟩
          rw [hemp, sum_empty]
    have hsum_pad : ∑ j ∈ L.pad v, edge 0 (L.code z v.1 j (some v.2)) (L.code z j v.1 none) =
        (if ¬ ∃ w, G.adj v w ∧ w.1 = row 1 then
          edge t (L.code z (row 0) (row 1) (some (lab 0 a))) (L.code z (row 1) (row 0) none)
        else 0) +
        (if ¬ ∃ w, G.adj v w ∧ w.1 = row 2 then
          edge t (L.code z (row 0) (row 2) (some (lab 0 a))) (L.code z (row 2) (row 0) none)
        else 0) := by
      -- If `j ∈ L.pad v`, `L.InTri v` is false (so `t = 0`), and `L.pad v ⊆ {row 1, row 2}` with
      -- exact membership `¬ ∃ w, ...`
      have hpad_mem : ∀ r, r ∈ L.pad v ↔ (r = row 1 ∨ r = row 2) ∧ ¬ ∃ w, G.adj v w ∧ w.1 = r := by
        intro r
        by_cases hhub : L.hub v = none
        · have hst_eq : L.star v = (nbrs G v).image Prod.fst ∪ L.pad v := by
            unfold Layout.star; rw [hhub]
          have hdis := hL.pad_disj v
          constructor
          · intro hr
            have hs : r ∈ L.star v := by rw [hst_eq]; exact mem_union_right _ hr
            rw [hstar, mem_insert, mem_singleton] at hs
            refine ⟨hs, ?_⟩
            rintro ⟨w, hw, rfl⟩
            exact disjoint_left.mp hdis (mem_image.mpr ⟨w, mem_nbrs.mpr hw, rfl⟩) hr
          · rintro ⟨hr, hno⟩
            have hs : r ∈ L.star v := by rw [hstar, mem_insert, mem_singleton]; exact hr
            rw [hst_eq, mem_union] at hs
            rcases hs with hnb | hp
            · obtain ⟨w, hw, rfl⟩ := mem_image.mp hnb
              exact absurd ⟨w, mem_nbrs.mp hw, rfl⟩ hno
            · exact hp
        · have hp0 : L.pad v = ∅ := hL.pad_hub v hhub
          -- In a non-quiet hub (type 2 center), `v` has BOTH donors in `row 1` and `row 2`, so
          -- `∃ w` holds for both!
          rw [hp0]
          simp only [notMem_empty, false_iff, not_and, not_not]
          rintro (rfl | rfl)
          · -- Show `∃ w, G.adj v w ∧ w.1 = row 1` when `L.hub v ≠ none` and `v = (row 0, lab 0 a)`
            -- Wait: `L.star v = {row 1, row 2}`, and `v ∈ L.roots A` (type 2) has both donors in
            -- `L.star v`!
            obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp hhub
            have hq2 : qtype G A = 2 := by
              rcases hL.qtype_cases A with h0 | h2 | h3
              · exfalso; have hv :=
                  (hL.hub_iff v A).mp hA; simp [Layout.roots, Layout.dix, h0] at hv
              · exact h2
              · exact absurd ⟨A, hA, h3⟩ hnq
            have hv := (hL.hub_iff v A).mp hA
            -- Wait: if `v` is a donor to `A`, both neighbours of `v` lie in `A`, contradicting `h1`
            -- unless... wait `slotsMatch_one` is ONLY called for `v` with ≤ 1 nbr in row 1 and row
            -- 2 (center of type 2 or singletons)! If `v` were a donor to `A`, `L.star v` contains
            -- `A` and the other donor row `B`, and both nbrs of `v` are in `A`, contradicting `h1`!
            unfold Layout.roots at hv
            rw [ite_eq_right (by omega), ite_eq_left hq2, mem_union, mem_singleton] at hv
            rcases hv with hv0 | hdon
            · have d1 : 1 ∈ L.dix A := by simp [Layout.dix, hq2]
              have d2 : 2 ∈ L.dix A := by simp [Layout.dix, hq2]
              have e1 : G.adj v (L.d A 1) := hv0 ▸ G.symm ((hL.d_two A hq2 1 d1 0).mpr (.inl rfl))
              have e2 : G.adj v (L.d A 2) := hv0 ▸ G.symm ((hL.d_two A hq2 2 d2 0).mpr (.inl rfl))
              have hs1 := hL.adj_star e1; have hs2 := hL.adj_star e2
              rw [hstar, mem_insert, mem_singleton] at hs1 hs2
              have hne12 : (L.d A 1).1 ≠ (L.d A 2).1 := fun c => by
                have := hL.d_row A 1 d1 2 d2 c; omega
              rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2'
              · exact absurd (h1'.trans h2'.symm) hne12
              · exact ⟨L.d A 1, e1, h1'⟩
              · exact ⟨L.d A 2, e2, h2'⟩
              · exact absurd (h1'.trans h2'.symm) hne12
            · obtain ⟨j, hj, hjv⟩ := mem_image.mp hdon
              have hd : v ∈ donors G A := by rw [hL.donors_eq A, ← hjv]; exact mem_image_of_mem _ hj
              obtain ⟨c1, c2, hc, ec1, ec2⟩ := exists_two_of_mem_donors hd
              have hA_st := hL.adj_star ec1
              rw [hstar, mem_insert, mem_singleton] at hA_st
              rcases hA_st with hA1 | hA2
              · exact absurd (h1 1 (.inl rfl) (A, c1) (A, c2) ec1 ec2 hA1 hA1) (by simpa using hc)
              · exact absurd (h1 2 (.inr rfl) (A, c1) (A, c2) ec1 ec2 hA2 hA2) (by simpa using hc)
          · obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp hhub
            have hq2 : qtype G A = 2 := by
              rcases hL.qtype_cases A with h0 | h2 | h3
              · exfalso; have hv :=
                  (hL.hub_iff v A).mp hA; simp [Layout.roots, Layout.dix, h0] at hv
              · exact h2
              · exact absurd ⟨A, hA, h3⟩ hnq
            have hv := (hL.hub_iff v A).mp hA
            unfold Layout.roots at hv
            rw [ite_eq_right (by omega), ite_eq_left hq2, mem_union, mem_singleton] at hv
            rcases hv with hv0 | hdon
            · have d1 : 1 ∈ L.dix A := by simp [Layout.dix, hq2]
              have d2 : 2 ∈ L.dix A := by simp [Layout.dix, hq2]
              have e1 : G.adj v (L.d A 1) := hv0 ▸ G.symm ((hL.d_two A hq2 1 d1 0).mpr (.inl rfl))
              have e2 : G.adj v (L.d A 2) := hv0 ▸ G.symm ((hL.d_two A hq2 2 d2 0).mpr (.inl rfl))
              have hs1 := hL.adj_star e1; have hs2 := hL.adj_star e2
              rw [hstar, mem_insert, mem_singleton] at hs1 hs2
              have hne12 : (L.d A 1).1 ≠ (L.d A 2).1 := fun c => by
                have := hL.d_row A 1 d1 2 d2 c; omega
              rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2'
              · exact absurd (h1'.trans h2'.symm) hne12
              · exact ⟨L.d A 2, e2, h2'⟩
              · exact ⟨L.d A 1, e1, h1'⟩
              · exact absurd (h1'.trans h2'.symm) hne12
            · obtain ⟨j, hj, hjv⟩ := mem_image.mp hdon
              have hd : v ∈ donors G A := by rw [hL.donors_eq A, ← hjv]; exact mem_image_of_mem _ hj
              obtain ⟨c1, c2, hc, ec1, ec2⟩ := exists_two_of_mem_donors hd
              have hA_st := hL.adj_star ec1
              rw [hstar, mem_insert, mem_singleton] at hA_st
              rcases hA_st with hA1 | hA2
              · exact absurd (h1 1 (.inl rfl) (A, c1) (A, c2) ec1 ec2 hA1 hA1) (by simpa using hc)
              · exact absurd (h1 2 (.inr rfl) (A, c1) (A, c2) ec1 ec2 hA2 hA2) (by simpa using hc)
      have hnt_of_no : ∀ j, j = 1 ∨ j = 2 → (¬ ∃ w, G.adj v w ∧ w.1 = row j) → t = 0 := by
        intro j hj hno
        rw [ht_eq, ite_eq_right]
        rintro ⟨w1, w2, e1, e2, e12⟩
        have hs1 := hL.adj_star e1; have hs2 := hL.adj_star e2
        rw [hstar, mem_insert, mem_singleton] at hs1 hs2
        have hne := G.cross e12
        rcases hj with rfl | rfl <;> rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2'
        · exact hne (h1'.trans h2'.symm)
        · exact hno ⟨w1, e1, h1'⟩
        · exact hno ⟨w2, e2, h2'⟩
        · exact hne (h1'.trans h2'.symm)
        · exact hne (h1'.trans h2'.symm)
        · exact hno ⟨w2, e2, h2'⟩
        · exact hno ⟨w1, e1, h1'⟩
        · exact hne (h1'.trans h2'.symm)
      have hsub_pad : L.pad v = ({row 1, row 2} : Finset R).filter fun r =>
        ¬ ∃ w, G.adj v w ∧ w.1 = r := by
        ext r; simp only [mem_filter, mem_insert, mem_singleton, hpad_mem]
      rw [hsub_pad, sum_filter, sum_pair h12]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases hc : ¬ ∃ w, G.adj v w ∧ w.1 = row 1
        · rw [ite_eq_left hc, ite_eq_left hc, hnt_of_no 1 (.inl rfl) hc]
        · rw [ite_eq_right hc, ite_eq_right hc]
      · by_cases hc : ¬ ∃ w, G.adj v w ∧ w.1 = row 2
        · rw [ite_eq_left hc, ite_eq_left hc, hnt_of_no 2 (.inr rfl) hc]
        · rw [ite_eq_right hc, ite_eq_right hc]
    rw [hsum_nb, hsum_pad]
    by_cases h1e : ∃ w, G.adj v w ∧ w.1 = row 1 <;> by_cases h2e : ∃ w, G.adj v w ∧ w.1 = row 2 <;>
      simp [h1e, h2e] <;> ring
  rw [hedge_sum]
  ring

/-- Case C: `sl = slots S (4*i + a.val) true 0 0` for a donor root `v = (row i, lab i a)` (`i = 1`
or `2`) whose two neighbours lie in `row 0`. -/
theorem slotsMatch_donor (h : Realizes G D x S row lab) (hn : S.n = 3)
    {i : ℕ} (hi : i = 1 ∨ i = 2) (a : Label) (hnq : ¬ L.Quiet (row i, lab i a))
    (hpad : L.pad (row i, lab i a) = ∅)
    (hdon : (row i, lab i a) ∈ donors G (row 0)) :
    h.SlotsMatch L i a (slots S (4 * i + a.val) true 0 0) := by
  set v : Vertex R := (row i, lab i a)
  have hi3 : i < S.n := by omega
  have hi0 : i ≠ 0 := by omega
  obtain ⟨c1, c2, hc12, ec1, ec2⟩ := exists_two_of_mem_donors hdon
  let b1 := (lab 0).symm c1
  let b2 := (lab 0).symm c2
  have hb12 : b1 ≠ b2 := fun e => hc12 ((lab 0).symm.injective e)
  have hnb : nbrs G v = {(row 0, lab 0 b1), (row 0, lab 0 b2)} := by
    ext w; simp only [mem_nbrs, mem_insert, mem_singleton, b1, b2, Equiv.apply_symm_apply]
    exact ⟨nbr_cases G ec1 ec2 (by simpa using hc12), by rintro (rfl | rfl) <;> assumption⟩
  have hnt : ¬ L.InTri v := by
    rintro ⟨u1, u2, e1, e2, e12⟩
    have hu1 : u1 ∈ nbrs G v := mem_nbrs.mpr e1
    have hu2 : u2 ∈ nbrs G v := mem_nbrs.mpr e2
    rw [hnb, mem_insert, mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> exact G.cross e12 rfl
  have histri : isTri S (slots S (4 * i + a.val) true 0 0) = false := by
    simp only [slots, force_eq, Bool.cond_true, isTri]
    set w1 := firstIn (S.nb (4 * i + a.val)) 0
    set w2 := firstIn (diff (S.nb (4 * i + a.val)) (Nat.shiftLeft 1 w1)) 0
    cases h1 : (!Nat.beq w1 16 && !Nat.beq w2 16)
    · simp
    · simp only [Bool.true_and]
      cases h2 : tb (S.nb w1) w2
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_op, beq_eq_false_iff_ne] at h1
        have hw1_lt : w1 < 4 := by
          have := (firstIn_cases (S.nb (4 * i + a.val)) 0).resolve_left h1.1; omega
        have hw2_lt : w2 < 4 := by
          have := (firstIn_cases (diff (S.nb (4 * i + a.val)) (Nat.shiftLeft 1 w1)) 0).resolve_left
              h1.2; omega
        have hwf := (h.G_wf w1 (by omega) w2 (by omega) h2).2.2
        omega
  have hPv : tb S.P (4 * i + a.val) = true := by
    rw [h.alive i hi3 a]
    intro r er
    have hr := mem_nbrs.mpr er
    rw [hnb, mem_insert, mem_singleton] at hr
    rcases hr with e | e
      <;> exact mem_compl.mp r.2 (mem_of_fst (congrArg Prod.fst e) (h.row_mem 0 (by omega)))
  have hnb_zero : ∀ b : Label, tb (S.nb (4 * i + a.val)) (4 * 0 + b.val) = true ↔
      tb S.P (4 * 0 + b.val) = true ∧ (b = b1 ∨ b = b2) := by
    intro b
    constructor
    · intro htb
      have hPb :=
        (h.G_wf _ (by have := a.isLt; omega) (4 * 0 + b.val) (by have := b.isLt; omega) htb).2.1
      have hadj := (h.adj i hi3 0 (by omega) a b hPv hPb).mp htb
      have hm := mem_nbrs.mpr hadj
      rw [hnb, mem_insert, mem_singleton] at hm
      refine ⟨hPb, ?_⟩
      rcases hm with e | e
      · exact .inl ((lab 0).injective (congrArg Prod.snd e))
      · exact .inr ((lab 0).injective (congrArg Prod.snd e))
    · rintro ⟨hPb, rfl | rfl⟩
      · exact (h.adj i hi3 0 (by omega) a b1 hPv hPb).mpr (by simpa [b1] using ec1)
      · exact (h.adj i hi3 0 (by omega) a b2 hPv hPb).mpr (by simpa [b2] using ec2)
  intro y hy
  dsimp only
  rw [histri]
  set z := glue D x y
  change cond (Nat.beq 0 1) _ 0 + edgeSum S 0 i (4 * i + a.val) (h.enc y) (h.freeMask y) _ =
    L.triCh z v + L.edgeCh z v + L.dummyCh z v
  simp only [Bool.cond_false, Nat.beq, zero_add, slots, force_eq, Bool.cond_true, edgeSum, add_zero,
    Layout.triCh, ite_eq_right hnt, Layout.edgeCh, ite_eq_right hnq, Layout.dummyCh,
      hpad, sum_empty]
  rw [hnb, sum_pair (by intro e; exact hb12 ((lab 0).injective (congrArg Prod.snd e)))]
  rw [h.ecode_eq_code (j := 0) L hy hi3 (by omega) a]
  -- Case split on whether `b1` and `b2` are alive in `S`
  cases hP1 : tb S.P (4 * 0 + b1.val) <;> cases hP2 : tb S.P (4 * 0 + b2.val)
  · -- Neither alive
    have hf1 : firstIn (S.nb (4 * i + a.val)) 0 = 16 := firstIn_eq_16 fun b => by
      cases htb : tb (S.nb (4 * i + a.val)) (4 * 0 + b.val)
      · rfl
      · exfalso; obtain ⟨hPb, rfl | rfl⟩ := (hnb_zero b).mp htb <;> simp_all
    have hf2 : firstIn (diff (S.nb (4 * i + a.val)) (Nat.shiftLeft 1 16)) 0 = 16 :=
      firstIn_eq_16 fun b => by
      rw [tb_diff (by have := b.isLt; omega)]
      cases htb : tb (S.nb (4 * i + a.val)) (4 * 0 + b.val)
      · rfl
      · exfalso; obtain ⟨hPb, rfl | rfl⟩ := (hnb_zero b).mp htb <;> simp_all
    rw [hf1, hf2]
    exact congrArg₂ (· + ·)
      (congrArg (edge 0 _) (h.ecode_16_eq_code_dead (i := 0) L hy (by omega) hi3 hP1))
      (congrArg (edge 0 _) (h.ecode_16_eq_code_dead (i := 0) L hy (by omega) hi3 hP2))
  · -- Only `b2` alive
    have hf1 : firstIn (S.nb (4 * i + a.val)) 0 = 4 * 0 + b2.val := firstIn_eq_some
      ((hnb_zero b2).mpr ⟨hP2, .inr rfl⟩) fun b htb => by
        obtain ⟨hPb, rfl | rfl⟩ := (hnb_zero b).mp htb
        · rw [hP1] at hPb; exact absurd hPb (by decide)
        · rfl
    have hf2 : firstIn (diff (S.nb (4 * i + a.val)) (Nat.shiftLeft 1 (4 * 0 + b2.val))) 0 = 16 :=
      firstIn_eq_16 fun b => by
      rw [tb_diff (by have := b.isLt; omega)]
      cases htb : tb (S.nb (4 * i + a.val)) (4 * 0 + b.val)
      · rfl
      · obtain ⟨hPb, rfl | rfl⟩ := (hnb_zero b).mp htb
        · rw [hP1] at hPb; exact absurd hPb (by decide)
        · rw [tb_shiftLeft_one, decide_eq_true rfl]; rfl
    rw [hf1, hf2, h.ecode_eq_code (i := 0) L hy (by omega) hi3 b2,
      h.ecode_16_eq_code_dead (i := 0) L hy (by omega) hi3 hP1, add_comm]
  · -- Only `b1` alive
    have hf1 : firstIn (S.nb (4 * i + a.val)) 0 = 4 * 0 + b1.val := firstIn_eq_some
      ((hnb_zero b1).mpr ⟨hP1, .inl rfl⟩) fun b htb => by
        obtain ⟨hPb, rfl | rfl⟩ := (hnb_zero b).mp htb
        · rfl
        · rw [hP2] at hPb; exact absurd hPb (by decide)
    have hf2 : firstIn (diff (S.nb (4 * i + a.val)) (Nat.shiftLeft 1 (4 * 0 + b1.val))) 0 = 16 :=
      firstIn_eq_16 fun b => by
      rw [tb_diff (by have := b.isLt; omega)]
      cases htb : tb (S.nb (4 * i + a.val)) (4 * 0 + b.val)
      · rfl
      · obtain ⟨hPb, rfl | rfl⟩ := (hnb_zero b).mp htb
        · rw [tb_shiftLeft_one, decide_eq_true rfl]; rfl
        · rw [hP2] at hPb; exact absurd hPb (by decide)
    rw [hf1, hf2, h.ecode_eq_code (i := 0) L hy (by omega) hi3 b1,
      h.ecode_16_eq_code_dead (i := 0) L hy (by omega) hi3 hP2]
  · -- Both `b1, b2` alive
    have h2 := firstIn_two (m := S.nb (4 * i + a.val)) (j := 0) (by norm_num) hb12
      ((hnb_zero b1).mpr ⟨hP1, .inl rfl⟩) ((hnb_zero b2).mpr ⟨hP2, .inr rfl⟩)
      (fun c hc => ((hnb_zero c).mp hc).2)
    rcases h2 with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
    · rw [hf2, hf1, h.ecode_eq_code (i := 0) L hy (by omega) hi3 b1,
        h.ecode_eq_code (i := 0) L hy (by omega) hi3 b2]
    · rw [hf2, hf1, h.ecode_eq_code (i := 0) L hy (by omega) hi3 b1,
        h.ecode_eq_code (i := 0) L hy (by omega) hi3 b2, add_comm]

/-! ## Master bridge theorem: `rootNet atomQ` = fiber sum of root terms -/

theorem rootNet_eq (hL : L.Good) (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    {i : ℕ} (hi : i < S.n) (a : Label) (hD : D = insert (row i) (L.star (row i, lab i a)))
    {hh : Hits} (hH : h.HitsMatch i hh) {sl : List (ℕ × ℕ)} (hS : h.SlotsMatch L i a sl) :
    let v : Vertex R := (row i, lab i a)
    rootNet atomQ S S.fills (4 * i + a.val) hh sl =
      ∑ y ∈ fiber G D x,
        ((if Sel (glue D x y) v then L.atomSum v (glue D x y) else 0) + L.moveSum v (glue D x y) -
          RR * (L.baseCh (glue D x y) v + L.twiceCh (glue D x y) v + L.edgeCh (glue D x y) v +
            L.dummyCh (glue D x y) v + L.triCh (glue D x y) v)) := by
  intro v
  simp only [v]
  unfold rootNet
  have hdiv : (4 * i + a.val) / 4 = i := by have := a.isLt; omega
  simp only [force_eq, forceP_eq, hdiv]
  symm
  refine h.sum_fiber_eq_sumF hx
    (fun q => (if Sel q (row i, lab i a) then L.atomSum (row i, lab i a) q else 0) +
    L.moveSum (row i, lab i a) q -
      RR * (L.baseCh q (row i, lab i a) + L.twiceCh q (row i, lab i a) +
      L.edgeCh q (row i, lab i a) + L.dummyCh q (row i, lab i a) + L.triCh q (row i, lab i a))) _
        fun y hy => ?_
  unfold rootAt
  simp only [force_eq]
  have hidx := h.idx_eq_state hi hH hy
  rw [h.pop4_freeMask hy hi] at hidx
  have hbase : base hh.isSome (free G (glue D x y) (row i)).card
      (stat G (glue D x y) (row i, lab i a)) =
      L.baseCh (glue D x y) (row i, lab i a) := by
    unfold Layout.baseCh
    congr 1
    cases hh with
    | none => simp only [HitsMatch] at hH; simp [hH]
    | some _ => simp only [HitsMatch] at hH; simp [hH.1]
  have htwice := h.twice_eq_twiceCh hL hi a hD hH hy
  have hsl := hS y hy
  dsimp only at htwice hsl
  rw [h.pop4_freeMask hy hi, hidx, h.st_eq_stat hy hi a, hbase, htwice]
  have hl := mem_fiber.mp hy
  have hsel_term := fun hsel => h.selTerm_eq_atomSum hL hx hi a hD hH hy hsel
  have hmv_term := fun hm1 hns => h.moveTerm_eq_moveSum hL hi a hD hH hy hm1 hns
  dsimp only at hsel_term hmv_term
  refine congrArg₂ (· - ·) ?_ (congrArg (RR * ·) (by linarith [hsl]))
  generalize glue D x y = z at *
  by_cases hsel : Sel z (row i, lab i a)
  · have hst : stat G z (row i, lab i a) = 2 := by unfold stat; rw [ite_eq_left hsel]
    have hmv0 : L.moveSum (row i, lab i a) z = 0 := by
      unfold Layout.moveSum; rw [ite_eq_right fun c => c.2 hsel]
    rw [ite_eq_left hsel, hst, hmv0, add_zero]
    exact (hsel_term hsel).symm
  · rw [ite_eq_right hsel, zero_add]
    by_cases hf : lab i a ∈ free G z (row i)
    · have hst : stat G z (row i, lab i a) = 1 := by
        unfold stat; rw [ite_eq_right hsel, ite_eq_left hf]
      rw [hst]
      unfold Layout.moveSum
      rw [ite_eq_right fun c =>
        hsel (Finset.card_le_one.mp c.1.le (z (row i)) (self_free hl (row i)) (lab i a) hf)]
      rfl
    · have hst : stat G z (row i, lab i a) = 0 := by
        unfold stat; rw [ite_eq_right hsel, ite_eq_right hf]
      rw [hst]
      by_cases hm1 : (free G z (row i)).card = 1
      · have := hmv_term hm1 hsel
        rw [← this, hm1]
        rfl
      · unfold Layout.moveSum
        rw [ite_eq_right fun c => hm1 c.1, beq_ne hm1]
        rfl

end Realizes
end DegreeTwo.Entropy
