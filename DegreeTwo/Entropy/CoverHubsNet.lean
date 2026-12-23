module

public import DegreeTwo.Entropy.CoverInduct
public import DegreeTwo.Entropy.CoverStar

@[expose] public section

/-!
# The group of a hub: its roots, their scores and the net score of a star of type 2

`hub_score` removes the charges that a root of a hub does not carry. `centerNet_eq`: if a star
realizes the rows of a hub of type 2, with the centre, the wings and the spare as labels 0 to 3 of
row 0, then `centerNet` is the sum of `hubScore` over the fiber.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G}

/-- The rows of the group of the hub `A`. -/
def Layout.hubRows (L : Layout G) (A : R) : Finset R :=
  insert A ((L.dix A).image fun j => (L.d A j).1)

theorem Layout.Good.d_mem (hL : L.Good) {A : R} {j : ℕ} (hj : j ∈ L.dix A) :
    L.d A j ∈ donors G A := by
  rw [hL.donors_eq]; exact mem_image_of_mem _ hj

theorem Layout.Good.d_ne_row (hL : L.Good) {A : R} {j : ℕ} (hj : j ∈ L.dix A) : (L.d A j).1 ≠ A :=
  fun e => by
  obtain ⟨c, _, _, e1, _⟩ := exists_two_of_mem_donors (hL.d_mem hj)
  exact G.cross e1 e

theorem Layout.Good.d_root (_ : L.Good) {A : R} {j : ℕ} (hj : j ∈ L.dix A) : L.d A j ∈ L.roots A :=
  mem_union_right _ (mem_image_of_mem _ hj)

theorem Layout.hub_row {A : R} {v : Vertex R} (hv : v ∈ L.roots A) :
    v.1 ∈ L.hubRows A := by
  unfold Layout.roots at hv
  rw [mem_union] at hv
  rcases hv with hv | hv
  · have : v.1 = A := by
      split_ifs at hv
      · simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> rfl
      · rw [mem_singleton] at hv; rw [hv]; rfl
      · exact absurd hv (notMem_empty _)
    rw [this]; exact mem_insert_self _ _
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mem_insert_of_mem (mem_image_of_mem (fun j => (L.d A j).1) hj)

/-- The rows of the group are the star of each of its roots. -/
theorem Layout.Good.hub_star (hL : L.Good) {A : R} {v : Vertex R} (hv : v ∈ L.roots A) :
    L.hubRows A = insert v.1 (L.star v) := by
  have e : L.star v = (L.hubRows A).erase v.1 := by
    unfold Layout.star
    rw [(hL.hub_iff v A).mpr hv]
    rfl
  rw [e, insert_erase (Layout.hub_row hv)]

/-- The part of the score that `rootNet` computes. -/
def Layout.rn (L : Layout G) (z : Choice R) (v : Vertex R) : ℤ :=
  (if Sel z v then L.atomSum v z else 0) + L.moveSum v z -
    RR * (L.baseCh z v + L.twiceCh z v + L.edgeCh z v + L.dummyCh z v + L.triCh z v)

/-- A donor lies in a row of type 0, or it is a mutual wing of its row. -/
theorem Layout.Good.donor_row (hL : L.Good) {A : R} {j : ℕ} (hj : j ∈ L.dix A) :
    (¬ L.Mutual A j ∧ qtype G (L.d A j).1 = 0) ∨
      (L.Mutual A j ∧ ∃ p ∈ Layout.wings, L.Mutual (L.d A j).1 p.1 ∧
        L.d A j = L.lab (L.d A j).1 p.2) := by
  rcases hL.qtype_cases A with h | h2 | h3
  · rw [Layout.dix, ite_eq_right (by omega), ite_eq_right (by omega)] at hj; exact absurd hj
      (notMem_empty _)
  · have hj' := hj
    rw [L.dix_two h2, mem_insert, mem_singleton] at hj'
    obtain ⟨a, ha⟩ : ∃ a, (j, a) ∈ Layout.wings := by
      rcases hj' with rfl | rfl
      · exact ⟨1, by simp [Layout.wings]⟩
      · exact ⟨2, by simp [Layout.wings]⟩
    by_cases hm : L.Mutual A j
    · obtain ⟨p, hp, h1, h2, -⟩ := hL.mate A (j, a) ha hm
      exact .inr ⟨hm, p, hp, h1, h2⟩
    · exact .inl ⟨hm, hL.nonmutual A h2 (j, a) ha hm⟩
  · refine .inl ⟨fun hm => ?_, hL.three_zero A h3 j hj⟩
    have := hm.1; omega

theorem Layout.Good.hub_link (hL : L.Good) {A : R} {v : Vertex R} (hv : v ∈ L.roots A)
    (z : Choice R) : L.linkCh z v = 0 := by
  have hbr : (univ.filter fun B => qtype G B = 2 ∧ role G B = 1 ∧ L.br B = v) = ∅ :=
    filter_eq_empty_iff.mpr fun B _ ⟨h1, h2, h3⟩ => by
      have := (hL.bridge B h1 h2).2.2.2.1
      rw [h3, (hL.hub_iff v A).mpr hv] at this
      exact Option.some_ne_none _ this
  have key : (¬ (qtype G v.1 ≠ 0 ∧ v = L.lab v.1 3)) ∧
      ∀ p ∈ Layout.wings, ¬ (qtype G v.1 = 2 ∧ ¬ L.Mutual v.1 p.1 ∧ v = L.lab v.1 p.2) := by
    have core : ∀ B a, qtype G B ≠ 0 → v = L.lab B a → a ≠ 3 →
        (qtype G B = 2 → ∀ p ∈ Layout.wings, a = p.2 → L.Mutual B p.1) →
        (¬ (qtype G v.1 ≠ 0 ∧ v = L.lab v.1 3)) ∧
          ∀ p ∈ Layout.wings, ¬ (qtype G v.1 = 2 ∧ ¬ L.Mutual v.1 p.1 ∧ v = L.lab v.1 p.2) := by
      rintro B a - rfl h3 hw
      exact ⟨fun h => h3 (L.lab_cancel h.2), fun p hp h => h.2.1 (hw h.1 p hp (L.lab_cancel h.2.2))⟩
    have hv' := hv
    unfold Layout.roots at hv'
    rw [mem_union] at hv'
    rcases hv' with hv' | hv'
    · split_ifs at hv' with h3 h2
      · simp only [mem_insert, mem_singleton] at hv'
        rcases hv' with h | h | h
        · exact core A 0 (by omega) h (by decide) fun h2 => by omega
        · exact core A 1 (by omega) h (by decide) fun h2 => by omega
        · exact core A 2 (by omega) h (by decide) fun h2 => by omega
      · refine core A 0 (by omega) (mem_singleton.mp hv') (by decide) fun _ p hp e => ?_
        simp only [Layout.wings, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact absurd e (by decide)
      · exact absurd hv' (notMem_empty _)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hv'
      rcases hL.donor_row hj with ⟨-, h0⟩ | ⟨-, p, hp, hm, e⟩
      · exact ⟨fun h => h.1 h0, fun p _ h => by rw [h0] at h; exact absurd h.1 (by norm_num)⟩
      · refine core _ p.2 (by rw [hm.1]; norm_num) e ?_ fun _ q hq h => ?_
        · simp only [Layout.wings, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl <;> decide
        · simp only [Layout.wings, mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact hm
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact hm
  unfold Layout.linkCh
  rw [hbr, sum_empty, ite_eq_right key.1, sum_eq_zero fun p hp => ite_eq_right (key.2 p hp)]
  rfl

theorem Layout.Good.hub_score (hL : L.Good) {A : R} {v : Vertex R} (hv : v ∈ L.roots A)
    (z : Choice R) :
    L.score z v = L.rn z v - RR * L.ownCh z v := by
  have hbr : (univ.filter fun B => qtype G B = 2 ∧ role G B = 1 ∧ L.br B = v) = ∅ :=
    filter_eq_empty_iff.mpr fun B _ ⟨h1, h2, h3⟩ => by
      have := (hL.bridge B h1 h2).2.2.2.1
      rw [h3, (hL.hub_iff v A).mpr hv] at this
      exact Option.some_ne_none _ this
  unfold Layout.score Layout.rootCh Layout.rn
  rw [hbr, sum_empty, hL.hub_link hv]
  ring

theorem Layout.ownCh_zero {v : Vertex R} (hq : qtype G v.1 ≠ 0) (z : Choice R) : L.ownCh z v = 0 :=
  ite_eq_right hq

theorem Layout.Good.ownCh_donor (hL : L.Good) {A : R} {v : Vertex R} (hv : v ∈ donors G A)
    (hq : qtype G v.1 = 0) (z : Choice R) :
    L.ownCh z v = -(3 * pOnly (free G z v.1).card (stat G z v)) := by
  have e : (univ.filter fun a => ∃ A, (v.1, a) ∈ donors G A) = {v.2} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨B, hB⟩
      exact congrArg Prod.snd (hL.red.one_donor hq hB hv rfl rfl)
    · rintro rfl; exact ⟨A, hv⟩
  unfold Layout.ownCh
  rw [ite_eq_left hq, e, sum_singleton, ite_eq_left rfl]

/-! ## Masks with one or two bits -/

theorem pop_land_lor {m a M : ℕ} (ha : a < 16) (hM : tb M a = false) :
    pop (Nat.land m (Nat.lor (Nat.shiftLeft 1 a) M)) = bn (tb m a) + pop (Nat.land m M) := by
  rw [← pop_land_one ha, ← pop_lor_disjoint]
  · congr 1
    exact Nat.and_or_distrib_left m _ M
  · intro v _ ⟨h1, h2⟩
    rw [tb_land, Bool.and_eq_true, tb_shiftLeft_one, decide_eq_true_eq] at h1
    rw [tb_land, Bool.and_eq_true] at h2
    rw [← h1.2, hM] at h2
    exact Bool.noConfusion h2.2

theorem bn_sel {p : Prop} [Decidable p] {b : Bool} (h : b = true ↔ p) : bn b =
    if p then 1 else 0 := by
  rw [bn_eq]; exact if_congr h rfl rfl

/-! ## The status of labels that are blocked only from outside -/

section Star
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-- A label is dead exactly if a neighbour outside the star is selected. -/
theorem Realizes.dead_iff (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) (a : Label)
    (y : Choice ↥D) :
    tb S.P (4 * i + a.val) = false ↔ ∃ w, w.1 ∉ D ∧ G.adj (row i, lab i a) w ∧
      Sel (glue D x y) w := by
  rw [← Bool.not_eq_true, h.alive i hi a]
  push Not
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(r.1, x r), mem_compl.mp r.2, hr, ?_⟩
    unfold Sel
    rw [glue, dite_eq_right (mem_compl.mp r.2)]
  · rintro ⟨w, hw, e, hs⟩
    refine ⟨⟨w.1, mem_compl.mpr hw⟩, ?_⟩
    unfold Sel at hs
    rw [glue, dite_eq_right hw] at hs
    rw [hs]; exact e

/-- A label without neighbours in the star is blocked exactly if it is dead. -/
theorem Realizes.dead_eq (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) (a : Label)
    (hno : ∀ w, w.1 ∈ D → ¬ G.adj (row i, lab i a) w) {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    dead S (4 * i + a.val) = if stat G (glue D x y) (row i, lab i a) = 0 then 1 else 0 := by
  unfold dead
  refine bn_sel ?_
  rw [Bool.not_eq_true', h.dead_iff hi a y, stat_eq_zero (mem_fiber.mp hy)]
  constructor
  · rintro ⟨w, -, e, hs⟩; exact ⟨w, mem_nbrs.mpr e, hs⟩
  · rintro ⟨w, e, hs⟩; exact ⟨w, fun c => hno w c (mem_nbrs.mp e), mem_nbrs.mp e, hs⟩

/-- The bit of the deletion mask at a wing: it is hit by a neighbour other than its donor. -/
theorem Realizes.armHit_eq (h : Realizes G D x S row lab) (h0 : 0 < S.n) {j : ℕ} (hj : j < S.n)
    (a p : Label) {y : Choice ↥D}
    (hy : y ∈ fiber G D x) :
    armHit S a.val (4 * j + p.val) (h.enc y) =
      if ∃ w ∈ nbrs G (row 0, lab 0 a), w ≠ (row j, lab j p) ∧
          Sel (glue D x y) w then 1 else 0 := by
  have hn := h.n_le
  have hp := p.isLt
  unfold armHit
  refine bn_sel ?_
  rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  have hd := h.dead_iff h0 a y
  simp only [mul_zero, zero_add] at hd
  have hlt : diff (Nat.land (S.nb a.val) (h.enc y)) (Nat.shiftLeft 1 (4 * j + p.val)) < 2 ^ 16 :=
    diff_lt _ _ (by rw [land_eq]; exact Nat.and_lt_two_pow _ (h.enc_lt y))
  have hz : Nat.beq (diff (Nat.land (S.nb a.val) (h.enc y)) (Nat.shiftLeft 1 (4 * j + p.val))) 0 =
      false ↔
      ∃ u < 16, tb (S.nb a.val) u = true ∧ tb (h.enc y) u = true ∧ 4 * j + p.val ≠ u := by
    rw [beq_eq_op, beq_eq_false_iff_ne, ne_eq, mask_eq_zero_iff hlt]
    push Not
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [ne_eq, Bool.not_eq_false, tb_diff hu, tb_land, tb_shiftLeft_one]
    simp [and_assoc]
  rw [hd, hz]
  constructor
  · rintro (⟨w, hw, e, hs⟩ | ⟨u, hu, e1, e2, hne⟩)
    · exact ⟨w, mem_nbrs.mpr e, fun c => hw (by rw [c]; exact h.row_mem j hj), hs⟩
    · obtain ⟨k, hk, b, rfl, -, -, e⟩ := h.nb_decode h0 a hu (by simpa using e1)
      refine ⟨_, mem_nbrs.mpr e, fun c => hne ?_, (h.tb_enc_iff y hk b).mp e2⟩
      have hkj := h.row_inj k hk j hj (congrArg Prod.fst c)
      subst hkj
      rw [(lab k).injective (congrArg Prod.snd c)]
  · rintro ⟨w, hw, hne, hs⟩
    by_cases hw' : w.1 ∈ D
    · by_cases hal : tb S.P a.val = true
      · obtain ⟨k, hk, ek⟩ := h.row_surj hw'
        obtain ⟨b, hb⟩ : ∃ b, lab k b = w.2 := ⟨(lab k).symm w.2, Equiv.apply_symm_apply _ _⟩
        have hwe : w = (row k, lab k b) := Prod.ext ek.symm hb.symm
        have hbl := b.isLt
        rw [hwe] at hs hw hne
        have hsel := (h.tb_enc_iff y hk b).mpr hs
        refine .inr ⟨4 * k + b.val, by omega, ?_, hsel, fun c => hne ?_⟩
        · have := (h.tb_nb_iff h0 hk a b).mpr ⟨by simpa using hal, ?_, mem_nbrs.mp hw⟩
          · simpa using this
          · rw [h.alive k hk b]
            intro r hr
            have hsr : (row k, lab k b) = (row k, glue D x y (row k)) := Prod.ext rfl hs.symm
            refine (mem_fiber.mp hy) (row k) r.1 ?_
            rw [show glue D x y r.1 = x r by rw [glue, dite_eq_right (mem_compl.mp r.2)], ← hsr]
            exact hr
        · have hkj : k = j := by omega
          subst hkj
          rw [show b = p from Fin.ext (by omega)]
      · rw [Bool.not_eq_true] at hal
        obtain ⟨w', h1, h2, h3⟩ := hd.mp hal
        exact .inl ⟨w', h1, h2, h3⟩
    · exact .inl ⟨w, hw', mem_nbrs.mp hw, hs⟩

/-! ## The net score of a star of type 2 -/

theorem Layout.Good.hits_two (hL : L.Good) {A : R} (h2 : qtype G A = 2) (z : Choice R) :
    hitsOn G univ z A = (if Sel z (L.d A 1) then 1 else 0) + if Sel z (L.d A 2) then 1 else 0 := by
  unfold hitsOn
  rw [hL.donors_eq A, card_filter, sum_image fun i hi j hj e =>
    hL.d_row A i hi j hj (congrArg Prod.fst e), L.dix_two h2,
    sum_pair (by norm_num)]
  simp only [mem_univ, true_and]

theorem pFee_exchange : ∀ a < 2, ∀ b < 2, ∀ c < 2, ∀ d < 2, ∀ e < 2,
    pFee 0 (a + 2 * b + 4 * c + 8 * d + 16 * e) = pFee 0 (b + 2 * a + 4 * d + 8 * c + 16 * e) := by
      decide +kernel

/-- The place of a hub of type 2 in a star: row 0 is `A` with centre 0, wings 1, 2 and spare 3; the
wing `j` of the star is the wing `s j` of the layout and has the donor `p j` in row `j`. The wings
may be exchanged only for role 0. -/
structure Placed (L : Layout G) (A : R) (row : ℕ → R) (lab : ℕ → Equiv.Perm Label)
    (s1 s2 p1 p2 : Label) : Prop where
  two : qtype G A = 2
  order : (s1 = 1 ∧ s2 = 2) ∨ (role G A = 0 ∧ s1 = 2 ∧ s2 = 1)
  r0 : row 0 = A
  l0 : lab 0 0 = L.σ A 0
  l1 : lab 0 1 = L.σ A s1
  l2 : lab 0 2 = L.σ A s2
  l3 : lab 0 3 = L.σ A 3
  d1 : (row 1, lab 1 p1) = L.d A s1.val
  d2 : (row 2, lab 2 p2) = L.d A s2.val


theorem Placed.root0 {A : R} {s1 s2 p1 p2 : Label} (pl : Placed L A row lab s1 s2 p1 p2)
    (a s : Label) (e : lab 0 a = L.σ A s) :
    (row 0, lab 0 a) = L.lab A s := Prod.ext pl.r0 e

theorem Placed.dix1 {A : R} {s1 s2 p1 p2 : Label} (pl : Placed L A row lab s1 s2 p1 p2) :
    s1.val ∈ L.dix A := by
  rw [L.dix_two pl.two]; rcases pl.order with ⟨rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide

theorem Placed.dix2 {A : R} {s1 s2 p1 p2 : Label} (pl : Placed L A row lab s1 s2 p1 p2) :
    s2.val ∈ L.dix A := by
  rw [L.dix_two pl.two]; rcases pl.order with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> decide

/-- The part of the hub charge at the wing `j`. -/
def Layout.armAt (L : Layout G) (z : Choice R) (A : R) (j : ℕ) (a : Label) : ℤ :=
  if L.Mutual A j then L.mutAt z A j a else -L.wingAt z A j a

theorem Realizes.arm_eq (h : Realizes G D x S row lab) {A : R} (h2 : qtype G A = 2) (r0 : row 0 = A)
    (l0 : lab 0 0 = L.σ A 0)
    {k k' : ℕ} (hk : k < S.n) (hk' : k' < S.n) {a s p p' : Label} (hak : a.val = k)
      (hl : lab 0 a = L.σ A s)
    (hd : (row k, lab k p) = L.d A s.val) (hd' : (row k', lab k' p') = L.d A (3 - s.val))
    (hm : k ≤ role G A ↔ s.val ≤ role G A) {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    armCh (role G A) k (4 * k + p.val) (4 * k' + p'.val) (h.enc y) (h.freeMask y)
      (free G (glue D x y) A).card =
      L.armAt (glue D x y) A s.val s := by
  have h0 : 0 < S.n := by omega
  have t1 := h.pop4_freeMask hy hk
  have t2 := h.st_eq_stat hy hk p
  have t3 := h.st_eq_stat hy h0 a
  have t4 := h.st_eq_stat hy h0 0
  have t5 := h.pop4_freeMask hy h0
  have t6 := bn_sel (h.tb_enc_iff y hk' p')
  rw [mul_zero, zero_add] at t3 t4
  rw [hd] at t2
  rw [hd'] at t6
  rw [show row k = (L.d A s.val).1 from congrArg Prod.fst hd] at t1
  rw [show (row 0, lab 0 a) = L.lab A s from Prod.ext r0 hl, hak] at t3
  rw [show (row 0, lab 0 0) = L.lab A 0 from Prod.ext r0 l0] at t4
  rw [r0] at t5
  unfold armCh Layout.armAt Layout.Mutual
  by_cases hle : k ≤ role G A
  · rw [Nat.ble_eq_true_of_le hle, Bool.cond_true, ite_eq_left ⟨h2, hm.mp hle⟩, t1, t2, t3]
    rfl
  · have hb : Nat.ble k (role G A) = false := by
      rw [← Bool.not_eq_true]; exact fun c => hle (Nat.le_of_ble_eq_true c)
    rw [hb, Bool.cond_false, ite_eq_right fun c => hle (hm.mpr c.2)]
    unfold spoke Layout.wingAt
    have t4' : st (h.enc y) (h.freeMask y) 0 = _ := t4
    rw [t1, t2, t3, t4', t5, t6]

/-- The hub charge and the fee at an assignment, read off the star. `hsp`: the spare is blocked only
from outside; `hcyc`: the bits of the separate nine-cycle. -/
theorem centerCh_eq (hL : L.Good) (h : Realizes G D x S row lab) (hn : S.n = 3) {A : R}
    {s1 s2 p1 p2 : Label}
    (pl : Placed L A row lab s1 s2 p1 p2) (hsp : ∀ w, w.1 ∈ D → ¬ G.adj (L.lab A 3) w)
    {y : Choice ↥D} (hy : y ∈ fiber G D x)
    (hcyc : role G A = 1 → bn (tb (h.enc y) (8 + p2.val)) + 2 * dead S 2 + 4 * dead S 5 +
      8 * dead S 3 + 16 * dead S 7 =
      L.cycMask (glue D x y) A) :
    centerCh S (role G A) (4 + p1.val) (8 + p2.val) (h.enc y) (h.freeMask y) =
      L.hubCh (glue D x y) A + L.fee (glue D x y) A := by
  have h0 : 0 < S.n := by omega
  have h1 : 1 < S.n := by omega
  have h2' : 2 < S.n := by omega
  set z := glue D x y with hz
  have q2 := pl.two
  have b1 := bn_sel (h.tb_enc_iff y h1 p1)
  have b2 := bn_sel (h.tb_enc_iff y h2' p2)
  rw [pl.d1, mul_one] at b1
  rw [pl.d2, show 4 * 2 = 8 from rfl] at b2
  have t5 := h.pop4_freeMask hy h0
  rw [pl.r0] at t5
  have t3 := h.st_eq_stat hy h0 3
  rw [pl.root0 3 3 pl.l3, mul_zero, zero_add] at t3
  have a1 := h.armHit_eq h0 h1 1 p1 hy
  have a2 := h.armHit_eq h0 h2' 2 p2 hy
  rw [pl.root0 1 s1 pl.l1, pl.d1, mul_one] at a1
  rw [pl.root0 2 s2 pl.l2, pl.d2, show 4 * 2 = 8 from rfl] at a2
  have hd := h.dead_eq h0 3 (by rw [pl.root0 3 3 pl.l3]; exact hsp) hy
  rw [pl.root0 3 3 pl.l3, mul_zero, zero_add] at hd
  have hu := hL.hits_two q2 z
  have o3 : (1 ≤ role G A ↔ s1.val ≤ role G A) ∧ (2 ≤ role G A ↔ s2.val ≤ role G A) ∧
      3 - s1.val = s2.val ∧ 3 - s2.val = s1.val := by
    rcases pl.order with ⟨rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
    · exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩
    · rw [hr]; decide
  have m1 :=
    h.arm_eq q2 pl.r0 pl.l0 h1 h2' (a := 1) rfl pl.l1 pl.d1 (by rw [o3.2.2.1]; exact pl.d2) o3.1 hy
  have m2 :=
    h.arm_eq q2 pl.r0 pl.l0 h2' h1 (a := 2) rfl pl.l2 pl.d2
    (by rw [o3.2.2.2]; exact pl.d1) o3.2.1 hy
  rw [mul_one, show 4 * 2 = 8 from rfl] at m1 m2
  have hfee : pFee (role G A) (bn (tb (h.enc y) (4 + p1.val)) + 2 * bn (tb (h.enc y) (8 + p2.val)) +
      4 * armHit S 1 (4 + p1.val) (h.enc y) +
      8 * armHit S 2 (8 + p2.val) (h.enc y) + 16 * dead S 3) = L.fee z A := by
    have e1 : armHit S 1 (4 + p1.val) (h.enc y) = _ := a1
    have e2 : armHit S 2 (8 + p2.val) (h.enc y) = _ := a2
    have e3 : dead S 3 = _ := hd
    rw [b1, b2, e1, e2, e3]
    unfold Layout.fee Layout.feeMask
    simp only
    rw [ite_eq_right (show ¬ qtype G A = 3 by omega)]
    rcases pl.order with ⟨rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
    · rfl
    · rw [hr]
      refine pFee_exchange _ ?_ _ ?_ _ ?_ _ ?_ _ ?_ <;> split_ifs <;> norm_num
  have harms : L.armAt z A s1.val s1 + L.armAt z A s2.val s2 =
      ∑ p ∈ Layout.wings, if L.Mutual A p.1 then L.mutAt z A p.1 p.2 else -L.wingAt z
        A p.1 p.2 := by
    unfold Layout.wings
    rw [sum_pair (by decide)]
    rcases pl.order with ⟨rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hu' : (if Sel z (L.d A s1.val) then 1 else 0) + (if Sel z (L.d A s2.val) then 1 else 0) =
      hitsOn G univ z A := by
    rw [hu]
    rcases pl.order with ⟨rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hu2 : min 2 (hitsOn G univ z A) = hitsOn G univ z A := by
    rw [hu]; split_ifs <;> rfl
  have hc : cond (Nat.beq (role G A) 1)
      (pCyc (bn (tb (h.enc y) (8 + p2.val)) + 2 * dead S 2 + 4 * dead S 5 + 8 * dead S 3 +
      16 * dead S 7)) 0 =
      if qtype G A = 2 ∧ role G A = 1 then pCyc (L.cycMask z A) else 0 := by
    by_cases hr : role G A = 1
    · rw [hcyc hr, ite_eq_left ⟨q2, hr⟩, hr]; rfl
    · rw [ite_eq_right fun c => hr c.2, beq_ne hr]; rfl
  unfold centerCh
  simp only [force_eq]
  rw [hfee, hc, t5, m1, m2, b1, b2, hu']
  unfold Layout.hubCh
  rw [ite_eq_left q2, ← harms]
  unfold Layout.extraAt
  rw [hu2]
  have t3' : st (h.enc y) (h.freeMask y) 3 = _ := t3
  rw [t3']
  ring

/-- What `rootNet` computes at a root of a hub. -/
theorem Realizes.rootNet_hub (hL : L.Good) (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    {A : R} (hD : D = L.hubRows A)
    {i : ℕ} (hi : i < S.n) (a : Label) (hv : (row i, lab i a) ∈ L.roots A)
    {hh : Hits} (hH : h.HitsMatch i hh) {sl : List (ℕ × ℕ)} (hS : h.SlotsMatch L i a sl) :
    rootNet atomQ S S.fills (4 * i + a.val) hh sl = ∑ y ∈ fiber G D x,
      L.rn (glue D x y) (row i, lab i a) :=
  h.rootNet_eq hL hx hi a (hD.trans (hL.hub_star hv)) hH hS

theorem Layout.Good.hub_pad (hL : L.Good) {A : R} {v : Vertex R} (hv : v ∈ L.roots A) :
    L.pad v = ∅ :=
  hL.pad_hub v (by rw [(hL.hub_iff v A).mpr hv]; exact Option.some_ne_none _)

theorem Layout.Good.quiet_iff (hL : L.Good) {A : R} {v : Vertex R} (hv : v ∈ L.roots A) :
    L.Quiet v ↔ qtype G A = 3 := by
  unfold Layout.Quiet
  rw [(hL.hub_iff v A).mpr hv]
  exact ⟨fun ⟨B, e, q⟩ => by rw [Option.some.inj e]; exact q, fun q => ⟨A, rfl, q⟩⟩

/-- The balancing charge at the own donor. -/
theorem Realizes.ownNet_eq (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    (hL : L.Good) {A : R}
    {i : ℕ} (hi : i < S.n) (p : Label) (hv : (row i, lab i p) ∈ donors G A)
      (hq : qtype G (row i) = 0) :
    ownNet S.fills i (4 * i + p.val) = ∑ y ∈ fiber G D x,
      -(RR * L.ownCh (glue D x y) (row i, lab i p)) := by
  unfold ownNet
  rw [← h.sum_fiber_eq_sumF hx (fun z => pOnly (free G z (row i)).card (stat G z (row i, lab i p)))
    _ fun y hy => by
    rw [h.pop4_freeMask hy hi, h.st_eq_stat hy hi p], mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hL.ownCh_donor hv hq]
  ring

/-- The state of the row of the donor `d A j` as the checker computes it: `m` describes the donors
of a mutual wing. -/
def DonorHits (h : Realizes G D x S row lab) (A : R) (i : ℕ) (m : ℕ × ℕ) : Prop :=
  i ≤ role G A → h.HitsMatch i (some (m.1, Nat.lor (Nat.shiftLeft 1 i) m.2))

theorem Realizes.donorRoot_eq (hL : L.Good) (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    (hn : S.n = 3) {A : R}
    (hD : D = L.hubRows A) (h2 : qtype G A = 2) (r0 : row 0 = A) {i : ℕ} (hi : i = 1 ∨ i = 2)
      {p s : Label} (hs : s.val ∈ L.dix A)
    (hd : (row i, lab i p) = L.d A s.val) (hm : i ≤ role G A ↔ s.val ≤ role G A) {m : ℕ × ℕ}
      (hH : DonorHits h A i m) :
    donorRoot atomQ S S.fills (role G A) i (4 * i + p.val) m = ∑ y ∈ fiber G D x,
      L.score (glue D x y) (L.d A s.val) := by
  have hi3 : i < S.n := by omega
  have hv : (row i, lab i p) ∈ L.roots A := by rw [hd]; exact hL.d_root hs
  have hdon : (row i, lab i p) ∈ donors G A := by rw [hd]; exact hL.d_mem hs
  have hsl : h.SlotsMatch L i p (slots S (4 * i + p.val) true 0 0) :=
    Realizes.slotsMatch_donor h hn hi p (by rw [hL.quiet_iff hv]; omega) (hL.hub_pad hv)
      (by rw [r0]; exact hdon)
  unfold donorRoot
  rw [← hd]
  have hrow := hL.donor_row hs
  rw [← hd] at hrow
  by_cases hle : i ≤ role G A
  · rw [Nat.ble_eq_true_of_le hle, Bool.cond_true, h.rootNet_hub hL hx hD hi3 p hv (hH hle) hsl]
    refine sum_congr rfl fun y _ => ?_
    have hq : qtype G (row i) ≠ 0 := (hH hle).1
    rw [hL.hub_score hv, Layout.ownCh_zero (v := (row i, lab i p)) hq, mul_zero, sub_zero]
  · have hb : Nat.ble i (role G A) = false := by
      rw [← Bool.not_eq_true]; exact fun c => hle (Nat.le_of_ble_eq_true c)
    have hq : qtype G (row i) = 0 := by
      rcases hrow with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (hm.mpr h.2) hle
    rw [hb, Bool.cond_false, h.rootNet_hub hL hx hD hi3 p hv (hh := none) hq hsl,
      h.ownNet_eq hx hL hi3 p hdon hq, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hL.hub_score hv]; ring

theorem Placed.sum_roots (hL : L.Good) {A : R} {s1 s2 p1 p2 : Label}
    (pl : Placed L A row lab s1 s2 p1 p2) (f : Vertex R → ℤ) :
    ∑ v ∈ L.roots A, f v = f (L.lab A 0) + (f (L.d A s1.val) + f (L.d A s2.val)) := by
  have q2 := pl.two
  have m1 : (1 : ℕ) ∈ L.dix A := by simp [L.dix_two q2]
  have m2 : (2 : ℕ) ∈ L.dix A := by simp [L.dix_two q2]
  have n0 : ∀ j ∈ L.dix A, L.lab A 0 ≠ L.d A j := fun j hj e =>
    hL.d_ne_row hj (congrArg Prod.fst e).symm
  have e : L.roots A = {L.lab A 0, L.d A 1, L.d A 2} := by
    unfold Layout.roots
    rw [ite_eq_right (show ¬ qtype G A = 3 by omega), ite_eq_left q2, L.dix_two q2, image_insert,
      image_singleton]
    rfl
  have h12 : L.d A 1 ≠ L.d A 2 := fun c =>
    absurd (hL.d_row A 1 m1 2 m2 (congrArg Prod.fst c)) (by norm_num)
  have base : ∑ v ∈ L.roots A, f v = f (L.lab A 0) + (f (L.d A 1) + f (L.d A 2)) := by
    rw [e, sum_insert, sum_pair h12]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨n0 1 m1, n0 2 m2⟩
  rw [base]
  rcases pl.order with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rfl
  · exact congrArg (f (L.lab A 0) + ·) (add_comm _ _)

theorem centerNet_eq (hL : L.Good) (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    (hn : S.n = 3) {A : R}
    (hD : D = L.hubRows A) {s1 s2 p1 p2 : Label} (pl : Placed L A row lab s1 s2 p1 p2)
    (hsp : ∀ w, w.1 ∈ D → ¬ G.adj (L.lab A 3) w)
    (hcyc : role G A = 1 → ∀ y ∈ fiber G D x, bn (tb (h.enc y) (8 + p2.val)) + 2 * dead S 2 +
      4 * dead S 5 + 8 * dead S 3 +
      16 * dead S 7 = L.cycMask (glue D x y) A)
    {m1 m2 : ℕ × ℕ} (hH1 : DonorHits h A 1 m1) (hH2 : DonorHits h A 2 m2) :
    centerNet atomQ S S.fills (role G A) (4 + p1.val) (8 + p2.val) m1 m2 = ∑ y ∈ fiber G D x,
      L.hubScore (glue D x y) A := by
  have h0 : 0 < S.n := by omega
  have h1 : 1 < S.n := by omega
  have h2' : 2 < S.n := by omega
  have q2 := pl.two
  have hp1 := p1.isLt
  have hp2 := p2.isLt
  have o3 : (1 ≤ role G A ↔ s1.val ≤ role G A) ∧ (2 ≤ role G A ↔ s2.val ≤ role G A) := by
    rcases pl.order with ⟨rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [hr]; decide
  have hv : (row 0, lab 0 0) ∈ L.roots A := by
    rw [pl.root0 0 0 pl.l0]
    unfold Layout.roots
    rw [ite_eq_right (by omega), ite_eq_left q2]
    exact mem_union_left _ (mem_singleton_self _)
  have hcross : (L.d A s1.val).1 ≠ (L.d A s2.val).1 := fun e => by
    have := hL.d_row A _ pl.dix1 _ pl.dix2 e
    rcases pl.order with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact absurd this (by decide)
  have hadj : ∀ s : Label, s.val ∈ L.dix A → G.adj (L.lab A 0) (L.d A s.val) := fun s hs =>
    G.symm ((hL.d_two A q2 _ hs 0).mpr (.inl rfl))
  have hone : ∀ j, j = 1 ∨ j = 2 → ∀ w1 w2, G.adj (row 0, lab 0 0) w1 → G.adj (row 0, lab 0 0) w2 →
      w1.1 = row j → w2.1 = row j → w1 = w2 := by
    intro j _ w1 w2 e1 e2 r1 r2
    rw [pl.root0 0 0 pl.l0] at e1 e2
    have hne : L.d A s1.val ≠ L.d A s2.val := fun e => hcross (congrArg Prod.fst e)
    rcases nbr_cases G (hadj s1 pl.dix1) (hadj s2 pl.dix2) hne e1 with e | e <;>
      rcases nbr_cases G (hadj s1 pl.dix1) (hadj s2 pl.dix2) hne e2 with e' | e'
    · rw [e, e']
    · exact absurd (by rw [← e, ← e', r1, r2]) hcross
    · exact absurd (by rw [← e, ← e', r1, r2]) hcross
    · rw [e, e']
  have hHc :
      h.HitsMatch 0
      (some (0, Nat.lor (Nat.shiftLeft 1 (4 + p1.val)) (Nat.shiftLeft 1 (8 + p2.val)))) := by
    refine ⟨by rw [pl.r0]; omega, fun y _ => ?_⟩
    have b1 := bn_sel (h.tb_enc_iff y h1 p1)
    have b2 := bn_sel (h.tb_enc_iff y h2' p2)
    rw [pl.d1, mul_one] at b1
    rw [pl.d2, show 4 * 2 = 8 from rfl] at b2
    rw [zero_add,
      pop_land_lor (by omega) (by rw [tb_shiftLeft_one]; exact decide_eq_false (by omega)),
      pop_land_one (by omega), b1, b2,
      pl.r0, hL.hits_two q2]
    congr 1
    rcases pl.order with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hr0 := h.rootNet_hub hL hx hD h0 0 hv hHc
    (Realizes.slotsMatch_one hL h hn 0 (hD.trans (hL.hub_star hv))
      (by rw [hL.quiet_iff hv]; omega) hone)
  have hr1 := h.donorRoot_eq hL hx hn hD q2 pl.r0 (.inl rfl) pl.dix1 pl.d1 o3.1 hH1
  have hr2 := h.donorRoot_eq hL hx hn hD q2 pl.r0 (.inr rfl) pl.dix2 pl.d2 o3.2 hH2
  have hch :=
    h.sum_fiber_eq_sumF hx (fun z => L.hubCh z A + L.fee z A)
    (centerCh S (role G A) (4 + p1.val) (8 + p2.val))
    fun y hy => (centerCh_eq hL h hn pl hsp hy fun hr => hcyc hr y hy).symm
  have e0 : rootNet atomQ S S.fills 0
      (some (0, Nat.lor (Nat.shiftLeft 1 (4 + p1.val)) (Nat.shiftLeft 1 (8 + p2.val))))
      (slots S 0 false 1 2) = _ := hr0
  have e1 : donorRoot atomQ S S.fills (role G A) 1 (4 + p1.val) m1 = _ := hr1
  have e2 : donorRoot atomQ S S.fills (role G A) 2 (8 + p2.val) m2 = _ := hr2
  unfold centerNet
  rw [e0, e1, e2, ← hch, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hs := pl.sum_roots hL (L.score (glue D x y))
  have hc0 : L.score (glue D x y) (L.lab A 0) = L.rn (glue D x y) (row 0, lab 0 0) := by
    rw [← pl.root0 0 0 pl.l0, hL.hub_score hv,
      Layout.ownCh_zero (by show qtype G (row 0) ≠ 0; rw [pl.r0]; omega), mul_zero, sub_zero]
  unfold Layout.hubScore
  rw [hs, hc0]
  ring

end Star
end DegreeTwo.Entropy
