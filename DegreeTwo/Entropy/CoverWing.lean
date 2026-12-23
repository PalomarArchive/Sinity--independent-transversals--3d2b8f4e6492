module

public import DegreeTwo.Entropy.CoverSpare

@[expose] public section

/-!
# The finite inequality for a nonmutual wing

The wing `j` of a row `A` of type 2 has its donor `d` in a row of type 0 of its star, and the other
donor `o` lies outside the star. The centre survives exactly if `o` is not selected. So the kernel
check can read off the star the donor, the centre and the state of `o`, and `one_wing` follows from
`checkWing`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-- What a passed check of a wing says, for the donor `w` and the centre `c` that it reads off the
star. -/
theorem checkWing_spec {f : ℕ → ℤ} {S : Star} {fl : List (ℕ × ℕ)} {v j w c ro : ℕ}
    (h : checkWing f S fl v j = true) (hro : ro ≤ 1)
    (hw : firstIn (S.nb v) j = w) (hc : firstIn (diff (S.nb w) (Nat.shiftLeft 1 v)) 0 = c)
      (hcond : wingCond S v w c j = true) :
    okNet 1 fl
      (rootNet f S fl v (some (bn (Nat.beq c 16), Nat.shiftLeft 1 w)) (slots S v false 1 2) -
      wingNet fl v w c j ro)
      = true := by
  unfold checkWing at h
  simp only [force_eq, forceI_eq, hw, hc, hcond, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at h
  interval_cases ro
  · exact h.1
  · exact h.2

theorem all12_of {f : ℕ → Bool} (h : ∀ i < 3, ∀ a : Label, f (4 * i + a.val) = true) :
    all12 f = true := by
  rw [all12_iff]
  intro u hu
  have := h (u / 4) (by omega) ⟨u % 4, Nat.mod_lt _ (by norm_num)⟩
  simp only at this
  rwa [show 4 * (u / 4) + u % 4 = u by omega] at this

/-- The donor and the wings of a row of type 2, for a wing `p`. -/
structure WingAt (L : Layout G) (A : R) (p : ℕ × Label) (k : Label) : Prop where
  d_mem : L.d A p.1 ∈ donors G A
  o_mem : L.d A (3 - p.1) ∈ donors G A
  ne : L.d A p.1 ≠ L.d A (3 - p.1)
  d_adj : ∀ a, G.adj (L.d A p.1) (L.lab A a) ↔ a = 0 ∨ a = p.2
  o_adj : ∀ a, G.adj (L.d A (3 - p.1)) (L.lab A a) ↔ a = 0 ∨ a = k
  p0 : p.2 ≠ 0
  pk : p.2 ≠ k
  k0 : k ≠ 0
  only : ∀ u ∈ donors G A, u = L.d A p.1 ∨ u = L.d A (3 - p.1)

theorem Layout.Good.wingAt (hL : L.Good) {A : R} (h2 : qtype G A = 2) {p : ℕ × Label}
    (hp : p ∈ Layout.wings) :
    ∃ k : Label, WingAt L A p k := by
  obtain ⟨d1, d2⟩ := hL.d_two' h2
  have i1 : 1 ∈ L.dix A := by simp [L.dix_two h2]
  have i2 : 2 ∈ L.dix A := by simp [L.dix_two h2]
  have m1 := hL.mem_donors_iff.mpr ⟨1, i1, rfl⟩
  have m2 := hL.mem_donors_iff.mpr ⟨2, i2, rfl⟩
  have e1 : ∀ a : Label, a.val = 1 ↔ a = 1 := by decide
  have e2 : ∀ a : Label, a.val = 2 ↔ a = 2 := by decide
  simp only [e1] at d1
  simp only [e2] at d2
  rcases Layout.wings_cases hp with rfl | rfl
  · exact ⟨2, m1, m2, hL.d_ne i1 i2 (by decide), d1, d2, by decide, by decide, by
      decide, fun u hu => (hL.donors_two h2).mp hu⟩
  · exact ⟨1, m2, m1, hL.d_ne i2 i1 (by decide), d2, d1, by decide, by decide, by
      decide, fun u hu => ((hL.donors_two h2).mp hu).symm⟩

/-- The score of a nonmutual wing. -/
theorem Layout.Good.score_wing (hL : L.Good) {A : R} (h2 : qtype G A = 2) {p : ℕ × Label}
    (hp : p ∈ Layout.wings)
    (hm : ¬ L.Mutual A p.1) (z : Choice R) : L.score z (L.lab A p.2) =
    ((if Sel z (L.lab A p.2) then L.atomSum (L.lab A p.2) z else 0) + L.moveSum (L.lab A p.2) z -
      RR * (L.baseCh z (L.lab A p.2) + L.twiceCh z (L.lab A p.2) + L.edgeCh z (L.lab A p.2) +
        L.dummyCh z (L.lab A p.2) +
        L.triCh z (L.lab A p.2))) - RR * L.wingAt z A p.1 p.2 := by
  have hq : qtype G A ≠ 0 := by omega
  have e : (univ.filter fun B => qtype G B = 2 ∧ role G B = 1 ∧ L.br B = L.lab A p.2) = ∅ :=
    filter_eq_empty_iff.mpr fun B _ ⟨h1, h2, h3⟩ =>
      hq (by have := (hL.bridge B h1 h2).2.2.1; rwa [h3] at this)
  have h3 : p.2 ≠ 3 := by rcases Layout.wings_cases hp with rfl | rfl <;> decide
  have e2 : L.linkCh z (L.lab A p.2) = L.wingAt z A p.1 p.2 := by
    unfold Layout.linkCh
    rw [e, sum_empty, add_zero, ite_eq_right (fun c => h3 (L.lab_cancel c.2)), zero_add,
      sum_eq_single p]
    · exact ite_eq_left ⟨h2, hm, rfl⟩
    · intro q hq' hne
      refine ite_eq_right fun c => hne ?_
      have := L.lab_cancel c.2.2
      rcases Layout.wings_cases hp with rfl | rfl <;> rcases Layout.wings_cases hq' with rfl | rfl
      · rfl
      · exact absurd this (by decide)
      · exact absurd this (by decide)
      · rfl
    · exact fun c => absurd hp c
  have e3 : L.ownCh z (L.lab A p.2) = 0 := ite_eq_right hq
  unfold Layout.score Layout.rootCh
  rw [e, sum_empty, e2, e3]
  ring

section Star
variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

/-- What the check reads off the star of a wing: `a` is the wing, `b` the donor in row `i`, `c` the
centre. -/
structure WingStar (S : Star) (a : Label) (i : ℕ) (b c : Label) (sel : Bool) : Prop where
  donor : firstIn (S.nb a.val) i = 4 * i + b.val
  center : firstIn (diff (S.nb (4 * i + b.val)) (Nat.shiftLeft 1 a.val)) 0 = cond sel 16 c.val
  cond : wingCond S a.val (4 * i + b.val) (cond sel 16 c.val) i = true
  dead : sel = true → tb S.P c.val = false

theorem Realizes.wingStar (h : Realizes G D x S row lab) (hn : S.n = 3)
    {p : ℕ × Label} {k : Label}
    (hW : WingAt L (row 0) p k) {a b : Label} {i : ℕ} (hi : i < 3) (hi0 : i ≠ 0)
      (ha : (row 0, lab 0 a) = L.lab (row 0) p.2)
    (hb : (row i, lab i b) = L.d (row 0) p.1) (hone : ∀ w1 w2, G.adj (row 0, lab 0 a) w1 →
      G.adj (row 0, lab 0 a) w2 → w1.1 = w2.1 → w1 = w2)
    (hin : ∀ w, G.adj (row 0, lab 0 a) w → w.1 ∈ D) (hq : qtype G (row i) = 0)
      (ho : (L.d (row 0) (3 - p.1)).1 ∉ D) (y : Choice ↥D) :
    WingStar S a i b (place L row lab 0) (decide (Sel (glue D x y) (L.d (row 0) (3 - p.1)))) := by
  have h0 : 0 < S.n := by omega
  have hiS : i < S.n := by omega
  have ha4 := a.isLt
  have hb4 := b.isLt
  set q := place L row lab with hqd
  set c := q 0 with hc
  have hc4 := c.isLt
  set d := L.d (row 0) p.1 with hd
  set o := L.d (row 0) (3 - p.1) with hod
  have lp : ∀ k, (row 0, lab 0 (q k)) = L.lab (row 0) k := fun k => lab_place k
  have qa : q p.2 = a := (lab 0).injective (congrArg Prod.snd ((lp p.2).trans ha.symm))
  have ca : c ≠ a := fun e => hW.p0 (q.injective (qa.trans e.symm))
  have ea : G.adj (row 0, lab 0 a) d := by rw [ha]; exact G.symm ((hW.d_adj _).mpr (.inr rfl))
  have ec : G.adj (row 0, lab 0 c) d := by rw [lp]; exact G.symm ((hW.d_adj _).mpr (.inl rfl))
  -- the neighbours of the donor
  have nd : ∀ w, G.adj d w → w = (row 0, lab 0 c) ∨ w = (row 0, lab 0 a) := fun w e =>
    nbr_cases G (G.symm ec) (G.symm ea) (fun e => ca ((lab 0).injective (congrArg Prod.snd e))) e
  have Pa : tb S.P a.val = true := h.alive_of h0 y fun w e hw => absurd (hin w e) hw
  have Pb : tb S.P (4 * i + b.val) = true := (h.alive i hiS b).mpr fun r e => by
    rw [hb] at e
    rcases nd _ e with c | c <;>
      exact mem_compl.mp r.2
        (by rw [show r.1 = row 0 from congrArg Prod.fst c]; exact h.row_mem 0 h0)
  have Pc : tb S.P c.val = !decide (Sel (glue D x y) o) := by
    have eo : G.adj (row 0, lab 0 c) o := by rw [lp]; exact G.symm ((hW.o_adj _).mpr (.inl rfl))
    by_cases s : Sel (glue D x y) o
    · rw [h.dead_of h0 ho eo s, decide_eq_true s]; rfl
    · rw [decide_eq_false s]
      refine h.alive_of h0 y fun w e hw => ?_
      rcases nbr_cases G ec eo hW.ne e with rfl | rfl
      · exact absurd (by rw [← hb]; exact h.row_mem i hiS) hw
      · exact s
  -- the bits of the donor
  have bits : ∀ u < 16, tb (S.nb (4 * i + b.val)) u =
      (decide (a.val = u) || (decide (c.val = u) && tb S.P c.val)) := by
    intro u hu
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro e
      obtain ⟨j, hj, l, rfl, -, p2, e'⟩ := h.nb_decode hiS b hu e
      rw [hb] at e'
      rcases nd _ e' with w | w
      · obtain rfl := h.row_inj j hj 0 h0 (congrArg Prod.fst w)
        obtain rfl := (lab 0).injective (congrArg Prod.snd w)
        exact .inr ⟨by omega, by simpa using p2⟩
      · obtain rfl := h.row_inj j hj 0 h0 (congrArg Prod.fst w)
        obtain rfl := (lab 0).injective (congrArg Prod.snd w)
        exact .inl (by omega)
    · rintro (rfl | ⟨rfl, e⟩)
      · have := (h.tb_nb_iff hiS h0 b a).mpr ⟨Pb, by simpa using Pa, by rw [hb]; exact G.symm ea⟩
        simpa using this
      · have := (h.tb_nb_iff hiS h0 b c).mpr ⟨Pb, by simpa using e, by rw [hb]; exact G.symm ec⟩
        simpa using this
  have hN : S.nb (4 * i + b.val) = cond (decide (Sel (glue D x y) o)) (Nat.shiftLeft 1 a.val)
      (Nat.lor (Nat.shiftLeft 1 a.val) (Nat.shiftLeft 1 c.val)) := by
    have sh : ∀ l : Label, Nat.shiftLeft 1 l.val < 2 ^ 16 := by decide
    refine tb_ext (n := 16) (nb_lt S _) ?_ fun u hu => ?_
    · cases decide (Sel (glue D x y) o)
      · exact Nat.or_lt_two_pow (sh a) (sh c)
      · exact sh a
    · rw [bits u hu, Pc]
      cases decide (Sel (glue D x y) o)
      · simp only [Bool.cond_false, tb_lor, tb_shiftLeft_one, Bool.not_false, Bool.and_true]
      · simp only [Bool.cond_true, tb_shiftLeft_one, Bool.not_true, Bool.and_false, Bool.or_false]
  have hdn : firstIn (S.nb a.val) i = 4 * i + b.val := by
    have key := fun l : Label => h.tb_nb_iff h0 hiS a l
    simp only [mul_zero, zero_add] at key
    refine firstIn_eq_some ((key b).mpr ⟨Pa, Pb, by rw [hb]; exact ea⟩) fun l hl => ?_
    have e := ((key l).mp hl).2.2
    have := hone _ (row i, lab i b) e (by rw [hb]; exact ea) rfl
    exact (lab i).injective (congrArg Prod.snd this)
  have hcn : firstIn (diff (S.nb (4 * i + b.val)) (Nat.shiftLeft 1 a.val)) 0 =
      cond (decide (Sel (glue D x y) o)) 16 c.val := by
    have tbd : ∀ l : Label, tb (diff (S.nb (4 * i + b.val)) (Nat.shiftLeft 1 a.val))
        (4 * 0 + l.val) =
        (decide (c = l) && tb S.P c.val) := by
      intro l
      have hl := l.isLt
      rw [mul_zero, zero_add, tb_diff (by omega), bits _ (by omega), tb_shiftLeft_one]
      by_cases e1 : a = l
      · subst e1; simp [ca]
      · have : a.val ≠ l.val := fun e => e1 (Fin.ext e)
        simp [this, Fin.ext_iff]
    cases s : decide (Sel (glue D x y) o)
    · rw [s] at Pc
      have := firstIn_eq_some (j := 0) (a := c) (by rw [tbd, Pc]; simp) fun l hl => by
        rw [tbd, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.symm
      simpa using this
    · rw [s] at Pc
      exact firstIn_eq_16 fun l => by rw [tbd, Pc]; simp
  refine ⟨hdn, hcn, ?_, fun s => by rw [Pc, s]; rfl⟩
  have t1 : tb (S.nb a.val) (4 * i + b.val) = true := by
    have := (h.tb_nb_iff h0 hiS a b).mpr ⟨by simpa using Pa, Pb, by rw [hb]; exact ea⟩
    simpa using this
  have t2 : Nat.beq ((4 * i + b.val) / 4) i = true := by
    rw [show (4 * i + b.val) / 4 = i by omega]; exact Nat.beq_refl i
  have t3 : clear S i = true := h.clear_of_zero hn hi hq
  have t4 : all12 (fun l => Nat.beq l (4 * i + b.val) || Nat.ble (pop4 (nib (S.nb l) 0)) 1) =
      true := by
    refine all12_of fun j hj l => ?_
    by_cases e : (row j, lab j l) ∈ donors G (row 0)
    · rcases hW.only _ e with e' | e'
      · replace e' := e'.trans hb.symm
        obtain rfl := h.row_inj j (by omega) i hiS (congrArg Prod.fst e')
        obtain rfl := (lab j).injective (congrArg Prod.snd e')
        rw [Nat.beq_refl]; rfl
      · exact absurd
          (show o.1 ∈ D from (congrArg Prod.fst e' : row j = o.1) ▸ h.row_mem j (by omega)) ho
    · rw [Nat.ble_eq_true_of_le (h.pop_row_le h0 (by omega) l e), Bool.or_true]
  unfold wingCond
  rw [t1, t2, t3, t4, hN]
  cases s : decide (Sel (glue D x y) o)
  · simp only [Bool.cond_false, Bool.true_and, Bool.and_true, Nat.beq_refl]
    rw [beq_ne (show c.val ≠ 16 by omega), beq_ne (fun e => ca (Fin.ext e)),
      show Nat.blt c.val 4 = true from Nat.ble_eq_true_of_le hc4]
    rfl
  · have hP : pop4 (nib S.P 0) ≤ 2 := by
      have z0 : tb S.P (q 0).val = false := by rw [← hc, Pc, s]; rfl
      have zk : tb S.P (q k).val = false :=
        h.dead_of h0 ho (by rw [lp]; exact G.symm ((hW.o_adj _).mpr (.inr rfl)))
        (of_decide_eq_true s)
      have b1 : ∀ b, bn b ≤ 1 := by decide
      have := survivors_eq (L := L) (row := row) (lab := lab) (S := S)
      rw [← hqd] at this
      have hk0 := hW.k0
      rw [z0] at this
      have b2 := b1 (tb S.P (q 1).val)
      have b3 := b1 (tb S.P (q 2).val)
      have b4 := b1 (tb S.P (q 3).val)
      have bf : bn false = 0 := rfl
      fin_cases k
      · exact absurd rfl hk0
      · simp only [Fin.mk_one] at zk; rw [zk] at this; omega
      · simp only [Fin.reduceFinMk] at zk; rw [zk] at this; omega
      · simp only [Fin.reduceFinMk] at zk; rw [zk] at this; omega
    simp only [Bool.cond_true, Bool.true_and, Bool.and_true, Nat.beq_refl]
    exact Nat.ble_eq_true_of_le hP

end Star

theorem Layout.Good.hits_wing (hL : L.Good) {A : R} (h2 : qtype G A = 2) {p : ℕ × Label}
    (hp : p ∈ Layout.wings) (z : Choice R) :
    hitsOn G univ z A = bn (decide (Sel z (L.d A (3 - p.1)))) +
      bn (decide (Sel z (L.d A p.1))) := by
  rw [hL.hits_sum, L.dix_two h2, sum_pair (by decide)]
  rcases Layout.wings_cases hp with rfl | rfl
  · exact Nat.add_comm _ _
  · rfl

/-- The inequality for a nonmutual wing. -/
theorem one_wing (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R} (h2 : qtype G A = 2)
    {p : ℕ × Label}
    (hp : p ∈ Layout.wings) (hm : ¬ L.Mutual A p.1) (hv : L.hub (L.lab A p.2) = none) :
    GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x (L.lab A p.2) := by
  have hq : qtype G A ≠ 0 := by omega
  have main :=
    sum_legal_le_of_fiber (G := G) (D := insert (L.lab A p.2).1 (L.star (L.lab A p.2))) (d := 1)
    (f := fun z => L.score z (L.lab A p.2)) fun x hne => by
    obtain ⟨y0, hy0⟩ := hne
    have hx := outLegal_of_mem_fiber hy0
    obtain ⟨S, a, row, lab, hn, h, ev, hck⟩ := exists_star hC hL hv x ⟨y0, hy0⟩
    obtain rfl : A = row 0 := congrArg Prod.fst ev
    have h0 : 0 < S.n := by omega
    obtain ⟨k, hW⟩ := hL.wingAt h2 hp
    have hin : ∀ w, G.adj (row 0, lab 0 a) w →
        w.1 ∈ insert (L.lab (row 0) p.2).1 (L.star (L.lab (row 0) p.2)) := fun w e =>
      mem_insert_of_mem (hL.adj_star (by rw [ev]; exact e))
    have ho : (L.d (row 0) (3 - p.1)).1 ∉ insert (L.lab (row 0) p.2).1
        (L.star (L.lab (row 0) p.2)) := fun c => by
      rcases mem_insert.mp c with c | c
      · exact G.cross ((hW.o_adj 0).mpr (.inl rfl)) c
      · refine hL.donor_not_star hv hW.o_mem (fun e => ?_) c
        rcases (hW.o_adj _).mp e with e | e
        · exact hW.p0 e
        · exact hW.pk e
    have ed : G.adj (row 0, lab 0 a) (L.d (row 0) p.1) := by
      rw [← ev]; exact G.symm ((hW.d_adj _).mpr (.inr rfl))
    obtain ⟨i, hi, ei⟩ := h.row_surj (hin _ ed)
    have hi0 : i ≠ 0 := fun e => by
      rw [e] at ei; exact G.cross ((hW.d_adj 0).mpr (.inl rfl)) ei.symm
    obtain ⟨b, hb'⟩ := (lab i).surjective (L.d (row 0) p.1).2
    have hb : (row i, lab i b) = L.d (row 0) p.1 := Prod.ext ei hb'
    have hone : ∀ w1 w2, G.adj (row 0, lab 0 a) w1 → G.adj (row 0, lab 0 a) w2 → w1.1 = w2.1 →
        w1 = w2 := fun w1 w2 a1 a2 e =>
      hL.single_one (by rw [← ev]; exact hv) a1 a2 e
    have W := h.wingStar hn hW (by omega) hi0 ev.symm hb hone hin
      (by rw [ei]; exact hL.nonmutual (row 0) h2 p hp hm) ho y0
    set c := place L row lab 0 with hc
    have hc4 := c.isLt
    have hb4 := b.isLt
    set s := decide (Sel (glue _ x y0) (L.d (row 0) (3 - p.1))) with hs
    have hsel : ∀ y, decide (Sel (glue _ x y) (L.d (row 0) (3 - p.1))) = s := fun y => by
      rw [hs]; unfold Sel; rw [glue, glue, dite_eq_right ho, dite_eq_right ho]
    have h16 : bn (Nat.beq (cond s 16 c.val) 16) = bn s := by
      cases s
      · simp only [Bool.cond_false]; rw [beq_ne (show c.val ≠ 16 by omega)]
      · rfl
    have hsd : ∀ y, bn (tb (h.enc y) (4 * i + b.val)) =
        bn (decide (Sel (glue _ x y) (L.d (row 0) p.1))) := fun y => by
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hb]
      exact h.tb_enc_iff y hi b
    have hH :
        h.HitsMatch 0 (some (bn (Nat.beq (cond s 16 c.val) 16), Nat.shiftLeft 1 (4 * i + b.val))) :=
        ⟨hq, fun y _ => by
      rw [pop_land_one (by omega), hsd, h16, hL.hits_wing h2 hp, hsel]⟩
    have hnet :=
      h.rootNet_eq hL hx h0 a (by rw [← ev]; rfl) hH (h.slotsMatch_one hL hn a (by rw [← ev]; rfl)
      (by rw [← ev]; exact not_quiet hv) fun j _ w1 w2 a1 a2 e1 e2 =>
        hone w1 w2 a1 a2 (e1.trans e2.symm))
    simp only [mul_zero, zero_add] at hnet
    have hro : role G (row 0) ≤ 1 := by
      have := hL.role_le _ h2
      unfold Layout.Mutual at hm
      rcases Layout.wings_cases hp with rfl | rfl
        <;> simp only [h2, true_and, not_le] at hm <;> omega
    have hcw : checkWing atomQ S S.fills a.val i = true := by
      unfold checkRoot at hck
      simp only [forceP_eq, Bool.and_eq_true] at hck
      obtain ⟨-, -, -, -, c1, c2⟩ := hck
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · exact c1
      · exact c2
    have hok := checkWing_spec hcw hro W.donor W.center W.cond
    have hsp : wingNet S.fills a.val (4 * i + b.val) (cond s 16 c.val) i (role G (row 0)) =
        RR * ∑ y ∈ fiber G (insert (L.lab (row 0) p.2).1 (L.star (L.lab (row 0) p.2))) x,
          L.wingAt (glue _ x y) (row 0) p.1 p.2 := by
      unfold wingNet
      congr 1
      symm
      refine h.sum_fiber_eq_sumF hx (fun z => L.wingAt z (row 0) p.1 p.2) _ fun y hy => ?_
      have ea := h.st_eq_stat hy h0 a
      have eb := h.st_eq_stat hy hi b
      have ec : st (h.enc y) (h.freeMask y) (cond s 16 c.val) =
          stat G (glue _ x y) (L.lab (row 0) 0) := by
        rw [← lab_place (L := L) (row := row) (lab := lab) 0]
        cases e : s
        · have := h.st_eq_stat hy h0 c
          simpa using this
        · rw [Bool.cond_true, h.st_16 y, h.stat_dead h0 (a := c) (by simpa using W.dead e) hy]
      simp only [mul_zero, zero_add] at ea
      unfold spoke Layout.wingAt
      rw [h.pop4_freeMask hy h0, h.pop4_freeMask hy hi, ea, eb, ec, hb, ei,
        show stat G (glue _ x y) (L.lab (row 0) p.2) = _ from congrArg (stat G _) ev, h16,
          ← hsel y, bn_eq]
      simp only [decide_eq_true_eq]
    rw [h.card_fiber_eq_length hx]
    refine (okNet_iff.mp hok).trans_eq ?_
    congr 1
    rw [hnet, hsp, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by rw [hL.score_wing h2 hp hm, ← ev]
  simpa using main

end DegreeTwo.Entropy
