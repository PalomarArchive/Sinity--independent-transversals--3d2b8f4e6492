module

public import DegreeTwo.Entropy.CoverInduct
public import DegreeTwo.Entropy.CoverStar

@[expose] public section

/-!
# The finite inequality for groups with one root

For a root outside the hubs, the residual star at every outside choice is one of the checked stars
(`exists_star`), and the kernel's net score of that star is the sum of the scores over the fiber.
`one_ordinary` treats the roots in a row of type 0 that are not the bridge of a separate
nine-cycle. -/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-- The residual star of a root outside the hubs is a checked star. -/
theorem exists_star (hC : KernelCerts reps rootReps) (hL : L.Good) {v : Vertex R}
    (hv : L.hub v = none)
    (x : Choice ↥((insert v.1 (L.star v))ᶜ)) (hne : (fiber G (insert v.1 (L.star v)) x).Nonempty) :
    ∃ (S : Star) (a : Label) (row : ℕ → R) (lab : ℕ → Equiv.Perm Label), S.n = 3 ∧
      Realizes G (insert v.1 (L.star v)) x S row lab ∧ v = (row 0, lab 0 a) ∧
        checkRoot atomQ S a.val = true := by
  obtain ⟨r1, r2, h12, hs⟩ := card_eq_two.mp (hL.star_card v hv)
  have hn := hL.not_mem_star v
  rw [hs, mem_insert, mem_singleton, not_or] at hn
  have hal : v.2 ∈ aliveSet G (insert v.1 (L.star v)) x v.1 :=
    mem_filter.mpr ⟨mem_univ _, fun q e =>
    mem_compl.mp q.2 (mem_insert_of_mem (hL.adj_star e))⟩
  obtain ⟨S, a, row, lab, h3, hR, e0, e1, hc⟩ :=
    exists_rootRep hC hL.red hn.1 hn.2 h12 (by rw [hs]) x hne hal
    fun w1 w2 a1 a2 e _ => hL.single_one hv a1 a2 e
  exact ⟨S, a, row, lab, h3, hR, Prod.ext e0.symm e1.symm, hc⟩

/-- If a net score passes with every possible own donor in the row of the root, the inequality holds
with the charges of the actual own donor. -/
theorem Realizes.own_ok (hL : L.Good) {S : Star} {a : Label} {row : ℕ → R}
    {lab : ℕ → Equiv.Perm Label}
    {x : Choice ↥((insert (row 0) (L.star (row 0, lab 0 a)))ᶜ)}
      (h : Realizes G (insert (row 0) (L.star (row 0, lab 0 a))) x S row lab)
    (hx : OutLegal G (insert (row 0) (L.star (row 0, lab 0 a))) x) (hn : S.n = 3)
      (hv : L.hub (row 0, lab 0 a) = none)
    (hq : qtype G (row 0) = 0) {r t : ℤ} (o1 : okNet 1 S.fills r = true)
    (o2 : ∀ w, w = 16 ∨ w < 4 → ownPlace S a.val w = true →
      okNet 1 S.fills (r - donorNet S.fills a.val w) = true)
    (ht : r - RR * ∑ y ∈ fiber G (insert (row 0) (L.star (row 0, lab 0 a))) x,
      L.ownCh (glue _ x y) (row 0, lab 0 a) = t) :
    GROUP * RR * ((1 * (fiber G (insert (row 0) (L.star (row 0, lab 0 a))) x).card : ℕ) : ℤ) ≤
      4 * t := by
  have h0 : 0 < S.n := by omega
  rw [h.card_fiber_eq_length hx, ← ht]
  rcases hL.ownCh_cases hv hq with hz | ⟨b, A, hb, hbv, hz⟩
  · simp only [hz, sum_const_zero, mul_zero, sub_zero]
    exact okNet_iff.mp o1
  · obtain ⟨c, rfl⟩ : ∃ c, lab 0 c = b := ⟨(lab 0).symm b, Equiv.apply_symm_apply _ _⟩
    have hca : c ≠ a := fun e => hbv (by rw [e])
    simp only [hz]
    cases hP : tb S.P c.val
    · rw [← h.donorNet_eq hx h0 a c 16 (.inr ⟨rfl, hP⟩)]
      refine okNet_iff.mp (o2 16 (.inl rfl) ?_)
      unfold ownPlace
      simp only [Nat.beq_refl, Bool.cond_true, Bool.not_eq_true']
      refine beq_ne fun h15 => ?_
      have := tb_nib (m := S.P) (i := 0) c.isLt
      rw [h15, mul_zero, zero_add, hP] at this
      revert this; clear * -; revert c; decide
    · rw [← h.donorNet_eq hx h0 a c c.val (.inl rfl)]
      refine okNet_iff.mp (o2 c.val (.inr c.isLt) ?_)
      have hnb : S.nb c.val = 0 := by
        rw [mask_eq_zero_iff (nb_lt S _)]
        intro u hu
        cases htb : tb (S.nb c.val) u
        · rfl
        · exfalso
          obtain ⟨j, hj, l, -, -, -, e⟩ := h.nb_decode h0 c hu (by simpa using htb)
          exact hL.own_apart hv hq hb (h.row_mem j hj) e
      unfold ownPlace
      rw [beq_ne (show c.val ≠ 16 by have := c.isLt; omega),
        beq_ne (fun e => hca (Fin.ext e)), hP, hnb,
        show Nat.blt c.val 4 = true from Nat.ble_eq_true_of_le c.isLt]
      rfl

/-- The inequality for a root in a row of type 0 that is not the bridge of a separate nine-cycle. -/
theorem one_ordinary (hC : KernelCerts reps rootReps) (hL : L.Good) {v : Vertex R}
    (hv : L.hub v = none)
    (hq : qtype G v.1 = 0) (hbr : ∀ A, qtype G A = 2 → role G A = 1 → L.br A ≠ v) :
    GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x v := by
  have hscore : ∀ z, L.score z v = ((if Sel z v then L.atomSum v z else 0) + L.moveSum v z -
      RR * (L.baseCh z v + L.twiceCh z v + L.edgeCh z v + L.dummyCh z v + L.triCh z v)) -
        RR * L.ownCh z v := by
    intro z
    have e : (univ.filter fun A => qtype G A = 2 ∧ role G A = 1 ∧ L.br A = v) = ∅ :=
      filter_eq_empty_iff.mpr fun A _ ⟨h1, h2, h3⟩ => hbr A h1 h2 h3
    have e2 : L.linkCh z v = 0 := by
      unfold Layout.linkCh
      rw [e, sum_empty, ite_eq_right (fun c => c.1 hq), sum_eq_zero fun p _ =>
        ite_eq_right (fun c => by rw [hq] at c; exact absurd c.1 (by norm_num))]
      rfl
    unfold Layout.score Layout.rootCh
    rw [e, sum_empty, e2]
    ring
  have main :=
    sum_legal_le_of_fiber (G := G) (D := insert v.1 (L.star v)) (d := 1) (f := fun z => L.score z v)
    fun x hne => by
    obtain ⟨y0, hy0⟩ := hne
    have hx := outLegal_of_mem_fiber hy0
    obtain ⟨S, a, row, lab, hn, h, rfl, hck⟩ := exists_star hC hL hv x ⟨y0, hy0⟩
    have h0 : 0 < S.n := by omega
    have hrow : ∀ j, j = 1 ∨ j = 2 → ∀ w1 w2, G.adj (row 0, lab 0 a) w1 →
        G.adj (row 0, lab 0 a) w2 →
        w1.1 = row j → w2.1 = row j → w1 = w2 := fun j _ w1 w2 a1 a2 e1 e2 =>
          hL.single_one hv a1 a2 (e1.trans e2.symm)
    have hnet :=
      h.rootNet_eq hL hx h0 a rfl (hh := none) hq (h.slotsMatch_one hL hn a rfl (not_quiet hv) hrow)
    simp only [mul_zero, zero_add] at hnet
    unfold checkRoot at hck
    simp only [forceP_eq, Bool.and_eq_true] at hck
    have ho := hck.1
    unfold checkOrdinary at ho
    simp only [forceI_eq, h.clear_of_zero hn (by norm_num) hq, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, allOwn_iff,
      Bool.or_eq_true, Bool.not_eq_true'] at ho
    obtain ⟨o1, o2, o3⟩ := ho
    refine h.own_ok hL hx hn hv hq o1 (fun w hw how => ?_) ?_
    · rcases hw with rfl | hw
      · exact o2.resolve_left fun c => by rw [how] at c; exact Bool.noConfusion c
      · exact (o3 ⟨w, hw⟩).resolve_left fun c => by rw [how] at c; exact Bool.noConfusion c
    · rw [hnet, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => (hscore _).symm
  simpa using main

end DegreeTwo.Entropy
