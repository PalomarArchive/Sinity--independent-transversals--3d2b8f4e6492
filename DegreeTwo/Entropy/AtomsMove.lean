module

public import DegreeTwo.Entropy.Weights
public import DegreeTwo.Entropy.RowBase

@[expose] public section

/-!
# The atoms: which rows take part in a transfer

`Good.exterior_le`: outside the star at most `expoOf` rows change whether `A` has one free
label. -/

noncomputable section
open Classical Finset DegreeTwo.Cover
namespace DegreeTwo.Entropy.Layout
variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G}

/-- A switch in row `j` changes whether `A` has one free label. -/
def Mov (L : Layout G) (x : Choice R) (A j : R) : Prop :=
  ∃ w ∈ L.alts x j, ¬ ((free G x A).card = 1 ↔ (free G (L.sw x j w) A).card = 1)

/-- A switch that opens a label of `A` releases a label with a single blocker. -/
theorem open_of_switch {x : Choice R} (hx : Legal G x) {A j : R} (hj : j ≠ A) {w : Label}
    (hw : w ∈ free G x j)
    (h1 : (free G x A).card = 1) (h2 : (free G (upd x j w) A).card ≠ 1) :
    ∃ a, a ≠ x A ∧ G.adj (A, a) (j, x j) ∧ ∀ i, G.adj (A, a) (i, x i) → i = j := by
  have hl := legal_upd hx hw
  have hs : x A ∈ free G (upd x j w) A := by
    have := self_freeOn hl univ A
    rwa [upd, Function.update_of_ne hj.symm] at this
  have hp := card_pos.mpr ⟨_, hs⟩
  obtain ⟨a, ha, hax⟩ := exists_mem_ne (show 1 < (free G (upd x j w) A).card by omega) (x A)
  have hn : a ∉ free G x A := fun e => hax (card_le_one.mp h1.le a e (x A) (self_free hx A))
  have hsole : ∀ i, G.adj (A, a) (i, x i) → i = j := by
    intro i e
    by_contra hi
    have := mem_freeOn.mp ha i (mem_univ i)
    rw [upd, Function.update_of_ne hi] at this
    exact this e
  rw [free, mem_freeOn] at hn
  push Not at hn
  obtain ⟨i, _, e⟩ := hn
  exact ⟨a, hax, hsole i e ▸ e, hsole⟩

theorem card_nonself (a : Label) : ((univ : Finset Label).erase a).card = 3 := by
  rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]

/-- The rows from which `A` receives, with the labels they release. -/
theorem release {x : Choice R} (hx : Legal G x) {A : R} (h1 : (free G x A).card = 1)
    {J : Finset R} (hJ : A ∉ J)
    (hM : ∀ j ∈ J, L.Mov x A j) :
    ∃ f : R → Label, Set.InjOn f J ∧ ∀ j ∈ J, f j ≠ x A ∧ G.adj (A, f j) (j, x j) ∧
      ∀ i, G.adj (A, f j) (i, x i) → i = j := by
  have key :
      ∀ j ∈ J, ∃ a, a ≠ x A ∧ G.adj (A, a) (j, x j) ∧ ∀ i, G.adj (A, a) (i, x i) → i = j := by
    intro j hj
    obtain ⟨w, hw, hc⟩ := hM j hj
    exact open_of_switch hx (fun e => hJ (e ▸ hj)) (mem_erase.mp hw).2 h1 fun h2 =>
      hc ⟨fun _ => h2, fun _ => h1⟩
  choose! f hf using key
  refine ⟨f, fun i hi j hj e => ?_, hf⟩
  have hi := mem_coe.mp hi
  have hj := mem_coe.mp hj
  exact (hf j hj).2.2 i (e ▸ (hf i hi).2.1)

/-- At most three rows, or two if a donor is selected. -/
theorem release_le {x : Choice R} (hx : Legal G x) {A : R} (h1 : (free G x A).card = 1)
    {J : Finset R} (hJ : A ∉ J)
    (hM : ∀ j ∈ J, L.Mov x A j) : J.card ≤ maxGet (state G x A) := by
  obtain ⟨f, hinj, hf⟩ := release hx h1 hJ hM
  have h3 : J.card ≤ 3 := by
    rw [← card_nonself (x A)]
    exact card_le_card_of_injOn f
      (fun j hj => mem_coe.mpr (mem_erase.mpr ⟨(hf j hj).1, mem_univ _⟩)) hinj
  by_cases hk : state G x A ≤ 5
  · unfold maxGet
    rw [Nat.ble_eq_true_of_le hk]
    exact h3
  · have hh : hitsOn G univ x A ≠ 0 := by
      intro h0
      apply hk
      change (freeOn G univ x A).card = 1 at h1
      unfold state stateOn stateOf
      rw [h0, h1]
      split_ifs <;> omega
    have hmax : maxGet (state G x A) = 2 := by
      unfold maxGet
      cases hb : Nat.ble (state G x A) 5
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hk
    rw [hmax]
    obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    obtain ⟨hd, _, hs⟩ := mem_filter.mp hu
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_two_of_mem_donors hd
    have eu : (u.1, x u.1) = u := Prod.ext rfl hs
    have hp' : G.adj (A, p) (u.1, x u.1) := by rw [eu]; exact G.symm hp
    have hq' : G.adj (A, q) (u.1, x u.1) := by rw [eu]; exact G.symm hq
    have hpx : p ≠ x A := fun e => hx A u.1 (e ▸ hp')
    have hqx : q ≠ x A := fun e => hx A u.1 (e ▸ hq')
    -- not both `p` and `q` are released
    have hex : ∃ c, c ≠ x A ∧ ∀ j ∈ J, f j ≠ c := by
      by_contra hc
      push Not at hc
      obtain ⟨j, hj, ej⟩ := hc p hpx
      obtain ⟨i, hi, ei⟩ := hc q hqx
      have h1 := (hf j hj).2.2 u.1 (ej ▸ hp')
      have h2 := (hf i hi).2.2 u.1 (ei ▸ hq')
      exact hpq (by rw [← ej, ← ei, ← h1, ← h2])
    obtain ⟨c, hcx, hc⟩ := hex
    have h2 : (((univ : Finset Label).erase (x A)).erase c).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hcx, mem_univ _⟩), card_nonself]
    rw [← h2]
    exact card_le_card_of_injOn f
      (fun j hj => mem_coe.mpr (mem_erase.mpr ⟨hc j hj, mem_erase.mpr ⟨(hf j hj).1, mem_univ _⟩⟩))
        hinj

/-- The labels released by rows outside the star are not alive. -/
theorem release_dead {x : Choice R} (hx : Legal G x) {A : R} (h1 : (free G x A).card = 1)
    {J : Finset R} (hJ : A ∉ J)
    (hM : ∀ j ∈ J, L.Mov x A j) (hS : ∀ j ∈ J, j ∉ L.star (A, x A)) :
    J.card ≤ 4 - (univ.filter fun a => L.Alive (A, x A) x (A, a)).card := by
  obtain ⟨f, hinj, hf⟩ := release hx h1 hJ hM
  have hc : ((univ : Finset Label) \ univ.filter fun a => L.Alive (A, x A) x (A, a)).card =
      4 - (univ.filter fun a => L.Alive (A, x A) x (A, a)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [← hc]
  refine card_le_card_of_injOn f
    (fun j hj => mem_coe.mpr (mem_sdiff.mpr ⟨mem_univ _, fun ha => ?_⟩)) hinj
  have hj := mem_coe.mp hj
  have := (mem_filter.mp ha).2
  unfold Alive at this
  refine mem_freeOn.mp this j ?_ (hf j hj).2.1
  rw [mem_compl, mem_insert, not_or]
  exact ⟨fun e : j = A => hJ (e ▸ hj), hS j hj⟩

/-- A giving row holds a neighbour of every other free label of `A`. -/
theorem giver {x : Choice R} (hx : Legal G x) {A j : R} (hj : j ≠ A) (h1 : (free G x A).card ≠ 1)
    (hM : L.Mov x A j) :
    ∃ w ∈ free G x j, ∀ b ∈ free G x A, b ≠ x A → G.adj (A, b) (j, w) := by
  obtain ⟨w, hw, hc⟩ := hM
  refine ⟨w, (mem_erase.mp hw).2, fun b hb hbx => ?_⟩
  refine hit_of_switch hx hj (mem_erase.mp hw).2 ?_ hb hbx
  by_contra h2
  exact hc ⟨fun e => absurd e h1, fun e => absurd e h2⟩

/-- The number of neighbours of `b` in the rows of `J` bounds the number of giving rows in `J`. -/
theorem givers_le {x : Choice R} (hx : Legal G x) {A : R} (h1 : (free G x A).card ≠ 1) {b : Label}
    (hb : b ∈ free G x A)
    (hbx : b ≠ x A) {J : Finset R} (hJ : A ∉ J) (hM : ∀ j ∈ J, L.Mov x A j) {N : Finset (Vertex R)}
    (hN : ∀ j ∈ J, ∀ w ∈ free G x j, G.adj (A, b) (j, w) → (j, w) ∈ N) : J.card ≤ N.card := by
  refine (card_le_card (t := N.image Prod.fst) fun j hj => ?_).trans card_image_le
  obtain ⟨w, hw, h⟩ := giver hx (fun e : j = A => hJ (e ▸ hj)) h1 (hM j hj)
  exact mem_image.mpr ⟨(j, w), hN j hj w hw (h b hb hbx), rfl⟩

theorem alive_of_free {x : Choice R} (v : Vertex R) {j : R} {w : Label} (hw : w ∈ free G x j) :
    L.Alive v x (j, w) :=
  mem_freeOn.mpr fun i _ => mem_freeOn.mp hw i (mem_univ i)

/-- The neighbours of a label inside and outside the residual star. -/
theorem rdeg_add_le (v w : Vertex R) (x : Choice R) :
    L.rdeg v x w +
      ((nbrs G w).filter fun y => ¬ (y.1 ∈ insert v.1 (L.star v) ∧ L.Alive v x y)).card ≤ 2 := by
  unfold rdeg
  rw [card_filter_add_card_filter_not]
  exact nbrs_card w

theorem movers_eq (x : Choice R) (v : Vertex R) :
    L.moversOf v x = ((L.star v).filter (L.Mov x v.1)).card := by
  unfold moversOf
  congr 1
  refine filter_congr fun j _ => ?_
  have hle : (L.alts x j).card ≤ 6 := (card_le_univ _).trans (by simp)
  unfold massOf Mov
  rw [Ne, sum_eq_zero_iff, not_forall]
  refine exists_congr fun w => ?_
  rw [Classical.not_imp]
  refine and_congr_right fun hw => ?_
  have hpos : 0 < 6 / (L.alts x j).card := Nat.div_pos hle (card_pos.mpr ⟨w, hw⟩)
  by_cases hc : (free G x v.1).card = 1 ↔ (free G (L.sw x j w) v.1).card = 1
  · simp only [ite_eq_left hc]; exact ⟨fun e => absurd trivial e, fun e => absurd hc e⟩
  · simp only [ite_eq_right hc]; exact ⟨fun _ => hc, fun _ => by positivity⟩

theorem others_card {x : Choice R} (hx : Legal G x) (A : R) :
    ((free G x A).erase (x A)).card = (free G x A).card - 1 :=
  card_erase_of_mem (self_free hx A)

/-- **The rows outside the star, and the caps.** -/
theorem Good.exterior (h : L.Good) {x : Choice R} (hx : Legal G x) (A : R) :
    (((L.T A \ L.star (A, x A)).filter (L.Mov x A)).card ≤ L.expoOf (A, x A) x) ∧
    L.expoOf (A, x A) x ≤ 3 ∧
    ((free G x A).card ≠ 1 → ((L.star (A, x A)).filter (L.Mov x A)).card + L.expoOf (A, x A) x ≤
      if 3 ≤ (free G x A).card then 1 else 2) := by
  set v : Vertex R := (A, x A) with hv
  set I := (L.star v).filter (L.Mov x A) with hI
  set M := (L.T A \ L.star v).filter (L.Mov x A) with hMd
  have hAS : A ∉ L.star v := h.A_notMem_star A _
  have hAI : A ∉ I := fun e => hAS (mem_filter.mp e).1
  have hAM : A ∉ M := fun e => h.T_not A (mem_sdiff.mp (mem_filter.mp e).1).1
  have hMS : ∀ j ∈ M, j ∉ L.star v := fun j hj => (mem_sdiff.mp (mem_filter.mp hj).1).2
  have hdis : Disjoint I M := disjoint_left.mpr fun j hj hj' => hMS j hj' (mem_filter.mp hj).1
  have hIM : ∀ j ∈ I, L.Mov x A j := fun j hj => (mem_filter.mp hj).2
  have hMM : ∀ j ∈ M, L.Mov x A j := fun j hj => (mem_filter.mp hj).2
  have hAU : A ∉ I ∪ M := fun e => (mem_union.mp e).elim hAI hAM
  have hUM : ∀ j ∈ I ∪ M, L.Mov x A j := fun j hj => (mem_union.mp hj).elim (hIM j) (hMM j)
  have hmov : L.moversOf v x = I.card := movers_eq x v
  have h4 := free_card_le (G := G) x A
  have h0 : 0 < (free G x A).card := card_pos.mpr ⟨_, self_free hx A⟩
  have hoth := others_card hx A
  have hin : ∀ b, ∀ j ∈ I, ∀ w ∈ free G x j, G.adj (A, b) (j, w) →
      (j, w) ∈ (nbrs G (A, b)).filter fun y => y.1 ∈ insert v.1 (L.star v) ∧ L.Alive v x y :=
        fun b j hj w hw e =>
    mem_filter.mpr ⟨mem_nbrs.mpr e, mem_insert_of_mem (mem_filter.mp hj).1, alive_of_free v hw⟩
  have hout : ∀ b, ∀ j ∈ M, ∀ w ∈ free G x j, G.adj (A, b) (j, w) →
      (j, w) ∈ (nbrs G (A, b)).filter fun y => ¬ (y.1 ∈ insert v.1 (L.star v) ∧ L.Alive v x y) :=
        fun b j hj w hw e =>
    mem_filter.mpr ⟨mem_nbrs.mpr e, fun hc =>
      (mem_insert.mp hc.1).elim (fun e : j = A => hAM (e ▸ hj)) (hMS j hj)⟩
  obtain hm | hm | hm | hm : (free G x A).card = 1 ∨ (free G x A).card = 2 ∨ (free G x A).card = 3 ∨
    (free G x A).card = 4 := by
    omega
  · have e : L.expoOf v x = min (4 - (univ.filter fun a => L.Alive v x (v.1, a)).card)
      (maxGet (state G x v.1) - L.moversOf v x) := by
      unfold expoOf
      simp only [show (free G x v.1).card = 1 from hm]
    have a1 := release_dead hx hm hAM hMM hMS
    have a2 := release_le hx hm hAU hUM
    rw [card_union_of_disjoint hdis] at a2
    have a3 : maxGet (state G x A) ≤ 3 := by unfold maxGet; cases Nat.ble (state G x A) 5 <;> decide
    rw [e, hmov]
    refine ⟨le_min a1 ?_, ?_, fun hc => absurd hm hc⟩
    · change M.card ≤ maxGet (state G x A) - I.card; omega
    · refine (min_le_right _ _).trans ?_
      change maxGet (state G x A) - I.card ≤ 3; omega
  · have hF : ((free G x A).erase (x A)).card = 1 := by omega
    obtain ⟨b, hb⟩ := card_eq_one.mp hF
    obtain ⟨hbx, hbf⟩ :=
      mem_erase.mp (show b ∈ (free G x A).erase (x A) by rw [hb]; exact mem_singleton_self b)
    have e : L.expoOf v x = 2 - L.rdeg v x (A, b) := by
      unfold expoOf
      simp only [show (free G x v.1).card = 2 from hm]
      rw [show (free G x v.1).erase v.2 = {b} from hb, sum_singleton]
    have hne : (free G x A).card ≠ 1 := by omega
    have b1 := givers_le hx hne hbf hbx hAI hIM (hin b)
    have b2 := givers_le hx hne hbf hbx hAM hMM (hout b)
    have b3 := rdeg_add_le (L := L) v (A, b) x
    change I.card ≤ L.rdeg v x (A, b) at b1
    rw [e]
    refine ⟨by omega, by omega, fun _ => ?_⟩
    rw [ite_eq_right (by omega)]
    omega
  · have hne : (free G x A).card ≠ 1 := by omega
    have hF : ((free G x A).erase (x A)).card = 2 := by omega
    obtain ⟨b, c, hbc, hbcF⟩ := card_eq_two.mp hF
    obtain ⟨hbx, hbf⟩ := mem_erase.mp (show b ∈ (free G x A).erase (x A) by rw [hbcF]; simp)
    obtain ⟨hcx, hcf⟩ := mem_erase.mp (show c ∈ (free G x A).erase (x A) by rw [hbcF]; simp)
    have e : L.expoOf v x = if state G x A = 7 ∧ I.card = 0 ∧ ∀ a ∈ (free G x A).erase (x A),
        L.rdeg v x (A, a) < 2 then 1 else 0 := by
      unfold expoOf
      simp only [show (free G x v.1).card = 3 from hm, hmov]
      rfl
    -- one giving row in all, and only in state 7
    have hone : (I ∪ M).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨w, _, hw⟩ := giver hx (fun e : i = A => hAU (e ▸ hi)) hne (hUM i hi)
      obtain ⟨w', _, hw'⟩ := giver hx (fun e : j = A => hAU (e ▸ hj)) hne (hUM j hj)
      exact congrArg Prod.fst
        (Good.donor_unique h hbc (G.symm (hw b hbf hbx)) (G.symm (hw c hcf hcx))
        (G.symm (hw' b hbf hbx)) (G.symm (hw' c hcf hcx)))
    rw [card_union_of_disjoint hdis] at hone
    have hle : L.expoOf v x ≤ 1 := by rw [e]; split_ifs <;> omega
    refine ⟨?_, by omega, fun _ => ?_⟩
    · by_cases hM0 : M = ∅
      · rw [hM0]; simp
      · obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.mp hM0
        have hMpos := card_pos.mpr ⟨j, hj⟩
        obtain ⟨w, hwf, hw⟩ := giver hx (fun e : j = A => hAM (e ▸ hj)) hne (hMM j hj)
        have hk : state G x A = 7 := by
          have hd := (donor_of_adj hbc (G.symm (hw b hbf hbx)) (G.symm (hw c hcf hcx))).1
          have hq : qtype G A ≠ 0 := fun h0 => by
            rw [card_eq_zero.mp h0] at hd
            exact notMem_empty _ hd
          obtain ⟨_, _, hc⟩ := state_cases hx univ A
          change (qtype G A = 0 ∧ state G x A = (free G x A).card) ∨
            (qtype G A ≠ 0 ∧ _ ∧ state G x A = 4 + (free G x A).card) ∨
            ((free G x A).card < 3 ∧ state G x A = 8 + (free G x A).card) ∨ state G x A = 11 at hc
          rcases hc with hc | hc | hc | hc
          · exact absurd hc.1 hq
          · omega
          · omega
          · exfalso
            -- in the state 11 a donor is selected, so at most two labels are free
            have hh : hitsOn G univ x A ≠ 0 := by
              intro h0
              unfold state stateOn stateOf at hc
              rw [h0, ite_eq_right hq, ite_eq_left rfl] at hc
              change 4 + (free G x A).card = 11 at hc
              omega
            obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
            obtain ⟨hd', _, hs⟩ := mem_filter.mp hu
            have eu : (u.1, x u.1) = u := Prod.ext rfl hs
            have h2 := mem_donors.mp hd'
            have hdj : Disjoint (free G x A) (hits G A u) := disjoint_left.mpr fun a ha hb =>
              mem_freeOn.mp ha u.1 (mem_univ _) (eu.symm ▸ G.symm (mem_hits.mp hb))
            have := card_le_univ (free G x A ∪ hits G A u)
            rw [card_union_of_disjoint hdj, Fintype.card_fin] at this
            omega
        have hr : ∀ a ∈ (free G x A).erase (x A), L.rdeg v x (A, a) < 2 := by
          intro a ha
          obtain ⟨hax, haf⟩ := mem_erase.mp ha
          have m1 := card_pos.mpr ⟨_, hout a j hj w hwf (hw a haf hax)⟩
          have m2 := rdeg_add_le (L := L) v (A, a) x
          omega
        rw [e, ite_eq_left ⟨hk, by omega, hr⟩]
        omega
    · rw [ite_eq_left (by omega), e]
      split_ifs with hc
      · omega
      · omega
  · have hne : (free G x A).card ≠ 1 := by omega
    have e : L.expoOf v x = 0 := by
      unfold expoOf
      simp only [show (free G x v.1).card = 4 from hm]
    -- a giving row would hold a label with three neighbours
    have hno : ∀ j ∈ I ∪ M, False := by
      intro j hj
      obtain ⟨w, _, hw⟩ := giver hx (fun e : j = A => hAU (e ▸ hj)) hne (hUM j hj)
      have h3 : ((free G x A).erase (x A)).card ≤ (nbrs G (j, w)).card :=
        card_le_card_of_injOn (fun a => (A, a)) (fun a ha => mem_coe.mpr (mem_nbrs.mpr (G.symm
          (hw a (mem_erase.mp (mem_coe.mp ha)).2 (mem_erase.mp (mem_coe.mp ha)).1)))) fun a _ b _
            e => congrArg Prod.snd e
      have := nbrs_card (G := G) (j, w)
      omega
    have hU : (I ∪ M).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr hno)
    rw [card_union_of_disjoint hdis] at hU
    rw [e]
    refine ⟨by omega, by omega, fun _ => ?_⟩
    split_ifs <;> omega

end DegreeTwo.Entropy.Layout
