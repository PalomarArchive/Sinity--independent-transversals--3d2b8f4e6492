module

public import DegreeTwo.Entropy.CoverRootEq
public import DegreeTwo.Entropy.LayoutRows

@[expose] public section

/-!
# Every star with three rows is listed

`KernelCerts` collects the finite facts that the modules in `Checks/` verify. By induction on the
number of surviving labels, `exists_rep3` finds every residual star with three rows in the list of
stars, and `exists_rootRep` finds it with its root in the list of stars with a root.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

/-- `G` has conflicts only between labels below 12. -/
def Clean (G : ℕ) : Prop := ∀ u < 16, ∀ w < 16, (12 ≤ u ∨ 12 ≤ w) →
    tb ((⟨3, 0, G⟩ : Star).nb u) w = false

/-! ## The finite facts -/

/-- All kernel-verified finite facts needed by the coverage proof. -/
structure KernelCerts (reps rootReps : ℕ → ℕ → ℕ → List ℕ) : Prop where
  atoms : ∀ q, atomT q ≤ atomQ q
  reps_clean : ∀ a b c, ∀ G ∈ reps a b c, Clean G
  rootReps_clean : ∀ a b c, ∀ G ∈ rootReps a b c, Clean G
  reps_base0 : ∀ c ≤ 4, 0 ∈ reps 0 0 c
  reps_base1 : ∀ b ≤ 4, 0 ∈ reps 0 b 0
  step_row1 : ∀ b < 4, ∀ c, 1 ≤ c → c ≤ 4 →
    ∀ G ∈ reps 0 b c, ∀ N ∈ nsets (fullM c 2),
      admissible (mk3 0 (b + 1) c (join G (4 + b) N)) = true →
      ∃ p q r, p < 24 ∧ q < 24 ∧ r < 24 ∧
        ∃ G' ∈ reps 0 (b + 1) c, sameBy (relab p q r) (mk3 0 (b + 1) c (join G (4 + b) N))
          (mk3 0 (b + 1) c G') = true
  step_row0 : ∀ a < 3, ∀ b ≤ 4, ∀ c ≤ b,
    ∀ G ∈ reps a b c, ∀ N ∈ nsets (Nat.lor (fullM b 1) (fullM c 2)),
      admissible (mk3 (a + 1) b c (join G a N)) = true →
      ∃ p q r, p < 24 ∧ q < 24 ∧ r < 24 ∧
        ∃ G' ∈ reps (a + 1) b c,
          sameBy (relab p q r) (mk3 (a + 1) b c (join G a N)) (mk3 (a + 1) b c G') = true
  root_hint : ∀ a < 4, ∀ b, 1 ≤ b → b ≤ 4 → ∀ c, 1 ≤ c → c ≤ b →
    ∀ G ∈ reps a b c, ∀ N ∈ nsets (Nat.lor (fullM b 1) (fullM c 2)),
      oneEach N = true → admissible (mk3 (a + 1) b c (join G a N)) = true →
      ∃ (sw : Bool) (p q r : ℕ), p < 24 ∧ q < 24 ∧ r < 24 ∧ perm4 p a = a ∧
        ∃ G' ∈ rootReps (a + 1) b c,
          sameBy (relabSwap sw p q r) (mk3 (a + 1) b c (join G a N)) (mk3 (a + 1) b c G') = true
  roots_ok : ∀ a, 1 ≤ a → a ≤ 4 → ∀ b, 1 ≤ b → b ≤ 4 → ∀ c, 1 ≤ c → c ≤ b →
    ∀ G ∈ rootReps a b c, checkRoot atomT (mk3 a b c G) (a - 1) = true
  core_ok : ∀ a ≤ 3, ∀ b ≤ 3, ∀ c ≤ b, a ≤ c →
    ∀ G ∈ reps a b c, clear3 G = true →
      okNet 6 (coreStar a b c 0 G).fills
        (coreNet atomT (coreStar a b c 0 G) (coreStar a b c 0 G).fills (4 + a) (8 + b) (12 + c)) =
        true ∧
      okNet 6 (coreStar a b c 1 G).fills
        (coreNet atomT (coreStar a b c 1 G) (coreStar a b c 1 G).fills (4 + a) (8 + b) (12 + c)) =
        true
  bridge_ok : ∀ n, 1 ≤ n → n ≤ 4 → ∀ a < 2, ∀ c < 2, ∀ e < 2, ∀ f < 2,
    checkBridgeStar atomT (bridgeStar n a c e f) = true
  center0_ok : ∀ w1 < 2, ∀ w2 < 2, ∀ z < 2, ∀ b ≤ 3, ∀ c ≤ b, ∀ t ≤ min c 2,
    checkCenter0Star atomT w1 w2 z b c t = true
  center1_ok : ∀ a < 2, ∀ b < 2, ∀ c < 2, ∀ d < 2, ∀ e ≤ 3,
    checkCenter1Star atomT a b c d e = true
  center2_ok : ∀ s0 < 2, ∀ s1 < 2, ∀ s2 < 2,
    checkCenter2Star atomT s0 s1 s2 = true

/-! ## Extractors from `stepOK`, `rootStepOK`, `rootsListOK`, `checkCoreList` -/

theorem of_hintOK {tgt : List ℕ} {a b c : ℕ} {S : Star} {h : ℕ}
    (hok : hintOK tgt a b c S h = true) :
    ∃ p q r, p < 24 ∧ q < 24 ∧ r < 24 ∧
      ∃ G' ∈ tgt, sameBy (relab p q r) S (mk3 a b c G') = true := by
  unfold hintOK at hok
  simp only [force_eq, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hp, hq⟩, hr⟩, hmatch⟩ := hok
  cases hget : tgt[h / 32768]? with
  | none => rw [hget] at hmatch; exact Bool.noConfusion hmatch
  | some G' =>
    rw [hget] at hmatch
    exact ⟨_, _, _, lt_of_blt hp, lt_of_blt hq, lt_of_blt hr,
      G', List.mem_of_getElem? hget, hmatch⟩

theorem of_extOK {tgt : List ℕ} {a b c v G : ℕ} :
    ∀ {l : List ℕ} {H : ℕ}, extOK tgt a b c v G l H = true →
      ∀ N ∈ l, admissible (mk3 a b c (join G v N)) = true →
        ∃ p q r, p < 24 ∧ q < 24 ∧ r < 24 ∧
          ∃ G' ∈ tgt, sameBy (relab p q r) (mk3 a b c (join G v N)) (mk3 a b c G') = true
  | [], _, _, _, hN, _ => nomatch hN
  | N0 :: l, H, hok, N, hN, hadm => by
    unfold extOK at hok
    simp only [force_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    rcases List.mem_cons.mp hN with rfl | hN'
    · rcases hok.1 with hbad | hhint
      · rw [hadm] at hbad; exact Bool.noConfusion hbad
      · exact of_hintOK hhint
    · exact of_extOK hok.2 N hN' hadm

theorem of_stepOK {tgt : List ℕ} {a b c v Q : ℕ} :
    ∀ {src hs : List ℕ}, stepOK tgt a b c v Q src hs = true →
      ∀ G ∈ src, ∀ N ∈ nsets Q, admissible (mk3 a b c (join G v N)) = true →
        ∃ p q r, p < 24 ∧ q < 24 ∧ r < 24 ∧
          ∃ G' ∈ tgt, sameBy (relab p q r) (mk3 a b c (join G v N)) (mk3 a b c G') = true
  | [], _, _, _, hG, _, _, _ => nomatch hG
  | G0 :: l, hs, hok, G, hG, N, hN, hadm => by
    unfold stepOK at hok
    simp only [force_eq, DegreeTwo.Cover.forceL_eq, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hG with rfl | hG'
    · exact of_extOK hok.1 N hN hadm
    · exact of_stepOK hok.2 G hG' N hN hadm

theorem of_rootHintOK {tgt : List ℕ} {a b c : ℕ} {S : Star} {h : ℕ}
    (hok : rootHintOK tgt a b c S h = true) :
    ∃ (sw : Bool) (p q r : ℕ), p < 24 ∧ q < 24 ∧ r < 24 ∧ perm4 p (a - 1) = a - 1 ∧
      ∃ G' ∈ tgt, sameBy (relabSwap sw p q r) S (mk3 a b c G') = true := by
  unfold rootHintOK at hok
  simp only [force_eq, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hp, hq⟩, hr⟩, hfix⟩, hmatch⟩ := hok
  cases hget : tgt[h / 65536]? with
  | none => rw [hget] at hmatch; exact Bool.noConfusion hmatch
  | some G' =>
    rw [hget] at hmatch
    exact ⟨Nat.beq (h / 32768 % 2) 1, _, _, _, lt_of_blt hp, lt_of_blt hq,
      lt_of_blt hr, Nat.eq_of_beq_eq_true hfix, G', List.mem_of_getElem? hget, hmatch⟩

theorem of_extRootOK {tgt : List ℕ} {a b c v G : ℕ} :
    ∀ {l : List ℕ} {H : ℕ}, extRootOK tgt a b c v G l H = true →
      ∀ N ∈ l, oneEach N = true → admissible (mk3 a b c (join G v N)) = true →
        ∃ (sw : Bool) (p q r : ℕ), p < 24 ∧ q < 24 ∧ r < 24 ∧ perm4 p (a - 1) = a - 1 ∧
          ∃ G' ∈ tgt, sameBy (relabSwap sw p q r) (mk3 a b c (join G v N)) (mk3 a b c G') = true
  | [], _, _, _, hN, _, _ => nomatch hN
  | N0 :: l, H, hok, N, hN, hone, hadm => by
    unfold extRootOK at hok
    simp only [force_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    rcases List.mem_cons.mp hN with rfl | hN'
    · rcases hok.1 with hno | (hbad | hhint)
      · rw [hone] at hno; exact Bool.noConfusion hno
      · rw [hadm] at hbad; exact Bool.noConfusion hbad
      · exact of_rootHintOK hhint
    · exact of_extRootOK hok.2 N hN' hone hadm

theorem of_rootStepOK {tgt : List ℕ} {a b c v Q : ℕ} :
    ∀ {src hs : List ℕ}, rootStepOK tgt a b c v Q src hs = true →
      ∀ G ∈ src, ∀ N ∈ nsets Q, oneEach N = true → admissible (mk3 a b c (join G v N)) = true →
        ∃ (sw : Bool) (p q r : ℕ), p < 24 ∧ q < 24 ∧ r < 24 ∧ perm4 p (a - 1) = a - 1 ∧
          ∃ G' ∈ tgt, sameBy (relabSwap sw p q r) (mk3 a b c (join G v N)) (mk3 a b c G') = true
  | [], _, _, _, hG, _, _, _, _ => nomatch hG
  | G0 :: l, hs, hok, G, hG, N, hN, hone, hadm => by
    unfold rootStepOK at hok
    simp only [force_eq, DegreeTwo.Cover.forceL_eq, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hG with rfl | hG'
    · exact of_extRootOK hok.1 N hN hone hadm
    · exact of_rootStepOK hok.2 G hG' N hN hone hadm

theorem of_rootsListOK {at_ : ℕ → ℤ} {a b c v : ℕ} {l : List ℕ}
    (hok : rootsListOK at_ a b c v l = true) :
    ∀ G ∈ l, checkRoot at_ (mk3 a b c G) v = true :=
  List.all_eq_true.mp hok

theorem of_checkCoreList {at_ : ℕ → ℤ} {a b c : ℕ} {l : List ℕ}
    (hok : checkCoreList at_ a b c l = true) :
    ∀ G ∈ l, clear3 G = true →
      okNet 6 (coreStar a b c 0 G).fills
        (coreNet at_ (coreStar a b c 0 G) (coreStar a b c 0 G).fills (4 + a) (8 + b) (12 + c)) =
        true ∧
      okNet 6 (coreStar a b c 1 G).fills
        (coreNet at_ (coreStar a b c 1 G) (coreStar a b c 1 G).fills (4 + a) (8 + b) (12 + c)) =
        true := by
  intro G hG hcl
  have h1 := List.all_eq_true.mp hok G hG
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, forceP_eq] at h1
  rcases h1 with hbad | hgood
  · rw [hcl] at hbad; exact Bool.noConfusion hbad
  · exact hgood

/-! ## Building 3-row graph bitmasks -/

/-- Build a 3-row adjacency bitmask `G < 2^192` from a Boolean predicate on `{0..11} × {0..11}`. -/
def mkGraph3 (adj : ℕ → ℕ → Bool) : ℕ :=
  ∑ p ∈ Finset.range 12 ×ˢ Finset.range 12,
    if adj p.1 p.2 = true then Nat.shiftLeft 1 (16 * p.1 + p.2) else 0

theorem mkGraph3_spec (adj : ℕ → ℕ → Bool) :
    mkGraph3 adj < 2 ^ 192 ∧
    ∀ u < 16, ∀ w < 16,
      tb ((⟨3, 0, mkGraph3 adj⟩ : Star).nb u) w = if u < 12 ∧ w < 12 then adj u w else false := by
  have haux : ∀ S : Finset (ℕ × ℕ), S ⊆ Finset.range 12 ×ˢ Finset.range 12 →
      (∑ p ∈ S, if adj p.1 p.2 = true then Nat.shiftLeft 1 (16 * p.1 + p.2) else 0) < 2 ^ 192 ∧
      ∀ k < 192,
        tb (∑ p ∈ S, if adj p.1 p.2 = true then Nat.shiftLeft 1 (16 * p.1 + p.2) else 0) k =
        decide ((k / 16, k % 16) ∈ S ∧ adj (k / 16) (k % 16) = true) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by norm_num, fun k _ => by simp [tb_zero]⟩
    | @insert q s hqs ih =>
      have hq : q.1 < 12 ∧ q.2 < 12 := by
        have := mem_product.mp (hS (mem_insert_self _ _))
        exact ⟨mem_range.mp this.1, mem_range.mp this.2⟩
      have hs : s ⊆ Finset.range 12 ×ˢ Finset.range 12 := (subset_insert q s).trans hS
      obtain ⟨ih_lt, ih_tb⟩ := ih hs
      rw [sum_insert hqs]
      by_cases hq_adj : adj q.1 q.2 = true
      · rw [ite_eq_left hq_adj]
        set t := Nat.shiftLeft 1 (16 * q.1 + q.2)
        set rest := ∑ p ∈ s, if adj p.1 p.2 = true then Nat.shiftLeft 1 (16 * p.1 + p.2) else 0
        have ht_lt : t < 2 ^ 192 := by
          unfold t; rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hdisj : ∀ k, ¬ (tb t k = true ∧ tb rest k = true) := by
          intro k ⟨h1, h2⟩
          rw [tb_shiftLeft_one, decide_eq_true_eq] at h1
          have hk192 : k < 192 := by omega
          rw [ih_tb k hk192, decide_eq_true_eq] at h2
          have hpair : (k / 16, k % 16) = q := Prod.ext (by omega) (by omega)
          rw [hpair] at h2
          exact hqs h2.1
        have hadd : t + rest = Nat.lor t rest := add_eq_lor_of_disjoint t rest hdisj
        refine ⟨by rw [hadd, lor_eq]; exact Nat.or_lt_two_pow ht_lt ih_lt, fun k hk => ?_⟩
        rw [hadd, tb_lor, tb_shiftLeft_one, ih_tb k hk]
        have hkeq : (16 * q.1 + q.2 = k) ↔ (k / 16, k % 16) = q := by
          constructor
          · intro e; exact Prod.ext (by omega) (by omega)
          · intro e
            have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
            simp only at e1 e2; omega
        by_cases he : (k / 16, k % 16) = q
        · have e1 : k / 16 = q.1 := congrArg Prod.fst he
          have e2 : k % 16 = q.2 := congrArg Prod.snd he
          simp [e1, e2, hq_adj, hkeq.mpr he]
        · have he' : 16 * q.1 + q.2 ≠ k := fun c => he (hkeq.mp c)
          simp [he, he']
      · rw [ite_eq_right hq_adj, zero_add]
        refine ⟨ih_lt, fun k hk => ?_⟩
        rw [ih_tb k hk]
        by_cases he : (k / 16, k % 16) = q
        · have e1 : k / 16 = q.1 := congrArg Prod.fst he
          have e2 : k % 16 = q.2 := congrArg Prod.snd he
          simp [e1, e2, hq_adj]
        · simp [he]
  obtain ⟨hlt, htb⟩ := haux _ Subset.rfl
  refine ⟨hlt, fun u hu w hw => ?_⟩
  rw [tb_nb hw]
  change tb (mkGraph3 adj) _ = _
  unfold mkGraph3
  by_cases hu12 : u < 12
  · have h192 : 16 * u + w < 192 := by omega
    rw [htb (16 * u + w) h192]
    have hdiv : (16 * u + w) / 16 = u := by omega
    have hmod : (16 * u + w) % 16 = w := by omega
    rw [hdiv, hmod]
    by_cases hw12 : w < 12
    · simp [hu12, hw12]
    · simp [hu12, hw12]
  · have hge : 192 ≤ 16 * u + w := by omega
    rw [tb_of_ge hlt hge, ite_eq_right (by omega)]

/-! ## `mk3` properties, well-formedness, and `admissible` -/

theorem mk3_P_lt {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (G : ℕ) :
    (mk3 a b c G).P < 2 ^ 16 := by
  unfold mk3
  simp only [lor_eq]
  exact Nat.or_lt_two_pow (fullM_lt ha (by norm_num))
    (Nat.or_lt_two_pow (fullM_lt hb (by norm_num)) (fullM_lt hc (by norm_num)))

theorem tb_mk3_P {a b c G u : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    tb (mk3 a b c G).P u =
      decide ((u / 4 = 0 ∧ u % 4 < a) ∨ (u / 4 = 1 ∧ u % 4 < b) ∨ (u / 4 = 2 ∧ u % 4 < c)) := by
  unfold mk3
  simp only [tb_lor, tb_fullM ha, tb_fullM hb, tb_fullM hc]
  by_cases h0 : u / 4 = 0 ∧ u % 4 < a <;>
  by_cases h1 : u / 4 = 1 ∧ u % 4 < b <;>
  by_cases h2 : u / 4 = 2 ∧ u % 4 < c <;> simp [h0, h1, h2]

theorem mk3_P_hi {a b c G : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    nib (mk3 a b c G).P 3 = 0 := by
  rw [mask_eq_zero_iff (show nib (mk3 a b c G).P 3 < 2 ^ 4 from nib_lt _ _)]
  intro x hx
  rw [tb_nib hx, tb_mk3_P ha hb hc]
  rw [decide_eq_false_iff_not]
  omega

/-- Well-formedness of a 3-row star `mk3 a b c G`. -/
def mk3Wf (a b c G : ℕ) : Prop :=
  a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 ∧
  ∀ u < 16, ∀ w < 16, tb ((mk3 a b c G).nb u) w = true →
    tb (mk3 a b c G).P u = true ∧ tb (mk3 a b c G).P w = true ∧ u / 4 ≠ w / 4 ∧
    tb ((mk3 a b c G).nb w) u = true

theorem mk3Wf_of_realizes {R : Type} [Fintype R] {G : Graph R} {D : Finset R} {x : Choice ↥(Dᶜ)}
    {a b c Gm : ℕ} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (h : Realizes G D x (mk3 a b c Gm) row lab) :
    mk3Wf a b c Gm :=
  ⟨ha, hb, hc, fun u hu w hw hnb =>
    let ⟨h1, h2, h3⟩ := h.G_wf u hu w hw hnb
    ⟨h1, h2, h3, by rwa [h.nb_symm hw hu]⟩⟩

theorem mk3Wf_of_sameBy {a b c G1 G2 : ℕ} {f : ℕ → ℕ}
    (hwf : mk3Wf a b c G1) (hhi : ∀ u < 16, ∀ w < 16, (12 ≤ u ∨ 12 ≤ w) →
      tb ((mk3 a b c G2).nb u) w = false)
    (hf_bij : ∀ u < 12, f u < 12 ∧ (∀ v < 12, f u = f v → u = v) ∧
      f u / 4 ≠ (if u / 4 = 0 then 3 else 3))
    (hrow_neq : ∀ u < 12, ∀ w < 12, u / 4 ≠ w / 4 → f u / 4 ≠ f w / 4)
    (hsame : sameBy f (mk3 a b c G1) (mk3 a b c G2) = true) :
    mk3Wf a b c G2 := by
  have hsurj : ∀ y < 12, ∃ u < 12, f u = y := by
    have hinj : Set.InjOn f ↑(Finset.range 12) := fun u hu v hv e =>
      (hf_bij u (mem_range.mp (mem_coe.mp hu))).2.1 v (mem_range.mp (mem_coe.mp hv)) e
    have him : (Finset.range 12).image f = Finset.range 12 := by
      apply eq_of_subset_of_card_le
      · intro y hy; obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
        exact mem_range.mpr (hf_bij u (mem_range.mp hu)).1
      · rw [card_image_of_injOn hinj]
    intro y hy
    have : y ∈ (Finset.range 12).image f := by rw [him]; exact mem_range.mpr hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp this
    exact ⟨u, mem_range.mp hu, rfl⟩
  unfold sameBy at hsame
  rw [all12_iff] at hsame
  have hP : ∀ u < 12, tb (mk3 a b c G1).P u = tb (mk3 a b c G2).P (f u) := fun u hu => by
    have h1 := hsame u hu; simp only [force_eq, Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
  have hnb : ∀ u < 12, ∀ w < 12, tb ((mk3 a b c G1).nb u) w = tb ((mk3 a b c G2).nb (f u)) (f w) :=
    fun u hu w hw => by
    have h1 := hsame u hu; simp only [force_eq, Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := h1.2
    cases h0 : (Nat.beq ((mk3 a b c G1).nb u) 0 && Nat.beq ((mk3 a b c G2).nb (f u)) 0)
    · simp only [h0, Bool.cond_false, all12_iff, beq_iff_eq] at h2; exact h2 w hw
    · simp only [Bool.and_eq_true, beq_eq_op, beq_iff_eq] at h0; rw [h0.1, h0.2, tb_zero, tb_zero]
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun u hu w hw h2 => ?_⟩
  have hu12 : u < 12 := by
    by_contra hc; have :=
      hhi u hu w hw (.inl (by omega)); rw [h2] at this; exact Bool.noConfusion this
  have hw12 : w < 12 := by
    by_contra hc; have :=
      hhi u hu w hw (.inr (by omega)); rw [h2] at this; exact Bool.noConfusion this
  obtain ⟨u0, hu0, rfl⟩ := hsurj u hu12
  obtain ⟨w0, hw0, rfl⟩ := hsurj w hw12
  rw [← hnb u0 hu0 w0 hw0] at h2
  obtain ⟨p1, p2, hne, hsym⟩ := hwf.2.2.2 u0 (by omega) w0 (by omega) h2
  exact ⟨by rwa [← hP u0 hu0], by rwa [← hP w0 hw0], hrow_neq u0 hu0 w0 hw0 hne, by
    rwa [← hnb w0 hw0 u0 hu0]⟩

/-! ## `admissible`: subgraph monotonicity, permutation invariance, and `Reduced G` -/

theorem linkOK_edges {S : Star} {i j : ℕ} :
    (sum4 fun a => pop4 (nib (S.nb (4 * i + a)) j)) =
      ((univ : Finset (Label × Label)).filter fun p =>
        tb (S.nb (4 * i + p.1.val)) (4 * j + p.2.val) = true).card := by
  rw [sum4_eq]
  simp only [pop4_nib_eq, card_filter, Fintype.sum_prod_type]

theorem linkOK_mono {S T : Star} {i j : ℕ} (hi : i < 3) (hj : j < 3)
    (hsub : ∀ u < 12, ∀ w < 12, tb (T.nb u) w = true → tb (S.nb u) w = true)
    (hsymS : ∀ u < 12, ∀ w < 12, tb (S.nb u) w = tb (S.nb w) u)
    (hsymT : ∀ u < 12, ∀ w < 12, tb (T.nb u) w = tb (T.nb w) u)
    (hS : linkOK S i j = true) : linkOK T i j = true := by
  unfold linkOK at hS ⊢
  simp only [force_eq, Bool.or_eq_true, Bool.and_eq_true] at hS ⊢
  rw [linkOK_edges (i := i) (j := j)] at hS ⊢
  set ES := (univ : Finset (Label × Label)).filter fun p =>
    tb (S.nb (4 * i + p.1.val)) (4 * j + p.2.val) = true
  set ET := (univ : Finset (Label × Label)).filter fun p =>
    tb (T.nb (4 * i + p.1.val)) (4 * j + p.2.val) = true
  have hsubE : ET ⊆ ES := fun ⟨a, b⟩ hab => by
    simp only [ET, ES, mem_filter, mem_univ, true_and] at hab ⊢
    exact hsub _ (by have := a.isLt; omega) _ (by have := b.isLt; omega) hab
  have hcard_le : ET.card ≤ ES.card := card_le_card hsubE
  by_cases h2 : ET.card ≤ 2
  · exact .inl (Nat.ble_eq_true_of_le h2)
  · right
    rcases hS with hS2 | ⟨hS3, hSw⟩
    · have := Nat.le_of_ble_eq_true hS2; omega
    · have hS3' : ES.card = 3 := Nat.eq_of_beq_eq_true hS3
      have hT3 : ET.card = 3 := by omega
      have hEq : ET = ES := eq_of_subset_of_card_le hsubE (by omega)
      have hnb_eq : ∀ a b : Label, tb (T.nb (4 * i + a.val)) (4 * j + b.val) =
          tb (S.nb (4 * i + a.val)) (4 * j + b.val) := by
        intro a b
        have := Finset.ext_iff.mp hEq (a, b)
        simp only [ET, ES, mem_filter, mem_univ, true_and] at this
        exact Bool.eq_iff_iff.mpr this
      have hnb_eq' : ∀ a b : Label, tb (T.nb (4 * j + b.val)) (4 * i + a.val) =
          tb (S.nb (4 * j + b.val)) (4 * i + a.val) := by
        intro a b
        have ha := a.isLt; have hb := b.isLt
        rw [hsymT _ (by omega) _ (by omega), hsymS _ (by omega) _ (by omega)]
        exact hnb_eq a b
      refine ⟨by rw [hT3]; rfl, ?_⟩
      rw [any4_iff] at hSw ⊢
      obtain ⟨a, ha⟩ := hSw
      simp only [Bool.and_eq_true, any4_iff] at ha
      obtain ⟨ha2, b, hb1, hb2⟩ := ha
      refine ⟨a, ?_⟩
      simp only [Bool.and_eq_true, any4_iff]
      refine ⟨?_, b, ?_, ?_⟩
      · rw [pop4_nib_eq] at ha2 ⊢
        simpa only [hnb_eq] using ha2
      · rwa [hnb_eq]
      · rw [pop4_nib_eq] at hb2 ⊢
        simpa only [hnb_eq'] using hb2

theorem admissible_mono {S T : Star}
    (hsub : ∀ u < 12, ∀ w < 12, tb (T.nb u) w = true → tb (S.nb u) w = true)
    (hhiT : ∀ u < 12, ∀ w, 12 ≤ w → w < 16 → tb (T.nb u) w = false)
    (hsymS : ∀ u < 12, ∀ w < 12, tb (S.nb u) w = tb (S.nb w) u)
    (hsymT : ∀ u < 12, ∀ w < 12, tb (T.nb u) w = tb (T.nb w) u)
    (hS : admissible S = true) : admissible T = true := by
  unfold admissible at hS ⊢
  simp only [Bool.and_eq_true, all12_iff] at hS ⊢
  obtain ⟨hdeg, h01, h02, h12⟩ := hS
  refine ⟨fun u hu => ?_, linkOK_mono (by norm_num) (by norm_num) hsub hsymS hsymT h01,
    linkOK_mono (by norm_num) (by norm_num) hsub hsymS hsymT h02,
    linkOK_mono (by norm_num) (by norm_num) hsub hsymS hsymT h12⟩
  have hdS := Nat.le_of_ble_eq_true (hdeg u hu)
  apply Nat.ble_eq_true_of_le
  refine le_trans ?_ hdS
  rw [pop_eq_card, pop_eq_card]
  refine card_le_card fun w hw => ?_
  obtain ⟨hw16, htb⟩ := mem_filter.mp hw
  have h16 := mem_range.mp hw16
  have hw12 : w < 12 := by
    by_contra hc; have := hhiT u hu w (by omega) h16; rw [htb] at this; exact Bool.noConfusion this
  exact mem_filter.mpr ⟨hw16, hsub u hu w hw12 htb⟩

/-- Within-row permutation of 3-row labels by `σ : ℕ → Equiv.Perm Label`. -/
def relabPerm (σ : ℕ → Equiv.Perm Label) (v : ℕ) : ℕ :=
  4 * (v / 4) + (σ (v / 4) ⟨v % 4, Nat.mod_lt v (by norm_num)⟩).val

theorem relabPerm_lt (σ : ℕ → Equiv.Perm Label) {v : ℕ} (hv : v < 12) : relabPerm σ v < 12 := by
  unfold relabPerm; have := (σ (v / 4) ⟨v % 4, Nat.mod_lt v (by norm_num)⟩).isLt; omega

theorem relabPerm_div (σ : ℕ → Equiv.Perm Label) (v : ℕ) : relabPerm σ v / 4 = v / 4 := by
  unfold relabPerm; have := (σ (v / 4) ⟨v % 4, Nat.mod_lt v (by norm_num)⟩).isLt; omega

theorem relabPerm_row (σ : ℕ → Equiv.Perm Label) (i : ℕ) (a : Label) :
    relabPerm σ (4 * i + a.val) = 4 * i + (σ i a).val := by
  unfold relabPerm
  have ha := a.isLt
  have hd : (4 * i + a.val) / 4 = i := by omega
  have hm : (⟨(4 * i + a.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Label) = a :=
    Fin.ext (by dsimp only; omega)
  rw [hd, hm]

theorem relabPerm_comp (σ1 σ2 : ℕ → Equiv.Perm Label) (v : ℕ) :
    relabPerm σ2 (relabPerm σ1 v) = relabPerm (fun i => (σ1 i).trans (σ2 i)) v := by
  unfold relabPerm
  have hlt := (σ1 (v / 4) ⟨v % 4, Nat.mod_lt v (by norm_num)⟩).isLt
  have hd : (4 * (v / 4) + (σ1 (v / 4) ⟨v % 4, Nat.mod_lt v (by norm_num)⟩).val) / 4 =
      v / 4 := by omega
  have hm : (⟨(4 * (v / 4) + (σ1 (v / 4) ⟨v % 4, Nat.mod_lt v (by norm_num)⟩).val) % 4,
      Nat.mod_lt _ (by norm_num)⟩ : Label) = σ1 (v / 4) ⟨v % 4, Nat.mod_lt v (by norm_num)⟩ :=
        Fin.ext (by dsimp only; omega)
  rw [hd, hm]
  rfl

theorem relab_eq_relabPerm {p q r : ℕ} (hp : p < 24) (hq : q < 24) (hr : r < 24) (v : ℕ)
    (hv : v < 12) :
    relab p q r v =
      relabPerm
      (fun i => if i = 0 then permEquiv p hp else if i = 1 then permEquiv q hq else permEquiv r hr)
      v := by
  unfold relab relabPerm
  have hdiv : v / 4 = 0 ∨ v / 4 = 1 ∨ v / 4 = 2 := by omega
  rcases hdiv with hd | hd | hd
  · rw [hd]; simp only [↓reduceIte, mul_zero, zero_add, permEquiv_val]; congr 1; omega
  · rw [hd]; simp only [one_ne_zero, ↓reduceIte, mul_one, permEquiv_val]; congr 1; congr 1; omega
  · rw [hd]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, permEquiv_val]; congr
      1; congr 1; omega

theorem sameBy_iff {f : ℕ → ℕ} {S T : Star} :
    sameBy f S T = true ↔
      (∀ u < 12, tb S.P u = tb T.P (f u)) ∧
      (∀ u < 12, ∀ w < 12, tb (S.nb u) w = tb (T.nb (f u)) (f w)) := by
  unfold sameBy
  rw [all12_iff]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun u hu w hw => ?_⟩
    · have h1 := h u hu; simp only [force_eq, Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
    · have h1 := h u hu; simp only [force_eq, Bool.and_eq_true, beq_iff_eq] at h1
      have h2 := h1.2
      cases h0 : (Nat.beq (S.nb u) 0 && Nat.beq (T.nb (f u)) 0)
      · simp only [h0, Bool.cond_false, all12_iff, beq_iff_eq] at h2; exact h2 w hw
      · simp only [Bool.and_eq_true, beq_eq_op, beq_iff_eq] at h0; rw [h0.1, h0.2, tb_zero, tb_zero]
  · intro ⟨hP, hnb⟩ u hu
    simp only [force_eq, Bool.and_eq_true, beq_iff_eq]
    refine ⟨hP u hu, ?_⟩
    cases h0 : (Nat.beq (S.nb u) 0 && Nat.beq (T.nb (f u)) 0)
    · simp only [Bool.cond_false, all12_iff, beq_iff_eq]
      exact fun w hw => hnb u hu w hw
    · rfl

theorem sameBy_comp {f g : ℕ → ℕ} {S T U : Star}
    (hf : ∀ u < 12, f u < 12)
    (h1 : sameBy f S T = true) (h2 : sameBy g T U = true) :
    sameBy (fun v => g (f v)) S U = true := by
  rw [sameBy_iff] at h1
  rw [sameBy_iff] at h2
  rw [sameBy_iff]
  exact ⟨fun u hu => (h1.1 u hu).trans (h2.1 (f u) (hf u hu)),
    fun u hu w hw => (h1.2 u hu w hw).trans (h2.2 (f u) (hf u hu) (f w) (hf w hw))⟩

theorem sameBy_congr {f g : ℕ → ℕ} {S T : Star} (hfg : ∀ u < 12, f u = g u)
    (h : sameBy f S T = true) : sameBy g S T = true := by
  rw [sameBy_iff] at h
  rw [sameBy_iff]
  exact ⟨fun u hu => hfg u hu ▸ h.1 u hu, fun u hu w hw => hfg u hu ▸ hfg w hw ▸ h.2 u hu w hw⟩

theorem admissible_of_sameBy_perm {S T : Star} {σ : ℕ → Equiv.Perm Label}
    (hhiS : ∀ u < 12, ∀ w, 12 ≤ w → w < 16 → tb (S.nb u) w = false)
    (hhiT : ∀ u < 12, ∀ w, 12 ≤ w → w < 16 → tb (T.nb u) w = false)
    (hsame : sameBy (relabPerm σ) S T = true) (hS : admissible S = true) :
    admissible T = true := by
  rw [sameBy_iff] at hsame
  obtain ⟨_, hnb⟩ := hsame
  have hnb_row : ∀ i < 3, ∀ j < 3, ∀ a b : Label,
      tb (S.nb (4 * i + a.val)) (4 * j + b.val) = tb (T.nb (4 * i + (σ i a).val))
        (4 * j + (σ j b).val) := by
    intro i hi j hj a b
    have := hnb (4 * i + a.val) (by have := a.isLt; omega) (4 * j + b.val)
        (by have := b.isLt; omega)
    rwa [relabPerm_row, relabPerm_row] at this
  have hpop_nib : ∀ i < 3, ∀ j < 3, ∀ a : Label,
      pop4 (nib (T.nb (4 * i + (σ i a).val)) j) = pop4 (nib (S.nb (4 * i + a.val)) j) := by
    intro i hi j hj a
    rw [pop4_nib_eq, pop4_nib_eq]
    symm
    refine Finset.card_bij (fun b _ => σ j b) ?_ ?_ ?_
    · intro b hb; rw [mem_filter] at hb ⊢; exact ⟨mem_univ _, by
        rw [← hnb_row i hi j hj a b]; exact hb.2⟩
    · intro b1 _ b2 _ e; exact (σ j).injective e
    · intro c hc; refine ⟨(σ j).symm c, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
      rw [hnb_row i hi j hj a ((σ j).symm c), Equiv.apply_symm_apply]; exact (mem_filter.mp hc).2
  have hpop_eq : ∀ i < 3, ∀ a : Label, pop (T.nb (4 * i + (σ i a).val)) =
      pop (S.nb (4 * i + a.val)) := by
    intro i hi a
    have hT3 : pop4 (nib (T.nb (4 * i + (σ i a).val)) 3) = 0 := by
      rw [pop4_nib_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ htb
      have h1 := hhiT (4 * i + (σ i a).val) (by have := (σ i a).isLt; omega) (4 * 3 + b.val)
          (by omega) (by have := b.isLt; omega)
      rw [htb] at h1; exact Bool.noConfusion h1
    have hS3 : pop4 (nib (S.nb (4 * i + a.val)) 3) = 0 := by
      rw [pop4_nib_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ htb
      have h1 := hhiS (4 * i + a.val) (by have := a.isLt; omega) (4 * 3 + b.val) (by omega)
          (by have := b.isLt; omega)
      rw [htb] at h1; exact Bool.noConfusion h1
    unfold pop
    rw [hT3, hS3, hpop_nib i hi 0 (by norm_num) a, hpop_nib i hi 1 (by norm_num) a,
      hpop_nib i hi 2 (by norm_num) a]
  have hlink : ∀ i < 3, ∀ j < 3, linkOK S i j = true → linkOK T i j = true := by
    intro i hi j hj hL
    unfold linkOK at hL ⊢
    simp only [force_eq, Bool.or_eq_true, Bool.and_eq_true, sum4_eq] at hL ⊢
    have he_eq : (∑ a : Label, pop4 (nib (T.nb (4 * i + a.val)) j)) =
        ∑ a : Label, pop4 (nib (S.nb (4 * i + a.val)) j) := by
      symm
      refine Finset.sum_bij (fun a _ => σ i a) (fun _ _ => mem_univ _)
        (fun _ _ _ _ e => (σ i).injective e)
          (fun c _ => ⟨(σ i).symm c, mem_univ _, Equiv.apply_symm_apply _ _⟩)
        (fun a _ => (hpop_nib i hi j hj a).symm)
    rw [he_eq]
    rcases hL with h2 | ⟨h3, hw⟩
    · exact .inl h2
    · right
      refine ⟨h3, ?_⟩
      rw [any4_iff] at hw ⊢
      obtain ⟨a, ha⟩ := hw
      simp only [Bool.and_eq_true, any4_iff] at ha
      obtain ⟨ha2, b, hb1, hb2⟩ := ha
      refine ⟨σ i a, ?_⟩
      simp only [Bool.and_eq_true, any4_iff]
      refine ⟨by rwa [hpop_nib i hi j hj a], σ j b, by rwa [← hnb_row i hi j hj a b], by
        rwa [hpop_nib j hj i hi b]⟩
  unfold admissible at hS ⊢
  simp only [Bool.and_eq_true, all12_iff] at hS ⊢
  obtain ⟨hdeg, h01, h02, h12⟩ := hS
  refine ⟨fun u hu => ?_, hlink 0 (by norm_num) 1 (by norm_num) h01,
    hlink 0 (by norm_num) 2 (by norm_num) h02, hlink 1 (by norm_num) 2 (by norm_num) h12⟩
  let a := (σ (u / 4)).symm ⟨u % 4, by omega⟩
  have heu : 4 * (u / 4) + (σ (u / 4) a).val = u := by
    simp only [a, Equiv.apply_symm_apply]; omega
  rw [← heu, hpop_eq (u / 4) (by omega) a]
  exact hdeg (4 * (u / 4) + a.val) (by have := a.isLt; omega)

/-! ## `admissible` holds for any 3-row realization of a `Reduced G` graph -/

theorem admissible_of_realizes {R : Type} [Fintype R] {G : Graph R} (hred : Reduced G)
    {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}
    (hn : S.n = 3) (hR : Realizes G D x S row lab) : admissible S = true := by
  have hdeg : ∀ u < 12, Nat.ble (pop (S.nb u)) 2 = true := by
    intro u hu
    apply Nat.ble_eq_true_of_le
    cases hPu : tb S.P u
    · have h0 : S.nb u = 0 := by
        rw [mask_eq_zero_iff (nb_lt S u)]
        intro w hw
        cases htb : tb (S.nb u) w
        · rfl
        · have := (hR.G_wf u (by omega) w hw htb).1; rw [hPu] at this; exact Bool.noConfusion this
      rw [h0]; decide
    · rw [pop_eq_card]
      have hsub : ((Finset.range 16).filter fun w => tb (S.nb u) w = true).card ≤
          (nbrs G (row (u / 4), lab (u / 4) ⟨u % 4, by omega⟩)).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => (row (w / 4), lab (w / 4) ⟨w % 4, by omega⟩)) ?_ ?_
        · intro w hw
          obtain ⟨hw16, htb⟩ := mem_filter.mp (mem_coe.mp hw)
          obtain ⟨_, hPw, _⟩ := hR.G_wf u (by omega) w (mem_range.mp hw16) htb
          have hdiv := hR.tb_P_div_lt hPw
          have eu : 4 * (u / 4) + u % 4 = u := by omega
          have ew : 4 * (w / 4) + w % 4 = w := by omega
          rw [mem_coe, mem_nbrs]
          exact (hR.adj (u / 4) (by omega) (w / 4) hdiv ⟨u % 4, by omega⟩ ⟨w % 4, by omega⟩
            (by simpa [eu] using hPu) (by simpa [ew] using hPw)).mp (by simpa [eu, ew] using htb)
        · intro w1 hw1 w2 hw2 e
          obtain ⟨h16_1, htb1⟩ := mem_filter.mp (mem_coe.mp hw1)
          obtain ⟨h16_2, htb2⟩ := mem_filter.mp (mem_coe.mp hw2)
          have hP1 := (hR.G_wf u (by omega) w1 (mem_range.mp h16_1) htb1).2.1
          have hP2 := (hR.G_wf u (by omega) w2 (mem_range.mp h16_2) htb2).2.1
          have hd := hR.row_inj _ (hR.tb_P_div_lt hP1) _ (hR.tb_P_div_lt hP2) (congrArg Prod.fst e)
          have hs := congrArg Prod.snd e; simp only [hd] at hs
          have hm := congrArg Fin.val ((lab (w2 / 4)).injective hs); simp only at hm
          omega
      exact hsub.trans (nbrs_card _)
  have hlink : ∀ i < 3, ∀ j < 3, i ≠ j → linkOK S i j = true := by
    intro i hi j hj hij
    have hrij : row i ≠ row j := fun e => hij (hR.row_inj i (by omega) j (by omega) e)
    unfold linkOK
    simp only [force_eq, Bool.or_eq_true, Bool.and_eq_true]
    rw [linkOK_edges (i := i) (j := j)]
    set E := (univ : Finset (Label × Label)).filter fun p =>
      tb (S.nb (4 * i + p.1.val)) (4 * j + p.2.val) = true
    have hE_sub : E.image (fun p => (lab i p.1, lab j p.2)) ⊆ link G (row i) (row j) := by
      intro q hq
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hq
      have htb := (mem_filter.mp hab).2
      obtain ⟨hPa, hPb, _⟩ := hR.G_wf _ (by have := a.isLt; omega) _ (by have := b.isLt; omega) htb
      rw [DegreeTwo.mem_link]
      exact (hR.adj i (by omega) j (by omega) a b hPa hPb).mp htb
    have hinj : Set.InjOn (fun p : Label × Label => (lab i p.1, lab j p.2)) ↑E := by
      rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext ((lab i).injective e.1) ((lab j).injective e.2)
    have hcard_le : E.card ≤ (link G (row i) (row j)).card := by
      rw [← card_image_of_injOn hinj]; exact card_le_card hE_sub
    rcases hred.sparse.links (row i) (row j) hrij with h2 | h9
    · exact .inl (Nat.ble_eq_true_of_le (hcard_le.trans h2))
    · by_cases hE2 : E.card ≤ 2
      · exact .inl (Nat.ble_eq_true_of_le hE2)
      · right
        obtain ⟨a0, a1, a2, b0, b1, b2, u, v, w, ha01, _, _, hb01, _, _, hlnk, _⟩ := h9
        have hlnk_card : (link G (row i) (row j)).card = 3 := by
          rw [hlnk, card_insert_of_notMem (by simp [hb01, ha01]), card_pair (by simp [ha01])]
        have hE3 : E.card = 3 := by omega
        have hEq : E.image (fun p => (lab i p.1, lab j p.2)) = link G (row i) (row j) :=
          eq_of_subset_of_card_le hE_sub (by rw [card_image_of_injOn hinj, hE3, hlnk_card])
        have hmem_E : ∀ c d : Label, (c, d) ∈ link G (row i) (row j) →
            tb (S.nb (4 * i + ((lab i).symm c).val)) (4 * j + ((lab j).symm d).val) = true := by
          intro c d hcd
          rw [← hEq] at hcd
          obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.mp hcd
          simp only [Prod.mk.injEq] at he
          have ha' : (lab i).symm c = a := by rw [← he.1, Equiv.symm_apply_apply]
          have hb' : (lab j).symm d = b := by rw [← he.2, Equiv.symm_apply_apply]
          rw [ha', hb']; exact (mem_filter.mp hab).2
        have h00 := hmem_E a0 b0 (by rw [hlnk]; simp)
        have h01' := hmem_E a0 b1 (by rw [hlnk]; simp)
        have h10 := hmem_E a1 b0 (by rw [hlnk]; simp)
        have h00' : tb (S.nb (4 * j + ((lab j).symm b0).val))
            (4 * i + ((lab i).symm a0).val) = true := by
          rw [hR.nb_symm (by have := ((lab j).symm b0).isLt; omega)
            (by have := ((lab i).symm a0).isLt; omega)]; exact h00
        have h10' : tb (S.nb (4 * j + ((lab j).symm b0).val))
            (4 * i + ((lab i).symm a1).val) = true := by
          rw [hR.nb_symm (by have := ((lab j).symm b0).isLt; omega)
            (by have := ((lab i).symm a1).isLt; omega)]; exact h10
        refine ⟨by rw [hE3]; rfl, ?_⟩
        rw [any4_iff]
        refine ⟨(lab i).symm a0, ?_⟩
        simp only [Bool.and_eq_true, any4_iff]
        have hcard_a0 : pop4 (nib (S.nb (4 * i + ((lab i).symm a0).val)) j) = 2 := by
          rw [pop4_nib_eq]
          have he : (univ.filter fun b : Label =>
            tb (S.nb (4 * i + ((lab i).symm a0).val)) (4 * j + b.val) = true) =
              {(lab j).symm b0, (lab j).symm b1} := by
            ext b; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro htb
              have hm : (a0, lab j b) ∈ link G (row i) (row j) := by
                rw [← hEq]; exact mem_image.mpr
                  ⟨((lab i).symm a0, b), mem_filter.mpr ⟨mem_univ _, htb⟩, by simp⟩
              rw [hlnk, mem_insert, mem_insert, mem_singleton] at hm
              rcases hm with e | e | e
              · exact .inl ((lab j).eq_symm_apply.mpr (congrArg Prod.snd e))
              · exact .inr ((lab j).eq_symm_apply.mpr (congrArg Prod.snd e))
              · exact absurd (congrArg Prod.fst e) ha01
            · rintro (rfl | rfl) <;> assumption
          rw [he, card_pair (fun e => hb01 ((lab j).symm.injective e))]
        have hcard_b0 : pop4 (nib (S.nb (4 * j + ((lab j).symm b0).val)) i) = 2 := by
          rw [pop4_nib_eq]
          have he : (univ.filter fun a : Label =>
            tb (S.nb (4 * j + ((lab j).symm b0).val)) (4 * i + a.val) = true) =
              {(lab i).symm a0, (lab i).symm a1} := by
            ext a; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro htb
              have htb' : tb (S.nb (4 * i + a.val)) (4 * j + ((lab j).symm b0).val) = true := by
                rwa [hR.nb_symm (by have := a.isLt; omega)
                  (by have := ((lab j).symm b0).isLt; omega)]
              have hm : (lab i a, b0) ∈ link G (row i) (row j) := by
                rw [← hEq]; exact mem_image.mpr
                  ⟨(a, (lab j).symm b0), mem_filter.mpr ⟨mem_univ _, htb'⟩, by simp⟩
              rw [hlnk, mem_insert, mem_insert, mem_singleton] at hm
              rcases hm with e | e | e
              · exact .inl ((lab i).eq_symm_apply.mpr (congrArg Prod.fst e))
              · exact absurd (congrArg Prod.snd e) hb01
              · exact .inr ((lab i).eq_symm_apply.mpr (congrArg Prod.fst e))
            · rintro (rfl | rfl) <;> assumption
          rw [he, card_pair (fun e => ha01 ((lab i).symm.injective e))]
        exact ⟨by rw [hcard_a0]; rfl, (lab j).symm b0, h00, by rw [hcard_b0]; rfl⟩
  unfold admissible
  simp only [Bool.and_eq_true, all12_iff]
  exact ⟨hdeg, hlink 0 (by norm_num) 1 (by norm_num) (by decide),
    hlink 0 (by norm_num) 2 (by norm_num) (by decide),
      hlink 1 (by norm_num) 2 (by norm_num) (by decide)⟩

/-! ## Building an `mk3` realization from any three distinct rows -/

/-- Any subset `A` of `Label` can be placed in positions `0 .. A.card - 1` by a permutation of
`Label`. -/
theorem exists_perm_alive_first (A : Finset Label) :
    ∃ π : Equiv.Perm Label, ∀ a : Label, π a ∈ A ↔ a.val < A.card := by
  have hc : A.card ≤ 4 := (card_le_univ _).trans (by simp)
  have h1 : (univ.filter fun a : Label => a.val < A.card).card = A.card := by
    have : ∀ k : Fin 5, (univ.filter fun a : Label => a.val < k.val).card = k.val := by decide
    exact this ⟨A.card, by omega⟩
  have h2 : (univ.filter fun a : Label => ¬ a.val < A.card).card = (univ \ A).card := by
    have hs1 :=
      card_filter_add_card_filter_not (s := (univ : Finset Label)) (fun a => a.val < A.card)
    have hs2 := card_sdiff_of_subset (subset_univ A)
    simp only [card_univ, Fintype.card_fin] at hs1 hs2
    omega
  let e1 : {a : Label // a.val < A.card} ≃ {b : Label // b ∈ A} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype, h1])
  let e2 : {a : Label // ¬ a.val < A.card} ≃ {b : Label // b ∉ A} :=
    Fintype.equivOfCardEq
      (by rw [Fintype.card_subtype, Fintype.card_subtype, h2]; congr 1; ext b; simp)
  let f : Label → Label := fun a =>
    if h : a.val < A.card then (e1 ⟨a, h⟩).1 else (e2 ⟨a, h⟩).1
  have hinj : Function.Injective f := by
    intro a1 a2 he
    dsimp only [f] at he
    split_ifs at he with h1' h2' h2'
    · have := congrArg Subtype.val (e1.injective (Subtype.ext he)); exact this
    · exact absurd (he ▸ (e1 ⟨a1, h1'⟩).2) (e2 ⟨a2, h2'⟩).2
    · exact absurd (he.symm ▸ (e1 ⟨a2, h2'⟩).2) (e2 ⟨a1, h1'⟩).2
    · have := congrArg Subtype.val (e2.injective (Subtype.ext he)); exact this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun a => ?_⟩
  show f a ∈ A ↔ a.val < A.card
  dsimp only [f]
  split_ifs with hlt
  · exact ⟨fun _ => hlt, fun _ => (e1 ⟨a, hlt⟩).2⟩
  · exact ⟨fun hm => absurd hm (e2 ⟨a, hlt⟩).2, fun hm => absurd hm hlt⟩

/-- Placing `A` in `0 .. A.card - 1` and a chosen `v0 ∈ A` at `A.card - 1`. -/
theorem exists_perm_alive_last (A : Finset Label) {v0 : Label} (hv0 : v0 ∈ A) :
    ∃ π : Equiv.Perm Label, (∀ a : Label, π a ∈ A ↔ a.val < A.card) ∧
      π ⟨A.card - 1, by
        have := card_pos.mpr ⟨v0, hv0⟩
        have := (card_le_univ A).trans (by simp : (univ : Finset Label).card = 4).le
        omega⟩ = v0 := by
  obtain ⟨π0, hπ0⟩ := exists_perm_alive_first A
  have hpos : 0 < A.card := card_pos.mpr ⟨v0, hv0⟩
  have hle : A.card ≤ 4 := (card_le_univ A).trans (by simp)
  let last : Label := ⟨A.card - 1, by omega⟩
  let pre := π0.symm v0
  have hpre_lt : pre.val < A.card := (hπ0 pre).mp (by simp [pre, hv0])
  let π := (Equiv.swap last pre).trans π0
  refine ⟨π, fun a => ?_, ?_⟩
  · simp only [π, Equiv.trans_apply, hπ0]
    by_cases h1 : a = last
    · subst h1; rw [Equiv.swap_apply_left]; exact ⟨fun _ => by show A.card - 1 < A.card; omega,
        fun _ => hpre_lt⟩
    · by_cases h2 : a = pre
      · subst h2; rw [Equiv.swap_apply_right]; exact ⟨fun _ => hpre_lt, fun _ => by
          show A.card - 1 < A.card; omega⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · show π0 (Equiv.swap last pre last) = v0
    rw [Equiv.swap_apply_left]; exact π0.apply_symm_apply v0

/-- Construct a well-formed `mk3 a b c Gm` realizing three distinct rows `r0, r1, r2`. -/
theorem exists_mk3_of_three_rows {R : Type} [Fintype R] {G : Graph R} {r0 r1 r2 : R}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (x : Choice ↥(({r0, r1, r2} : Finset R)ᶜ))
    (lab : ℕ → Equiv.Perm Label) {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (hal0 : ∀ l : Label, (∀ r : ↥(({r0, r1, r2} : Finset R)ᶜ), ¬ G.adj (r0, lab 0 l) (r.1, x r)) ↔
      l.val < a)
    (hal1 : ∀ l : Label, (∀ r : ↥(({r0, r1, r2} : Finset R)ᶜ), ¬ G.adj (r1, lab 1 l) (r.1, x r)) ↔
      l.val < b)
    (hal2 : ∀ l : Label, (∀ r : ↥(({r0, r1, r2} : Finset R)ᶜ), ¬ G.adj (r2, lab 2 l) (r.1, x r)) ↔
      l.val < c) :
    let row : ℕ → R := fun i => if i = 0 then r0 else if i = 1 then r1 else r2
    ∃ Gm, Realizes G {r0, r1, r2} x (mk3 a b c Gm) row lab := by
  intro row
  let adj : ℕ → ℕ → Bool := fun u w =>
    decide (u < 12 ∧ w < 12 ∧ u / 4 ≠ w / 4 ∧
      tb (mk3 a b c 0).P u = true ∧ tb (mk3 a b c 0).P w = true ∧
      G.adj (row (u / 4), lab (u / 4) ⟨u % 4, by omega⟩)
        (row (w / 4), lab (w / 4) ⟨w % 4, by omega⟩))
  refine ⟨mkGraph3 adj, ?_⟩
  have hspec := (mkGraph3_spec adj).2
  have hP_eq : ∀ u, tb (mk3 a b c (mkGraph3 adj)).P u = tb (mk3 a b c 0).P u := fun u => by
    rw [tb_mk3_P ha hb hc, tb_mk3_P ha hb hc]
  refine
    { n_le := show 3 ≤ 4 by norm_num
      P_lt := mk3_P_lt ha hb hc _
      G_wf := fun u hu w hw hnb => by
        have h1 : tb ((mk3 a b c (mkGraph3 adj)).nb u) w =
            tb ((⟨3, 0, mkGraph3 adj⟩ : Star).nb u) w := rfl
        rw [h1, hspec u hu w hw] at hnb
        split_ifs at hnb with h12'
        · simp only [adj, decide_eq_true_eq] at hnb
          exact ⟨(hP_eq u).trans hnb.2.2.2.1, (hP_eq w).trans hnb.2.2.2.2.1, hnb.2.2.1⟩
      row_inj := fun i hi j hj e => by
        change i < 3 at hi; change j < 3 at hj
        interval_cases i <;> interval_cases j <;> simp_all [row]
      row_mem := fun i hi => by
        change i < 3 at hi
        interval_cases i <;> simp [row]
      card_D := by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]; rfl
      P_hi := fun i hi1 hi2 => by
        change 3 ≤ i at hi1
        have : i = 3 := by omega
        subst this; exact mk3_P_hi ha hb hc
      alive := fun i hi l => by
        change i < 3 at hi
        rw [tb_mk3_P ha hb hc, decide_eq_true_eq]
        have hl := l.isLt
        have hd : (4 * i + l.val) / 4 = i := by omega
        have hm : (4 * i + l.val) % 4 = l.val := by omega
        rw [hd, hm]
        interval_cases i
        · simp only [row, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, false_and,
            or_false, true_and]
          exact (hal0 l).symm
        · simp only [row, one_ne_zero, ↓reduceIte, OfNat.one_ne_ofNat, false_and, false_or,
            or_false, true_and]
          exact (hal1 l).symm
        · simp only [row, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, false_and,
            false_or, true_and]
          exact (hal2 l).symm
      adj := fun i hi j hj l1 l2 hP1 hP2 => by
        change i < 3 at hi; change j < 3 at hj
        have hl1 := l1.isLt; have hl2 := l2.isLt
        have h1 : tb ((mk3 a b c (mkGraph3 adj)).nb (4 * i + l1.val)) (4 * j + l2.val) =
            tb ((⟨3, 0, mkGraph3 adj⟩ : Star).nb (4 * i + l1.val)) (4 * j + l2.val) := rfl
        rw [h1, hspec _ (by omega) _ (by omega), ite_eq_left ⟨by omega, by omega⟩]
        simp only [adj, decide_eq_true_eq]
        have hd1 : (4 * i + l1.val) / 4 = i := by omega
        have hd2 : (4 * j + l2.val) / 4 = j := by omega
        have hm1 : (⟨(4 * i + l1.val) % 4, by omega⟩ : Label) = l1 := Fin.ext (by dsimp only; omega)
        have hm2 : (⟨(4 * j + l2.val) % 4, by omega⟩ : Label) = l2 := Fin.ext (by dsimp only; omega)
        rw [hd1, hd2, hm1, hm2]
        constructor
        · intro h; exact h.2.2.2.2.2
        · intro hadj
          have hij : i ≠ j := by
            intro e; subst e; exact G.cross hadj rfl
          exact ⟨by omega, by omega, hij, (hP_eq _).symm.trans hP1,
            (hP_eq _).symm.trans hP2, hadj⟩ }

/-! ## `Realizes.of_sameBy_perm` -/

theorem Realizes.of_sameBy_perm {R : Type} [Fintype R] {G : Graph R} {D : Finset R}
    {x : Choice ↥(Dᶜ)}
    {S T : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}
    (h : Realizes G D x S row lab) (hn : S.n = 3) (hTn : T.n = 3) (hTP : T.P < 2 ^ 16)
    (hTG : ∀ u < 16, ∀ w < 16, tb (T.nb u) w = true → tb T.P u = true ∧ tb T.P w = true ∧
      u / 4 ≠ w / 4)
    (hThi : nib T.P 3 = 0)
    (σ : ℕ → Equiv.Perm Label) (hsame : sameBy (relabPerm σ) S T = true) :
    let lab' : ℕ → Equiv.Perm Label := fun i => (σ i).symm.trans (lab i)
    Realizes G D x T row lab' ∧
    ∀ i < 3, ∀ a : Label, (row i, lab' i (σ i a)) = (row i, lab i a) := by
  intro lab'
  have hhiS : ∀ u < 12, ∀ w, 12 ≤ w → w < 16 → tb (S.nb u) w = false := fun u hu w hw1 hw2 => by
    cases htb : tb (S.nb u) w
    · rfl
    · have hPw := (h.G_wf u (by omega) w hw2 htb).2.1
      have := h.tb_P_div_lt hPw; omega
  have hhiT : ∀ u < 12, ∀ w, 12 ≤ w → w < 16 → tb (T.nb u) w = false := fun u hu w hw1 hw2 => by
    cases htb : tb (T.nb u) w
    · rfl
    · have hPw := (hTG u (by omega) w hw2 htb).2.1
      have h1 := tb_nib (m := T.P) (i := 3) (a := w % 4) (by omega)
      rw [hThi, tb_zero, show 4 * 3 + w % 4 = w by omega] at h1
      rw [hPw] at h1; exact Bool.noConfusion h1
  rw [sameBy_iff] at hsame
  obtain ⟨hP_eq, hnb_eq⟩ := hsame
  refine ⟨?_, fun i _ a => by simp [lab']⟩
  refine
    { n_le := by omega
      P_lt := hTP
      G_wf := hTG
      row_inj := fun i hi j hj e => h.row_inj i (by omega) j (by omega) e
      row_mem := fun i hi => h.row_mem i (by omega)
      card_D := by rw [h.card_D, hn, hTn]
      P_hi := fun i hi1 hi2 => by
        have h3 : i = 3 := by omega
        rw [h3]; exact hThi
      alive := fun i hi a => by
        let b := (σ i).symm a
        have hb : relabPerm σ (4 * i + b.val) = 4 * i + a.val := by
          rw [relabPerm_row]; simp [b]
        rw [← hb, ← hP_eq (4 * i + b.val) (by have := b.isLt; omega), h.alive i (by omega) b]
        rfl
      adj := fun i hi j hj a b hPa hPb => by
        let a0 := (σ i).symm a
        let b0 := (σ j).symm b
        have ha : relabPerm σ (4 * i + a0.val) = 4 * i + a.val := by rw [relabPerm_row]; simp [a0]
        have hb : relabPerm σ (4 * j + b0.val) = 4 * j + b.val := by rw [relabPerm_row]; simp [b0]
        rw [← ha, ← hb, ← hnb_eq _ (by have := a0.isLt; omega) _ (by have := b0.isLt; omega)]
        rw [← ha, ← hP_eq _ (by have := a0.isLt; omega)] at hPa
        rw [← hb, ← hP_eq _ (by have := b0.isLt; omega)] at hPb
        exact h.adj i (by omega) j (by omega) a0 b0 hPa hPb }

/-! ## One-label deletion and induction to `reps` -/

/-- Delete label `v` from the adjacency bitmask `G`. -/
def delLabelG (G v : ℕ) : ℕ :=
  mkGraph3 fun u w => decide (u ≠ v ∧ w ≠ v) && tb ((⟨3, 0, G⟩ : Star).nb u) w

theorem delLabelG_spec {a b c G v : ℕ} (hwf : mk3Wf a b c G) :
    ∀ u < 16, ∀ w < 16,
      tb ((⟨3, 0, delLabelG G v⟩ : Star).nb u) w =
        if u ≠ v ∧ w ≠ v then tb ((⟨3, 0, G⟩ : Star).nb u) w else false := by
  intro u hu w hw
  unfold delLabelG
  rw [(mkGraph3_spec _).2 u hu w hw]
  by_cases h12 : u < 12 ∧ w < 12
  · rw [ite_eq_left h12]
    by_cases hne : u ≠ v ∧ w ≠ v
    · simp [hne]
    · simp [hne]
  · rw [ite_eq_right h12]
    split_ifs with hne
    · symm
      cases htb : tb ((⟨3, 0, G⟩ : Star).nb u) w
      · rfl
      · exfalso
        have hP := hwf.2.2.2 u hu w hw htb
        have hu12 : u < 12 := by
          have := hP.1; rw [tb_mk3_P hwf.1 hwf.2.1 hwf.2.2.1, decide_eq_true_eq] at this; omega
        have hw12 : w < 12 := by
          have := hP.2.1; rw [tb_mk3_P hwf.1 hwf.2.1 hwf.2.2.1, decide_eq_true_eq] at this; omega
        exact h12 ⟨hu12, hw12⟩
    · rfl

/-- Image of a neighbour mask `N` under `relabPerm σ`. -/
def mapMask (σ : ℕ → Equiv.Perm Label) (N : ℕ) : ℕ :=
  ∑ u ∈ Finset.range 12, if tb N u = true then Nat.shiftLeft 1 (relabPerm σ u) else 0

theorem mapMask_spec (σ : ℕ → Equiv.Perm Label) (N : ℕ) :
    mapMask σ N < 2 ^ 12 ∧
    (∀ u < 12, tb (mapMask σ N) (relabPerm σ u) = tb N u) ∧
    pop (mapMask σ N) = ((Finset.range 12).filter fun u => tb N u = true).card := by
  have hinj : ∀ u1 u2, u1 < 12 → u2 < 12 → relabPerm σ u1 = relabPerm σ u2 → u1 = u2 := by
    intro u1 u2 h1 h2 e
    have hd : u1 / 4 = u2 / 4 := by
      have := congrArg (· / 4) e; rwa [relabPerm_div, relabPerm_div] at this
    unfold relabPerm at e
    rw [hd] at e
    have hm : (σ (u2 / 4) ⟨u1 % 4, Nat.mod_lt u1 (by norm_num)⟩).val =
        (σ (u2 / 4) ⟨u2 % 4, Nat.mod_lt u2 (by norm_num)⟩).val := by omega
    have hm' := congrArg Fin.val ((σ (u2 / 4)).injective (Fin.ext hm))
    simp only at hm'; omega
  have haux : ∀ S : Finset ℕ, S ⊆ Finset.range 12 →
      (∑ u ∈ S, if tb N u = true then Nat.shiftLeft 1 (relabPerm σ u) else 0) < 2 ^ 12 ∧
      ∀ v < 12,
        tb (∑ u ∈ S, if tb N u = true then Nat.shiftLeft 1 (relabPerm σ u) else 0) v = true ↔
        ∃ u ∈ S, tb N u = true ∧ relabPerm σ u = v := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => refine ⟨by norm_num, fun v _ => by simp [tb_zero]⟩
    | @insert q s hqs ih =>
      have hq12 : q < 12 := mem_range.mp (hS (mem_insert_self _ _))
      obtain ⟨ih_lt, ih_tb⟩ := ih ((subset_insert q s).trans hS)
      rw [sum_insert hqs]
      by_cases hNq : tb N q = true
      · rw [ite_eq_left hNq]
        set t := Nat.shiftLeft 1 (relabPerm σ q)
        set rest := ∑ u ∈ s, if tb N u = true then Nat.shiftLeft 1 (relabPerm σ u) else 0
        have ht_lt : t < 2 ^ 12 := by
          unfold t; rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by norm_num) (relabPerm_lt σ hq12)
        have hdisj : ∀ v, ¬ (tb t v = true ∧ tb rest v = true) := by
          intro v ⟨h1, h2⟩
          rw [tb_shiftLeft_one, decide_eq_true_eq] at h1
          have hv12 : v < 12 := by rw [← h1]; exact relabPerm_lt σ hq12
          obtain ⟨u, hus, _, huq⟩ := (ih_tb v hv12).mp h2
          have hu12 : u < 12 := mem_range.mp (hS (mem_insert_of_mem hus))
          have := hinj u q hu12 hq12 (huq.trans h1.symm)
          exact hqs (this ▸ hus)
        have hadd := add_eq_lor_of_disjoint t rest hdisj
        refine ⟨by rw [hadd, lor_eq]; exact Nat.or_lt_two_pow ht_lt ih_lt, fun v hv => ?_⟩
        rw [hadd, tb_lor, Bool.or_eq_true, tb_shiftLeft_one, decide_eq_true_eq, ih_tb v hv]
        constructor
        · rintro (h | ⟨u, hus, hNu, huv⟩)
          · exact ⟨q, mem_insert_self _ _, hNq, h⟩
          · exact ⟨u, mem_insert_of_mem hus, hNu, huv⟩
        · rintro ⟨u, hus, hNu, huv⟩
          rcases mem_insert.mp hus with rfl | hus'
          · exact .inl huv
          · exact .inr ⟨u, hus', hNu, huv⟩
      · rw [ite_eq_right hNq, zero_add]
        refine ⟨ih_lt, fun v hv => ?_⟩
        rw [ih_tb v hv]
        constructor
        · rintro ⟨u, hus, hNu, huv⟩; exact ⟨u, mem_insert_of_mem hus, hNu, huv⟩
        · rintro ⟨u, hus, hNu, huv⟩
          rcases mem_insert.mp hus with rfl | hus'
          · exact absurd hNu hNq
          · exact ⟨u, hus', hNu, huv⟩
  obtain ⟨hlt, htb⟩ := haux _ Subset.rfl
  refine ⟨hlt, fun u hu => ?_, ?_⟩
  · unfold mapMask
    rw [Bool.eq_iff_iff, htb (relabPerm σ u) (relabPerm_lt σ hu)]
    constructor
    · rintro ⟨u', hu', hNu', he⟩
      have := hinj u' u (mem_range.mp hu') hu he
      rwa [← this]
    · intro hNu; exact ⟨u, mem_range.mpr hu, hNu, rfl⟩
  · rw [pop_eq_card]
    symm
    refine Finset.card_bij (fun u _ => relabPerm σ u) ?_ ?_ ?_
    · intro u hu
      have hu12 := mem_range.mp (mem_filter.mp hu).1
      exact mem_filter.mpr ⟨mem_range.mpr (lt_trans (relabPerm_lt σ hu12) (by norm_num)),
        (htb _ (relabPerm_lt σ hu12)).mpr ⟨u, mem_range.mpr hu12, (mem_filter.mp hu).2, rfl⟩⟩
    · intro u1 hu1 u2 hu2 e
      exact hinj u1 u2 (mem_range.mp (mem_filter.mp hu1).1) (mem_range.mp (mem_filter.mp hu2).1) e
    · intro v hv
      obtain ⟨hv16, htv⟩ := mem_filter.mp hv
      have hv12 : v < 12 := tb_lt_pow hlt htv
      obtain ⟨u, hu, hNu, huv⟩ := (htb v hv12).mp htv
      exact ⟨u, mem_filter.mpr ⟨hu, hNu⟩, huv⟩

/-- No conflicts with labels of row 3. -/
def Hi (S : Star) : Prop := ∀ u < 12, ∀ w, 12 ≤ w → w < 16 → tb (S.nb u) w = false

theorem mk3Wf.hi {a b c G : ℕ} (h : mk3Wf a b c G) : Hi (mk3 a b c G) := fun u hu w hw1 hw2 => by
  cases htb : tb ((mk3 a b c G).nb u) w
  · rfl
  · have hPw := (h.2.2.2 u (by omega) w hw2 htb).2.1
    rw [tb_mk3_P h.1 h.2.1 h.2.2.1, decide_eq_true_eq] at hPw; omega

theorem Clean.hi {a b c G : ℕ} (h : Clean G) : Hi (mk3 a b c G) := fun u hu w hw1 hw2 =>
  h u (by omega) w hw2 (.inr hw1)

theorem mk3Wf.symm' {a b c G : ℕ} (h : mk3Wf a b c G) {u w : ℕ} (hu : u < 16) (hw : w < 16) :
    tb ((mk3 a b c G).nb u) w = tb ((mk3 a b c G).nb w) u := by
  cases h1 : tb ((mk3 a b c G).nb u) w
  · cases h2 : tb ((mk3 a b c G).nb w) u
    · rfl
    · have := (h.2.2.2 w hw u hu h2).2.2.2; rw [h1] at this; exact Bool.noConfusion this
  · exact (h.2.2.2 u hu w hw h1).2.2.2.symm

theorem mk3Wf.off {a b c G : ℕ} (h : mk3Wf a b c G) {u w : ℕ} (hu : u < 16) (hw : w < 16)
    (hP : tb (mk3 a b c G).P u = false ∨ tb (mk3 a b c G).P w = false) : tb ((mk3 a b c G).nb u)
      w = false := by
  cases h1 : tb ((mk3 a b c G).nb u) w
  · rfl
  · obtain ⟨p1, p2, _⟩ := h.2.2.2 u hu w hw h1
    rcases hP with hP | hP
    · rw [hP] at p1; exact Bool.noConfusion p1
    · rw [hP] at p2; exact Bool.noConfusion p2

theorem relabPerm_inj (σ : ℕ → Equiv.Perm Label) {u w : ℕ}
    (e : relabPerm σ u = relabPerm σ w) : u = w := by
  have hd : u / 4 = w / 4 := by
    have := congrArg (· / 4) e; rwa [relabPerm_div, relabPerm_div] at this
  unfold relabPerm at e
  rw [hd] at e
  have hm : (σ (w / 4) ⟨u % 4, Nat.mod_lt u (by norm_num)⟩).val =
      (σ (w / 4) ⟨w % 4, Nat.mod_lt w (by norm_num)⟩).val := by omega
  have hm' := congrArg Fin.val ((σ (w / 4)).injective (Fin.ext hm))
  simp only at hm'; omega

theorem mk3Wf_of_perm {a b c G1 G2 : ℕ} {σ : ℕ → Equiv.Perm Label} (hwf : mk3Wf a b c G1)
    (hc : Clean G2)
    (hsame : sameBy (relabPerm σ) (mk3 a b c G1) (mk3 a b c G2) = true) : mk3Wf a b c G2 := by
  refine mk3Wf_of_sameBy hwf hc (f := relabPerm σ)
    (fun u hu => ⟨relabPerm_lt σ hu, fun v _ e => relabPerm_inj σ e, ?_⟩) ?_ hsame
  · rw [relabPerm_div]; split_ifs <;> omega
  · intro u _ w _ h; rwa [relabPerm_div, relabPerm_div]

/-- The label `v` is the last one of its row: the sizes `a' b' c'` are `a b c` with `v` added. -/
structure Adds (a b c a' b' c' v : ℕ) : Prop where
  lt : v < 12
  a_le : a ≤ 4
  b_le : b ≤ 4
  c_le : c ≤ 4
  P : ∀ u < 16, ((u / 4 = 0 ∧ u % 4 < a') ∨ (u / 4 = 1 ∧ u % 4 < b') ∨ (u / 4 = 2 ∧ u % 4 < c')) ↔
    ((u / 4 = 0 ∧ u % 4 < a) ∨ (u / 4 = 1 ∧ u % 4 < b) ∨ (u / 4 = 2 ∧ u % 4 < c)) ∨ u = v
  row : ∀ u, u / 4 = v / 4 →
    (((u / 4 = 0 ∧ u % 4 < a) ∨ (u / 4 = 1 ∧ u % 4 < b) ∨ (u / 4 = 2 ∧ u % 4 < c)) ↔ u < v)

theorem wf_del {a b c a' b' c' v G : ℕ} (hA : Adds a b c a' b' c' v) (hwf : mk3Wf a' b' c' G) :
    mk3Wf a b c (delLabelG G v) := by
  refine ⟨hA.a_le, hA.b_le, hA.c_le, fun u hu w hw hnb => ?_⟩
  have hnb' : tb ((⟨3, 0, delLabelG G v⟩ : Star).nb u) w = true := hnb
  rw [delLabelG_spec hwf u hu w hw] at hnb'
  split_ifs at hnb' with hne
  · obtain ⟨hPu, hPw, hdiv, hsym⟩ := hwf.2.2.2 u hu w hw hnb'
    rw [tb_mk3_P hwf.1 hwf.2.1 hwf.2.2.1, decide_eq_true_eq] at hPu hPw
    refine ⟨?_, ?_, hdiv, ?_⟩
    · rw [tb_mk3_P hA.a_le hA.b_le hA.c_le, decide_eq_true_eq];
        exact ((hA.P u hu).mp hPu).resolve_right hne.1
    · rw [tb_mk3_P hA.a_le hA.b_le hA.c_le, decide_eq_true_eq];
        exact ((hA.P w hw).mp hPw).resolve_right hne.2
    · change tb ((⟨3, 0, delLabelG G v⟩ : Star).nb w) u = true
      rw [delLabelG_spec hwf w hw u hu, ite_eq_left ⟨hne.2, hne.1⟩]
      exact hsym

theorem adm_del {a b c a' b' c' v G : ℕ} (hA : Adds a b c a' b' c' v) (hwf : mk3Wf a' b' c' G)
    (hadm : admissible (mk3 a' b' c' G) = true) :
      admissible (mk3 a b c (delLabelG G v)) = true := by
  have hwf0 := wf_del hA hwf
  refine admissible_mono (S := mk3 a' b' c' G) ?_ hwf0.hi (fun u hu w hw =>
    hwf.symm' (by omega) (by omega))
    (fun u hu w hw => hwf0.symm' (by omega) (by omega)) hadm
  intro u hu w hw hnb
  have hnb' : tb ((⟨3, 0, delLabelG G v⟩ : Star).nb u) w = true := hnb
  rw [delLabelG_spec hwf u (by omega) w (by omega)] at hnb'
  split_ifs at hnb' with hne
  exact hnb'

/-- A star whose one-label deletion is listed is, after relabelling, a one-label extension of a
listed star. -/
theorem join_form {a b c a' b' c' v G G0 : ℕ} (hA : Adds a b c a' b' c' v) (hwf : mk3Wf a' b' c' G)
    (hadm : admissible (mk3 a' b' c' G) = true) (hG0 : Clean G0) {σ0 : ℕ → Equiv.Perm Label}
    (hsame : sameBy (relabPerm σ0) (mk3 a b c (delLabelG G v)) (mk3 a b c G0) = true) :
    ∃ (σ : ℕ → Equiv.Perm Label) (N : ℕ), N < 2 ^ 12 ∧ pop N ≤ 2 ∧ relabPerm σ v = v ∧
      (∀ w < 12, tb N (relabPerm σ w) = tb ((mk3 a' b' c' G).nb v) w) ∧
      sameBy (relabPerm σ) (mk3 a' b' c' G) (mk3 a' b' c' (join G0 v N)) = true ∧
      Clean (join G0 v N) ∧ admissible (mk3 a' b' c' (join G0 v N)) = true := by
  have hv := hA.lt
  have hwf0 := wf_del hA hwf
  have hwfG0 := mk3Wf_of_perm hwf0 hG0 hsame
  have hs := sameBy_iff.mp hsame
  let k : Label := ⟨v % 4, by omega⟩
  let σ : ℕ → Equiv.Perm Label := fun i =>
    if i = v / 4 then (σ0 i).trans (Equiv.swap (σ0 i k) k) else σ0 i
  let A : ℕ → Prop := fun u => (u / 4 = 0 ∧ u % 4 < a) ∨ (u / 4 = 1 ∧ u % 4 < b) ∨
    (u / 4 = 2 ∧ u % 4 < c)
  have hPA : ∀ H u, tb (mk3 a b c H).P u = decide (A u) := fun H u =>
    tb_mk3_P hA.a_le hA.b_le hA.c_le
  have hPA' : ∀ H, ∀ u < 16, tb (mk3 a' b' c' H).P u = decide (A u ∨ u = v) := fun H u hu => by
    rw [tb_mk3_P hwf.1 hwf.2.1 hwf.2.2.1]; exact decide_eq_decide.mpr (hA.P u hu)
  have hAf : ∀ u < 12, (A u ↔ A (relabPerm σ0 u)) := fun u hu => by
    have := hs.1 u hu; rw [hPA, hPA] at this; exact decide_eq_decide.mp this
  have hσv : relabPerm σ v = v := by
    have e : v = 4 * (v / 4) + k.val := by show v = 4 * (v / 4) + v % 4; omega
    have h1 : σ (v / 4) k = k := by simp [σ, Equiv.swap_apply_left]
    conv_lhs => rw [e]
    rw [relabPerm_row, h1]; exact e.symm
  have hAv : ¬ A v := fun h => by have := (hA.row v rfl).mp h; omega
  have hσA : ∀ u < 12, A u → relabPerm σ u = relabPerm σ0 u := by
    intro u hu hAu
    by_cases hr : u / 4 = v / 4
    · have h2 := (hAf u hu).mp hAu
      have h3 : relabPerm σ0 u < v := (hA.row _ (by rw [relabPerm_div]; exact hr)).mp h2
      have h4 : u < v := (hA.row u hr).mp hAu
      unfold relabPerm at h3 ⊢
      congr 1
      set l : Label := ⟨u % 4, Nat.mod_lt u (by norm_num)⟩
      have h5 : σ0 (u / 4) l ≠ k := fun e => by
        rw [e] at h3; have : k.val = v % 4 := rfl; omega
      have h6 : σ0 (u / 4) l ≠ σ0 (u / 4) k := fun e => by
        have := congrArg Fin.val ((σ0 (u / 4)).injective e)
        have h7 : l.val = u % 4 := rfl
        have h8 : k.val = v % 4 := rfl
        omega
      have : σ (u / 4) l = σ0 (u / 4) l := by
        simp only [σ, ite_eq_left hr, Equiv.trans_apply]
        exact Equiv.swap_apply_of_ne_of_ne h6 h5
      rw [this]
    · unfold relabPerm; simp only [σ, ite_eq_right hr]
  have hAσ : ∀ u < 12, u ≠ v → (A u ↔ A (relabPerm σ u)) := by
    intro u hu huv
    have himg : ∀ u < 12, A u → A (relabPerm σ u) := fun u hu h => by
      rw [hσA u hu h]; exact (hAf u hu).mp h
    refine ⟨himg u hu, fun h => ?_⟩
    -- the relabelling maps the finite set of labels with `A` into itself, hence onto itself
    let T := (Finset.range 12).filter A
    have hT : T.image (relabPerm σ) = T := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_range.mpr (relabPerm_lt σ (mem_range.mp hw1)),
          himg w (mem_range.mp hw1) hw2⟩
      · rw [card_image_of_injective _ fun _ _ e => relabPerm_inj σ e]
    have : relabPerm σ u ∈ T.image (relabPerm σ) := by
      rw [hT]; exact mem_filter.mpr ⟨mem_range.mpr (relabPerm_lt σ hu), h⟩
    obtain ⟨w, hw, e⟩ := mem_image.mp this
    rw [← relabPerm_inj σ e]; exact (mem_filter.mp hw).2
  obtain ⟨hN12, hNt, hNp⟩ := mapMask_spec σ ((mk3 a' b' c' G).nb v)
  set N := mapMask σ ((mk3 a' b' c' G).nb v)
  have hN16 : N < 2 ^ 16 := lt_trans hN12 (by norm_num)
  have hpop : pop N ≤ 2 := by
    rw [hNp]
    have hd : pop ((mk3 a' b' c' G).nb v) ≤ 2 := by
      unfold admissible at hadm
      simp only [Bool.and_eq_true, all12_iff] at hadm
      exact Nat.le_of_ble_eq_true (hadm.1 v hv)
    rw [pop_eq_card] at hd
    refine le_trans (card_le_card fun u hu => ?_) hd
    obtain ⟨h1, h2⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h1; omega), h2⟩
  have hNv : tb N v = false := by
    have := hNt v hv; rw [hσv] at this; rw [this]
    cases h1 : tb ((mk3 a' b' c' G).nb v) v
    · rfl
    · exact absurd rfl (hwf.2.2.2 v (by omega) v (by omega) h1).2.2.1
  have hclean : Clean (join G0 v N) := by
    intro u hu w hw h
    rw [tb_join_hi hv hN12 hu hw h]
    exact hG0 u hu w hw h
  have hsame' : sameBy (relabPerm σ) (mk3 a' b' c' G) (mk3 a' b' c' (join G0 v N)) = true := by
    rw [sameBy_iff]
    constructor
    · intro u hu
      rw [hPA' _ u (by omega), hPA' _ _ (lt_trans (relabPerm_lt σ hu) (by norm_num))]
      apply decide_eq_decide.mpr
      by_cases huv : u = v
      · subst huv; rw [hσv]
      · have h1 : relabPerm σ u ≠ v := fun e => huv (relabPerm_inj σ (e.trans hσv.symm))
        simp only [huv, h1, or_false]; exact hAσ u hu huv
    · intro u hu w hw
      have hju := relabPerm_lt σ hu
      have hjw := relabPerm_lt σ hw
      have hj : tb ((mk3 a' b' c' (join G0 v N)).nb (relabPerm σ u)) (relabPerm σ w) =
          (tb ((mk3 a b c G0).nb (relabPerm σ u)) (relabPerm σ w) ||
            (decide (relabPerm σ u = v) && tb N (relabPerm σ w)) ||
            (decide (relabPerm σ w = v) && tb N (relabPerm σ u))) := tb_join hv hN16 hju (by omega)
      rw [hj]
      have hvdead : tb (mk3 a b c G0).P v = false := by rw [hPA]; exact decide_eq_false hAv
      by_cases huv : u = v
      · subst huv
        rw [hσv, hwfG0.off (by omega) (by omega) (.inl hvdead), decide_eq_true rfl, Bool.false_or,
          Bool.true_and, hNt w hw,
          hNv, Bool.and_false, Bool.or_false]
      · have hu' : relabPerm σ u ≠ v := fun e => huv (relabPerm_inj σ (e.trans hσv.symm))
        rw [decide_eq_false hu', Bool.false_and, Bool.or_false]
        by_cases hwv : w = v
        · subst hwv
          rw [hσv, hwfG0.off (by omega) (by omega) (.inr hvdead), decide_eq_true rfl, Bool.false_or,
            Bool.true_and,
            hNt u hu]
          exact hwf.symm' (by omega) (by omega)
        · have hw' : relabPerm σ w ≠ v := fun e => hwv (relabPerm_inj σ (e.trans hσv.symm))
          rw [decide_eq_false hw', Bool.false_and, Bool.or_false]
          have hdel : tb ((mk3 a b c (delLabelG G v)).nb u) w = tb ((mk3 a' b' c' G).nb u) w := by
            have := delLabelG_spec (v := v) hwf u (by omega) w (by omega)
            rw [ite_eq_left ⟨huv, hwv⟩] at this
            exact this
          rw [← hdel]
          by_cases hAu : A u
          · by_cases hAw : A w
            · rw [hσA u hu hAu, hσA w hw hAw]; exact hs.2 u hu w hw
            · rw [hwf0.off (by omega) (by omega) (.inr (by rw [hPA]; exact decide_eq_false hAw)),
                hwfG0.off (by omega) (by omega) (.inr (by
                  rw [hPA]; exact decide_eq_false (fun h => hAw ((hAσ w hw hwv).mpr h))))]
          · rw [hwf0.off (by omega) (by omega) (.inl (by rw [hPA]; exact decide_eq_false hAu)),
              hwfG0.off (by omega) (by omega) (.inl (by
                rw [hPA]; exact decide_eq_false (fun h => hAu ((hAσ u hu huv).mpr h))))]
  exact ⟨σ, N, hN12, hpop, hσv, hNt, hsame', hclean,
    admissible_of_sameBy_perm hwf.hi hclean.hi hsame' hadm⟩

theorem adds_row1 {b c : ℕ} (hb : b < 4) (hc : c ≤ 4) : Adds 0 b c 0 (b + 1) c (4 + b) where
  lt := by omega
  a_le := by omega
  b_le := by omega
  c_le := hc
  P := fun u hu => by omega
  row := fun u hu => by omega

theorem adds_row0 {a b c : ℕ} (ha : a < 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    Adds a b c (a + 1) b c a where
  lt := by omega
  a_le := by omega
  b_le := hb
  c_le := hc
  P := fun u hu => by omega
  row := fun u hu => by omega

/-- The new neighbours lie in the other rows. -/
theorem mask_sub {a b c v G N Q : ℕ} {σ : ℕ → Equiv.Perm Label} (hv : v < 12) (hwf : mk3Wf a b c G)
    (hN : ∀ w < 12, tb N (relabPerm σ w) = tb ((mk3 a b c G).nb v) w)
    {H : ℕ} (hsame : ∀ u < 12, tb (mk3 a b c G).P u = tb (mk3 a b c H).P (relabPerm σ u))
    (hQ : ∀ w < 12, w / 4 ≠ v / 4 → tb (mk3 a b c H).P w = true → tb Q w = true) :
    ∀ w < 12, tb N w = true → tb Q w = true := by
  intro y hy hyN
  obtain ⟨w, hw, rfl⟩ : ∃ w < 12, relabPerm σ w = y := by
    let l : Label := (σ (y / 4)).symm ⟨y % 4, by omega⟩
    refine ⟨4 * (y / 4) + l.val, by have := l.isLt; omega, ?_⟩
    rw [relabPerm_row]
    simp only [l, Equiv.apply_symm_apply]; omega
  rw [hN w hw] at hyN
  obtain ⟨_, hPw, hne, _⟩ := hwf.2.2.2 v (by omega) w (by omega) hyN
  refine hQ _ hy (by rw [relabPerm_div]; exact fun e => hne e.symm) ?_
  rw [← hsame w hw]; exact hPw

theorem sameBy_relab_comp {S T U : Star} {σ : ℕ → Equiv.Perm Label} {p q r : ℕ} (hp : p < 24)
    (hq : q < 24) (hr : r < 24)
    (h1 : sameBy (relabPerm σ) S T = true)
    (h2 : sameBy (relab p q r) T U = true) :
    ∃ τ : ℕ → Equiv.Perm Label, sameBy (relabPerm τ) S U = true := by
  let ρ : ℕ → Equiv.Perm Label := fun i =>
    if i = 0 then permEquiv p hp else if i = 1 then permEquiv q hq else permEquiv r hr
  have h3 : sameBy (relabPerm ρ) T U = true :=
    sameBy_congr (relab_eq_relabPerm hp hq hr) h2
  refine ⟨fun i => (σ i).trans (ρ i), ?_⟩
  exact sameBy_congr (fun u _ => relabPerm_comp σ ρ u)
    (sameBy_comp (fun u hu => relabPerm_lt σ hu) h1 h3)

/-- With at most one nonempty row there are no conflicts. -/
theorem sameBy_zero {a b c G : ℕ} (hwf : mk3Wf a b c G) (h0 : a = 0) (h : b = 0 ∨ c = 0) :
    sameBy (relabPerm fun _ => 1) (mk3 a b c G) (mk3 a b c 0) = true := by
  have hid : ∀ u, relabPerm (fun _ => 1) u = u := fun u => by
    unfold relabPerm; simp only [Equiv.Perm.coe_one, id_eq]; omega
  rw [sameBy_iff]
  refine ⟨fun u _ => by rw [hid]; rfl, fun u hu w hw => ?_⟩
  have h2 : tb ((mk3 a b c 0).nb (relabPerm (fun _ => 1) u))
      (relabPerm (fun _ => 1) w) = false := by
    simp [mk3, Star.nb, tb_eq_testBit]
  rw [h2]
  cases htb : tb ((mk3 a b c G).nb u) w
  · rfl
  · obtain ⟨hPu, hPw, hne, _⟩ := hwf.2.2.2 u (by omega) w (by omega) htb
    rw [tb_mk3_P hwf.1 hwf.2.1 hwf.2.2.1, decide_eq_true_eq] at hPu hPw
    omega

variable {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-- Induction on the number of labels in row 1 (`a = 0`) and then in row 0 (`c ≤ b`). -/
theorem exists_rep3 (hC : KernelCerts reps rootReps) :
    ∀ a ≤ 3, ∀ b ≤ 4, ∀ c ≤ 4, (a = 0 ∨ c ≤ b) →
      ∀ Gm, mk3Wf a b c Gm → admissible (mk3 a b c Gm) = true →
        ∃ (σ : ℕ → Equiv.Perm Label) (G_rep : ℕ), G_rep ∈ reps a b c ∧
          sameBy (relabPerm σ) (mk3 a b c Gm) (mk3 a b c G_rep) = true := by
  intro a
  induction a with
  | zero =>
    intro _ b
    induction b with
    | zero =>
      intro _ c hc _ Gm hwf _
      exact ⟨_, 0, hC.reps_base0 c hc, sameBy_zero hwf rfl (.inl rfl)⟩
    | succ b ihb =>
      intro hb c hc _ Gm hwf hadm
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨_, 0, hC.reps_base1 (b + 1) hb, sameBy_zero hwf rfl (.inr rfl)⟩
      · have hA := adds_row1 (b := b) (c := c) (by omega) hc
        obtain ⟨σ0, G0, hG0, hs0⟩ :=
          ihb (by omega) c hc (.inl rfl) _ (wf_del hA hwf) (adm_del hA hwf hadm)
        obtain ⟨σ, N, hN, hNp, _, hNt, hs, hcl, hadm'⟩ :=
          join_form hA hwf hadm (hC.reps_clean _ _ _ _ hG0) hs0
        have hP := (sameBy_iff.mp hs).1
        have hmem : N ∈ nsets (fullM c 2) :=
          mem_nsets hN hNp (mask_sub hA.lt hwf hNt hP fun w hw h1 h2 => by
          rw [tb_mk3_P (by omega) (by omega) hc, decide_eq_true_eq] at h2
          rw [tb_fullM hc, decide_eq_true_eq]; omega)
        obtain ⟨p, q, r, hp, hq, hr, G', hG', hs'⟩ :=
          hC.step_row1 b (by omega) c (by omega) hc G0 hG0 N hmem hadm'
        obtain ⟨τ, hτ⟩ :=
          sameBy_relab_comp hp hq hr hs hs'
        exact ⟨τ, G', hG', hτ⟩
  | succ a iha =>
    intro ha b hb c hc h Gm hwf hadm
    have hcb : c ≤ b := by omega
    have hA := adds_row0 (a := a) (by omega) hb hc
    obtain ⟨σ0, G0, hG0, hs0⟩ :=
      iha (by omega) b hb c hc (.inr hcb) _ (wf_del hA hwf) (adm_del hA hwf hadm)
    obtain ⟨σ, N, hN, hNp, _, hNt, hs, hcl, hadm'⟩ :=
      join_form hA hwf hadm (hC.reps_clean _ _ _ _ hG0) hs0
    have hP := (sameBy_iff.mp hs).1
    have hmem : N ∈ nsets (Nat.lor (fullM b 1) (fullM c 2)) :=
      mem_nsets hN hNp (mask_sub hA.lt hwf hNt hP fun w hw h1 h2 => by
      rw [tb_mk3_P (by omega) hb hc, decide_eq_true_eq] at h2
      rw [tb_lor, tb_fullM hb, tb_fullM hc, Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_true_eq]; omega)
    obtain ⟨p, q, r, hp, hq, hr, G', hG', hs'⟩ :=
      hC.step_row0 a (by omega) b hb c hcb G0 hG0 N hmem hadm'
    obtain ⟨τ, hτ⟩ := sameBy_relab_comp hp hq hr hs hs'
    exact ⟨τ, G', hG', hτ⟩

/-! ## Stars in given rows -/

theorem mk3Wf.tg {a b c G : ℕ} (h : mk3Wf a b c G) : ∀ u < 16, ∀ w < 16,
    tb ((mk3 a b c G).nb u) w = true →
    tb (mk3 a b c G).P u = true ∧ tb (mk3 a b c G).P w = true ∧ u / 4 ≠ w / 4 := fun u hu w hw h1 =>
  let ⟨p, q, r, _⟩ := h.2.2.2 u hu w hw h1
  ⟨p, q, r⟩

/-- The surviving labels of row `r`. -/
def aliveSet {R : Type} [Fintype R] (G : Graph R) (D : Finset R) (x : Choice ↥(Dᶜ)) (r : R) :
    Finset Label :=
  univ.filter fun l => ∀ q : ↥(Dᶜ), ¬ G.adj (r, l) (q.1, x q)

theorem aliveSet_le {R : Type} [Fintype R] (G : Graph R) (D : Finset R) (x : Choice ↥(Dᶜ)) (r : R) :
    (aliveSet G D x r).card ≤ 4 := (card_le_univ _).trans (by simp)

/-- Three rows in any labelling that puts the surviving labels first. -/
theorem exists_mk3 {R : Type} [Fintype R] {G : Graph R} {r0 r1 r2 : R} {D : Finset R}
    (hD : D = {r0, r1, r2})
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) (x : Choice ↥(Dᶜ)) (lab : ℕ → Equiv.Perm Label)
    (h0 : ∀ l, lab 0 l ∈ aliveSet G D x r0 ↔ l.val < (aliveSet G D x r0).card)
    (h1 : ∀ l, lab 1 l ∈ aliveSet G D x r1 ↔ l.val < (aliveSet G D x r1).card)
    (h2 : ∀ l, lab 2 l ∈ aliveSet G D x r2 ↔ l.val < (aliveSet G D x r2).card) :
    ∃ Gm, Realizes G D x
      (mk3 (aliveSet G D x r0).card (aliveSet G D x r1).card (aliveSet G D x r2).card Gm)
      (fun i => if i = 0 then r0 else if i = 1 then r1 else r2) lab := by
  subst hD
  have key : ∀ r l, l ∈ aliveSet G {r0, r1, r2} x r ↔
      ∀ q : ↥(({r0, r1, r2} : Finset R)ᶜ), ¬ G.adj (r, l) (q.1, x q) := fun r l => by
        simp [aliveSet]
  exact exists_mk3_of_three_rows h01 h02 h12 x lab (aliveSet_le _ _ _ _) (aliveSet_le _ _ _ _)
    (aliveSet_le _ _ _ _)
    (fun l => (key _ _).symm.trans (h0 l)) (fun l => (key _ _).symm.trans (h1 l))
      (fun l => (key _ _).symm.trans (h2 l))

theorem aliveSet_nonempty {R : Type} [Fintype R] {G : Graph R} {D : Finset R} {x : Choice ↥(Dᶜ)}
    (hne : (fiber G D x).Nonempty) {r : R} (hr : r ∈ D) : (aliveSet G D x r).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨y ⟨r, hr⟩, mem_filter.mpr ⟨mem_univ _, fun q e => ?_⟩⟩
  have := mem_fiber.mp hy r q.1
  rw [glue, dite_eq_left hr, glue, dite_eq_right (mem_compl.mp q.2)] at this
  exact this e

theorem relabSwap_spec {sw : Bool} {p q r u : ℕ} (hp : p < 24) (hq : q < 24) (hr : r < 24)
    (hu : u < 12) :
    relabSwap sw p q r u / 4 =
      (if u / 4 = 0 then 0 else if u / 4 = 1 then cond sw 2 1 else cond sw 1 2) ∧
      relabSwap sw p q r u % 4 =
        perm4 (if u / 4 = 0 then p else if u / 4 = 1 then q else r) (u % 4) := by
  have hd : u / 4 = 0 ∨ u / 4 = 1 ∨ u / 4 = 2 := by omega
  rcases hd with hd | hd | hd
  · have h1 : relabSwap sw p q r u = perm4 p (u % 4) := by
      unfold relabSwap; rw [hd, show u % 4 = u by omega]; rfl
    have h2 := perm4_lt hp (show u % 4 < 4 by omega)
    rw [h1, hd]; simp only [↓reduceIte]; omega
  · have h1 : relabSwap sw p q r u = cond sw 8 4 + perm4 q (u % 4) := by
      unfold relabSwap; rw [hd, show u % 4 = u - 4 by omega]; rfl
    have h2 := perm4_lt hq (show u % 4 < 4 by omega)
    rw [h1, hd]; simp only [one_ne_zero, ↓reduceIte]
    cases sw <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  · have h1 : relabSwap sw p q r u = cond sw 4 8 + perm4 r (u % 4) := by
      unfold relabSwap; rw [hd, show u % 4 = u - 8 by omega]; rfl
    have h2 := perm4_lt hr (show u % 4 < 4 by omega)
    rw [h1, hd]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    cases sw <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem mk3Wf_of_swap {a b c G1 G2 : ℕ} {sw : Bool} {p q r : ℕ} (hp : p < 24)
    (hq : q < 24) (hr : r < 24)
    (hwf : mk3Wf a b c G1) (hc : Clean G2)
    (hsame : sameBy (relabSwap sw p q r) (mk3 a b c G1) (mk3 a b c G2) = true) :
      mk3Wf a b c G2 := by
  have hrow : ∀ u < 12, ∀ w < 12, relabSwap sw p q r u / 4 = relabSwap sw p q r w / 4 →
      u / 4 = w / 4 := by
    intro u hu w hw e
    rw [(relabSwap_spec hp hq hr hu).1, (relabSwap_spec hp hq hr hw).1] at e
    have hu' : u / 4 = 0 ∨ u / 4 = 1 ∨ u / 4 = 2 := by omega
    have hw' : w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 := by omega
    rcases hu' with h1 | h1 | h1 <;> rcases hw' with h2 | h2 | h2 <;> rw [h1, h2] at e ⊢
      <;> cases sw <;> simp at e
  refine mk3Wf_of_sameBy hwf hc (f := relabSwap sw p q r)
    (fun u hu => ⟨relabSwap_lt hp hq hr hu, fun w hw e => ?_, ?_⟩) (fun u hu w hw h e =>
      h (hrow u hu w hw e)) hsame
  · have h4 := hrow u hu w hw (congrArg (· / 4) e)
    have h5 := congrArg (· % 4) e
    simp only [(relabSwap_spec hp hq hr hu).2, (relabSwap_spec hp hq hr hw).2, h4] at h5
    have : u % 4 = w % 4 := perm4_inj (by split_ifs <;> assumption) (by omega) (by omega) h5
    omega
  · have := relabSwap_lt (sw := sw) hp hq hr hu
    split_ifs <;> omega

/-- **Coverage of the one-root stars.** A label `v` that survives, with at most one neighbour in
each of two other rows, is the root of a checked star. -/
theorem exists_rootRep (hC : KernelCerts reps rootReps) {R : Type} [Fintype R] {G : Graph R}
    (hred : Reduced G)
    {v : Vertex R} {r1 r2 : R} (h01 : v.1 ≠ r1) (h02 : v.1 ≠ r2) (h12 : r1 ≠ r2) {D : Finset R}
      (hD : D = {v.1, r1, r2})
    (x : Choice ↥(Dᶜ)) (hne : (fiber G D x).Nonempty) (hv : v.2 ∈ aliveSet G D x v.1)
    (hone : ∀ w1 w2, G.adj v w1 → G.adj v w2 → w1.1 = w2.1 → w1.1 ∈ D → w1 = w2) :
    ∃ (S : Star) (a : Label) (row : ℕ → R) (lab : ℕ → Equiv.Perm Label), S.n = 3 ∧
      Realizes G D x S row lab ∧
      row 0 = v.1 ∧ lab 0 a = v.2 ∧ checkRoot atomQ S a.val = true := by
  wlog hcb : (aliveSet G D x r2).card ≤ (aliveSet G D x r1).card generalizing r1 r2
  · exact this h02 h01 h12.symm (by rw [hD, pair_comm r1 r2]) (by omega)
  obtain ⟨π0, hπ0, hπv⟩ := exists_perm_alive_last _ hv
  obtain ⟨π1, hπ1⟩ := exists_perm_alive_first (aliveSet G D x r1)
  obtain ⟨π2, hπ2⟩ := exists_perm_alive_first (aliveSet G D x r2)
  let lab : ℕ → Equiv.Perm Label := fun i => if i = 0 then π0 else if i = 1 then π1 else π2
  obtain ⟨Gm, hR⟩ := exists_mk3 hD h01 h02 h12 x lab hπ0 hπ1 hπ2
  have hpos0 : 0 < (aliveSet G D x v.1).card := card_pos.mpr ⟨_, hv⟩
  have hpos1 : 0 < (aliveSet G D x r1).card :=
    card_pos.mpr (aliveSet_nonempty hne (by rw [hD]; simp))
  have hpos2 : 0 < (aliveSet G D x r2).card :=
    card_pos.mpr (aliveSet_nonempty hne (by rw [hD]; simp))
  have hle0 := aliveSet_le G D x v.1
  have hle1 := aliveSet_le G D x r1
  have hle2 := aliveSet_le G D x r2
  obtain ⟨a, ha⟩ : ∃ a, (aliveSet G D x v.1).card = a + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos0).symm⟩
  have hπv' : ∀ h : a < 4, π0 ⟨a, h⟩ = v.2 := fun h => by
    rw [← hπv]; congr 1; exact Fin.ext (by simp only; omega)
  rw [ha] at hR hle0
  generalize (aliveSet G D x r1).card = b at *
  generalize (aliveSet G D x r2).card = c at *
  have hwf := mk3Wf_of_realizes (by omega) (by omega) (by omega) hR
  have hadm := admissible_of_realizes hred rfl hR
  have hA := adds_row0 (a := a) (by omega) hle1 hle2
  obtain ⟨σ0, G0, hG0, hs0⟩ :=
    exists_rep3 hC a (by omega) b hle1 c hle2 (.inr hcb) _ (wf_del hA hwf) (adm_del hA hwf hadm)
  obtain ⟨σ, N, hN, hNp, hσ, hNt, hs, hcl, hadm'⟩ :=
    join_form hA hwf hadm (hC.reps_clean _ _ _ _ hG0) hs0
  have hP := (sameBy_iff.mp hs).1
  have hmem : N ∈ nsets (Nat.lor (fullM b 1) (fullM c 2)) :=
    mem_nsets hN hNp (mask_sub hA.lt hwf hNt hP fun w hw h1 h2 => by
    rw [tb_mk3_P (by omega) hle1 hle2, decide_eq_true_eq] at h2
    rw [tb_lor, tb_fullM hle1, tb_fullM hle2, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq]; omega)
  let a' : Label := ⟨a, by omega⟩
  have hPv : tb (mk3 (a + 1) b c Gm).P (4 * 0 + a'.val) = true := by
    rw [tb_mk3_P (by omega) hle1 hle2, decide_eq_true_eq]
    left; simp only [a']; omega
  have h1each : oneEach N = true := by
    have : ∀ j, j = 1 ∨ j = 2 → pop4 (nib N j) ≤ 1 := by
      intro j hj
      rw [pop4_nib_eq, Finset.card_le_one]
      intro l1 hl1 l2 hl2
      have pre : ∀ l : Label, tb N (4 * j + l.val) = true →
          ∃ m : Label, σ j m = l ∧ G.adj v (if j = 1 then r1 else r2, lab j m) := by
        intro l hl
        refine ⟨(σ j).symm l, Equiv.apply_symm_apply _ _, ?_⟩
        have h2 := hNt (4 * j + ((σ j).symm l).val) (by have := ((σ j).symm l).isLt; omega)
        rw [relabPerm_row, Equiv.apply_symm_apply, hl] at h2
        have h3 := h2.symm
        have hPw := (hwf.2.2.2 a (by omega) _ (by have := ((σ j).symm l).isLt; omega) h3).2.1
        have h4 :=
          (hR.adj 0 (show 0 < 3 by norm_num) j (show j < 3 by omega) a' ((σ j).symm l) hPv hPw).mp
          (by rw [show 4 * 0 + a'.val = a by simp [a']]; exact h3)
        have h5 : lab 0 a' = v.2 := hπv' _
        rw [h5] at h4
        rcases hj with rfl | rfl
        · simpa using h4
        · simpa using h4
      obtain ⟨m1, e1, g1⟩ := pre l1 (mem_filter.mp hl1).2
      obtain ⟨m2, e2, g2⟩ := pre l2 (mem_filter.mp hl2).2
      have := hone _ _ g1 g2 rfl (by rw [hD]; split_ifs <;> simp)
      rw [← e1, ← e2, (lab j).injective (congrArg Prod.snd this)]
    unfold oneEach
    rw [Nat.ble_eq_true_of_le (this 1 (.inl rfl)), Nat.ble_eq_true_of_le (this 2 (.inr rfl))]; rfl
  obtain ⟨sw, p, q, r, hp, hq, hr, hfix, G', hG', hs'⟩ :=
    hC.root_hint a (by omega) b hpos1 hle1 c hpos2 hcb G0 hG0 N hmem h1each hadm'
  have hwfj := mk3Wf_of_perm hwf hcl hs
  obtain ⟨hR1, hlab1⟩ := hR.of_sameBy_perm rfl rfl (mk3_P_lt (by omega) hle1 hle2 _) hwfj.tg
    (mk3_P_hi (by omega) hle1 hle2) σ hs
  have hclG' := hC.rootReps_clean _ _ _ _ hG'
  have hwf' := mk3Wf_of_swap hp hq hr hwfj hclG' hs'
  obtain ⟨hR2, hlab2⟩ := hR1.of_sameBy rfl rfl (mk3_P_lt (by omega) hle1 hle2 _) hwf'.tg
    (mk3_P_hi (by omega) hle1 hle2) hp hq hr hs'
  have hck :=
    checkRoot_mono hC.atoms (hC.roots_ok (a + 1) (by omega) hle0 b hpos1 hle1 c hpos2 hcb G' hG')
  refine ⟨_, a', _, _, rfl, hR2, rfl, ?_, hck⟩
  have hσa : σ 0 a' = a' := by
    have h1 := relabPerm_row σ 0 a'
    rw [show 4 * 0 + a'.val = a by simp [a'], hσ] at h1
    exact Fin.ext (by simp only [a'] at h1 ⊢; omega)
  have hpa : (permEquiv p hp).symm a' = a' := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hfix.symm
  simp only [↓reduceIte, Equiv.trans_apply, hpa]
  rw [show (σ 0).symm a' = a' from (Equiv.symm_apply_eq _).mpr hσa.symm]
  exact hπv' _

end DegreeTwo.Entropy
