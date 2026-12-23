module

public import DegreeTwo.Count12.Class
public import DegreeTwo.Count12.Links

@[expose] public section

/-!
# The class of a vacant row in a layout

For a layout, a legal partial transversal `X0` and a vacant row `A`, the class is
`cls G X0 A (Vset lay X0 A)`. What is constant on it (`vset_cls`, `uset_cls`, `psize_cls`,
`rmask_cls`, `kOut_cls`, `roomAt_cls`, `cur_cls`, `sole_cls`), the credits of the rows of `V` and
`U` (`cred_V`, `cred_U`, `out_split`), and the bound of the fixed hits by `R`
(`fixedHits_le_room`). -/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R} (lay : Layout G)

theorem mem_Vset {X : PT R} {A C : R} :
    C ∈ Vset lay X A ↔ C ∉ lay.blk A ∧ ∃ y, X C = some y ∧ ∀ a, ¬ G.adj (A, a) (C, y) := by
  simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_Uset {X : PT R} {A B : R} :
    B ∈ Uset lay X A ↔ B ∉ lay.blk A ∧ ∃ y, X B = some y ∧ ∃ a, G.adj (A, a) (B, y) := by
  simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem vset_ok' (X0 : PT R) (A : R) : VOK G X0 A (Vset lay X0 A) := by
  intro C hC
  rw [mem_Vset] at hC
  exact ⟨fun h => hC.1 (h ▸ lay.mem_blk A), hC.2⟩

theorem vset_ok {X0 : PT R} {A : R} (_hA : X0 A = none) : VOK G X0 A (Vset lay X0 A) :=
  vset_ok' lay X0 A

private theorem U_not_V {X : PT R} {A B : R} (hU : B ∈ Uset lay X A) : B ∉ Vset lay X A := by
  intro hV
  obtain ⟨-, y, hy, a, ha⟩ := (mem_Uset lay).mp hU
  obtain ⟨-, z, hz, hn⟩ := (mem_Vset lay).mp hV
  obtain rfl := Option.some.inj (hy.symm.trans hz)
  exact hn a ha

variable {X0 X : PT R} {A : R}

/-- Occupation is the same for all members. -/
private theorem occ_iff (hX : X ∈ cls G X0 A (Vset lay X0 A)) (r : R) :
    X r ≠ none ↔ X0 r ≠ none := by
  obtain ⟨-, hag, hV⟩ := mem_cls.mp hX
  by_cases hr : r ∈ Vset lay X0 A
  · obtain ⟨y, hy, -⟩ := hV r hr
    obtain ⟨-, y0, hy0, -⟩ := (mem_Vset lay).mp hr
    rw [hy, hy0]
    exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
  · rw [hag r hr]

theorem vset_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) : Vset lay X A = Vset lay X0 A := by
  obtain ⟨-, hag, hV⟩ := mem_cls.mp hX
  ext C
  by_cases hC : C ∈ Vset lay X0 A
  · simp only [hC, iff_true]
    obtain ⟨hb, -⟩ := (mem_Vset lay).mp hC
    exact (mem_Vset lay).mpr ⟨hb, hV C hC⟩
  · rw [mem_Vset lay, mem_Vset lay, hag C hC]

theorem uset_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) : Uset lay X A = Uset lay X0 A := by
  obtain ⟨-, hag, hV⟩ := mem_cls.mp hX
  ext B
  by_cases hC : B ∈ Vset lay X0 A
  · obtain ⟨y, hy, hn⟩ := hV B hC
    obtain ⟨-, y0, hy0, hn0⟩ := (mem_Vset lay).mp hC
    rw [mem_Uset lay, mem_Uset lay]
    constructor
    · rintro ⟨-, z, hz, a, ha⟩
      obtain rfl := Option.some.inj (hy.symm.trans hz)
      exact absurd ha (hn a)
    · rintro ⟨-, z, hz, a, ha⟩
      obtain rfl := Option.some.inj (hy0.symm.trans hz)
      exact absurd ha (hn0 a)
  · rw [mem_Uset lay, mem_Uset lay, hag B hC]

/-- The rows of `U` keep their choice. -/
theorem cur_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) {B : R} (hB : B ∈ Uset lay X0 A) :
    X B = X0 B ∧ X B = some (cur X0 B) := by
  obtain ⟨-, hag, -⟩ := mem_cls.mp hX
  have h := hag B (U_not_V lay hB)
  obtain ⟨-, y, hy, -⟩ := (mem_Uset lay).mp hB
  refine ⟨h, ?_⟩
  rw [h, cur, hy]
  rfl

theorem psize_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) : psize X = psize X0 := by
  unfold psize
  exact congrArg Finset.card (Finset.filter_congr fun r _ => occ_iff lay hX r)

theorem rmask_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) : rmask lay X A = rmask lay X0 A := by
  obtain ⟨-, hag, hV⟩ := mem_cls.mp hX
  have key : ∀ (s : ℕ) (r : R) (b : Label), lay.occ A s = some (r, b) → s < nslots (lay.q A) →
      (X r = some b ↔ X0 r = some b) := by
    intro s r b hy hs
    by_cases hr : r ∈ Vset lay X0 A
    · obtain ⟨l, hl, hsl⟩ := slot_meets (lay.q_ok A) hs
      have hadj : G.adj (A, lay.loc A l) (r, b) :=
        ((lay.frame A).adj_iff l (r, b) hl).mpr ⟨s, hs, hsl, hy⟩
      obtain ⟨z, hz, hn⟩ := hV r hr
      obtain ⟨-, z0, hz0, hn0⟩ := (mem_Vset lay).mp hr
      constructor
      · intro h
        obtain rfl := Option.some.inj (hz.symm.trans h)
        exact absurd hadj (hn _)
      · intro h
        obtain rfl := Option.some.inj (hz0.symm.trans h)
        exact absurd hadj (hn0 _)
    · rw [hag r hr]
  unfold rmask
  apply Nat.eq_of_testBit_eq
  intro s
  rw [testBit_bmask, testBit_bmask, decide_eq_decide]
  constructor
  · rintro ⟨hs, ⟨r, b⟩, hy, hx⟩
    exact ⟨hs, (r, b), hy, (key s r b hy hs).mp hx⟩
  · rintro ⟨hs, ⟨r, b⟩, hy, hx⟩
    exact ⟨hs, (r, b), hy, (key s r b hy hs).mpr hx⟩

theorem kOut_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) : kOut lay X A = kOut lay X0 A := by
  unfold kOut
  exact congrArg Finset.card (Finset.filter_congr fun r _ => and_congr_right' (occ_iff lay hX r))

theorem roomAt_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) : roomAt lay X A = roomAt lay X0 A := by
  unfold roomAt
  rw [rmask_cls lay hX, psize_cls lay hX, kOut_cls lay hX]

theorem vacant_cls (hA : X0 A = none) (hX : X ∈ cls G X0 A (Vset lay X0 A)) : X A = none := by
  obtain ⟨-, hag, -⟩ := mem_cls.mp hX
  have hAV : A ∉ Vset lay X0 A := fun h => ((mem_Vset lay).mp h).1 (lay.mem_blk A)
  rw [hag A hAV, hA]

/-- Exposure of a vertex with respect to `A` is the same for all members. -/
theorem sole_cls (hX : X ∈ cls G X0 A (Vset lay X0 A)) (v : Vertex R) :
    soleAt G X A v ↔ soleAt G X0 A v := by
  simp only [soleAt, hitters_A (vset_ok' lay X0 A) hX]

/-- The rows outside the block of `A` are those of `U`, those of `V` and the vacant ones. -/
theorem out_split (X : PT R) (A : R) (f : R → ℤ) (hf : ∀ B, X B = none → f B = 0) :
    ∑ B ∈ Finset.univ.filter (fun B => B ∉ lay.blk A), f B =
      ∑ B ∈ Uset lay X A, f B + ∑ C ∈ Vset lay X A, f C := by
  have hsplit : (Finset.univ.filter fun B => B ∉ lay.blk A).filter (fun B => X B ≠ none) =
      Uset lay X A ∪ Vset lay X A := by
    ext B
    rw [Finset.mem_union, mem_Uset lay, mem_Vset lay, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hB, hX⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hX
      by_cases h : ∃ a, G.adj (A, a) (B, y)
      · exact Or.inl ⟨hB, y, hy, h⟩
      · exact Or.inr ⟨hB, y, hy, fun a ha => h ⟨a, ha⟩⟩
    · rintro (⟨hB, y, hy, -⟩ | ⟨hB, y, hy, -⟩) <;>
        exact ⟨hB, by rw [hy]; exact Option.some_ne_none y⟩
  have hdisj : Disjoint (Uset lay X A) (Vset lay X A) :=
    Finset.disjoint_left.mpr fun _ hU => U_not_V lay hU
  rw [← Finset.sum_union hdisj, ← hsplit]
  symm
  apply Finset.sum_filter_of_ne
  intro B _ hfB hB
  exact hfB (hf B hB)

/-- The credit of a row of `V`: `c` possible choices, and `d = 1` unless the row has type `0`. -/
theorem cred_V {X : PT R} {A C : R} (hC : C ∈ Vset lay X A) (i : ℕ) :
    credAt lay i X A C =
      creditV i ((alt G A X C).card : ℤ) (if lay.q C = 0 then 0 else 1) := by
  obtain ⟨-, y, hy, hn⟩ := (mem_Vset lay).mp hC
  have hm : meetCnt G A (C, y) = 0 := meetCnt_eq_zero.mpr hn
  have hc : (alt G A X C).card + availCnt G X A C = (freeAt G X C).card := by
    rw [alt, availCnt, ← Finset.card_filter_add_card_filter_not (s := freeAt G X C)
      (fun z => ∀ a, ¬ G.adj (A, a) (C, z))]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
    simp only [not_forall, not_not]
  simp only [credAt, hy, hm, credit, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
  congr 1
  omega

/-- The credit of a row of `U`. -/
theorem cred_U {X : PT R} {A B : R} (hB : B ∈ Uset lay X A) (i : ℕ) :
    credAt lay i X A B =
      creditU i (meetCnt G A (B, cur X B)) (decide (soleAt G X A (B, cur X B)))
        (decide (sendsTo G A B)) (DegreeTwo.link G A B).card (freeAt G X B).card
        (availCnt G X A B) (lay.q B) (hitsOn G X B) := by
  obtain ⟨-, y, hy, a, ha⟩ := (mem_Uset lay).mp hB
  have hm : meetCnt G A (B, y) ≠ 0 := fun h => meetCnt_eq_zero.mp h a ha
  have hcur : cur X B = y := by rw [cur, hy]; rfl
  rw [hcur]
  simp only [credAt, hy, credit]
  rw [ite_eq_right (by simpa using hm)]

/-- The chosen vertices in rows outside `V`. -/
private def chosenOut (X0 : PT R) (V : Finset R) : Finset (Vertex R) :=
  Finset.univ.filter fun v => X0 v.1 = some v.2 ∧ v.1 ∉ V

/-- **The fixed labels have at most `R` incidences outside `A`**: the labels chosen in the block
of `A` and in `U` number `(psize - kOut) + |U|`, each has at most two neighbours, and the hits on
`A` come from them. -/
theorem fixedHits_le_room {X0 : PT R} (hX0 : PLegal G X0) {A : R} (_hA : X0 A = none)
    (Tg : Finset (Vertex R)) (hT : ∀ t ∈ Tg, t.1 ≠ A) :
    (fixedHits G X0 (Vset lay X0 A) Tg : ℤ) ≤ roomAt lay X0 A := by
  -- exchange the sums
  have h1 : fixedHits G X0 (Vset lay X0 A) Tg =
      ∑ v ∈ chosenOut X0 (Vset lay X0 A), (Tg.filter fun t => G.adj t v).card := by
    unfold fixedHits
    have e : ∀ t : Vertex R, (hitters G X0 t.1 t.2).filter (fun v => v.1 ∉ Vset lay X0 A) =
        (chosenOut X0 (Vset lay X0 A)).filter (fun v => G.adj t v) := by
      intro t
      ext v
      simp only [hitters, chosenOut, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta]
      tauto
    simp only [e, Finset.card_filter]
    exact Finset.sum_comm
  -- a vertex has at most two neighbours
  have h2 : ∀ v : Vertex R, (Tg.filter fun t => G.adj t v).card + meetCnt G A v ≤ 2 := by
    intro v
    have himg : meetCnt G A v =
        ((Finset.univ.filter fun a : Label => G.adj (A, a) v).image fun a => (A, a)).card := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2)]
      rfl
    have hd : Disjoint (Tg.filter fun t => G.adj t v)
        ((Finset.univ.filter fun a : Label => G.adj (A, a) v).image fun a => (A, a)) := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hw hw'
      obtain ⟨a, -, rfl⟩ := hw'
      exact hT _ hw.1 rfl
    rw [himg, ← Finset.card_union_of_disjoint hd]
    refine le_trans (Finset.card_le_card ?_) (OneRow.card_adj_le G v)
    intro w hw
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hw ⊢
    rcases hw with ⟨-, h⟩ | ⟨a, h, rfl⟩
    · exact G.symm h
    · exact G.symm h
  -- the hits on `A` come from the chosen vertices outside `V`
  have h3 : ∑ v ∈ chosenOut X0 (Vset lay X0 A), meetCnt G A v = hitsOn G X0 A := by
    have e : ∀ a, hitters G X0 A a =
        (chosenOut X0 (Vset lay X0 A)).filter (fun v => G.adj (A, a) v) := by
      intro a
      ext ⟨r, b⟩
      simp only [hitters, chosenOut, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hadj⟩
        refine ⟨⟨hx, fun hr => ?_⟩, hadj⟩
        obtain ⟨-, z, hz, hn⟩ := (mem_Vset lay).mp hr
        obtain rfl := Option.some.inj (hx.symm.trans hz)
        exact hn a hadj
      · rintro ⟨⟨hx, -⟩, hadj⟩
        exact ⟨hx, hadj⟩
    unfold hitsOn meetCnt
    simp only [e, Finset.card_filter]
    exact Finset.sum_comm
  -- the number of chosen vertices outside `V`
  let W : Finset R := Finset.univ.filter fun r => X0 r ≠ none ∧ r ∉ Vset lay X0 A
  have h4a : (chosenOut X0 (Vset lay X0 A)).card = W.card := by
    apply Finset.card_nbij' Prod.fst (fun r => (r, cur X0 r))
    · intro v hv
      simp only [Finset.mem_coe, chosenOut, W, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv ⊢
      exact ⟨by rw [hv.1]; exact Option.some_ne_none _, hv.2⟩
    · intro r hr
      simp only [Finset.mem_coe, chosenOut, W, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr ⊢
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hr.1
      refine ⟨?_, hr.2⟩
      rw [cur, hy]
      rfl
    · intro v hv
      simp only [Finset.mem_coe, chosenOut, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv
      obtain ⟨r, b⟩ := v
      simp only [cur]
      rw [hv.1]
      rfl
    · intro r _
      rfl
  have h4b : W.card = (Finset.univ.filter fun r => r ∈ lay.blk A ∧ X0 r ≠ none).card +
      (Uset lay X0 A).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := W) (fun r => r ∈ lay.blk A)
    have e1 : W.filter (fun r => r ∈ lay.blk A) =
        Finset.univ.filter fun r => r ∈ lay.blk A ∧ X0 r ≠ none := by
      ext r
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hx, -⟩, hb⟩
        exact ⟨hb, hx⟩
      · rintro ⟨hb, hx⟩
        exact ⟨⟨hx, fun hr => ((mem_Vset lay).mp hr).1 hb⟩, hb⟩
    have e2 : W.filter (fun r => ¬ r ∈ lay.blk A) = Uset lay X0 A := by
      ext r
      rw [mem_Uset lay]
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hx, hv⟩, hb⟩
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hx
        refine ⟨hb, y, hy, ?_⟩
        by_contra h
        exact hv ((mem_Vset lay).mpr ⟨hb, y, hy, fun a ha => h ⟨a, ha⟩⟩)
      · intro h
        have hU : r ∈ Uset lay X0 A := (mem_Uset lay).mpr h
        obtain ⟨hb, y, hy, -⟩ := h
        exact ⟨⟨by rw [hy]; exact Option.some_ne_none _, U_not_V lay hU⟩, hb⟩
    rw [e1, e2] at hs
    omega
  have h4c : psize X0 = (Finset.univ.filter fun r => r ∈ lay.blk A ∧ X0 r ≠ none).card +
      kOut lay X0 A := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => X0 i ≠ none) (fun r => r ∈ lay.blk A)
    have e1 : (Finset.univ.filter fun i => X0 i ≠ none).filter (fun r => r ∈ lay.blk A) =
        Finset.univ.filter fun r => r ∈ lay.blk A ∧ X0 r ≠ none := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have e2 : (Finset.univ.filter fun i => X0 i ≠ none).filter (fun r => ¬ r ∈ lay.blk A) =
        Finset.univ.filter fun r' => r' ∉ lay.blk A ∧ X0 r' ≠ none := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [e1, e2] at hs
    unfold psize kOut
    omega
  have hsum : ∑ v ∈ chosenOut X0 (Vset lay X0 A),
      ((Tg.filter fun t => G.adj t v).card + meetCnt G A v) ≤
        ∑ _v ∈ chosenOut X0 (Vset lay X0 A), 2 := Finset.sum_le_sum fun v _ => h2 v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h3] at hsum
  unfold roomAt room
  rw [← uset_card lay hX0 A, ← lay.hits_eq X0 A]
  omega

end DegreeTwo.Count12
