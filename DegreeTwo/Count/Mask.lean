module

public import DegreeTwo.Count.Partial

@[expose] public section

/-!
# Masks of rows

The mask `bmask occ q X` of a row with frame `(q, loc, occ)` under a partial transversal `X`, and
its relation to the free labels (`RowFrame.isFree_iff`, `RowFrame.freeCnt_eq`), to the size of `X`
(`RowFrame.popc_le`) and to extensions of `X` (`bmask_ext_slot`, `bmask_ext_none`).
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- A sum of distinct powers of two below `2 ^ n` is below `2 ^ n`. -/
theorem bitsum_lt (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (∑ t ∈ Finset.range n, if p t then 2 ^ t else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    split <;> omega

/-- The bits of a sum of distinct powers of two. -/
theorem testBit_bitsum (p : ℕ → Prop) [DecidablePred p] (n s : ℕ) :
    (∑ t ∈ Finset.range n, if p t then 2 ^ t else 0).testBit s = decide (s < n ∧ p s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt := bitsum_lt p n
    by_cases hp : p n
    · rw [ite_eq_left hp, Nat.add_comm]
      rcases Nat.lt_trichotomy s n with h | h | h
      · rw [Nat.testBit_two_pow_add_gt h, ih, decide_eq_decide]
        constructor
        · rintro ⟨_, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨_, h2⟩; exact ⟨h, h2⟩
      · subst h
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hp]
      · rw [Nat.testBit_lt_two_pow, eq_comm, decide_eq_false_iff_not]
        · rintro ⟨h', _⟩; omega
        · calc 2 ^ n + _ < 2 ^ n + 2 ^ n := by omega
            _ = 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) h
    · rw [ite_eq_right hp, Nat.add_zero, ih, decide_eq_decide]
      constructor
      · rintro ⟨_, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_ge s n with h | h
        · exact h
        · have : s = n := by omega
          subst this
          exact absurd h2 hp

omit [Fintype R] in
theorem testBit_bmask (occ : ℕ → Option (Vertex R)) (q : ℕ) (X : PT R) (s : ℕ) :
    (bmask occ q X).testBit s = decide (s < nslots q ∧ ∃ y, occ s = some y ∧ X y.1 = some y.2) := by
  unfold bmask
  exact testBit_bitsum _ _ _

omit [Fintype R] in
theorem bmask_lt (occ : ℕ → Option (Vertex R)) (q : ℕ) (X : PT R) :
    bmask occ q X < 2 ^ nslots q := by
  unfold bmask
  exact bitsum_lt _ _

theorem testBit_blockedAux (ls : List ℕ) (m a : ℕ) :
    (blockedAux ls m).testBit a = true ↔
      ∃ s, s < ls.length ∧ m.testBit s = true ∧ (ls.getD s 0).testBit a = true := by
  induction ls generalizing m with
  | nil => simp [blockedAux]
  | cons l ls ih =>
    rw [blockedAux, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨s, hs, hm, hl⟩)
      · by_cases h2 : m % 2 = 1
        · refine ⟨0, by simp, ?_, ?_⟩
          · rw [Nat.testBit_zero]; simp [h2]
          · simpa [h2] using h
        · simp [h2] at h
      · refine ⟨s + 1, by simp; omega, ?_, ?_⟩
        · rwa [← Nat.testBit_div_two]
        · simpa using hl
    · rintro ⟨s, hs, hm, hl⟩
      cases s with
      | zero =>
        left
        rw [Nat.testBit_zero] at hm
        have h2 : m % 2 = 1 := by simpa using hm
        simpa [h2] using hl
      | succ s =>
        right
        refine ⟨s, by simp at hs; omega, ?_, ?_⟩
        · rwa [Nat.testBit_div_two]
        · simpa using hl

theorem lmasks_length (q : ℕ) : (lmasks q).length = nslots q := by
  by_cases h0 : q = 0 <;> by_cases h3 : q = 3 <;> simp [lmasks, nslots, h0, h3]

/-- A local label is blocked exactly when an active slot meets it. -/
theorem blocked_iff {q : ℕ} (_hq : typeOK q = true) (mask : ℕ) {a : ℕ} (_ha : a < 4) :
    (blockedBits q mask).testBit a = true ↔
      ∃ s, s < nslots q ∧ mask.testBit s = true ∧ slotHas q s a = true := by
  rw [blockedBits, testBit_blockedAux, lmasks_length]
  simp only [slotHas, lmask]

/-- `popc n x` counts the set bits below `n`. -/
theorem popc_eq_card (n x : ℕ) :
    popc n x = ((Finset.range n).filter fun s => x.testBit s = true).card := by
  induction n generalizing x with
  | zero => simp [popc]
  | succ n ih =>
    rw [popc, ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp only [Nat.testBit_div_two]
    have h0 : (if x.testBit 0 = true then 1 else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h0, Nat.add_comm]

/-- `freeCnt` counts the free local labels. -/
theorem freeCnt_eq_card (q mask : ℕ) :
    freeCnt q mask = ((Finset.range 4).filter fun a => isFree q mask a = true).card := by
  rw [freeCnt, popc_eq_card]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range 4)
    (fun a => (blockedBits q mask).testBit a = true)
  have h2 : ((Finset.range 4).filter fun a => isFree q mask a = true) =
      (Finset.range 4).filter fun a => ¬ (blockedBits q mask).testBit a = true := by
    apply Finset.filter_congr
    intro a _
    simp [isFree]
  rw [h2]
  rw [Finset.card_range] at h
  omega

omit [Fintype R] in
/-- Every label is a local label. -/
theorem RowFrame.loc_surj {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (a : Label) : ∃ l, l < 4 ∧ loc l = a := by
  have hinj : Set.InjOn loc (Finset.range 4 : Set ℕ) := by
    intro l hl l' hl' h
    simp only [Finset.coe_range, Set.mem_Iio] at hl hl'
    exact F.loc_inj l l' hl hl' h
  have hcard : ((Finset.range 4).image loc).card = Fintype.card Label := by
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hu := Finset.eq_univ_of_card _ hcard
  have ha : a ∈ (Finset.range 4).image loc := by
    rw [hu]
    exact Finset.mem_univ a
  obtain ⟨l, hl, hla⟩ := Finset.mem_image.mp ha
  exact ⟨l, Finset.mem_range.mp hl, hla⟩

/-- Every slot of a type code meets some local label. -/
theorem slot_meets {q : ℕ} (hq : typeOK q = true) {s : ℕ} (hs : s < nslots q) :
    ∃ l, l < 4 ∧ slotHas q s l = true := by
  have key : ∀ q', ((((q' = 0 ∨ q' = 2) ∨ q' = 3) ∨ q' = 4) ∨ q' = 5) →
      ∀ s, s < nslots q' → ∃ l, l < 4 ∧ slotHas q' s l = true := by
    rintro q' ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide
  exact key q (by simpa [typeOK] using hq) s hs

/-- A local label is free in the mask exactly when it is a legal extension. -/
theorem RowFrame.isFree_iff {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (hq : typeOK q = true) (X : PT R) {l : ℕ} (hl : l < 4) :
    isFree q (bmask occ q X) l = true ↔ loc l ∈ freeAt G X r := by
  have hb : ∀ s, (bmask occ q X).testBit s = true ↔
      s < nslots q ∧ ∃ y, occ s = some y ∧ X y.1 = some y.2 := by
    intro s
    rw [testBit_bmask, decide_eq_true_iff]
  have key : (blockedBits q (bmask occ q X)).testBit l = true ↔ loc l ∉ freeAt G X r := by
    rw [blocked_iff hq _ hl, mem_freeAt]
    constructor
    · rintro ⟨s, hs, hm, hsl⟩ hfa
      rw [hb] at hm
      obtain ⟨_, y, hy, hXy⟩ := hm
      exact hfa y.1 y.2 hXy ((F.adj_iff l y hl).mpr ⟨s, hs, hsl, hy⟩)
    · intro hn
      push Not at hn
      obtain ⟨j, b, hXj, hadj⟩ := hn
      obtain ⟨s, hs, hsl, hocc⟩ := (F.adj_iff l (j, b) hl).mp hadj
      exact ⟨s, hs, (hb s).mpr ⟨hs, (j, b), hocc, hXj⟩, hsl⟩
  rw [isFree]
  cases hB : (blockedBits q (bmask occ q X)).testBit l
  · simp only [Bool.not_false, true_iff]
    by_contra hc
    have h1 := key.mpr hc
    rw [hB] at h1
    exact Bool.false_ne_true h1
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact key.mp hB

theorem RowFrame.freeCnt_eq {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (hq : typeOK q = true) (X : PT R) :
    freeCnt q (bmask occ q X) = (freeAt G X r).card := by
  rw [freeCnt_eq_card]
  apply Finset.card_bij (fun l _ => loc l)
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact (F.isFree_iff hq X hl.1).mp hl.2
  · intro l1 h1 l2 h2 h
    rw [Finset.mem_filter, Finset.mem_range] at h1 h2
    exact F.loc_inj l1 l2 h1.1 h2.1 h
  · intro b hb
    obtain ⟨l, hl, rfl⟩ := F.loc_surj b
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, (F.isFree_iff hq X hl).mpr hb⟩, rfl⟩

/-- Active slots hold chosen labels of different rows. -/
theorem RowFrame.popc_le {r : R} {q : ℕ} {loc : ℕ → Label} {occ : ℕ → Option (Vertex R)}
    (F : RowFrame G r q loc occ) (X : PT R) : popc (nslots q) (bmask occ q X) ≤ psize X := by
  rw [popc_eq_card]
  have hfilt : ((Finset.range (nslots q)).filter fun s => (bmask occ q X).testBit s = true) =
      (Finset.range (nslots q)).filter fun s => ∃ y, occ s = some y ∧ X y.1 = some y.2 := by
    apply Finset.filter_congr
    intro s hs
    rw [Finset.mem_range] at hs
    rw [testBit_bmask, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  rw [hfilt, psize]
  apply Finset.card_le_card_of_injOn (fun s => ((occ s).map Prod.fst).getD r)
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    obtain ⟨_, y, hy, hXy⟩ := hs
    rw [Finset.mem_coe, Finset.mem_filter]
    simp [hy, hXy]
  · intro s1 h1 s2 h2 he
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    obtain ⟨_, y1, hy1, hX1⟩ := h1
    obtain ⟨_, y2, hy2, hX2⟩ := h2
    simp only [hy1, hy2, Option.map_some, Option.getD_some] at he
    have h12 : y1 = y2 := by
      have h3 : some y1.2 = some y2.2 := by rw [← hX1, ← hX2, he]
      exact Prod.ext he (Option.some.inj h3)
    subst h12
    exact F.occ_inj s1 s2 y1 hy1 hy2

omit [Fintype R] in
/-- A chosen label in a row vacant in `Y` lies in another row. -/
private theorem row_ne_of_vacant {Y : PT R} {r' : R} (hY : Y r' = none) {y : Vertex R}
    (hX : Y y.1 = some y.2) : y.1 ≠ r' := by
  intro e
  rw [e, hY] at hX
  simp at hX

omit [Fintype R] in
/-- A label chosen in `ext Y r' b` is either chosen in `Y` or `(r', b)`. -/
private theorem ext_chosen {Y : PT R} {r' : R} {b : Label} {y : Vertex R}
    (hX : ext Y r' b y.1 = some y.2) : y = (r', b) ∨ (y.1 ≠ r' ∧ Y y.1 = some y.2) := by
  by_cases hyr : y.1 = r'
  · left
    have h1 : ext Y r' b y.1 = some b := by rw [hyr]; exact ext_same Y r' b
    rw [h1] at hX
    exact Prod.ext hyr (Option.some.inj hX).symm
  · right
    exact ⟨hyr, by rw [← ext_ne Y b hyr]; exact hX⟩

omit [Fintype R] in
/-- Choosing the occupant of slot `s` activates exactly that slot. -/
theorem bmask_ext_slot {occ : ℕ → Option (Vertex R)} {q : ℕ}
    (hinj : ∀ s s' y, occ s = some y → occ s' = some y → s = s') (Y : PT R) {r' : R} {b : Label}
    {s : ℕ} (hY : Y r' = none) (hs : occ s = some (r', b)) (hlt : s < nslots q) :
    bmask occ q (ext Y r' b) = bmask occ q Y ||| 1 <<< s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, testBit_bmask, testBit_bmask,
    Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, y, hy, hX⟩
    rcases ext_chosen hX with rfl | ⟨_, hYy⟩
    · right
      exact hinj s i _ hs hy
    · left
      exact ⟨hi, y, hy, hYy⟩
  · rintro (⟨hi, y, hy, hX⟩ | rfl)
    · exact ⟨hi, y, hy, by rw [ext_ne Y b (row_ne_of_vacant hY hX)]; exact hX⟩
    · exact ⟨hlt, (r', b), hs, ext_same Y r' b⟩

omit [Fintype R] in
/-- Choosing a label that occupies no slot leaves the mask unchanged. -/
theorem bmask_ext_none {occ : ℕ → Option (Vertex R)} {q : ℕ} (Y : PT R) {r' : R} {b : Label}
    (hY : Y r' = none) (hs : ∀ s, occ s ≠ some (r', b)) :
    bmask occ q (ext Y r' b) = bmask occ q Y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bmask, testBit_bmask, decide_eq_decide]
  constructor
  · rintro ⟨hi, y, hy, hX⟩
    rcases ext_chosen hX with rfl | ⟨_, hYy⟩
    · exact absurd hy (hs i)
    · exact ⟨hi, y, hy, hYy⟩
  · rintro ⟨hi, y, hy, hX⟩
    exact ⟨hi, y, hy, by rw [ext_ne Y b (row_ne_of_vacant hY hX)]; exact hX⟩

omit [Fintype R] in
/-- The slot of a chosen-free row is inactive. -/
theorem testBit_bmask_vacant {occ : ℕ → Option (Vertex R)} {q : ℕ} (Y : PT R) {s : ℕ}
    {y : Vertex R} (hs : occ s = some y) (hY : Y y.1 = none) : (bmask occ q Y).testBit
      s = false := by
  rw [testBit_bmask, decide_eq_false_iff_not]
  rintro ⟨_, y', hy', hX⟩
  rw [hs] at hy'
  obtain rfl := Option.some.inj hy'
  rw [hY] at hX
  simp at hX

end DegreeTwo.Count
