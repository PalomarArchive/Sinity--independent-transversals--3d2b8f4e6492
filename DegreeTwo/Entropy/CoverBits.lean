module

public import DegreeTwo.Entropy.CoverCheckDefs
public import DegreeTwo.Entropy.CoverMono
public import DegreeTwo.Entropy.Global
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Bit operations of the checks

The operations on masks in `Defs`, `CoverDefs` and `CoverCheckDefs`, in terms of `Finset` and
`Label`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Cover (force force_eq)

/-! ## Bridges from explicit `Nat.*` to infix operators -/

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shiftLeft_eq_op (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem shiftRight_eq_op (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem pow_eq_op (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem beq_eq_op (a b : ℕ) : Nat.beq a b = (a == b) :=
  Bool.eq_iff_iff.mpr
    (by rw [beq_iff_eq]; exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩)
theorem min_eq_op (a b : ℕ) : Nat.min a b = min a b := rfl
theorem max_eq_op (a b : ℕ) : Nat.max a b = max a b := rfl

/-! ## `tb` and `Nat.testBit` -/

theorem tb_eq_testBit (m v : ℕ) : tb m v = m.testBit v := by
  unfold tb
  rw [Nat.testBit, land_eq, shiftRight_eq_op, beq_eq_op, Nat.and_one_is_mod, Nat.and_comm 1,
    Nat.and_one_is_mod]
  cases h : (m >>> v) % 2 with
  | zero => rfl
  | succ k =>
    have : k = 0 := by omega
    subst this
    rfl

theorem tb_zero (v : ℕ) : tb 0 v = false := by
  rw [tb_eq_testBit, Nat.zero_testBit]

theorem tb_lor (a b v : ℕ) : tb (Nat.lor a b) v = (tb a v || tb b v) := by
  rw [tb_eq_testBit, tb_eq_testBit, tb_eq_testBit, lor_eq, Nat.testBit_or]

theorem tb_land (a b v : ℕ) : tb (Nat.land a b) v = (tb a v && tb b v) := by
  rw [tb_eq_testBit, tb_eq_testBit, tb_eq_testBit, land_eq, Nat.testBit_and]

theorem tb_xor (a b v : ℕ) : tb (Nat.xor a b) v = (tb a v ^^ tb b v) := by
  rw [tb_eq_testBit, tb_eq_testBit, tb_eq_testBit, xor_eq, Nat.testBit_xor]

theorem tb_shiftLeft (a k v : ℕ) : tb (Nat.shiftLeft a k) v = (decide (k ≤ v) && tb a (v - k)) := by
  rw [tb_eq_testBit, tb_eq_testBit, shiftLeft_eq_op, Nat.testBit_shiftLeft]

theorem tb_shiftRight (a k v : ℕ) : tb (Nat.shiftRight a k) v = tb a (k + v) := by
  rw [tb_eq_testBit, tb_eq_testBit, shiftRight_eq_op, Nat.testBit_shiftRight]

theorem tb_shiftLeft_one (u v : ℕ) : tb (Nat.shiftLeft 1 u) v = decide (u = v) := by
  rw [tb_shiftLeft, tb_eq_testBit]
  by_cases h : u ≤ v
  · simp only [h, decide_true, Bool.true_and]
    cases hv : v - u with
    | zero =>
      have : u = v := by omega
      simp [this]
    | succ k =>
      have hne : u ≠ v := by omega
      rw [decide_eq_false hne]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · have : u ≠ v := by omega
    simp [h, this]

theorem tb_of_ge {m n v : ℕ} (hm : m < 2 ^ n) (hv : n ≤ v) : tb m v = false := by
  rw [tb_eq_testBit]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hv))

theorem tb_lt_pow {m n v : ℕ} (hm : m < 2 ^ n) (h : tb m v = true) : v < n := by
  by_contra hc
  have := tb_of_ge hm (Nat.le_of_not_lt hc)
  rw [h] at this
  exact Bool.noConfusion this

theorem testBit_65535 (v : ℕ) : (65535 : ℕ).testBit v = decide (v < 16) := by
  have h : (65535 : ℕ) = 2 ^ 16 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

theorem testBit_15 (v : ℕ) : (15 : ℕ).testBit v = decide (v < 4) := by
  have h : (15 : ℕ) = 2 ^ 4 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

theorem tb_diff {m l v : ℕ} (hv : v < 16) : tb (diff m l) v = (tb m v && !tb l v) := by
  unfold diff
  rw [tb_land, tb_xor, tb_eq_testBit 65535 v, testBit_65535, decide_eq_true hv, Bool.true_xor]

theorem diff_lt (m l : ℕ) (hm : m < 2 ^ 16) : diff m l < 2 ^ 16 := by
  unfold diff
  rw [land_eq, Nat.and_comm]
  exact Nat.and_lt_two_pow _ hm

theorem tb_rowM (i v : ℕ) : tb (rowM i) v = decide (v / 4 = i) := by
  unfold rowM
  rw [tb_shiftLeft, tb_eq_testBit, testBit_15]
  by_cases h : 4 * i ≤ v <;> by_cases h2 : v - 4 * i < 4
  · simp [h, h2, show v / 4 = i by omega]
  · simp [h, h2, show v / 4 ≠ i by omega]
  · simp [h, show v / 4 ≠ i by omega]
  · simp [h, show v / 4 ≠ i by omega]

theorem tb_fullM {a i v : ℕ} (ha : a ≤ 4) : tb (fullM a i) v = decide (v / 4 = i ∧ v % 4 < a) := by
  unfold fullM
  rw [tb_shiftLeft, tb_eq_testBit, shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : 4 * i ≤ v
  · by_cases h2 : v - 4 * i < a
    · simp [h1, h2, show v / 4 = i by omega, show v % 4 < a by omega]
    · have : ¬ (v / 4 = i ∧ v % 4 < a) := by omega
      simp [h1, h2, this]
  · have : ¬ (v / 4 = i ∧ v % 4 < a) := by omega
    simp [h1, this]

theorem fullM_lt {a i : ℕ} (ha : a ≤ 4) (hi : i < 4) : fullM a i < 2 ^ 16 := by
  unfold fullM
  rw [shiftLeft_eq_op, shiftLeft_eq_op, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ a - 1 < 2 ^ 4 := by
    have : 2 ^ a ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) ha
    omega
  have h2 : (2 ^ a - 1) * 2 ^ (4 * i) < 2 ^ 4 * 2 ^ (4 * i) :=
    Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  refine lt_of_lt_of_le h2 ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem nb_lt (S : Star) (u : ℕ) : S.nb u < 2 ^ 16 := by
  unfold Star.nb
  rw [land_eq]
  exact Nat.and_lt_two_pow _ (by decide : 65535 < 2 ^ 16)

theorem tb_nb {S : Star} {u w : ℕ} (hw : w < 16) : tb (S.nb u) w = tb S.G (16 * u + w) := by
  unfold Star.nb
  rw [tb_land, tb_shiftRight, tb_eq_testBit 65535 w, testBit_65535, decide_eq_true hw,
    Bool.and_true]

theorem tb_ext {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ v < n, tb a v = tb b v) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro v
  rw [← tb_eq_testBit, ← tb_eq_testBit]
  by_cases hv : v < n
  · exact h v hv
  · rw [tb_of_ge ha (Nat.le_of_not_lt hv), tb_of_ge hb (Nat.le_of_not_lt hv)]

theorem mask_eq_zero_iff {m n : ℕ} (hm : m < 2 ^ n) : m = 0 ↔ ∀ v < n, tb m v = false := by
  constructor
  · rintro rfl v _; exact tb_zero v
  · intro h; exact tb_ext hm (by positivity) fun v hv => (h v hv).trans (tb_zero v).symm

/-! ## `bn`, `nib`, `pop4`, `pop` -/

theorem bn_eq (b : Bool) : bn b = if b = true then 1 else 0 := by cases b <;> rfl

theorem nib_lt (m i : ℕ) : nib m i < 16 := by
  unfold nib
  rw [land_eq]
  exact Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)

theorem tb_nib {m i a : ℕ} (ha : a < 4) : tb (nib m i) a = tb m (4 * i + a) := by
  unfold nib
  rw [tb_land, tb_shiftRight, tb_eq_testBit 15 a, testBit_15, decide_eq_true ha, Bool.and_true]

private theorem pop4_bits_fin (n : Fin 16) :
    pop4 n.val = bn (tb n.val 0) + bn (tb n.val 1) + bn (tb n.val 2) + bn (tb n.val 3) := by
  revert n; decide

theorem pop4_eq {n : ℕ} (hn : n < 16) :
    pop4 n = ((Finset.univ : Finset Label).filter fun a => tb n a.val = true).card := by
  rw [pop4_bits_fin ⟨n, hn⟩, Finset.card_filter, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, bn_eq]
  have h3 : ((3 : Label) : ℕ) = 3 := rfl
  rw [h3]

theorem pop4_nib_eq (m i : ℕ) :
    pop4 (nib m i) = ((Finset.univ : Finset Label).filter fun a =>
      tb m (4 * i + a.val) = true).card := by
  rw [pop4_eq (nib_lt m i)]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, tb_nib a.isLt]

theorem pop_eq_sum (m : ℕ) : pop m = ∑ i ∈ Finset.range 4, pop4 (nib m i) := by
  unfold pop
  simp [Finset.sum_range_succ]

theorem pop_eq_card (m : ℕ) : pop m = ((Finset.range 16).filter fun v => tb m v = true).card := by
  rw [pop_eq_sum]
  have e : ∀ i ∈ Finset.range 4, pop4 (nib m i) =
      (((Finset.range 16).filter fun v => tb m v = true).filter fun v => v / 4 = i).card := by
    intro i hi
    have hi4 := mem_range.mp hi
    rw [pop4_nib_eq]
    refine Finset.card_bij (fun a _ => 4 * i + a.val) ?_ ?_ ?_
    · intro a ha
      have ha' := (mem_filter.mp ha).2
      have hlt := a.isLt
      simp only [mem_filter, mem_range]
      exact ⟨⟨by omega, ha'⟩, by omega⟩
    · intro a _ b _ hab
      exact Fin.ext (by omega)
    · intro v hv
      simp only [mem_filter, mem_range] at hv
      refine ⟨⟨v % 4, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have : 4 * i + v % 4 = v := by omega
        simpa only [this] using hv.1.2
      · show 4 * i + v % 4 = v; omega
  rw [Finset.sum_congr rfl e, ← Finset.card_biUnion]
  · congr 1
    ext v
    simp only [mem_biUnion, mem_range, mem_filter]
    constructor
    · rintro ⟨i, _, hv, _⟩; exact hv
    · intro hv; exact ⟨v / 4, by omega, hv, rfl⟩
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

theorem pop_shiftLeft_one {u : ℕ} (hu : u < 16) : pop (Nat.shiftLeft 1 u) = 1 := by
  rw [pop_eq_card]
  have e : ((Finset.range 16).filter fun v => tb (Nat.shiftLeft 1 u) v = true) = {u} := by
    ext v
    simp only [mem_filter, mem_range, mem_singleton, tb_shiftLeft_one, decide_eq_true_eq]
    exact ⟨fun h => h.2.symm, fun h => ⟨by omega, h.symm⟩⟩
  rw [e, card_singleton]

theorem pop_land_one {m a : ℕ} (ha : a < 16) : pop (Nat.land m (Nat.shiftLeft 1 a)) =
    bn (tb m a) := by
  cases h : tb m a
  · have : Nat.land m (Nat.shiftLeft 1 a) = 0 := by
      refine (mask_eq_zero_iff (n := 16) ?_).mpr fun v _ => ?_
      · rw [land_eq]
        refine Nat.and_lt_two_pow _ ?_
        rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by norm_num) ha
      · rw [tb_land, tb_shiftLeft_one]
        by_cases e : a = v
        · subst e; rw [h]; rfl
        · simp [e]
    rw [this]; rfl
  · have : Nat.land m (Nat.shiftLeft 1 a) = Nat.shiftLeft 1 a := by
      refine Nat.eq_of_testBit_eq fun v => ?_
      rw [← tb_eq_testBit, ← tb_eq_testBit, tb_land, tb_shiftLeft_one]
      by_cases e : a = v
      · subst e; rw [h]; simp
      · simp [e]
    rw [this, pop_shiftLeft_one ha]; rfl

theorem pop_lor_disjoint {a b : ℕ} (h : ∀ v < 16, ¬ (tb a v = true ∧ tb b v = true)) :
    pop (Nat.lor a b) = pop a + pop b := by
  rw [pop_eq_card, pop_eq_card, pop_eq_card, ← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_filter, mem_range, mem_union, tb_lor, Bool.or_eq_true]
    tauto
  · rw [disjoint_left]
    intro v h1 h2
    exact h v (mem_range.mp (mem_filter.mp h1).1) ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩

/-! ## Row combinators -/

theorem sum4_eq (f : ℕ → ℕ) : sum4 f = ∑ a : Label, f a.val := by
  unfold sum4
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have : ((3 : Label) : ℕ) = 3 := rfl
  rw [this]
  omega

theorem all4_iff (f : ℕ → Bool) : all4 f = true ↔ ∀ a : Label, f a.val = true := by
  unfold all4
  simp only [Bool.and_eq_true]
  constructor
  · intro ⟨h0, h1, h2, h3⟩ a
    fin_cases a <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩

theorem any4_iff (f : ℕ → Bool) : any4 f = true ↔ ∃ a : Label, f a.val = true := by
  unfold any4
  simp only [Bool.or_eq_true]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))

theorem all12_iff (f : ℕ → Bool) : all12 f = true ↔ ∀ v < 12, f v = true := by
  unfold all12
  simp only [Bool.and_eq_true, all4_iff]
  constructor
  · intro ⟨h0, h1, h2⟩ v hv
    by_cases hv4 : v < 4
    · exact h0 ⟨v, hv4⟩
    · by_cases hv8 : v < 8
      · have := h1 ⟨v - 4, by omega⟩; simp only at this; rwa [show v - 4 + 4 = v by omega] at this
      · have := h2 ⟨v - 8, by omega⟩; simp only at this; rwa [show v - 8 + 8 = v by omega] at this
  · intro h
    exact ⟨fun a => h a.val (by omega), fun a => h (a.val + 4) (by omega), fun a =>
      h (a.val + 8) (by omega)⟩

theorem allOwn_iff (f : ℕ → Bool) : allOwn f = true ↔ f 16 = true ∧
    ∀ a : Label, f a.val = true := by
  unfold allOwn
  rw [Bool.and_eq_true, all4_iff]

theorem sumRow_eq (O j : ℕ) (f : ℕ → ℕ) :
    sumRow O j f = ∑ a : Label, if tb O (4 * j + a.val) = true then f (4 * j + a.val) else 0 := by
  unfold sumRow
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  have h3 : ((3 : Label) : ℕ) = 3 := rfl
  rw [h3]
  cases tb O (4 * j) <;> cases tb O (4 * j + 1) <;> cases tb O (4 * j + 2)
    <;> cases tb O (4 * j + 3) <;>
    simp <;> omega

theorem sumRowI_eq (O j : ℕ) (f : ℕ → ℤ) :
    sumRowI O j f = ∑ a : Label, if tb O (4 * j + a.val) = true then f (4 * j + a.val) else 0 := by
  unfold sumRowI
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  have h3 : ((3 : Label) : ℕ) = 3 := rfl
  rw [h3]
  cases tb O (4 * j) <;> cases tb O (4 * j + 1) <;> cases tb O (4 * j + 2)
    <;> cases tb O (4 * j + 3) <;>
    simp <;> omega

/-! ## `sel`, `switch`, `options`, `firstIn` -/

theorem sel_eq {x h : ℕ} {a : Label} (hx : x < 2 ^ 16) (hh : h < 4)
    (ha : tb x (4 * h + a.val) = true) (hu : ∀ b : Label, b ≠ a → tb x (4 * h + b.val) = false) :
    sel x h = 4 * h + a.val := by
  unfold sel
  have hlt1 : Nat.land x (rowM h) < 2 ^ 16 := by
    rw [land_eq, Nat.and_comm]; exact Nat.and_lt_two_pow _ hx
  have hlt2 : Nat.shiftLeft 1 (4 * h + a.val) < 2 ^ 16 := by
    rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by have := a.isLt; omega)
  have heq : Nat.land x (rowM h) = Nat.shiftLeft 1 (4 * h + a.val) := by
    apply tb_ext hlt1 hlt2
    intro v hv
    rw [tb_land, tb_rowM, tb_shiftLeft_one]
    by_cases hv4 : v / 4 = h
    · simp only [hv4, decide_true, Bool.and_true]
      have hv_eq : v = 4 * h + v % 4 := by omega
      let b : Label := ⟨v % 4, by omega⟩
      by_cases hba : b = a
      · have e : 4 * h + a.val = v := by
          have := congrArg Fin.val hba; simp only [b] at this; omega
        rw [e, decide_eq_true rfl, ← e, ha]
      · have hne : 4 * h + a.val ≠ v := by
          intro c; apply hba; apply Fin.ext; simp only [b]; omega
        rw [decide_eq_false hne]
        have := hu b hba
        simpa only [b, ← hv_eq] using this
    · have : 4 * h + a.val ≠ v := by have := a.isLt; omega
      simp [hv4, this]
  rw [heq, shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul, Nat.log2_two_pow]

theorem tb_switch {x j w v : ℕ} (hw : w / 4 = j) :
    tb (switch x j w) v = if v / 4 = j then decide (v = w) else tb x v := by
  unfold switch
  rw [tb_lor, tb_xor, tb_land, tb_rowM, tb_shiftLeft_one]
  by_cases h : v / 4 = j
  · simp only [h, decide_true, Bool.and_true, Bool.xor_self, Bool.false_or, ite_true]
    by_cases he : w = v
    · subst he; simp
    · simp [he, Ne.symm he]
  · have hne : w ≠ v := by omega
    simp [h, hne]

theorem switch_lt {x j w : ℕ} (hx : x < 2 ^ 16) (hw : w < 16) : switch x j w < 2 ^ 16 := by
  unfold switch
  rw [lor_eq, xor_eq, land_eq]
  apply Nat.or_lt_two_pow
  · exact Nat.xor_lt_two_pow hx (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ hx)
  · rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hw

theorem tb_options {x F j v : ℕ} (hsub : ∀ u, tb x u = true → tb F u = true) :
    tb (options x F j) v = (decide (v / 4 = j) && tb F v && !tb x v) := by
  unfold options
  rw [tb_land, tb_xor, tb_rowM]
  cases hx : tb x v <;> cases hF : tb F v
  · simp
  · simp
  · exact absurd (hsub v hx) (by simp [hF])
  · simp

theorem firstIn_eq_some {m j : ℕ} {a : Label} (ha : tb m (4 * j + a.val) = true)
    (hu : ∀ b : Label, tb m (4 * j + b.val) = true → b = a) : firstIn m j = 4 * j + a.val := by
  unfold firstIn
  have hne : ∀ b : Label, b ≠ a → tb m (4 * j + b.val) = false := by
    intro b hb
    cases h : tb m (4 * j + b.val)
    · rfl
    · exact absurd (hu b h) hb
  rcases a with ⟨av, hav⟩
  interval_cases av
  · simp only [add_zero] at ha; simp [ha]
  · have h0 :=
      hne 0 (Fin.ne_of_val_ne (by simp)); simp only [Fin.val_zero, add_zero] at h0; simp [h0, ha]
  · have h0 := hne 0 (Fin.ne_of_val_ne (by simp)); have h1 := hne 1 (Fin.ne_of_val_ne (by simp))
    simp only [Fin.val_zero, Fin.val_one, add_zero] at h0 h1; simp [h0, h1, ha]
  · have h0 := hne 0 (Fin.ne_of_val_ne (by simp)); have h1 :=
      hne 1 (Fin.ne_of_val_ne (by simp)); have h2 := hne 2 (Fin.ne_of_val_ne (by simp))
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at h0 h1 h2; simp [h0, h1, h2, ha]

theorem firstIn_eq_16 {m j : ℕ} (h0 : ∀ a : Label, tb m (4 * j + a.val) = false) :
    firstIn m j = 16 := by
  unfold firstIn
  have h0' := h0 0; have h1' := h0 1; have h2' := h0 2; have h3' := h0 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at h0' h1' h2'
  have : ((3 : Label) : ℕ) = 3 := rfl
  rw [this] at h3'
  simp [h0', h1', h2', h3']

theorem firstIn_two {m j : ℕ} (hj : j < 4) {a b : Label} (hab : a ≠ b)
    (ha : tb m (4 * j + a.val) = true) (hb : tb m (4 * j + b.val) = true)
    (hu : ∀ c : Label, tb m (4 * j + c.val) = true → c = a ∨ c = b) :
    (firstIn m j = 4 * j + a.val ∧ firstIn (diff m (Nat.shiftLeft 1 (firstIn m j))) j =
      4 * j + b.val) ∨
    (firstIn m j = 4 * j + b.val ∧ firstIn (diff m (Nat.shiftLeft 1 (firstIn m j))) j =
      4 * j + a.val) := by
  have hstep : ∀ x y : Label, x ≠ y → tb m (4 * j + x.val) = true → tb m (4 * j + y.val) = true →
      (∀ c : Label, tb m (4 * j + c.val) = true → c = x ∨ c = y) →
      firstIn m j = 4 * j + x.val →
      firstIn (diff m (Nat.shiftLeft 1 (firstIn m j))) j = 4 * j + y.val := by
    intro x y hxy hx hy hxyu hf
    rw [hf]
    apply firstIn_eq_some
    · have hy4 := y.isLt
      rw [tb_diff (by omega), hy, tb_shiftLeft_one,
        decide_eq_false (by intro e; apply hxy; exact Fin.ext (by omega))]
      rfl
    · intro c hc
      have hc4 := c.isLt
      rw [tb_diff (by omega), Bool.and_eq_true, Bool.not_eq_true', tb_shiftLeft_one,
        decide_eq_false_iff_not] at hc
      rcases hxyu c hc.1 with rfl | rfl
      · exact absurd rfl hc.2
      · rfl
  have hf : firstIn m j = 4 * j + a.val ∨ firstIn m j = 4 * j + b.val := by
    unfold firstIn
    cases h0 : tb m (4 * j)
    · cases h1 : tb m (4 * j + 1)
      · cases h2 : tb m (4 * j + 2)
        · cases h3 : tb m (4 * j + 3)
          · exfalso; rcases a with ⟨av, hav⟩; interval_cases av <;> simp_all
          · have := hu 3 h3; rcases this with rfl | rfl <;> simp
        · have := hu 2 h2; rcases this with rfl | rfl <;> simp
      · have := hu 1 h1; rcases this with rfl | rfl <;> simp
    · have := hu 0 (by simpa using h0); rcases this with rfl | rfl <;> simp
  rcases hf with hf | hf
  · exact .inl ⟨hf, hstep a b hab ha hb hu hf⟩
  · exact .inr ⟨hf, hstep b a hab.symm hb ha (fun c hc => (hu c hc).symm) hf⟩

/-! ## `choose3`, `akey`, `atomQ` -/

private theorem choose3_fin (u c : Fin 4) : c.val ≤ u.val →
    choose3 u.val c.val = u.val.choose c.val := by
  revert u c; decide

theorem choose3_eq {u c : ℕ} (hu : u ≤ 3) (hc : c ≤ u) : choose3 u c = u.choose c :=
  choose3_fin ⟨u, by omega⟩ ⟨c, by omega⟩ hc

theorem atomQ_akey {n e W k mv cap : ℕ} (hW : W < 2 ^ 96) (hk : k < 16) (hcap : cap < 4)
    (hn : n < 8) (he : e < 8) :
    atomQ (akey n e W k mv cap) = atomVal TERMS n e W k mv cap := by
  unfold atomQ atomKey akey
  simp only [force_eq, pow_eq_op]
  have hmod : (W + (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) * 2 ^ 96) % 2 ^ 96 = W := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hW]
  have hdiv : (W + (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) * 2 ^ 96) / 2 ^ 96 =
      k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv))) := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hW, zero_add]
  rw [hmod, hdiv]
  have e1 : (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) % 16 = k := by omega
  have e2 : (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) / 16 % 4 = cap := by omega
  have e3 : (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) / 64 % 8 = n := by omega
  have e4 : (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) / 512 % 8 = e := by omega
  have e5 : (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) / 4096 = mv := by omega
  rw [e1, e2, e3, e4, e5]

/-! ## Permutations `perm4`, `relab`, `relabSwap` -/

private theorem perm4_lt_fin (p : Fin 24) (a : Fin 4) : perm4 p.val a.val < 4 := by
  revert p a; decide +kernel

private theorem perm4_inj_fin (p : Fin 24) (a b : Fin 4) : perm4 p.val a.val =
    perm4 p.val b.val → a = b := by
  revert p a b; decide +kernel

theorem perm4_lt {p a : ℕ} (hp : p < 24) (ha : a < 4) : perm4 p a < 4 :=
  perm4_lt_fin ⟨p, hp⟩ ⟨a, ha⟩

theorem perm4_inj {p a b : ℕ} (hp : p < 24) (ha : a < 4) (hb : b < 4)
    (h : perm4 p a = perm4 p b) : a = b :=
  congrArg Fin.val (perm4_inj_fin ⟨p, hp⟩ ⟨a, ha⟩ ⟨b, hb⟩ h)

/-- The permutation of `Label` numbered `p < 24`. -/
def permEquiv (p : ℕ) (hp : p < 24) : Equiv.Perm Label :=
  Equiv.ofBijective (fun a : Label => ⟨perm4 p a.val, perm4_lt hp a.isLt⟩)
    (Finite.injective_iff_bijective.mp fun a b h =>
      Fin.ext (perm4_inj hp a.isLt b.isLt (congrArg Fin.val h)))

@[simp]
theorem permEquiv_val (p : ℕ) (hp : p < 24) (a : Label) : (permEquiv p hp a).val =
    perm4 p a.val := rfl

theorem relabSwap_lt {sw : Bool} {p q r v : ℕ} (hp : p < 24) (hq : q < 24) (hr : r < 24)
    (hv : v < 12) :
    relabSwap sw p q r v < 12 := by
  unfold relabSwap
  have h4 : v / 4 = 0 ∨ v / 4 = 1 ∨ v / 4 = 2 := by omega
  rcases h4 with h | h | h
  · rw [h]; exact lt_trans (perm4_lt hp (by omega)) (by norm_num)
  · rw [h]
    have hq' := perm4_lt hq (show v - 4 < 4 by omega)
    cases sw <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  · rw [h]
    have hr' := perm4_lt hr (show v - 8 < 4 by omega)
    cases sw <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-! ## `smallSets`, `nsets`, `join`, `addEdge`, `mkStar`, `coreStar` -/

private theorem mem_smallSets_zero : 0 ∈ smallSets := by decide
private theorem mem_smallSets_one (i : Fin 12) : Nat.shiftLeft 1 i.val ∈ smallSets := by
  revert i; decide +kernel
private theorem mem_smallSets_two (i j : Fin 12) :
    i.val < j.val → Nat.lor (Nat.shiftLeft 1 i.val) (Nat.shiftLeft 1 j.val) ∈ smallSets := by
  revert i j; decide +kernel

theorem mem_smallSets {N : ℕ} (hN : N < 2 ^ 12) (hp : pop N ≤ 2) : N ∈ smallSets := by
  set S := (Finset.range 16).filter fun v => tb N v = true with hS
  have hcard : S.card ≤ 2 := by rw [← pop_eq_card]; exact hp
  have hlt12 : ∀ v ∈ S, v < 12 := fun v hv => tb_lt_pow hN (mem_filter.mp hv).2
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hN0 : N = 0 := by
      apply tb_ext hN (by norm_num)
      intro v hv
      rw [tb_zero]
      by_contra htb
      have htb' : tb N v = true := Bool.eq_true_of_not_eq_false htb
      have : v ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), htb'⟩
      rw [card_eq_zero.mp h0] at this
      exact notMem_empty v this
    rw [hN0]; exact mem_smallSets_zero
  · obtain ⟨i, hi⟩ := card_eq_one.mp h1
    have hiS : i ∈ S := by rw [hi]; exact mem_singleton_self i
    have hi12 : i < 12 := hlt12 i hiS
    have hNeq : N = Nat.shiftLeft 1 i := by
      have hlt : Nat.shiftLeft 1 i < 2 ^ 12 := by
        rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by norm_num) hi12
      apply tb_ext hN hlt
      intro v hv
      rw [tb_shiftLeft_one, Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · intro htb
        have hvS : v ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), htb⟩
        rw [hi, mem_singleton] at hvS
        exact hvS.symm
      · rintro rfl; exact (mem_filter.mp hiS).2
    rw [hNeq]; exact mem_smallSets_one ⟨i, hi12⟩
  · obtain ⟨i, j, hij, hSij⟩ := card_eq_two.mp h2
    have hiS : i ∈ S := by rw [hSij]; simp
    have hjS : j ∈ S := by rw [hSij]; simp
    have hi12 : i < 12 := hlt12 i hiS
    have hj12 : j < 12 := hlt12 j hjS
    have hEq : ∀ a b, a < 12 → b < 12 → S = {a, b} →
        N = Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b) := by
      intro a b ha hb hSab
      have hlt : Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b) < 2 ^ 12 := by
        rw [lor_eq]
        refine Nat.or_lt_two_pow ?_ ?_ <;>
          (rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right
            (by norm_num) (by omega))
      apply tb_ext hN hlt
      intro v hv
      rw [tb_lor, tb_shiftLeft_one, tb_shiftLeft_one, Bool.eq_iff_iff, Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · intro htb
        have hvS : v ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), htb⟩
        rw [hSab, mem_insert, mem_singleton] at hvS
        rcases hvS with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact (mem_filter.mp (by rw [hSab]; simp : a ∈ S)).2
        · exact (mem_filter.mp (by rw [hSab]; simp : b ∈ S)).2
    by_cases hlt : i < j
    · rw [hEq i j hi12 hj12 hSij]; exact mem_smallSets_two ⟨i, hi12⟩ ⟨j, hj12⟩ hlt
    · have hlt' : j < i := by omega
      rw [hEq j i hj12 hi12 (by rw [hSij, pair_comm])]; exact mem_smallSets_two ⟨j, hj12⟩
        ⟨i, hi12⟩ hlt'

theorem mem_nsets {Q N : ℕ} (hN : N < 2 ^ 12) (hp : pop N ≤ 2)
    (hsub : ∀ v < 12, tb N v = true → tb Q v = true) : N ∈ nsets Q := by
  unfold nsets
  rw [List.mem_filter]
  refine ⟨mem_smallSets hN hp, ?_⟩
  rw [beq_eq_op, beq_iff_eq]
  have hlt : Nat.land N Q < 2 ^ 12 := by rw [land_eq, Nat.and_comm]; exact Nat.and_lt_two_pow _ hN
  apply tb_ext hlt hN
  intro v hv
  rw [tb_land]
  cases hNv : tb N v
  · simp
  · simp [hsub v hv hNv]

theorem tb_joinGo {v N : ℕ} (hv : v < 16) :
    ∀ k G, ∀ u < 16, ∀ w < 16,
      tb ((⟨3, 0, joinGo v N k G⟩ : Star).nb u) w =
        (tb ((⟨3, 0, G⟩ : Star).nb u) w || (decide (u < k) && tb N u && decide (w = v)))
  | 0, G, u, _, w, _ => by simp [joinGo]
  | k + 1, G, u, hu, w, hw => by
    unfold joinGo
    rw [tb_joinGo hv k _ u hu w hw]
    by_cases hNk : tb N k = true
    · simp only [hNk, Bool.cond_true, tb_nb hw, tb_lor, tb_shiftLeft_one]
      have hidx : (16 * k + v = 16 * u + w) ↔ (u = k ∧ w = v) := by omega
      rw [show decide (16 * k + v = 16 * u + w) = (decide (u = k) && decide (w = v)) by
        by_cases h1 : u = k <;> by_cases h2 : w = v <;> simp_all]
      by_cases hu1 : u < k
      · have hne : u ≠ k := by omega
        have hu2 : u < k + 1 := by omega
        simp [hu1, hu2, hne]
      · by_cases hu2 : u = k
        · subst hu2
          simp [hNk]
        · have hnot : ¬ (u < k + 1) := by omega
          simp [hu1, hu2, hnot]
    · have hNk' : tb N k = false := Bool.eq_false_iff.mpr hNk
      simp only [hNk', Bool.cond_false]
      by_cases hu1 : u = k
      · subst hu1; simp [hNk']
      · have : (u < k + 1) ↔ (u < k) := by omega
        simp [this]

theorem tb_join {G v N u w : ℕ} (hv : v < 12) (hN : N < 2 ^ 16) (hu : u < 12) (hw : w < 16) :
    tb ((⟨3, 0, join G v N⟩ : Star).nb u) w =
      (tb ((⟨3, 0, G⟩ : Star).nb u) w || (decide (u = v) && tb N w) ||
        (decide (w = v) && tb N u)) := by
  unfold join
  rw [tb_joinGo (by omega) 12 _ u (by omega) w hw]
  simp only [tb_nb hw, tb_lor, tb_shiftLeft]
  have h1 : decide (u < 12) = true := decide_eq_true hu
  rw [h1, Bool.true_and]
  have h2 : (decide (16 * v ≤ 16 * u + w) && tb N (16 * u + w - 16 * v)) =
      (decide (u = v) && tb N w) := by
    by_cases huv : u = v
    · subst huv
      have hle : 16 * u ≤ 16 * u + w := by omega
      have hsub : 16 * u + w - 16 * u = w := by omega
      simp [hle, hsub]
    · simp only [huv, decide_false, Bool.false_and]
      by_cases hle : 16 * v ≤ 16 * u + w
      · have hge : 16 ≤ 16 * u + w - 16 * v := by omega
        rw [decide_eq_true hle, Bool.true_and, tb_of_ge hN hge]
      · simp [hle]
  rw [h2]
  cases tb G (16 * u + w) <;> cases decide (u = v) <;> cases tb N w <;>
    cases tb N u <;> cases decide (w = v) <;> rfl

theorem tb_join_hi {G v N u w : ℕ} (hv : v < 12) (hN : N < 2 ^ 12) (hu : u < 16) (hw : w < 16)
    (hhi : 12 ≤ u ∨ 12 ≤ w) :
    tb ((⟨3, 0, join G v N⟩ : Star).nb u) w = tb ((⟨3, 0, G⟩ : Star).nb u) w := by
  unfold join
  rw [tb_joinGo (by omega) 12 _ u hu w hw]
  simp only [tb_nb hw, tb_lor, tb_shiftLeft]
  rcases hhi with hu12 | hw12
  · have h1 : ¬ (u < 12) := by omega
    have h2 : 12 ≤ 16 * u + w - 16 * v := by omega
    rw [decide_eq_false h1, Bool.false_and, Bool.false_and, Bool.or_false]
    by_cases hle : 16 * v ≤ 16 * u + w
    · rw [decide_eq_true hle, Bool.true_and, tb_of_ge hN h2, Bool.or_false]
    · simp [hle]
  · have h1 : w ≠ v := by omega
    rw [decide_eq_false h1, Bool.and_false, Bool.or_false]
    by_cases hle : 16 * v ≤ 16 * u + w
    · have hge : 12 ≤ 16 * u + w - 16 * v := by omega
      rw [decide_eq_true hle, Bool.true_and, tb_of_ge hN hge, Bool.or_false]
    · simp [hle]

theorem tb_addEdge {G a b u w : ℕ} (ha : a < 16) (hb : b < 16) (hw : w < 16) :
    tb ((⟨4, 0, addEdge G a b⟩ : Star).nb u) w =
      (tb ((⟨4, 0, G⟩ : Star).nb u) w || (decide (u = a) && decide (w = b)) ||
        (decide (u = b) && decide (w = a))) := by
  unfold addEdge
  simp only [tb_nb hw, tb_lor, tb_shiftLeft_one]
  have e1 : (16 * a + b = 16 * u + w) ↔ (u = a ∧ w = b) := by omega
  have e2 : (16 * b + a = 16 * u + w) ↔ (u = b ∧ w = a) := by omega
  have d1 : decide (16 * a + b = 16 * u + w) = (decide (u = a) && decide (w = b)) := by
    by_cases h1 : u = a <;> by_cases h2 : w = b <;> simp_all
  have d2 : decide (16 * b + a = 16 * u + w) = (decide (u = b) && decide (w = a)) := by
    by_cases h1 : u = b <;> by_cases h2 : w = a <;> simp_all
  rw [d1, d2, Bool.or_assoc]

theorem tb_foldl_addEdge :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 < 16 ∧ e.2 < 16) → ∀ G u w, u < 16 → w < 16 →
      (tb ((⟨4, 0, es.foldl (fun G e => addEdge G e.1 e.2) G⟩ : Star).nb u) w = true ↔
        tb ((⟨4, 0, G⟩ : Star).nb u) w = true ∨ (u, w) ∈ es ∨ (w, u) ∈ es)
  | [], _, G, u, w, _, _ => by simp
  | ⟨a, b⟩ :: es, hes, G, u, w, hu, hw => by
    simp only [List.foldl_cons, List.mem_cons, Prod.mk.injEq]
    have he := hes (a, b) (.head _)
    have hes' : ∀ x ∈ es, x.1 < 16 ∧ x.2 < 16 := fun x hx => hes x (.tail _ hx)
    rw [tb_foldl_addEdge es hes' _ u w hu hw, tb_addEdge he.1 he.2 hw]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    tauto

theorem add_eq_lor_of_disjoint (a b : ℕ) (h : ∀ u, ¬ (tb a u = true ∧ tb b u = true)) :
    a + b = Nat.lor a b := by
  have haux : ∀ n (a b : ℕ), a + b ≤ n → (∀ u, ¬ (a.testBit u = true ∧ b.testBit u = true)) →
      a + b = a ||| b := by
    intro n
    induction n with
    | zero =>
      intro a b hab _
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      rw [ha, hb]; rfl
    | succ n ih =>
      intro a b hab hd
      by_cases h0 : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h0; rfl
      · have hsum : a / 2 + b / 2 ≤ n := by omega
        have hd' : ∀ u, ¬ ((a / 2).testBit u = true ∧ (b / 2).testBit u = true) := by
          intro u ⟨h1, h2⟩
          rw [Nat.testBit_div_two] at h1 h2
          exact hd (u + 1) ⟨h1, h2⟩
        have hih := ih (a / 2) (b / 2) hsum hd'
        have hbit0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨h1, h2⟩
          exact hd 0 ⟨by rw [Nat.testBit_zero, decide_eq_true_eq]; exact h1,
            by rw [Nat.testBit_zero, decide_eq_true_eq]; exact h2⟩
        have hdiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
          apply Nat.eq_of_testBit_eq; intro u
          rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two,
            Nat.testBit_div_two]
        have hmod2 : (a ||| b) % 2 = a % 2 + b % 2 := by
          have htb0 : ((a ||| b) % 2 = 1) ↔ (a % 2 = 1 ∨ b % 2 = 1) := by
            have := congrArg (· = true) (Nat.testBit_or a b 0)
            exact iff_of_eq
              (by simpa only [Nat.testBit_zero, Bool.or_eq_true, decide_eq_true_eq] using this)
          omega
        have hre : a ||| b = 2 * ((a ||| b) / 2) + (a ||| b) % 2 :=
          (Nat.div_add_mod (a ||| b) 2).symm
        rw [hre, hdiv, ← hih, hmod2]
        omega
  rw [lor_eq]
  exact haux (a + b) a b le_rfl (fun u ⟨h1, h2⟩ =>
    h u ⟨by rwa [tb_eq_testBit], by rwa [tb_eq_testBit]⟩)

/-! ## `maskOfSet` and `sort3` -/

/-- The row mask of a set `P` of row indices `< 4`. -/
def maskOfSet (P : Finset ℕ) : ℕ := ∑ j ∈ P, rowM j

theorem tb_maskOfSet {P : Finset ℕ} (hP : ∀ j ∈ P, j < 4) :
    ∀ {v : ℕ}, v < 16 → tb (maskOfSet P) v = decide (v / 4 ∈ P) := by
  induction P using Finset.induction_on with
  | empty => intro v _; simp [maskOfSet, tb_zero]
  | @insert j s hj ih =>
    intro v hv
    have hj4 : j < 4 := hP j (mem_insert_self _ _)
    have hs4 : ∀ k ∈ s, k < 4 := fun k hk => hP k (mem_insert_of_mem hk)
    have ih' := fun {u} (hu : u < 16) => ih hs4 hu
    unfold maskOfSet
    rw [sum_insert hj]
    have hdisj : ∀ u, ¬ (tb (rowM j) u = true ∧ tb (maskOfSet s) u = true) := by
      intro u ⟨h1, h2⟩
      rw [tb_rowM, decide_eq_true_eq] at h1
      have hu16 : u < 16 := by omega
      rw [ih' hu16, decide_eq_true_eq, h1] at h2
      exact hj h2
    have hadd : rowM j + maskOfSet s = Nat.lor (rowM j) (maskOfSet s) :=
      add_eq_lor_of_disjoint _ _ hdisj
    change tb (rowM j + maskOfSet s) v = _
    rw [hadd, tb_lor, tb_rowM, ih' hv]
    by_cases h1 : v / 4 = j <;> by_cases h2 : v / 4 ∈ s <;> simp [h1, h2]

theorem maskOfSet_lt {P : Finset ℕ} (hP : ∀ j ∈ P, j < 4) : maskOfSet P < 2 ^ 16 := by
  induction P using Finset.induction_on with
  | empty => simp [maskOfSet]
  | @insert j s hj ih =>
    have hj4 : j < 4 := hP j (mem_insert_self _ _)
    have hs4 : ∀ k ∈ s, k < 4 := fun k hk => hP k (mem_insert_of_mem hk)
    have hlt := ih hs4
    have hdisj : ∀ u, ¬ (tb (rowM j) u = true ∧ tb (maskOfSet s) u = true) := by
      intro u ⟨h1, h2⟩
      rw [tb_rowM, decide_eq_true_eq] at h1
      have hu16 : u < 16 := by omega
      rw [tb_maskOfSet hs4 hu16, decide_eq_true_eq, h1] at h2
      exact hj h2
    unfold maskOfSet
    rw [sum_insert hj]
    change rowM j + maskOfSet s < 2 ^ 16
    have hadd : rowM j + maskOfSet s = Nat.lor (rowM j) (maskOfSet s) :=
      add_eq_lor_of_disjoint _ _ hdisj
    rw [hadd, lor_eq]
    refine Nat.or_lt_two_pow ?_ hlt
    unfold rowM
    rw [shiftLeft_eq_op, Nat.shiftLeft_eq]
    have h15 : 15 * 2 ^ (4 * j) < 16 * 2 ^ (4 * j) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    refine lt_of_lt_of_le h15 ?_
    have h16 : (16 : ℕ) * 2 ^ (4 * j) = 2 ^ (4 + 4 * j) := by rw [Nat.pow_add]
    rw [h16]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sort3_of_le {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    sort3 a b c = (a * 1024 + b) * 1024 + c := by
  unfold sort3
  simp only [min_eq_op, max_eq_op]
  have hlo : min a (min b c) = a := by omega
  have hhi : max a (max b c) = c := by omega
  rw [hlo, hhi]
  have hmid : a + b + c - a - c = b := by omega
  rw [hmid]

theorem sort3_of_perm {a b c x y z : ℕ} (h : List.Perm [x, y, z] [a, b, c]) :
    sort3 a b c = sort3 x y z := by
  have hm : ∀ u, u ∈ [x, y, z] ↔ u ∈ [a, b, c] := fun u => h.mem_iff
  have ha := (hm a).mpr (by simp); have hb := (hm b).mpr (by simp); have hc := (hm c).mpr (by simp)
  have hx := (hm x).mp (by simp); have hy := (hm y).mp (by simp); have hz := (hm z).mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hx hy hz
  have hlo : min a (min b c) = min x (min y z) := by omega
  have hhi : max a (max b c) = max x (max y z) := by omega
  have hsum : a + b + c = x + y + z := by
    have hs := h.sum_eq
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    omega
  unfold sort3
  simp only [min_eq_op, max_eq_op]
  rw [hlo, hhi, hsum]

theorem sort3sum_triple {R : Type} [Fintype R] {r0 r1 r2 : R} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2)
    (h12 : r1 ≠ r2)
    (f : R → ℕ) : Layout.triCh.sort3sum {r0, r1, r2} f = sort3 (f r0) (f r1) (f r2) := by
  unfold Layout.triCh.sort3sum
  have hval : ({r0, r1, r2} : Finset R).val = r0 ::ₘ r1 ::ₘ {r2} := by
    rw [insert_val_of_notMem (by simp [h01, h02]), insert_val_of_notMem (by simp [h12]),
      singleton_val]
  rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton]
  set s : Multiset ℕ := f r0 ::ₘ f r1 ::ₘ {f r2}
  set l := s.sort (· ≤ ·)
  have hcoe : (l : Multiset ℕ) = s := Multiset.sort_eq s (· ≤ ·)
  have hperm : List.Perm l [f r0, f r1, f r2] := Multiset.coe_eq_coe.mp hcoe
  have hlen : l.length = 3 := hperm.length_eq
  have hpw : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort s (· ≤ ·)
  match hl : l with
  | [x, y, z] =>
    have hxy : x ≤ y := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw; exact hpw.1.1
    have hyz : y ≤ z := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw; exact hpw.2.1.1
    rw [sort3_of_perm hperm, sort3_of_le hxy hyz]
    simp [List.foldl]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

/-! ## Monotonicity for `CoverCheckDefs` -/

theorem withOwn_mono {fl : List (ℕ × ℕ)} {a b : ℤ} (h : a ≤ b) (own : Option ℕ) : withOwn fl a
    own ≤ withOwn fl b own := by
  cases own
  · exact h
  · exact sub_le_sub_right h _

theorem checkBridgeStar_mono {f g : ℕ → ℤ} (h : ∀ q, f q ≤ g q) {S : Star}
    (hc : checkBridgeStar f S = true) : checkBridgeStar g S = true := by
  unfold checkBridgeStar at *
  have r := bridgeNet_mono h S S.fills
  simp only [forceP_eq, forceI_eq, Bool.and_eq_true, allOwn, all4, Bool.or_eq_true] at *
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hc
  have k : ∀ o, okNet 1 S.fills (withOwn S.fills (bridgeNet f S S.fills) o) = true →
      okNet 1 S.fills (withOwn S.fills (bridgeNet g S S.fills) o) = true := fun o =>
        okNet_mono (withOwn_mono r o)
  exact ⟨k _ h0, h1.imp_right (k _), h2.imp_right (k _), h3.imp_right (k _), h4.imp_right (k _),
    h5.imp_right (k _)⟩

/-- What `checkBridgeStar` says. -/
theorem checkBridgeStar_iff {f : ℕ → ℤ} {S : Star} : checkBridgeStar f S = true ↔
    okNet 1 S.fills (bridgeOwnNet f S S.fills none) = true ∧
      ∀ w, w = 16 ∨ w < 4 → ownPlace S 0 w = true →
        okNet 1 S.fills (bridgeOwnNet f S S.fills (some w)) = true := by
  unfold checkBridgeStar bridgeOwnNet
  simp only [forceP_eq, forceI_eq, Bool.and_eq_true, allOwn_iff, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun w hw ho => ?_⟩
    rcases hw with rfl | hw
    · exact h1.resolve_left (by rw [ho]; exact Bool.noConfusion)
    · exact (h2 ⟨w, hw⟩).resolve_left (by simp only; rw [ho]; exact Bool.noConfusion)
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_, fun a => ?_⟩
    · cases ho : ownPlace S 0 16
      · exact .inl rfl
      · exact .inr (h1 16 (.inl rfl) ho)
    · cases ho : ownPlace S 0 a.val
      · exact .inl rfl
      · exact .inr (h1 a.val (.inr a.isLt) ho)

end DegreeTwo.Entropy
