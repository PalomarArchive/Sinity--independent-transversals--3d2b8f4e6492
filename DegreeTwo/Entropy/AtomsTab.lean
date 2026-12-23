module

public import DegreeTwo.Entropy.LogCert
public import DegreeTwo.Entropy.DefsAtom

@[expose] public section

/-!
# The atoms: digits, tables, and the bound at one rank

`rank_get`, `rank_give`: `rankVal` is a lower bound for the logarithm of the weight with any
exterior volumes in the simplex.
-/

noncomputable section
open Finset
namespace DegreeTwo.Entropy

/-! ## Digits -/

theorem digit_eq {b : ℕ} (hb : 0 < b) : ∀ (s N : ℕ) (n : ℕ → ℕ), (∀ i, n i < b) → s < N →
    (∑ i ∈ range N, n i * b ^ i) / b ^ s % b = n s
  | 0, N + 1, n, h, _ => by
    rw [sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have : ∑ i ∈ range N, n (i + 1) * b ^ (i + 1) = b * ∑ i ∈ range N, n (i + 1) * b ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0)]
  | s + 1, N + 1, n, h, hs => by
    rw [sum_range_succ', pow_zero, mul_one]
    have : ∑ i ∈ range N, n (i + 1) * b ^ (i + 1) = b * ∑ i ∈ range N, n (i + 1) * b ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hb,
      Nat.div_eq_of_lt (h 0), add_zero]
    exact digit_eq hb s N (fun i => n (i + 1)) (fun i => h _) (by omega)

theorem digits_lt {b : ℕ} (hb : 0 < b) : ∀ (N : ℕ) (n : ℕ → ℕ), (∀ i, n i < b) → ∑ i ∈ range N,
    n i * b ^ i < b ^ N
  | 0, _, _ => by simp
  | N + 1, n, h => by
    rw [sum_range_succ, pow_succ]
    have h1 := digits_lt hb N n h
    have h2 : n N * b ^ N + b ^ N ≤ b ^ N * b := by
      have := Nat.mul_le_mul_right (b ^ N) (h N)
      rw [Nat.succ_mul] at this
      rwa [Nat.mul_comm (b ^ N) b]
    omega

theorem dig_eq {N s : ℕ} {n : ℕ → ℕ} (h : ∀ i, n i < 64) (hs : s < N) :
    dig (∑ i ∈ range N, n i * 64 ^ i) 6 s = n s := by
  unfold dig
  have := digit_eq (b := 64) (by norm_num) s N n h hs
  rw [show Nat.shiftRight (∑ i ∈ range N, n i * 64 ^ i) (6 * s) = (∑ i ∈ range N, n i * 64 ^ i) / 2
    ^ (6 * s) from
    Nat.shiftRight_eq_div_pow _ _, pow_mul]
  exact this

theorem dot_eq : ∀ (l : List ℕ) (n : ℕ → ℕ), (∀ i, n i < 256) →
    dot l (∑ i ∈ range l.length, n i * 256 ^ i) = ∑ i ∈ range l.length, n i * l.getD i 0
  | [], _, _ => by simp [dot]
  | g :: l, n, h => by
    have e : ∑ i ∈ range (g :: l).length,
        n i * 256 ^ i = 256 * (∑ i ∈ range l.length, n (i + 1) * 256 ^ i) + n 0 := by
      rw [List.length_cons, sum_range_succ', pow_zero, mul_one, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e, dot, Cover.force_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0),
      Nat.mul_add_div (by norm_num),
      Nat.div_eq_of_lt (h 0), add_zero, dot_eq l (fun i => n (i + 1)) fun i =>
        h _, List.length_cons, sum_range_succ',
      Nat.add_comm]
    simp

/-! ## The table of transfers -/

/-- An entry of the table: two states, the transfers `δ` by rank, and their linear terms at both
ends. -/
abbrev Entry := ℕ × ℕ × List ℕ × List ℕ × List ℕ

/-- The entry at `(i, j)` and the rank `r`. -/
def trL (l : List Entry) (i j r : ℕ) : ℕ × ℕ × ℕ :=
  match l.find? fun e => e.1 == i && e.2.1 == j with
  | some (_, _, d, a, b) => (d.getD r 0, a.getD r 0, b.getD r 0)
  | none => (0, 0, 0)

theorem trL_cons (i' j' : ℕ) (d a b : List ℕ) (l : List Entry) (i j r : ℕ) :
    trL ((i', j', d, a, b) :: l) i j r = if i' = i ∧
      j' = j then (d.getD r 0, a.getD r 0, b.getD r 0) else trL l i j r := by
  unfold trL
  rw [List.find?_cons]
  by_cases h : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have e : (i' == i && j' == j) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
      exact h hc
    simp only [e, ite_eq_right h]

theorem trL_none {l : List Entry} {i j : ℕ} (h : (i, j) ∉ l.map fun e => (e.1, e.2.1)) (r : ℕ) :
    trL l i j r = (0, 0, 0) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨i', j', d, a, b⟩ := e
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [trL_cons, ite_eq_right fun hc => h.1 (by rw [hc.1, hc.2]), ih h.2]

/-- The entries have different keys, and all states are below 12. -/
def KeysOK (l : List Entry) : Prop := (l.map fun e => (e.1, e.2.1)).Nodup ∧
    ∀ e ∈ l, e.1 < 12 ∧ e.2.1 < 12

theorem KeysOK.tail {e : Entry} {l : List Entry} (h : KeysOK (e :: l)) : KeysOK l :=
  ⟨(List.nodup_cons.mp h.1).2, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩

theorem keys_ok : KeysOK TRANSFERS := by
  unfold KeysOK
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Sum over the entries that receive in state `k`. -/
def getSum (k : ℕ) (f : ℕ → List ℕ × List ℕ × List ℕ → ℝ) : List Entry → ℝ
  | [] => 0
  | (i, j, e) :: l => (if i = k then f j e else 0) + getSum k f l

/-- Sum over the entries that give in state `k`. -/
def giveSum (k : ℕ) (f : ℕ → List ℕ × List ℕ × List ℕ → ℝ) : List Entry → ℝ
  | [] => 0
  | (i, j, e) :: l => (if j = k then f i e else 0) + giveSum k f l

theorem getSum_eq (k r : ℕ) (V : ℕ → ℝ) (φ : ℕ × ℕ × ℕ → ℝ) (h0 : φ (0, 0, 0) = 0) : ∀ l, KeysOK l →
    ∑ s ∈ range 12,
      V s * φ (trL l k s r) =
      getSum k (fun j e => V j * φ (e.1.getD r 0, e.2.1.getD r 0, e.2.2.getD r 0)) l
  | [], _ => by simp [trL, h0, getSum]
  | (i, j, d, a, b) :: l, h => by
    have hn := (List.nodup_cons.mp h.1).1
    have hj := (h.2 _ List.mem_cons_self).2
    rw [getSum, ← getSum_eq k r V φ h0 l h.tail]
    by_cases hi : i = k
    · subst hi
      have e : ∀ s ∈ range 12, V s * φ (trL ((i, j, d, a, b) :: l) i s r) =
          (if j = s then V j * φ (d.getD r 0, a.getD r 0, b.getD r 0) else 0) +
            V s * φ (trL l i s r) := by
        intro s _
        rw [trL_cons]
        by_cases hs : j = s
        · subst hs
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, trL_none hn, h0, mul_zero, add_zero]
        · rw [ite_eq_right fun hc => hs hc.2, ite_eq_right hs, zero_add]
      rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_range.mpr hj),
        ite_eq_left rfl]
    · rw [ite_eq_right hi, zero_add]
      exact sum_congr rfl fun s _ => by rw [trL_cons, ite_eq_right fun hc => hi hc.1]

theorem giveSum_eq (k r : ℕ) (V : ℕ → ℝ) (φ : ℕ × ℕ × ℕ → ℝ) (h0 : φ (0, 0, 0) = 0) :
    ∀ l, KeysOK l →
    ∑ s ∈ range 12,
      V s * φ (trL l s k r) =
      giveSum k (fun j e => V j * φ (e.1.getD r 0, e.2.1.getD r 0, e.2.2.getD r 0)) l
  | [], _ => by simp [trL, h0, giveSum]
  | (i, j, d, a, b) :: l, h => by
    have hn := (List.nodup_cons.mp h.1).1
    have hi := (h.2 _ List.mem_cons_self).1
    rw [giveSum, ← giveSum_eq k r V φ h0 l h.tail]
    by_cases hj : j = k
    · subst hj
      have e : ∀ s ∈ range 12, V s * φ (trL ((i, j, d, a, b) :: l) s j r) =
          (if i = s then V i * φ (d.getD r 0, a.getD r 0, b.getD r 0) else 0) +
            V s * φ (trL l s j r) := by
        intro s _
        rw [trL_cons]
        by_cases hs : i = s
        · subst hs
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, trL_none hn, h0, mul_zero, add_zero]
        · rw [ite_eq_right fun hc => hs hc.1, ite_eq_right hs, zero_add]
      rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_range.mpr hi),
        ite_eq_left rfl]
    · rw [ite_eq_right hj, zero_add]
      exact sum_congr rfl fun s _ => by rw [trL_cons, ite_eq_right fun hc => hj hc.2]

/-- An entry is in the list or vanishes. -/
theorem trL_mem (l : List Entry) (i j r : ℕ) : trL l i j r = (0, 0, 0) ∨
    ∃ d a b, (i, j, d, a, b) ∈ l ∧ trL l i j r = (d.getD r 0, a.getD r 0, b.getD r 0) := by
  induction l with
  | nil => exact .inl rfl
  | cons e l ih =>
    obtain ⟨i', j', d, a, b⟩ := e
    rw [trL_cons]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨d, a, b, List.mem_cons_self, rfl⟩
    · rcases ih with h' | ⟨d', a', b', h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨d', a', b', List.mem_cons_of_mem _ h1, h2⟩

/-! ## The integer sums -/

theorem flow_true (C k mv r : ℕ) : ∀ l, ((flow true C k mv r l : ℕ) : ℝ) =
    C * getSum k (fun j e => dig mv 6 j * (e.1.getD r 0 : ℝ)) l
  | [] => by simp [flow, getSum]
  | (i, j, d, a, b) :: l => by
    rw [flow, getSum, Nat.cast_add, flow_true C k mv r l, mul_add]
    congr 1
    by_cases h : i = k
    · subst h
      simp only [Bool.cond_true, Nat.beq_refl, ite_true]
      push_cast; ring
    · have : Nat.beq i k = false := by
        cases hh : Nat.beq i k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) h
      simp [this, h]

theorem flow_false (C k mv r : ℕ) : ∀ l, ((flow false C k mv r l : ℕ) : ℝ) =
    C * giveSum k (fun j e => dig mv 6 j * (e.1.getD r 0 : ℝ)) l
  | [] => by simp [flow, giveSum]
  | (i, j, d, a, b) :: l => by
    rw [flow, giveSum, Nat.cast_add, flow_false C k mv r l, mul_add]
    congr 1
    by_cases h : j = k
    · subst h
      simp only [Bool.cond_false, Nat.beq_refl, Bool.cond_true, ite_true]
      push_cast; ring
    · have : Nat.beq j k = false := by
        cases hh : Nat.beq j k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) h
      simp [this, h]

theorem taxOf_eq (k mv r : ℕ) : ∀ l, ((taxOf k mv r l : ℤ) : ℝ) =
    getSum k (fun j e => dig mv 6 j * (e.2.1.getD r 0 : ℝ)) l -
      giveSum k (fun j e => dig mv 6 j * (e.2.2.getD r 0 : ℝ)) l
  | [] => by simp [taxOf, getSum, giveSum]
  | (i, j, d, a, b) :: l => by
    have hb : ∀ n : ℕ, n ≠ k → Nat.beq n k = false := fun n h => by
      cases hh : Nat.beq n k
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [taxOf, getSum, giveSum]
    push_cast
    rw [taxOf_eq k mv r l]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2, hb] <;> ring

theorem getSum_zero {k : ℕ} {f : ℕ → List ℕ × List ℕ × List ℕ → ℝ} : ∀ {l : List Entry},
    (∀ e ∈ l, e.1 ≠ k) → getSum k f l = 0
  | [], _ => rfl
  | (i, j, e) :: l, h => by
    rw [getSum, ite_eq_right (h _ List.mem_cons_self), getSum_zero fun x hx =>
      h x (List.mem_cons_of_mem _ hx), zero_add]

theorem giveSum_zero {k : ℕ} {f : ℕ → List ℕ × List ℕ × List ℕ → ℝ} : ∀ {l : List Entry},
    (∀ e ∈ l, e.2.1 ≠ k) → giveSum k f l = 0
  | [], _ => rfl
  | (i, j, e) :: l, h => by
    rw [giveSum, ite_eq_right (h _ List.mem_cons_self), giveSum_zero fun x hx =>
      h x (List.mem_cons_of_mem _ hx), zero_add]

theorem vertices_le (t num den C k cap r : ℕ) : ∀ (l : List Entry) (c : ℤ),
    vertices t num den C k cap r l c ≤ c ∧
    (∀ j d a b, (k, j, d, a, b) ∈ l → vertices t num den C k cap r l c ≤
      logLo t (num + 6 * C * cap * d.getD r 0) den - Int.ofNat (cap * a.getD r 0)) ∧
    ((∀ e ∈ l, e.1 ≠ k) → ∀ i d a b, (i, k, d, a, b) ∈ l → vertices t num den C k cap r l c ≤
      logLo t (num - 6 * C * cap * d.getD r 0) den + Int.ofNat (cap * b.getD r 0))
  | [], c => ⟨le_refl c, by simp, by simp⟩
  | (i, j, d, a, b) :: l, c => by
    have hb : ∀ n : ℕ, n ≠ k → Nat.beq n k = false := fun n h => by
      cases hh : Nat.beq n k
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [vertices]
    set c' :=
      (cond (Nat.beq i k)
      (min c (logLo t (num + 6 * C * cap * d.getD r 0) den - Int.ofNat (cap * a.getD r 0)))
        (cond (Nat.beq j k)
          (min c (logLo t (num - 6 * C * cap * d.getD r 0) den + Int.ofNat (cap * b.getD r 0))) c))
          with hc'
    obtain ⟨h1, h2, h3⟩ := vertices_le t num den C k cap r l c'
    have hcc : c' ≤ c := by
      rw [hc']
      cases Nat.beq i k <;> cases Nat.beq j k <;> simp
    refine ⟨h1.trans hcc, ?_, ?_⟩
    · intro j' d' a' b' hm
      rcases List.mem_cons.mp hm with e | hm
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
        refine h1.trans ?_
        rw [hc', Nat.beq_refl, Bool.cond_true]
        exact min_le_right _ _
      · exact h2 _ _ _ _ hm
    · intro hk i' d' a' b' hm
      rcases List.mem_cons.mp hm with e | hm
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
        refine h1.trans ?_
        rw [hc', hb _ (hk _ List.mem_cons_self), Bool.cond_false, Nat.beq_refl, Bool.cond_true]
        exact min_le_right _ _
      · exact h3 (fun e he => hk e (List.mem_cons_of_mem _ he)) _ _ _ _ hm

/-! ## Facts read off the tables -/

theorem get_states : ∀ e ∈ TRANSFERS, (e.1 = 1 ∨ e.1 = 5 ∨ e.1 = 9 ∨ e.1 = 11) ∧
    (e.2.1 = 2 ∨ e.2.1 = 6 ∨ e.2.1 = 7 ∨ e.2.1 = 10) := by
  decide +kernel

theorem weight_len : ∀ r < 13, (WEIGHT.getD r []).length = 11 := by decide +kernel

attribute [local irreducible] TRANSFERS WEIGHT vertices flow taxOf dot logLo UNIT

/-! ## The bound at one rank -/

/-- The concavity step: `δ` and `α` are signed. -/
theorem core_sound {m0 : ℤ} {ρ cap : ℝ} {δ α t : ℕ → ℝ} (hρ : 0 < ρ) (ht : ∀ s ∈ range 12, 0 ≤ t s)
    (hs : ∑ s ∈ range 12, t s ≤ cap) (h0 : (m0 : ℝ) ≤ UNIT * Real.log (ρ / 2))
    (hv : ∀ s ∈ range 12, 0 < ρ + cap * δ s ∧ (m0 : ℝ) ≤ UNIT * Real.log ((ρ + cap * δ s) / 2) -
      UNIT * (cap * α s)) :
    (m0 : ℝ) ≤ UNIT * (Real.log ((ρ + ∑ s ∈ range 12, t s * δ s) / 2) - ∑ s ∈ range 12,
      t s * α s) := by
  have hU := UNIT_pos
  have key :=
    log_simplex (range 12) (ρ := ρ / 2) (l := cap) (m := m0 / UNIT) (δ := fun s => δ s / 2)
    (α := α) (t := t)
    (by positivity) ht hs (by rw [div_le_iff₀ hU]; linarith) (by
      intro s hs
      obtain ⟨h1, h2⟩ := hv s hs
      have e : ρ / 2 + cap * (δ s / 2) = (ρ + cap * δ s) / 2 := by ring
      rw [e]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hU]; linarith)
  have e : ρ / 2 + ∑ s ∈ range 12, t s * (δ s / 2) = (ρ + ∑ s ∈ range 12, t s * δ s) / 2 := by
    rw [add_div, sum_div]
    congr 1
    exact sum_congr rfl fun s _ => by ring
  rw [e, div_le_iff₀ hU] at key
  linarith

theorem ceil_six (a : ℤ) : (a : ℝ) / 6 ≤ (((a + 5) / 6 : ℤ) : ℝ) := by
  have : a ≤ 6 * ((a + 5) / 6) := by omega
  have : (a : ℝ) ≤ 6 * (((a + 5) / 6 : ℤ) : ℝ) := by exact_mod_cast this
  linarith

/-- The integer part of `rankVal` before the constants. -/
def headVal (t W C k mv cap r : ℕ) : ℤ :=
  let num := 6 * dot (WEIGHT.getD r []) W + flow true C k mv r TRANSFERS -
    flow false C k mv r TRANSFERS
  cond (Nat.beq cap 0) (logLo t num (12 * C * UNIT))
    (vertices t num (12 * C * UNIT) C k cap r TRANSFERS (logLo t num (12 * C * UNIT)))

theorem rankVal_eq (t W C k mv cap r : ℕ) : rankVal t W C k mv cap r =
    headVal t W C k mv cap r + Int.ofNat UNIT - Int.ofNat ((WEIGHT.getD r []).getD (k-1) 0) -
      (taxOf k mv r TRANSFERS + 5) / 6 := by
  unfold rankVal headVal
  simp only [Cover.force_eq]

theorem rank_final {t W C k mv cap r : ℕ} {X tx : ℝ} (h : (headVal t W C k mv cap r : ℝ) ≤ X)
    (htx : UNIT * tx = (taxOf k mv r TRANSFERS : ℝ) / 6) :
    (rankVal t W C k mv cap r : ℝ) ≤ X +
      UNIT * (1 - ((WEIGHT.getD r []).getD (k-1) 0 : ℕ) / UNIT - tx) := by
  have h6 := ceil_six (taxOf k mv r TRANSFERS)
  have e : (UNIT : ℝ) * (1 - ((WEIGHT.getD r []).getD (k-1) 0 : ℕ) / UNIT - tx) =
      UNIT - ((WEIGHT.getD r []).getD (k-1) 0 : ℕ) - UNIT * tx := by
    have := UNIT_pos.ne'
    field_simp
  rw [e, htx, rankVal_eq]
  simp only [Int.ofNat_eq_natCast]
  push_cast at h6 ⊢
  linarith

/-- Receiving: a state `k` that never gives. -/
theorem rank_get {t W C k mv cap r : ℕ} (hC : 0 < C) (hk : ∀ e ∈ TRANSFERS, e.2.1 ≠ k)
    (hW : 0 < dot (WEIGHT.getD r []) W)
    {V : ℕ → ℕ} (hV : ∀ s < 12, dig mv 6 s = V s) {v : ℕ → ℝ} (hv : ∀ s ∈ range 12, 0 ≤ v s)
      (hs : ∑ s ∈ range 12, v s ≤ cap) :
    let ρ : ℝ := dot (WEIGHT.getD r []) W / (UNIT * C) + ∑ s ∈ range 12,
      (V s / 6 + v s) * ((trL TRANSFERS k s r).1 / UNIT)
    0 < ρ ∧ (rankVal t W C k mv cap r : ℝ) ≤
      UNIT * (Real.log (ρ / 2) + 1 - ((WEIGHT.getD r []).getD (k-1) 0 : ℕ) / UNIT -
      ∑ s ∈ range 12, (V s / 6 + v s) * ((trL TRANSFERS k s r).2.1 / UNIT)) := by
  intro ρ
  have hU := UNIT_pos
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hD : (0 : ℝ) < dot (WEIGHT.getD r []) W := by exact_mod_cast hW
  set D := dot (WEIGHT.getD r []) W with hDdef
  -- the integer sums as sums over the states
  have f1 : ((flow true C k mv r TRANSFERS : ℕ) : ℝ) = C * ∑ s ∈ range 12,
      (V s : ℝ) * (trL TRANSFERS k s r).1 := by
    rw [flow_true, ← getSum_eq k r (fun s => (dig mv 6 s : ℝ)) (fun p => (p.1 : ℝ))
      (by simp) _ keys_ok]
    congr 1
    exact sum_congr rfl fun s hs => by rw [hV s (mem_range.mp hs)]
  have f2 : flow false C k mv r TRANSFERS = 0 := by
    have := flow_false C k mv r TRANSFERS
    rw [giveSum_zero hk, mul_zero] at this
    exact_mod_cast this
  have f3 : (taxOf k mv r TRANSFERS : ℝ) = ∑ s ∈ range 12,
      (V s : ℝ) * (trL TRANSFERS k s r).2.1 := by
    rw [taxOf_eq, giveSum_zero hk, sub_zero,
      ← getSum_eq k r (fun s => (dig mv 6 s : ℝ)) (fun p => (p.2.1 : ℝ)) (by simp) _ keys_ok]
    exact sum_congr rfl fun s hs => by rw [hV s (mem_range.mp hs)]
  set ρ1 : ℝ := D / (UNIT * C) + ∑ s ∈ range 12,
    (V s : ℝ) / 6 * ((trL TRANSFERS k s r).1 / UNIT) with hρ1
  have p1 : 0 < ρ1 := add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun s _ => by positivity)
  have eρ : ρ = ρ1 + ∑ s ∈ range 12, v s * ((trL TRANSFERS k s r).1 / UNIT) := by
    rw [hρ1, add_assoc, ← sum_add_distrib]
    exact congrArg (fun z : ℝ => (D : ℝ) / (UNIT * C) + z) (sum_congr rfl fun s _ => add_mul _ _ _)
  set num := 6 * D + flow true C k mv r TRANSFERS - flow false C k mv r TRANSFERS with hnum
  have n1 : num = 6 * D + flow true C k mv r TRANSFERS := by rw [hnum, f2, Nat.sub_zero]
  have n2 : (num : ℝ) = 6 * (C * UNIT) * ρ1 := by
    rw [n1, Nat.cast_add, f1, hρ1, mul_add, mul_sum, mul_sum]
    congr 1
    · push_cast; field_simp
    · exact sum_congr rfl fun s _ => by field_simp
  have npos : 0 < num := by rw [n1]; omega
  have dpos : 0 < 12 * C * UNIT := by unfold UNIT; positivity
  have r0 : (num : ℝ) / ((12 * C * UNIT : ℕ) : ℝ) = ρ1 / 2 := by
    rw [n2]; push_cast; field_simp; ring
  have l0 := logLo_le t npos dpos
  rw [r0] at l0
  have hh : ∃ m0 : ℤ, m0 = headVal t W C k mv cap r ∧ (m0 : ℝ) ≤ UNIT * Real.log (ρ1 / 2) ∧
      ∀ s ∈ range 12,
      0 < ρ1 + cap * ((trL TRANSFERS k s r).1 / UNIT : ℝ) ∧
        (m0 : ℝ) ≤ UNIT * Real.log ((ρ1 + cap * ((trL TRANSFERS k s r).1 / UNIT)) / 2) -
        UNIT * (cap * ((trL TRANSFERS k s r).2.1 / UNIT)) := by
    refine ⟨_, rfl, ?_⟩
    have hv := vertices_le t num (12 * C * UNIT) C k cap r TRANSFERS (logLo t num (12 * C * UNIT))
    unfold headVal
    simp only
    rw [← hDdef, ← hnum]
    have hpos : ∀ s, 0 < ρ1 + cap * ((trL TRANSFERS k s r).1 / UNIT : ℝ) := fun s => by positivity
    cases hc : Nat.beq cap 0 with
    | true =>
      have hc0 := Nat.eq_of_beq_eq_true hc
      subst hc0
      rw [Bool.cond_true]
      exact ⟨l0, fun s _ => ⟨hpos s, by simpa using l0⟩⟩
    | false =>
      rw [Bool.cond_false]
      have l1 :
          ((vertices t num (12 * C * UNIT) C k cap r TRANSFERS (logLo t num (12 * C * UNIT)) : ℤ) :
          ℝ) ≤ UNIT * Real.log (ρ1 / 2) :=
        le_trans (by exact_mod_cast hv.1) l0
      refine ⟨l1, fun s _ => ⟨hpos s, ?_⟩⟩
      rcases trL_mem TRANSFERS k s r with h0 | ⟨d, a, b, hm, he⟩
      · rw [h0]; simpa using l1
      · rw [he]
        have l2 := hv.2.1 s d a b hm
        have l3 := logLo_le t (a := num + 6 * C * cap * d.getD r 0) (by omega) dpos
        have r1 : ((num + 6 * C * cap * d.getD r 0 : ℕ) : ℝ) / ((12 * C * UNIT : ℕ) : ℝ) =
            (ρ1 + cap * ((d.getD r 0 : ℕ) / UNIT)) / 2 := by
          rw [Nat.cast_add, n2]; push_cast; field_simp; ring
        rw [r1] at l3
        have l4 :
            ((vertices t num (12 * C * UNIT) C k cap r TRANSFERS
            (logLo t num (12 * C * UNIT)) : ℤ) : ℝ) ≤
            ((logLo t (num + 6 * C * cap * d.getD r 0) (12 * C * UNIT) : ℤ) : ℝ) -
              cap * (a.getD r 0 : ℕ) := by
          have := (Int.cast_le (R := ℝ)).mpr l2
          push_cast [Int.ofNat_eq_natCast] at this
          exact this
        have e : (UNIT : ℝ) * (cap * ((a.getD r 0 : ℕ) / UNIT)) = cap * (a.getD r 0 : ℕ) := by
          field_simp
        dsimp only
        rw [e]
        linarith
  obtain ⟨m0, hm0, a1, a2⟩ := hh
  have core := core_sound p1 hv hs a1 a2
  rw [← eρ] at core
  have ρpos : 0 < ρ := by
    rw [eρ]
    exact add_pos_of_pos_of_nonneg p1 (sum_nonneg fun s hs => mul_nonneg (hv s hs) (by positivity))
  refine ⟨ρpos, ?_⟩
  have fin :=
    rank_final
    (X := UNIT * (Real.log (ρ / 2) - ∑ s ∈ range 12, v s * ((trL TRANSFERS k s r).2.1 / UNIT)))
    (tx := ∑ s ∈ range 12, (V s : ℝ) / 6 * ((trL TRANSFERS k s r).2.1 / UNIT)) (hm0 ▸ core) (by
      rw [f3, mul_sum, sum_div]
      exact sum_congr rfl fun s _ => by field_simp)
  refine fin.trans (le_of_eq ?_)
  simp only [add_mul, sum_add_distrib]
  ring

/-- Giving: a state `k` that never receives, if the weight exceeds all gifts. -/
theorem rank_give {t W C k mv cap r : ℕ} (hC : 0 < C) (hk : ∀ e ∈ TRANSFERS, e.1 ≠ k)
    {V : ℕ → ℕ} (hV : ∀ s < 12, dig mv 6 s = V s) {v : ℕ → ℝ} (hv : ∀ s ∈ range 12, 0 ≤ v s)
      (hs : ∑ s ∈ range 12, v s ≤ cap)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ s ∈ range 12, ((trL TRANSFERS s k r).1 : ℝ) ≤ Δ)
    (hW : ((∑ s ∈ range 12, (V s : ℝ)) / 6 + cap) * Δ * C < dot (WEIGHT.getD r []) W) :
    let ρ : ℝ := dot (WEIGHT.getD r []) W / (UNIT * C) - ∑ s ∈ range 12,
      (V s / 6 + v s) * ((trL TRANSFERS s k r).1 / UNIT)
    0 < ρ ∧ (rankVal t W C k mv cap r : ℝ) ≤
      UNIT * (Real.log (ρ / 2) + 1 - ((WEIGHT.getD r []).getD (k-1) 0 : ℕ) / UNIT +
      ∑ s ∈ range 12, (V s / 6 + v s) * ((trL TRANSFERS s k r).2.2 / UNIT)) := by
  intro ρ
  have hU := UNIT_pos
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  set D := dot (WEIGHT.getD r []) W with hDdef
  have f1 : ((flow false C k mv r TRANSFERS : ℕ) : ℝ) = C * ∑ s ∈ range 12,
      (V s : ℝ) * (trL TRANSFERS s k r).1 := by
    rw [flow_false, ← giveSum_eq k r (fun s => (dig mv 6 s : ℝ)) (fun p => (p.1 : ℝ))
      (by simp) _ keys_ok]
    congr 1
    exact sum_congr rfl fun s hs => by rw [hV s (mem_range.mp hs)]
  have f2 : flow true C k mv r TRANSFERS = 0 := by
    have := flow_true C k mv r TRANSFERS
    rw [getSum_zero hk, mul_zero] at this
    exact_mod_cast this
  have f3 : (taxOf k mv r TRANSFERS : ℝ) = - ∑ s ∈ range 12,
      (V s : ℝ) * (trL TRANSFERS s k r).2.2 := by
    rw [taxOf_eq, getSum_zero hk, zero_sub,
      ← giveSum_eq k r (fun s => (dig mv 6 s : ℝ)) (fun p => (p.2.2 : ℝ)) (by simp) _ keys_ok]
    congr 1
    exact sum_congr rfl fun s hs => by rw [hV s (mem_range.mp hs)]
  have b1 :
      ∑ s ∈ range 12, (V s : ℝ) * (trL TRANSFERS s k r).1 ≤ (∑ s ∈ range 12, (V s : ℝ)) * Δ := by
    rw [sum_mul]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hΔ s hs) (by positivity)
  set ρ1 : ℝ := D / (UNIT * C) + ∑ s ∈ range 12,
    (V s : ℝ) / 6 * (-((trL TRANSFERS s k r).1 / UNIT)) with hρ1
  have n2 : 6 * (C * UNIT) * ρ1 = 6 * D - C * ∑ s ∈ range 12,
      (V s : ℝ) * (trL TRANSFERS s k r).1 := by
    rw [hρ1, mul_add, sub_eq_add_neg, mul_sum, mul_sum, ← sum_neg_distrib]
    congr 1
    · field_simp
    · exact sum_congr rfl fun s _ => by field_simp
  -- the weight exceeds the interior gifts and any vertex
  have big : 6 * C * cap * Δ < 6 * (C * UNIT) * ρ1 := by
    rw [n2]
    have := mul_le_mul_of_nonneg_left b1 hC'.le
    nlinarith
  have hpos : ∀ s ∈ range 12, 0 < ρ1 + cap * (-((trL TRANSFERS s k r).1 / UNIT) : ℝ) := by
    intro s hs
    have h1 : 6 * C * cap * ((trL TRANSFERS s k r).1 : ℝ) ≤ 6 * C * cap * Δ :=
      mul_le_mul_of_nonneg_left (hΔ s hs) (by positivity)
    have h2 : 0 < 6 * (C * UNIT) * (ρ1 + cap * (-((trL TRANSFERS s k r).1 / UNIT) : ℝ)) := by
      have : 6 * (C * UNIT) * (ρ1 + cap * (-((trL TRANSFERS s k r).1 / UNIT) : ℝ)) =
          6 * (C * UNIT) * ρ1 - 6 * C * cap * ((trL TRANSFERS s k r).1 : ℝ) := by field_simp; ring
      rw [this]; linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h2
  have p1 : 0 < ρ1 := by
    have : (0 : ℝ) < 6 * (C * UNIT) * ρ1 := lt_of_le_of_lt (by positivity) big
    exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  have eρ : ρ = ρ1 + ∑ s ∈ range 12, v s * (-((trL TRANSFERS s k r).1 / UNIT)) := by
    rw [hρ1, add_assoc, ← sum_add_distrib]
    refine (sub_eq_add_neg _ _).trans (congrArg (fun z : ℝ => (D : ℝ) / (UNIT * C) + z) ?_)
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun s _ => by ring
  set num := 6 * D + flow true C k mv r TRANSFERS - flow false C k mv r TRANSFERS with hnum
  have hle : flow false C k mv r TRANSFERS < 6 * D := by
    have : ((flow false C k mv r TRANSFERS : ℕ) : ℝ) < ((6 * D : ℕ) : ℝ) := by
      rw [f1]; push_cast
      have : (0 : ℝ) < 6 * (C * UNIT) * ρ1 := by positivity
      linarith
    exact_mod_cast this
  have n1 : num = 6 * D - flow false C k mv r TRANSFERS := by rw [hnum, f2, Nat.add_zero]
  have n3 : (num : ℝ) = 6 * (C * UNIT) * ρ1 := by
    rw [n1, Nat.cast_sub hle.le, f1, n2]; push_cast; ring
  have npos : 0 < num := by rw [n1]; omega
  have dpos : 0 < 12 * C * UNIT := by unfold UNIT; positivity
  have r0 : (num : ℝ) / ((12 * C * UNIT : ℕ) : ℝ) = ρ1 / 2 := by
    rw [n3]; push_cast; field_simp; ring
  have l0 := logLo_le t npos dpos
  rw [r0] at l0
  have hh : ∃ m0 : ℤ, m0 = headVal t W C k mv cap r ∧ (m0 : ℝ) ≤ UNIT * Real.log (ρ1 / 2) ∧
      ∀ s ∈ range 12,
      0 < ρ1 + cap * (-((trL TRANSFERS s k r).1 / UNIT) : ℝ) ∧
        (m0 : ℝ) ≤ UNIT * Real.log ((ρ1 + cap * (-((trL TRANSFERS s k r).1 / UNIT))) / 2) -
        UNIT * (cap * (-((trL TRANSFERS s k r).2.2 / UNIT))) := by
    refine ⟨_, rfl, ?_⟩
    have hv := vertices_le t num (12 * C * UNIT) C k cap r TRANSFERS (logLo t num (12 * C * UNIT))
    unfold headVal
    simp only
    rw [← hDdef, ← hnum]
    cases hc : Nat.beq cap 0 with
    | true =>
      have hc0 := Nat.eq_of_beq_eq_true hc
      subst hc0
      rw [Bool.cond_true]
      exact ⟨l0, fun s hs => ⟨hpos s hs, by simpa using l0⟩⟩
    | false =>
      rw [Bool.cond_false]
      have l1 :
          ((vertices t num (12 * C * UNIT) C k cap r TRANSFERS (logLo t num (12 * C * UNIT)) : ℤ) :
          ℝ) ≤ UNIT * Real.log (ρ1 / 2) :=
        le_trans (by exact_mod_cast hv.1) l0
      refine ⟨l1, fun s hs => ⟨hpos s hs, ?_⟩⟩
      have hps := hpos s hs
      rcases trL_mem TRANSFERS s k r with h0 | ⟨d, a, b, hm, he⟩
      · rw [h0]; simpa using l1
      · rw [he] at hps ⊢
        dsimp only at hps ⊢
        have l2 := hv.2.2 hk s d a b hm
        have q1 : (num : ℝ) - 6 * C * cap * (d.getD r 0 : ℕ) =
            6 * (C * UNIT) * (ρ1 + cap * (-((d.getD r 0 : ℕ) / UNIT))) := by
          rw [n3]; field_simp; ring
        have q2 : 6 * C * cap * d.getD r 0 < num := by
          have : ((6 * C * cap * d.getD r 0 : ℕ) : ℝ) < num := by
            have : 0 < 6 * (C * UNIT) * (ρ1 + cap * (-((d.getD r 0 : ℕ) / UNIT : ℝ))) := by
              positivity
            push_cast; linarith
          exact_mod_cast this
        have l3 := logLo_le t (a := num - 6 * C * cap * d.getD r 0) (by omega) dpos
        have r1 : ((num - 6 * C * cap * d.getD r 0 : ℕ) : ℝ) / ((12 * C * UNIT : ℕ) : ℝ) =
            (ρ1 + cap * (-((d.getD r 0 : ℕ) / UNIT))) / 2 := by
          rw [Nat.cast_sub q2.le]
          have : ((6 * C * cap * d.getD r 0 : ℕ) : ℝ) = 6 * C * cap * (d.getD r 0 : ℕ) := by
            push_cast; ring
          rw [this, q1]; push_cast; field_simp; ring
        rw [r1] at l3
        have l4 :
            ((vertices t num (12 * C * UNIT) C k cap r TRANSFERS
            (logLo t num (12 * C * UNIT)) : ℤ) : ℝ) ≤
            ((logLo t (num - 6 * C * cap * d.getD r 0) (12 * C * UNIT) : ℤ) : ℝ) +
              cap * (b.getD r 0 : ℕ) := by
          have := (Int.cast_le (R := ℝ)).mpr l2
          push_cast [Int.ofNat_eq_natCast] at this
          exact this
        have e : (UNIT : ℝ) * (cap * (-((b.getD r 0 : ℕ) / UNIT))) = -(cap * (b.getD r 0 : ℕ)) := by
          field_simp
        rw [e]
        linarith
  obtain ⟨m0, hm0, a1, a2⟩ := hh
  have core := core_sound p1 hv hs a1 a2
  rw [← eρ] at core
  have ρpos : 0 < ρ := by
    have h1 : ∑ s ∈ range 12, v s * ((trL TRANSFERS s k r).1 / UNIT : ℝ) ≤ cap * (Δ / UNIT) := by
      refine le_trans (sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hΔ s hs) hU.le) (hv s hs)) ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    have h2 : 0 < ρ1 - cap * (Δ / UNIT) := by
      have : 0 < 6 * (C * UNIT) * (ρ1 - cap * (Δ / UNIT)) := by
        have : 6 * (C * UNIT) * (ρ1 - cap * (Δ / UNIT)) = 6 * (C * UNIT) * ρ1 -
            6 * C * cap * Δ := by field_simp
        rw [this]; linarith
      exact (mul_pos_iff_of_pos_left (by positivity)).mp this
    rw [eρ]
    simp only [mul_neg, sum_neg_distrib]
    linarith
  refine ⟨ρpos, ?_⟩
  have fin :=
    rank_final
    (X := UNIT * (Real.log (ρ / 2) - ∑ s ∈ range 12, v s * (-((trL TRANSFERS s k r).2.2 / UNIT))))
    (tx := ∑ s ∈ range 12, (V s : ℝ) / 6 * (-((trL TRANSFERS s k r).2.2 / UNIT))) (hm0 ▸ core) (by
      rw [f3, mul_sum, ← sum_neg_distrib, sum_div]
      exact sum_congr rfl fun s _ => by field_simp)
  refine fin.trans (le_of_eq ?_)
  simp only [add_mul, sum_add_distrib, mul_neg, sum_neg_distrib]
  ring

end DegreeTwo.Entropy
