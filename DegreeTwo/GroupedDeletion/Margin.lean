module

public import DegreeTwo.Cert.Sound
public import DegreeTwo.GroupedDeletion.Defs

@[expose] public section

/-!
# The group sums of the checker as integers

`marg S = W · C(S) − 2^k · (weight surviving S)` is the function `F` of `dtc/linked`;
`gz` is `G(S, u)` and `hz` is `H(T, u, e, t)`. The `_spec` lemmas restate the Boolean checks
of `DegreeTwo.GroupedDeletion.Defs` as inequalities between these integers.
-/

namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Cert DegreeTwo.Cover

/-- `F(S) = W · C(S) − 2^k · (surviving weight)`. -/
def marg (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (S : ℕ) : ℤ :=
  (W : ℤ) * (countC opts S : ℤ) - 2 ^ k * (survW mm S : ℤ)

/-- `G(S, u) = F(S ∪ {i0}) + F(S ∪ {i6}) + u · F(S)`. -/
def gz (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (i0 i6 S : ℕ) (u : ℕ) : ℤ :=
  marg k W opts mm (S + 2 ^ i0) + marg k W opts mm (S + 2 ^ i6) + (u : ℤ) * marg k W opts mm S

/-- The term of a label with status `st` (see `stTerm`). -/
def gst (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (i0 i6 st T u : ℕ) : ℤ :=
  if st = 0 then 0 else if st = 1 then gz k W opts mm i0 i6 T u else gz k W opts mm i0 i6 T (u - 1)

/-- `H(T, u, e, t)` with `nb` for "the index of `β` is not selected". -/
def hz (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (i0 i6 c4 c5 nb T u e t : ℕ) : ℤ :=
  gz k W opts mm i0 i6 (T + 2 ^ c4) u + (e : ℤ) * gz k W opts mm i0 i6 (T + 2 ^ c5) u +
    ((e : ℤ) * nb + t) * gz k W opts mm i0 i6 T u

theorem allSub_spec {P : ℕ → Bool} : ∀ {l : List ℕ} {S : ℕ}, allSub P l S = true →
    ∀ l' : List ℕ, l'.Sublist l → P (S + (l'.map fun i => 2 ^ i).sum) = true
  | [], S, h, l', hl => by
    rw [List.sublist_nil.mp hl]
    simpa [allSub] using h
  | i :: is, S, h, l', hl => by
    simp only [allSub, Bool.and_eq_true] at h
    cases hl with
    | cons _ hl' => exact allSub_spec h.1 l' hl'
    | cons_cons _ hl' =>
      have := allSub_spec h.2 _ hl'
      simp only [List.map_cons, List.sum_cons]
      rw [← Nat.add_assoc]
      exact this

open Classical in
/-- A check over all subsets of the indices `free` holds at the bit set of any selection that
only contains free indices. -/
theorem allSub_selMask {P : ℕ → Bool} {free : List ℕ} (h : allSub P free 0 = true)
    (hnd : free.Nodup) (Q : ℕ → Prop) (n : ℕ) (hQ : ∀ i < n, Q i → i ∈ free) :
    P (selMask Q n) = true := by
  let l' := free.filter (fun i => decide (i < n ∧ Q i))
  have hfin : l'.toFinset = (Finset.range n).filter Q := by
    ext i
    simp only [l', List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_range,
      decide_eq_true_eq]
    constructor
    · intro hi
      exact hi.2
    · intro hi
      exact ⟨hQ i hi.1 hi.2, hi⟩
  have hsel : selMask Q n = (l'.map fun i => 2 ^ i).sum := by
    rw [← List.sum_toFinset _ (hnd.filter _), hfin, Finset.sum_filter]
    unfold selMask
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hq : Q i <;> simp [hq]
  have := allSub_spec h l' List.filter_sublist
  rw [Nat.zero_add] at this
  rw [hsel]
  exact this

private theorem gz_eq (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (i0 i6 T u : ℕ) :
    gz k W opts mm i0 i6 T u =
      (W : ℤ) * ((countC opts (T + 2 ^ i0) + countC opts (T + 2 ^ i6) + u * countC opts T : ℕ) : ℤ)
        - 2 ^ k * ((survW mm (T + 2 ^ i0) + survW mm (T + 2 ^ i6) + u * survW mm T : ℕ) : ℤ) := by
  simp only [gz, marg]
  push_cast
  ring

private theorem gst_eq (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ)) (i0 i6 st T u : ℕ) :
    gst k W opts mm i0 i6 st T u =
      (W : ℤ) * ((stTerm st u (countC opts (T + 2 ^ i0) + countC opts (T + 2 ^ i6))
          (countC opts T) : ℕ) : ℤ)
        - 2 ^ k * ((stTerm st u (survW mm (T + 2 ^ i0) + survW mm (T + 2 ^ i6))
          (survW mm T) : ℕ) : ℤ) := by
  unfold gst stTerm
  by_cases h0 : st = 0
  · subst h0
    simp
  · by_cases h1 : st = 1
    · subst h1
      simp only [gz, marg, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
      push_cast
      ring
    · simp only [gz, marg, beq_iff_eq, h0, h1, ↓reduceIte]
      push_cast
      ring

/-- The values entering `H`: surviving weights for `val = survW mm`, completions for
`val = countC opts`. -/
private def hS (val : ℕ → ℕ) (i0 i6 c4 c5 nb T u e t : ℕ) : ℕ :=
  hTerm u e t nb
    (val (T + 2 ^ c4 + 2 ^ i0) + val (T + 2 ^ c4 + 2 ^ i6)) (val (T + 2 ^ c4))
    (val (T + 2 ^ c5 + 2 ^ i0) + val (T + 2 ^ c5 + 2 ^ i6)) (val (T + 2 ^ c5))
    (val (T + 2 ^ i0) + val (T + 2 ^ i6)) (val T)

private theorem hz_eq (k W : ℕ) (opts : List ℕ) (mm : List (ℕ × List ℕ))
    (i0 i6 c4 c5 nb T u e t : ℕ) :
    hz k W opts mm i0 i6 c4 c5 nb T u e t =
      (W : ℤ) * (hS (countC opts) i0 i6 c4 c5 nb T u e t : ℤ)
        - 2 ^ k * (hS (survW mm) i0 i6 c4 c5 nb T u e t : ℤ) := by
  simp only [hz, gz, marg, hS, hTerm]
  push_cast
  ring

theorem linkedAt_spec {k W : ℕ} {opts : List ℕ} {mm : List (ℕ × List ℕ)} {i0 i6 S : ℕ}
    (h : linkedAt k W opts mm i0 i6 S = true) {u : ℕ} (hu : u ≤ 2) :
    0 ≤ gz k W opts mm i0 i6 S u := by
  rw [linkedAt_eq, List.all_eq_true] at h
  have hl := h u (List.mem_range.mpr (by omega))
  simp only [le2, Nat.ble_eq] at hl
  have hc := (Nat.cast_le (α := ℤ)).mpr hl
  rw [gz_eq]
  push_cast at hc ⊢
  linarith

theorem twoRowAt_spec {k W : ℕ} {opts : List ℕ} {mm : List (ℕ × List ℕ)} {i0 i6 z xm S : ℕ}
    (h : twoRowAt k W opts mm i0 i6 z xm S = true) {u a b c : ℕ} (hu : u ≤ 2) (ha : a ≤ 2)
    (hb : b ≤ 2) (hc : c ≤ 2) (hok : stOK u a b c = true) :
    0 ≤ gz k W opts mm i0 i6 (S + 2 ^ z) u + gst k W opts mm i0 i6 a (S + xm) u +
      gst k W opts mm i0 i6 b S u + gst k W opts mm i0 i6 c S u := by
  rw [twoRowAt_eq] at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hl := h u (by omega) a (by omega) b (by omega) c (by omega)
  simp only [hok, Bool.not_true, Bool.false_or, le2, Nat.ble_eq] at hl
  have hc := (Nat.cast_le (α := ℤ)).mpr hl
  rw [gz_eq, gst_eq, gst_eq, gst_eq]
  push_cast at hc ⊢
  linarith

theorem threeRowAt_spec {k W : ℕ} {opts : List ℕ} {mm : List (ℕ × List ℕ)}
    {i0 i6 zi c4 c5 bi S : ℕ} (h : threeRowAt k W opts mm i0 i6 zi c4 c5 bi S = true)
    {u e t : ℕ} (hu : u ≤ 2) (he : e ≤ 1) (ht : t ≤ 1) :
    0 ≤ hz k W opts mm i0 i6 c4 c5 (if S.testBit bi then 0 else 1) (S + 2 ^ zi) u e t ∧
    ∀ v f h' : ℕ, v ≤ u → u ≤ v + 1 → f ≤ e → h' ≤ t →
      0 ≤ hz k W opts mm i0 i6 c4 c5 (if S.testBit bi then 0 else 1) (S + 2 ^ zi) u e t +
        3 * hz k W opts mm i0 i6 c4 c5 (if S.testBit bi then 0 else 1) S v f h' := by
  simp only [threeRowAt, force_eq, gval_eq] at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h u (by omega) e (by omega) t (by omega)
  constructor
  · simp only [le2, Nat.ble_eq] at h1
    have hc := (Nat.cast_le (α := ℤ)).mpr h1
    rw [hz_eq]
    simp only [hS]
    push_cast at hc ⊢
    linarith
  · intro v f h' hvu huv hfe hht
    have hl := h2 v (by omega) f (by omega) h' (by omega)
    simp only [decide_eq_true hvu, decide_eq_true huv, decide_eq_true hfe, decide_eq_true hht,
      Bool.and_self, Bool.not_true, Bool.false_or, le2, Nat.ble_eq] at hl
    have hc := (Nat.cast_le (α := ℤ)).mpr hl
    rw [hz_eq, hz_eq]
    simp only [hS]
    push_cast at hc ⊢
    linarith

end DegreeTwo.GroupedDeletion
