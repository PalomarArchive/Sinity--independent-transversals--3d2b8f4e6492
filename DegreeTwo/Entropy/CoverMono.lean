module

public import DegreeTwo.Entropy.Tables
public import DegreeTwo.Entropy.CoverDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

/-! # Net scores are monotone in the atoms -/

namespace DegreeTwo.Entropy
open DegreeTwo.Cover (force force_eq)

variable {f g : Nat → Int}

theorem capSum_mono (h : ∀ q, f q ≤ g q) (n u e W k mv : Nat) :
    ∀ c, capSum f n u e W k mv c ≤ capSum g n u e W k mv c
  | 0 => le_rfl
  | c+1 => by
    simp only [capSum, force_eq]
    exact add_le_add (capSum_mono h n u e W k mv c)
      (mul_le_mul_of_nonneg_left (h _) (Int.natCast_nonneg _))

theorem selSum_mono (h : ∀ q, f q ≤ g q) (S : Star) (ys : List (Nat × Nat)) (x k u : Nat)
    (ms : List (Nat × Nat)) : ∀ l, selSum f S ys x k u ms l ≤ selSum g S ys x k u ms l
  | [] => le_rfl
  | p :: l => by
    simp only [selSum, force_eq]
    exact add_le_add (capSum_mono h _ _ _ _ _ _ _) (selSum_mono h S ys x k u ms l)

theorem rootAt_mono (h : ∀ q, f q ≤ g q) (S : Star) (v : Nat) (hh : Hits)
    (sb ys sl : List (Nat × Nat))
    (t : Nat) (tri : Int) (i x F : Nat) :
    rootAt f S v hh sb ys sl t tri i x F ≤ rootAt g S v hh sb ys sl t tri i x F := by
  simp only [rootAt, force_eq]
  apply sub_le_sub_right
  split
  · exact le_rfl
  · exact le_rfl
  · simp only [selTerm, forceP_eq, force_eq]
    exact selSum_mono h _ _ _ _ _ _ _

theorem sumF_mono {p q : Nat → Nat → Int} (h : ∀ x F, p x F ≤ q x F) : ∀ l, sumF p l ≤ sumF q l
  | [] => le_rfl
  | (x, F) :: l => add_le_add (h x F) (sumF_mono h l)

theorem rootNet_mono (h : ∀ q, f q ≤ g q) (S : Star) (fl : List (Nat × Nat)) (v : Nat) (hh : Hits)
    (sl : List (Nat × Nat)) : rootNet f S fl v hh sl ≤ rootNet g S fl v hh sl := by
  simp only [rootNet, force_eq, forceP_eq]
  exact sumF_mono (fun x F => rootAt_mono h _ _ _ _ _ _ _ _ _ _ _) fl

theorem coreNet_mono (h : ∀ q, f q ≤ g q) (S : Star) (fl : List (Nat × Nat)) (a b c : Nat) :
    coreNet f S fl a b c ≤ coreNet g S fl a b c := by
  simp only [coreNet, force_eq]
  have r := fun v hh => rootNet_mono h S fl v hh []
  have := r 0
      (some (0, Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c))))
  have := r 1
      (some (0, Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c))))
  have := r 2
      (some (0, Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c))))
  have := r a none
  have := r b none
  have := r c none
  linarith

theorem donorRoot_mono (h : ∀ q, f q ≤ g q) (S : Star) (fl : List (Nat × Nat)) (kind j d : Nat)
    (m : Nat × Nat) :
    donorRoot f S fl kind j d m ≤ donorRoot g S fl kind j d m := by
  unfold donorRoot
  cases Nat.ble j kind
  · exact add_le_add_left (rootNet_mono h _ _ _ _ _) _
  · exact rootNet_mono h _ _ _ _ _

theorem centerNet_mono (h : ∀ q, f q ≤ g q) (S : Star) (fl : List (Nat × Nat)) (kind a b : Nat)
    (m1 m2 : Nat × Nat) :
    centerNet f S fl kind a b m1 m2 ≤ centerNet g S fl kind a b m1 m2 := by
  unfold centerNet
  have := rootNet_mono h S fl 0 (some (0, Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)))
      (slots S 0 false 1 2)
  have := donorRoot_mono h S fl kind 1 a m1
  have := donorRoot_mono h S fl kind 2 b m2
  linarith

theorem bridgeNet_mono (h : ∀ q, f q ≤ g q) (S : Star) (fl : List (Nat × Nat)) :
    bridgeNet f S fl ≤ bridgeNet g S fl :=
  sub_le_sub_right (rootNet_mono h _ _ _ _ _) _

theorem okNet_iff {d : Nat} {fl : List (Nat × Nat)} {z : Int} :
    okNet d fl z = true ↔ GROUP * RR * ((d * fl.length : Nat) : Int) ≤ 4 * z := by
  unfold okNet
  rw [decide_eq_true_iff]
  exact Iff.rfl

theorem okNet_mono {d : Nat} {fl : List (Nat × Nat)} {a b : Int} (hab : a ≤ b)
    (h : okNet d fl a = true) :
    okNet d fl b = true := by
  rw [okNet_iff] at *
  linarith

theorem checkOrdinary_mono (h : ∀ q, f q ≤ g q) {S : Star} {fl : List (Nat × Nat)} {v : Nat}
    (hc : checkOrdinary f S fl v = true) : checkOrdinary g S fl v = true := by
  unfold checkOrdinary at *
  have r := rootNet_mono h S fl v none (slots S v false 1 2)
  simp only [forceI_eq, Bool.or_eq_true, Bool.and_eq_true, allOwn, all4] at *
  refine hc.imp_right fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨okNet_mono r h1, ?_⟩
  refine ⟨h2.imp_right ?_, h3.imp_right ?_, h4.imp_right ?_, h5.imp_right ?_, h6.imp_right ?_⟩ <;>
    exact okNet_mono (sub_le_sub_right r _)

theorem checkSpare_mono (h : ∀ q, f q ≤ g q) {S : Star} {fl : List (Nat × Nat)} {v u : Nat}
    (hc : checkSpare f S fl v u = true) : checkSpare g S fl v u = true := by
  unfold checkSpare at *
  have r := rootNet_mono h S fl v (some (u, 0)) (slots S v false 1 2)
  simp only [forceI_eq, Bool.or_eq_true, Bool.and_eq_true] at *
  refine hc.imp_left fun ⟨h0, h1⟩ => ⟨h0, ?_⟩
  simp only [all4, Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  obtain ⟨h2, h3, h4, h5⟩ := h1
  refine ⟨h2.imp_right ?_, h3.imp_right ?_, h4.imp_right ?_, h5.imp_right ?_⟩ <;>
    exact okNet_mono (sub_le_sub_right r _)

theorem checkWing_mono (h : ∀ q, f q ≤ g q) {S : Star} {fl : List (Nat × Nat)} {v j : Nat}
    (hc : checkWing f S fl v j = true) : checkWing g S fl v j = true := by
  unfold checkWing at *
  simp only [force_eq, forceI_eq, Bool.or_eq_true, Bool.and_eq_true] at *
  refine hc.imp_right fun ⟨h1, h2⟩ => ⟨?_, ?_⟩
  · exact okNet_mono (sub_le_sub_right (rootNet_mono h _ _ _ _ _) _) h1
  · exact okNet_mono (sub_le_sub_right (rootNet_mono h _ _ _ _ _) _) h2

theorem checkRoot_mono (h : ∀ q, f q ≤ g q) {S : Star} {v : Nat}
    (hc : checkRoot f S v = true) : checkRoot g S v = true := by
  unfold checkRoot at *
  simp only [forceP_eq, Bool.and_eq_true] at *
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  exact ⟨checkOrdinary_mono h h1, checkSpare_mono h h2, checkSpare_mono h h3, checkSpare_mono h h4,
    checkWing_mono h h5, checkWing_mono h h6⟩

/-- If the table entries are lower bounds, so is `atomT`. -/
theorem atomT_le (h : ∀ q, atomGet q = 0 ∨ atomOK q (atomGet q) = true) (q : Nat) :
    atomT q ≤ atomQ q := by
  unfold atomT
  cases hz : atomGet q with
  | ofNat n =>
    cases n with
    | zero => exact le_rfl
    | succ m =>
      rcases h q with h0 | h1
      · rw [hz] at h0; cases h0
      · rw [hz] at h1; exact of_decide_eq_true h1
  | negSucc n =>
    rcases h q with h0 | h1
    · rw [hz] at h0; cases h0
    · rw [hz] at h1; exact of_decide_eq_true h1

end DegreeTwo.Entropy
