module

public import DegreeTwo.Entropy.CoverCheckDefs
public import DegreeTwo.Entropy.FeesData

@[expose] public section

/-!
# The surviving labels and the conflicts of the explicit stars of the hubs

Finite facts, checked by the kernel, without classical decidability.
-/

namespace DegreeTwo.Entropy

/-- The labels of a row, without the classical instances of `Label`. -/
abbrev Lb := Fin 4

/-- The finite conditions on an explicit star with three rows. -/
def OkStar (S : Star) : Prop := S.n = 3 ∧ S.P < 2 ^ 12 ∧ ∀ u < 16, ∀ w < 16,
    tb (S.nb u) w = tb (S.nb w) u ∧
  (tb (S.nb u) w = true → tb S.P u = true ∧ tb S.P w = true ∧ u / 4 ≠ w / 4)

instance (S : Star) : Decidable (OkStar S) := by unfold OkStar; infer_instance

/-- The surviving labels of `center1Star`. -/
def Spec1 (S : Star) (a b c d e : ℕ) : Prop :=
  OkStar S ∧ (∀ l : Lb, tb S.P l.val = true ↔ (l = 2 → a = 1) ∧ (l = 3 → b = 1)) ∧
    (∀ l : Lb, tb S.P (4 + l.val) = true ↔ (l = 1 → c = 1) ∧ (l = 2 → a = 1 ∧ c = 1) ∧
      (l = 3 → d = 1)) ∧
    (∀ l : Lb, tb S.P (8 + l.val) = true ↔ l.val < e + 1)

instance (S : Star) (a b c d e : ℕ) : Decidable (Spec1 S a b c d e) := by
  unfold Spec1; infer_instance

theorem center1_spec : ∀ a < 2, ∀ b < 2, ∀ c < 2, ∀ d < 2, ∀ e < 4,
    Spec1 (center1Star a b c d e) a b c d e := by decide +kernel

/-- The conflicts of `center1Star`. -/
def Edges1 (S : Star) : Prop := ∀ l k : Lb,
  (tb S.P l.val = true → tb S.P (4 + k.val) = true →
    (tb (S.nb l.val) (4 + k.val) = true ↔ linkB l.val (Equiv.swap (0 : Lb) 1 k).val = true)) ∧
  (tb S.P l.val = true → tb S.P (8 + k.val) = true →
    (tb (S.nb l.val) (8 + k.val) = true ↔ k = 0 ∧ (l = 0 ∨ l.val = 2))) ∧
  tb (S.nb (4 + l.val)) (8 + k.val) = false

instance (S : Star) : Decidable (Edges1 S) := by unfold Edges1; infer_instance

theorem center1_edges : ∀ a < 2, ∀ b < 2, ∀ c < 2, ∀ d < 2, ∀ e < 4,
    Edges1 (center1Star a b c d e) := by decide +kernel

/-- The surviving labels of `center2Star`. -/
def Spec2 (S : Star) (s0 s1 s2 : ℕ) : Prop :=
  OkStar S ∧ (∀ l : Lb, tb S.P l.val = true ↔ (l = 3 → s0 = 1)) ∧
    (∀ l : Lb, tb S.P (4 + l.val) = true ↔ (l = 3 → s1 = 1)) ∧
    (∀ l : Lb, tb S.P (8 + l.val) = true ↔ (l = 3 → s2 = 1))

instance (S : Star) (a b c : ℕ) : Decidable (Spec2 S a b c) := by unfold Spec2; infer_instance

theorem center2_spec : ∀ s0 < 2, ∀ s1 < 2, ∀ s2 < 2, Spec2 (center2Star s0 s1 s2) s0 s1 s2 := by
  decide +kernel

/-- The conflicts of `center2Star`. -/
def Edges2 (S : Star) : Prop := ∀ l k : Lb,
  (tb (S.nb l.val) (4 + k.val) = true ↔ (l = 0 ∧ k = 0) ∨ (l = 1 ∧ (k = 1 ∨ k = 0))) ∧
  (tb (S.nb l.val) (8 + k.val) = true ↔ (l = 0 ∧ k = 0) ∨ (l = 2 ∧ (k = 1 ∨ k = 0))) ∧
  (tb (S.nb (4 + l.val)) (8 + k.val) = true ↔ (l = 1 ∧ k = 2) ∨ (l = 2 ∧ (k = 1 ∨ k = 2)))

instance (S : Star) : Decidable (Edges2 S) := by unfold Edges2; infer_instance

theorem center2_edges : ∀ s0 < 2, ∀ s1 < 2, ∀ s2 < 2, Edges2 (center2Star s0 s1 s2) := by
  decide +kernel

/-- The surviving labels of `center0Star`. -/
def Spec0 (S : Star) (w1 w2 z b c : ℕ) : Prop :=
  OkStar S ∧
    (∀ l : Lb, tb S.P l.val = true ↔ (l = 1 → w1 = 1) ∧ (l = 2 → w2 = 1) ∧ (l = 3 → z = 1)) ∧
    (∀ l : Lb, tb S.P (4 + l.val) = true ↔ l.val < b + 1) ∧
      (∀ l : Lb, tb S.P (8 + l.val) = true ↔ l.val < c + 1)

instance (S : Star) (w1 w2 z b c : ℕ) : Decidable (Spec0 S w1 w2 z b c) := by
  unfold Spec0; infer_instance

/-- `Q b c t` for all parameters of `center0Star`. -/
def All0 (Q : ℕ → ℕ → ℕ → Prop) : Prop := ∀ b < 4, ∀ c < 4, ∀ t < 3, c ≤ b → t ≤ c → Q b c t

instance (Q : ℕ → ℕ → ℕ → Prop) [∀ b c t, Decidable (Q b c t)] : Decidable (All0 Q) := by
  unfold All0; infer_instance

theorem center0_spec : ∀ w1 < 2, ∀ w2 < 2, ∀ z < 2, All0 fun b c t =>
  Spec0 (center0Star w1 w2 z b c t) w1 w2 z b c := by
  decide +kernel

/-- The conflicts of `center0Star`. -/
def Edges0 (S : Star) (b c t : ℕ) : Prop := ∀ l k : Lb,
  (tb S.P l.val = true → (tb (S.nb l.val) (4 + k.val) = true ↔ k.val = b ∧ (l = 0 ∨ l = 1))) ∧
  (tb S.P l.val = true → (tb (S.nb l.val) (8 + k.val) = true ↔ k.val = c ∧ (l = 0 ∨ l = 2))) ∧
  (tb (S.nb (4 + l.val)) (8 + k.val) = true ↔ l = k ∧ l.val < t)

instance (S : Star) (b c t : ℕ) : Decidable (Edges0 S b c t) := by unfold Edges0; infer_instance

theorem center0_edges : ∀ w1 < 2, ∀ w2 < 2, ∀ z < 2, All0 fun b c t =>
  Edges0 (center0Star w1 w2 z b c t) b c t := by
  decide +kernel

theorem core_row0 : ∀ sp < 2, ∀ u < 16, tb (7 + 8 * sp) u = true ↔ u < 3 ∨ (u = 3 ∧ sp = 1) := by
  decide +kernel

theorem linkB_three : ∀ b : Lb, linkB (3 : Lb).val b.val = false ∧
    linkB b.val (3 : Lb).val = false := by decide

theorem coreStar_n (a b c sp G : ℕ) : (coreStar a b c sp G).n = 4 := rfl

end DegreeTwo.Entropy
