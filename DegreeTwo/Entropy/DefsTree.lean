module

public import DegreeTwo.Cover.Defs
public import DegreeTwo.Entropy.LogDefs

@[expose] public section

/-! # Search trees with integer values, for the tables of the entropy argument (core Lean) -/

namespace DegreeTwo.Entropy

/-- Binary search trees with integer values. -/
inductive Tree where
  | nil : Tree
  | node (l : Tree) (k : Nat) (v : Int) (r : Tree) : Tree

/-- The value at the key `q`, and `0` if there is none. -/
def Tree.get : Tree → Nat → Int
  | .nil, _ => 0
  | .node l k v r, q =>
    cond (Nat.beq q k) v (cond (Nat.ble q k) (l.get q) (r.get q))

/-- Every entry satisfies `p`. -/
def Tree.all (p : Nat → Int → Bool) : Tree → Bool
  | .nil => true
  | .node l k v r => p k v && (l.all p && r.all p)

theorem Tree.get_of_all {p : Nat → Int → Bool} {q : Nat} :
    ∀ {t : Tree}, t.all p = true → t.get q = 0 ∨ p q (t.get q) = true
  | .nil, _ => .inl rfl
  | .node l k v r, h => by
    simp only [Tree.all, Bool.and_eq_true] at h
    unfold Tree.get
    cases h1 : Nat.beq q k with
    | true =>
      have := Nat.eq_of_beq_eq_true h1
      subst this
      exact .inr h.1
    | false =>
      cases Nat.ble q k with
      | true => exact Tree.get_of_all h.2.1
      | false => exact Tree.get_of_all h.2.2

end DegreeTwo.Entropy
