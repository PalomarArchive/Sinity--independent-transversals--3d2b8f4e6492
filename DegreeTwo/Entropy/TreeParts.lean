module

public import DegreeTwo.Entropy.DefsTree

@[expose] public section

/-! # Checking the entries of a search tree in parts (core Lean) -/

namespace DegreeTwo.Entropy

/-- The left subtree. -/
def Tree.left : Tree → Tree
  | .nil => .nil
  | .node l _ _ _ => l

/-- The right subtree. -/
def Tree.right : Tree → Tree
  | .nil => .nil
  | .node _ _ _ r => r

/-- The entry at the root satisfies `p`. -/
def Tree.root (p : Nat → Int → Bool) : Tree → Bool
  | .nil => true
  | .node _ k v _ => p k v

theorem Tree.all_of_parts {p : Nat → Int → Bool} {t : Tree} (h : t.root p = true)
    (hl : t.left.all p = true)
    (hr : t.right.all p = true) : t.all p = true := by
  cases t with
  | nil => rfl
  | node l k v r =>
    simp only [Tree.root, Tree.left, Tree.right] at h hl hr
    simp only [Tree.all, h, hl, hr, Bool.and_self]

end DegreeTwo.Entropy
