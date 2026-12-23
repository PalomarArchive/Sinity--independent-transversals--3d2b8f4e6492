module

public import DegreeTwo.Entropy.CoverDefs
public import DegreeTwo.Entropy.Tables

@[expose] public section

/-!
# Checks for the stars with a root and for the hubs (core Lean)

* `rootStepOK`: every admissible extension of a listed star by a root is, after permuting labels
  inside the rows and possibly exchanging the rows 1 and 2, in the list of stars with a root;
  `rootsListOK` checks the groups of the stars in that list.
* `bridgeStar`, `center0Star`, `center1Star`, `center2Star`, `coreStar`: the explicit stars of the
  bridge of a separate nine-cycle and of the hubs, with their checks.
-/

namespace DegreeTwo.Entropy
open DegreeTwo.Cover (force force_eq)

/-- Relabelling of three rows by permutations `p, q, r`, optionally swapping rows 1 and 2. -/
def relabSwap (sw : Bool) (p q r v : Nat) : Nat :=
  match v / 4 with
  | 0 => perm4 p v
  | 1 => (cond sw 8 4) + perm4 q (v - 4)
  | _ => (cond sw 4 8) + perm4 r (v - 8)

/-- A hint mapping an admissible `(a, b, c)` star with root `a - 1` to a listed target graph in
`tgt`, preserving the root label `a - 1`. -/
def rootHintOK (tgt : List Nat) (a b c : Nat) (S : Star) (h : Nat) : Bool :=
  force (h % 32) fun p => force (h / 32 % 32) fun q => force (h / 1024 % 32) fun r =>
    force (h / 32768 % 2) fun sw =>
      Nat.blt p 24 && Nat.blt q 24 && Nat.blt r 24 && Nat.beq (perm4 p (a - 1)) (a - 1) &&
      match tgt[h / 65536]? with
      | none => false
      | some G => sameBy (relabSwap (Nat.beq sw 1) p q r) S (mk3 a b c G)

/-- For each neighbour set of the root `v`: not one-each, or not admissible, or the hint maps it to
`tgt`. -/
def extRootOK (tgt : List Nat) (a b c v G : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | N :: l, H =>
    (!oneEach N || force (join G v N) fun G' =>
      !admissible (mk3 a b c G') || rootHintOK tgt a b c (mk3 a b c G') (H % 268435456)) &&
    force (H / 268435456) (extRootOK tgt a b c v G l)

/-- Deduplication check for all one-root extensions of a list of `(a - 1, b, c)` stars. -/
def rootStepOK (tgt : List Nat) (a b c v Q : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | G :: l, hs =>
    force G (fun G => force (hs.headD 0) fun H => DegreeTwo.Cover.forceL (nsets Q) fun Ns =>
      extRootOK tgt a b c v G Ns H) &&
    rootStepOK tgt a b c v Q l hs.tail

/-- Check `checkRoot` on a list of `(a, b, c)` stars with root `v`. -/
def rootsListOK (at_ : Nat → Int) (a b c v : Nat) (l : List Nat) : Bool :=
  l.all fun G => checkRoot at_ (mk3 a b c G) v

/-! ## The explicit stars -/

/-- The conflicts `G` with the conflict `u w` added. -/
def addEdge (G u w : Nat) : Nat :=
  Nat.lor G (Nat.lor (Nat.shiftLeft 1 (16 * u + w)) (Nat.shiftLeft 1 (16 * w + u)))

/-- The star with `n` rows, surviving labels `P` and the listed conflicts. -/
def mkStar (n P : Nat) (edges : List (Nat × Nat)) : Star :=
  ⟨n, P, edges.foldl (fun G e => addEdge G e.1 e.2) 0⟩

/-- Separate nine-cycle bridge star: row 0 = bridge row (`n` alive labels, bridge = 0), rows 1, 2 =
`A, B`. -/
def bridgeStar (n a c e f : Nat) : Star :=
  let u1 := 1 + 6 * a + 8 * e
  let u2 := 1 + 6 * c + 8 * f
  let P := Nat.lor (fullM n 0) (Nat.lor (Nat.shiftLeft u1 4) (Nat.shiftLeft u2 8))
  let es :=
    [(4, 8)] ++ (cond (Nat.beq c 1) [(4, 9), (0, 10)] []) ++
    (cond (Nat.beq a 1) [(8, 5), (0, 6)] [])
  mkStar 3 P es

/-- The net score `r` of a root in row 0, label 0, with the charges of the own donor of its row, if
there is one. -/
def withOwn (fl : List (Nat × Nat)) (r : Int) : Option Nat → Int
  | none => r
  | some w => r - donorNet fl 0 w

/-- The net score of the bridge of a separate nine-cycle whose row has the own donor `own` (16 if it
is deleted). -/
def bridgeOwnNet (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (own : Option Nat) : Int :=
  withOwn fl (bridgeNet at_ S fl) own

/-- Check `bridgeOwnNet` without own donor and with every admissible own donor. `bridgeNet` is
evaluated only once. -/
def checkBridgeStar (at_ : Nat → Int) (S : Star) : Bool :=
  forceP S.fills fun fl =>
    forceI (bridgeNet at_ S fl) fun r =>
      okNet 1 fl (withOwn fl r none) && allOwn fun w => !ownPlace S 0 w ||
        okNet 1 fl (withOwn fl r (some w))

/-- Type 2, role 0 center star: `w1, w2, z ∈ {0, 1}`, `0 ≤ c ≤ b ≤ 3`, `0 ≤ t ≤ min c 2`. -/
def center0Star (w1 w2 z b c t : Nat) : Star :=
  let p0 := 1 + 2 * w1 + 4 * w2 + 8 * z
  let P := Nat.lor p0 (Nat.lor (fullM (b + 1) 1) (fullM (c + 1) 2))
  let d1 := 4 + b
  let d2 := 8 + c
  let es := [(0, d1), (0, d2)]
    ++ (cond (Nat.beq w1 1) [(1, d1)] [])
    ++ (cond (Nat.beq w2 1) [(2, d2)] [])
    ++ (cond (Nat.ble 1 t) [(4, 8)] [])
    ++ (cond (Nat.ble 2 t) [(5, 9)] [])
  mkStar 3 P es

/-- The inequality for a centre of role 0. -/
def checkCenter0Star (at_ : Nat → Int) (w1 w2 z b c t : Nat) : Bool :=
  let S := center0Star w1 w2 z b c t
  forceP S.fills fun fl =>
    okNet 3 fl (centerNet at_ S fl 0 (4 + b) (8 + c) (0, 0) (0, 0))

/-- Type 2, role 1 center star: `a, b, c, d ∈ {0, 1}`, `e ∈ {0, 1, 2, 3}`. -/
def center1Star (a b c d e : Nat) : Star :=
  let p0 := 3 + 4 * a + 8 * b
  let p1 := 1 + 2 * c + 4 * (a * c) + 8 * d
  let P := Nat.lor p0 (Nat.lor (Nat.shiftLeft p1 4) (fullM (e + 1) 2))
  let es :=
    [(0, 4), (0, 8), (1, 4)] ++ (cond (Nat.beq a 1) [(2, 8)] []) ++ (cond (Nat.beq c 1) [(1, 5)] [])
  mkStar 3 P es

/-- The inequality for a centre of role 1. -/
def checkCenter1Star (at_ : Nat → Int) (a b c d e : Nat) : Bool :=
  let S := center1Star a b c d e
  forceP S.fills fun fl =>
    okNet 3 fl (centerNet at_ S fl 1 4 8 (1 - c, 0) (0, 0))

/-- Type 2, role 2 (folded nine-cycle) center star: `s0, s1, s2 ∈ {0, 1}`. -/
def center2Star (s0 s1 s2 : Nat) : Star :=
  let P := Nat.lor (7 + 8 * s0)
    (Nat.lor (Nat.shiftLeft (7 + 8 * s1) 4) (Nat.shiftLeft (7 + 8 * s2) 8))
  mkStar 3 P [(0, 4), (0, 8), (1, 4), (1, 5), (2, 8), (2, 9), (9, 6), (6, 10), (10, 5)]

/-- The inequality for a centre of role 2. -/
def checkCenter2Star (at_ : Nat → Int) (s0 s1 s2 : Nat) : Bool :=
  let S := center2Star s0 s1 s2
  forceP S.fills fun fl =>
    okNet 3 fl (centerNet at_ S fl 2 4 8 (0, Nat.shiftLeft 1 10) (0, Nat.shiftLeft 1 6))

/-- Type 3 core star built from a 3-row graph `G` on the non-donor labels of rows 1, 2, 3. -/
def coreStar (a b c sp G : Nat) : Star :=
  let d1 := 4 + a
  let d2 := 8 + b
  let d3 := 12 + c
  let P := Nat.lor (7 + 8 * sp)
    (Nat.lor (fullM (a + 1) 1) (Nat.lor (fullM (b + 1) 2) (fullM (c + 1) 3)))
  let G0 := Nat.shiftLeft G 68
  let G1 :=
    addEdge (addEdge (addEdge (addEdge (addEdge (addEdge G0 1 d1) 2 d1) 0 d2) 2 d2) 0 d3) 1 d3
  ⟨4, P, G1⟩

/-- Every label of the 3-row graph `G` has at most one neighbour in each row (no donors between
type-0 rows). -/
def clear3 (G : Nat) : Bool :=
  let S : Star := ⟨3, 0, G⟩
  clear S 0 && clear S 1 && clear S 2

/-- The inequality for the cores built from the listed three-row stars, without and with a fourth
label in row 0. -/
def checkCoreList (at_ : Nat → Int) (a b c : Nat) (l : List Nat) : Bool :=
  l.all fun G => !clear3 G || (
    (let S := coreStar a b c 0 G; forceP S.fills fun fl =>
      okNet 6 fl (coreNet at_ S fl (4 + a) (8 + b) (12 + c))) &&
    (let S := coreStar a b c 1 G; forceP S.fills fun fl =>
      okNet 6 fl (coreNet at_ S fl (4 + a) (8 + b) (12 + c))))

end DegreeTwo.Entropy
