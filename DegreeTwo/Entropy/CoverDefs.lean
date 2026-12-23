module

public import DegreeTwo.Entropy.DefsAtom

@[expose] public section

/-!
# The enumeration of the stars and what is checked for each (core Lean)

`stepOK` is the closure check: every admissible extension of a listed star by one label is, after
permuting labels inside the rows, a listed star. `checkRoot` tests every kind of one-root
group. -/

namespace DegreeTwo.Entropy
open DegreeTwo.Cover (force force_eq)

/-- The first `a` labels of row `i`. -/
def fullM (a i : Nat) : Nat := Nat.shiftLeft (Nat.shiftLeft 1 a - 1) (4 * i)

/-- The star with `a`, `b`, `c` surviving labels in its rows, numbered first. -/
def mk3 (a b c G : Nat) : Star := ⟨3, Nat.lor (fullM a 0) (Nat.lor (fullM b 1) (fullM c 2)), G⟩

/-- The conflicts `G` with `v` joined to the labels of the mask `N`; `k` runs down from the number
of labels. -/
def joinGo (v N : Nat) : Nat → Nat → Nat
  | 0, G => G
  | w+1, G => joinGo v N w (cond (tb N w) (Nat.lor G (Nat.shiftLeft 1 (16 * w + v))) G)

/-- The conflicts `G` with the label `v` joined to the labels of the mask `N`. -/
def join (G v N : Nat) : Nat := joinGo v N 12 (Nat.lor G (Nat.shiftLeft N (16 * v)))

/-- All sets of at most two of 12 labels. -/
def smallSets : List Nat :=
  [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048,
   3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132,
     136, 144, 160, 192,
   257, 258, 260, 264, 272, 288, 320, 384, 513, 514, 516, 520, 528, 544, 576, 640, 768,
   1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536,
   2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072]

/-- The sets of at most two labels inside `Q`. -/
def nsets (Q : Nat) : List Nat := smallSets.filter fun N => Nat.beq (Nat.land N Q) N

/-- The sum of `f` over the four labels of a row. -/
def sum4 (f : Nat → Nat) : Nat := f 0 + (f 1 + (f 2 + f 3))
/-- `f` holds for all four labels of a row. -/
def all4 (f : Nat → Bool) : Bool := f 0 && (f 1 && (f 2 && f 3))
/-- `f` holds for some label of a row. -/
def any4 (f : Nat → Bool) : Bool := f 0 || (f 1 || (f 2 || f 3))
/-- `f` holds for all labels of three rows. -/
def all12 (f : Nat → Bool) : Bool := all4 f && (all4 (fun a => f (a+4)) && all4 fun a => f (a+8))

/-- Rows `i`, `j` span at most two conflicts, or three that form a path. -/
def linkOK (S : Star) (i j : Nat) : Bool :=
  force (sum4 fun a => pop4 (nib (S.nb (4*i+a)) j)) fun e =>
    Nat.ble e 2 || (Nat.beq e 3 && any4 fun a => Nat.beq (pop4 (nib (S.nb (4*i+a)) j)) 2 &&
      any4 fun b => tb (S.nb (4*i+a)) (4*j+b) && Nat.beq (pop4 (nib (S.nb (4*j+b)) i)) 2)

/-- At most two neighbours per label and sparse links. -/
def admissible (S : Star) : Bool :=
  all12 (fun v => Nat.ble (pop (S.nb v)) 2) && (linkOK S 0 1 && (linkOK S 0 2 && linkOK S 1 2))

/-- The permutations of four labels: `perm4 p a` is the image of `a` under the number `p < 24`. -/
def PERMS : Nat := 0x1b4b278763931e4e36c672d22d8d39c9b1e16c9c78d8b4e4

/-- The image of `a` under the permutation numbered `p`. -/
def perm4 (p a : Nat) : Nat := Nat.land (Nat.shiftRight PERMS (8 * p + 2 * a)) 3

/-- The relabelling of three rows by the permutations numbered `p`, `q`, `r`. -/
def relab (p q r v : Nat) : Nat :=
  match v / 4 with
  | 0 => perm4 p v
  | 1 => 4 + perm4 q (v - 4)
  | _ => 8 + perm4 r (v - 8)

/-- `T` is `S` relabelled by `f`. -/
def sameBy (f : Nat → Nat) (S T : Star) : Bool :=
  all12 fun u => force (f u) fun fu => tb S.P u == tb T.P fu &&
    force (S.nb u) fun a => force (T.nb fu) fun b =>
      cond (Nat.beq a 0 && Nat.beq b 0) true (all12 fun w => tb a w == tb b (f w))

/-- The hint `h` names three permutations and an entry of `tgt` to which they take the star `S`. -/
def hintOK (tgt : List Nat) (a b c : Nat) (S : Star) (h : Nat) : Bool :=
  force (h % 32) fun p => force (h / 32 % 32) fun q => force (h / 1024 % 32) fun r =>
    Nat.blt p 24 && Nat.blt q 24 && Nat.blt r 24 &&
    match tgt[h / 32768]? with
    | none => false
    | some G => sameBy (relab p q r) S (mk3 a b c G)

/-- For each neighbour set of the new label `v`: not admissible, or the next hint is good. -/
def extOK (tgt : List Nat) (a b c v G : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | N :: l, H =>
    (force (join G v N) fun G' => !admissible (mk3 a b c G') ||
      hintOK tgt a b c (mk3 a b c G') (H % 33554432)) &&
      force (H / 33554432) (extOK tgt a b c v G l)

/-- The closure check for one new label: `a b c` are the new sizes, `v` the new label, `Q` its
possible neighbours. The second list holds the hints for each star. -/
def stepOK (tgt : List Nat) (a b c v Q : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | G :: l, hs =>
    force G (fun G => force (hs.headD 0) fun H => DegreeTwo.Cover.forceL (nsets Q) fun Ns =>
    extOK tgt a b c v G Ns H) &&
      stepOK tgt a b c v Q l hs.tail

/-! ## The kinds with one root -/

/-- `f z`, with `z` evaluated first. -/
def forceI {α : Sort _} (z : Int) (f : Int → α) : α :=
  match z with
  | .ofNat n => force n fun n => f (.ofNat n)
  | .negSucc n => force n fun n => f (.negSucc n)

theorem forceI_eq {α : Sort _} (z : Int) (f : Int → α) : forceI z f = f z := by
  cases z <;> (unfold forceI; exact force_eq _ _)

/-- No label has two neighbours in row `i`. -/
def clear (S : Star) (i : Nat) : Bool := all12 fun v => Nat.ble (pop4 (nib (S.nb v) i)) 1

/-- `w` is a possible place of the own donor in the row of an ordinary root `v`: deleted, or alive
without neighbours. -/
def ownPlace (S : Star) (v w : Nat) : Bool :=
  cond (Nat.beq w 16) (!Nat.beq (nib S.P 0) 15) (Nat.blt w 4 && !Nat.beq w v && tb S.P w &&
    Nat.beq (S.nb w) 0)

/-- `f` holds for every possible own donor: a deleted one (16) and the four labels of the row. -/
def allOwn (f : Nat → Bool) : Bool := f 16 && all4 f

/-- All ordinary groups with root `v`. -/
def checkOrdinary (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (v : Nat) : Bool :=
  !clear S 0 || forceI (rootNet at_ S fl v none (slots S v false 1 2)) fun r =>
    okNet 1 fl r && allOwn fun w => !ownPlace S v w || okNet 1 fl (r - donorNet fl v w)

/-- The number of contacts of the labels of row 0 other than `v`. -/
def contacts (S : Star) (v : Nat) : Nat := sum4 fun w => cond (Nat.beq w v) 0 (pop (S.nb w))

/-- The conditions on a star whose root `v` is the spare of a row with role `role` and `u` selected
donors (2 for more). -/
def spareCond (S : Star) (v u role : Nat) : Bool :=
  force (pop4 (nib S.P 0)) fun a => force (contacts S v) fun c =>
    clear S 0 && all4 (fun w => Nat.beq w v || Nat.ble (pop (S.nb w)) 1) &&
    (match u with
      | 0 => Nat.ble 2 a && Nat.ble c (a - 2)
      | 1 => Nat.ble a 2
      | _ => Nat.beq a 1) &&
    Nat.ble c (2 - role) &&
    (!Nat.beq role 3 || match u with | 0 => Nat.beq a 4 | 1 => Nat.beq a 2 | _ => Nat.beq a 1)

/-- The groups whose root `v` is the spare of a row with `u` selected donors, for every role. -/
def checkSpare (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (v u : Nat) : Bool :=
  !all4 (fun role => !spareCond S v u role) &&
    forceI (rootNet at_ S fl v (some (u, 0)) (slots S v false 1 2)) (fun r =>
      all4 fun role => !spareCond S v u role || okNet 1 fl (r - spareNet fl v u role)) ||
  all4 fun role => !spareCond S v u role

/-- The conditions on a star whose root `v` is a nonmutual wing with donor `w` in row `j` and centre
`c` (16 if deleted). -/
def wingCond (S : Star) (v w c j : Nat) : Bool :=
  tb (S.nb v) w && Nat.beq (w / 4) j && clear S j &&
  cond (Nat.beq c 16) (Nat.beq (S.nb w) (Nat.shiftLeft 1 v) && Nat.ble (pop4 (nib S.P 0)) 2)
    (Nat.beq (S.nb w) (Nat.lor (Nat.shiftLeft 1 v) (Nat.shiftLeft 1 c)) && !Nat.beq c v &&
      Nat.blt c 4) &&
  all12 fun l => Nat.beq l w || Nat.ble (pop4 (nib (S.nb l) 0)) 1

/-- The wings of role 0 and 1 with root `v` and donor in row `j`; the centre is read off the
star. -/
def checkWing (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (v j : Nat) : Bool :=
  force (firstIn (S.nb v) j) fun w => force (firstIn (diff (S.nb w) (Nat.shiftLeft 1 v)) 0) fun c =>
    !wingCond S v w c j ||
      forceI (rootNet at_ S fl v (some (bn (Nat.beq c 16), Nat.shiftLeft 1 w))
        (slots S v false 1 2)) fun r =>
        okNet 1 fl (r - wingNet fl v w c j 0) && okNet 1 fl (r - wingNet fl v w c j 1)

/-- All kinds of groups with the one root `v`. -/
def checkRoot (at_ : Nat → Int) (S : Star) (v : Nat) : Bool :=
  forceP S.fills fun fl => checkOrdinary at_ S fl v &&
    (checkSpare at_ S fl v 0 && (checkSpare at_ S fl v 1 &&
    (checkSpare at_ S fl v 2 && (checkWing at_ S fl v 1 && checkWing at_ S fl v 2))))

/-- At most one neighbour in each of the rows 1, 2. -/
def oneEach (N : Nat) : Bool := Nat.ble (pop4 (nib N 1)) 1 && Nat.ble (pop4 (nib N 2)) 1

end DegreeTwo.Entropy
