module

public import DegreeTwo.Cover.Defs
public import DegreeTwo.Count.Consts

@[expose] public section

/-!
# Counting bounds for 4 to 10 rows: computable definitions

Core Lean only. This file mirrors `qpfull/check.py` (see `graph-qpfull.md`) in a form the kernel
can evaluate, and states in plain form (`PairOK`, `BlockOK`, `DummyOK`, `Good`) what the checks
mean. `scripts/count_lib.py` is the Python mirror.

## Rows, slots, masks

A row has a *type code* `q`: `0`, `2`, `3` (a row that is its own block, receiving that many
double hits), `4` (a row of a two-row block) or `5` (a row of a three-row block). Its outside
neighbours sit in *slots*; slot `s` meets the local labels in the bit set `lmask q s`
(`0, 0, 1, 1, 2, 2, 3, 3` for type `0`, `01, 02, 12, 3, 3` for type `3` and `01, 02, 1, 2, 3, 3`
for the other types). A *mask* is the set of active slots (those whose occupant is selected).

## Scores

`Scores` gives, for a partial transversal of size `j` and a vacant row of type `q` and mask `m`,
the integers `v j q m` (base towards a vacant row), `w j q m` (base towards an occupied row) and
the rates `rt j q m s` of its slots. `Prm` holds the order `n`, the scale `L` and the sequences
`al j = L' A_j / (n - j)`, `be j = L' A_{j+1} / (j + 1)`, `de j = δ_j` of the note.
-/

namespace DegreeTwo.Count
open DegreeTwo.Cover (force forceL force_eq forceL_eq)

/-! ## Forcing integers -/

/-- `forceI t f = f t`, evaluating `t` once in the kernel. -/
def forceI {α : Sort _} (t : Int) (f : Int → α) : α :=
  match t with
  | Int.ofNat n => force n fun m => f (Int.ofNat m)
  | Int.negSucc n => force n fun m => f (Int.negSucc m)

theorem forceI_eq {α : Sort _} (t : Int) (f : Int → α) : forceI t f = f t := by
  cases t <;> simp only [forceI, force_eq]

/-- `forceIL l f = f l`, evaluating the entries of `l` once. -/
def forceIL {α : Sort _} (l : List Int) (f : List Int → α) : α :=
  match l with
  | [] => f []
  | x :: xs => forceIL xs fun ys => forceI x fun y => f (y :: ys)

theorem forceIL_eq {α : Sort _} : ∀ (l : List Int) (f : List Int → α), forceIL l f = f l
  | [], _ => rfl
  | x :: xs, f => by
    rw [forceIL, forceIL_eq xs]
    exact forceI_eq x _

/-! ## Slots -/

/-- The label sets of the slots of a row of type `q`, as bit masks of local labels. -/
def lmasks (q : Nat) : List Nat :=
  if q == 0 then [1, 1, 2, 2, 4, 4, 8, 8] else if q == 3 then [3, 5, 6, 8, 8]
      else [3, 5, 2, 4, 8, 8]

/-- The number of slots of a row of type `q`. -/
def nslots (q : Nat) : Nat := if q == 0 then 8 else if q == 3 then 5 else 6

/-- The local labels that slot `s` meets, as a bit mask. -/
def lmask (q s : Nat) : Nat := (lmasks q).getD s 0

/-- Slot `s` of a row of type `q` meets the local label `a`. -/
def slotHas (q s a : Nat) : Bool := (lmask q s).testBit a

/-- The slots pointing outside the block of the row. -/
def extSlots (q : Nat) : List Nat :=
  if q == 4 then [1, 3, 4, 5] else if q == 5 then [4, 5] else List.range (nslots q)

/-- `q` is a type code. -/
def typeOK (q : Nat) : Bool := q == 0 || q == 2 || q == 3 || q == 4 || q == 5

/-- In types `4`, `5` the slots `0`, `2` hold labels of one row, so they are not both active;
in type `5` the same holds for the slots `1`, `3`. -/
def validM (q mask : Nat) : Bool :=
  !(decide (4 ≤ q) && mask.testBit 0 && mask.testBit 2) &&
    !(q == 5 && mask.testBit 1 && mask.testBit 3)

/-- The union of the label sets of the active slots. -/
def blockedAux : List Nat → Nat → Nat
  | [], _ => 0
  | l :: ls, m => (if m % 2 == 1 then l else 0) ||| blockedAux ls (m / 2)

/-- The bit set of local labels met by an active slot. -/
def blockedBits (q mask : Nat) : Nat := blockedAux (lmasks q) mask

/-- The local label `a` is met by no active slot. -/
def isFree (q mask a : Nat) : Bool := !(blockedBits q mask).testBit a

/-- The number of ones among the `n` low bits of `x`. -/
def popc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 + popc n (x / 2)

/-- The number of free labels. -/
def freeCnt (q mask : Nat) : Nat := 4 - popc 4 (blockedBits q mask)

/-! ## Links between two rows of different blocks

A link is described from one side by the list `sl` of its slots there and the list `labs` of the
local labels of this row that the link meets, in the order of the slots of the opposite row. -/

/-- The mask contains exactly one label. -/
def isSingle (m : Nat) : Bool := m == 1 || m == 2 || m == 4 || m == 8

/-- `sl` and `labs` describe a possible link of a row of type `q`: its slots point outside the block
and meet exactly the listed labels. -/
def linkOK (q : Nat) (sl labs : List Nat) : Bool :=
  match sl, labs with
  | [], [] => true
  | [s], [a] => (extSlots q).contains s && decide (a < 4) && lmask q s == 1 <<< a
  | [s], [a, b] => (extSlots q).contains s && decide (a < 4) && decide (b < 4) && a != b &&
      lmask q s == (1 <<< a) ||| (1 <<< b)
  | [s, t], [a, b] => (extSlots q).contains s && (extSlots q).contains t && s != t &&
      decide (q < 4) && decide (a < 4) && decide (b < 4) && a != b &&
      lmask q s == 1 <<< a && lmask q t == 1 <<< b
  | [s, t], [a] => (extSlots q).contains s && (extSlots q).contains t && s != t &&
      q == 0 && decide (a < 4) && lmask q s == 1 <<< a && lmask q t == 1 <<< a
  | _, _ => false

/-- All `(sl, labs)` with `linkOK q sl labs` (generated; see `linkOK_mem`). -/
def allLinks (q : Nat) : List (List Nat × List Nat) :=
  if q == 0 then links0 else if q == 2 then links2 else if q == 3 then links3
  else if q == 4 then links4 else links5

/-- The availability bits of the labels `labs`: bit `i` says that `labs[i]` is free. -/
def bitsVal (q mask : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (if isFree q mask a then 1 else 0) + 2 * bitsVal q mask as

/-- A row state with a link, valid for partial transversals of size `k`. -/
def itemOK (k q mask : Nat) (sl labs : List Nat) : Bool :=
  decide (mask < 2 ^ nslots q) && validM q mask && decide (popc (nslots q) mask ≤ k) &&
    linkOK q sl labs && sl.all fun s => !mask.testBit s

/-! ## Scores and the directed sums -/

/-- The scores: `v` towards a vacant row, `w` towards an occupied row, and the rates `rt` of the
slots. -/
structure Scores where
  v : Nat → Nat → Nat → Int
  w : Nat → Nat → Nat → Int
  rt : Nat → Nat → Nat → Nat → Int

/-- The parameters: the order `n`, the scale `L` and the sequences `al`, `be`, `de` described
above. -/
structure Prm where
  n : Nat
  L : Int
  al : Nat → Int
  be : Nat → Int
  de : Nat → Int

/-- The sum of the rates of the slots `sl`. -/
def sumRt (S : Scores) (j q mask : Nat) (sl : List Nat) : Int := (sl.map (S.rt j q mask)).sum

/-- Payment of a vacant row with link slots `sl` to a vacant row, at size `k` (without `δ`). -/
def cost0 (S : Scores) (k q mask : Nat) (sl : List Nat) : Int := S.v k q mask + sumRt S k q mask sl

/-- Payment of a vacant row with link slots `sl` to an occupied row, at size `k + 1`. -/
def cost1 (S : Scores) (k q mask : Nat) (sl : List Nat) : Int :=
  S.w (k + 1) q mask + sumRt S (k + 1) q mask sl

/-- `pick ds fv`: the sum of the `ds[i]` with bit `i` of `fv` set. -/
def pick : List Int → Nat → Int
  | [], _ => 0
  | d :: ds, fv => (if fv % 2 == 1 then d else 0) + pick ds (fv / 2)

/-- **The directed sum.** All payments of the row `(q, mask)` with link slots `sl` towards one
other row, over a fixed partial transversal of size `k` avoiding both rows and its extensions by
a legal choice in the other row: `b` is the number of such choices and bit `i` of `fv` says that
the choice activating slot `sl[i]` is legal. -/
def dirv (S : Scores) (P : Prm) (k q mask : Nat) (sl : List Nat) (b fv : Nat) : Int :=
  cost0 S k q mask sl + P.de k + ((b - popc sl.length fv : Nat) : Int) * cost1 S k q mask sl +
    pick (sl.map fun s => cost1 S k q (mask ||| 1 <<< s) sl) fv

/-- **Pair groups.** For two row states with matching links, the two directed sums together are
nonnegative. -/
def PairOK (S : Scores) (P : Prm) (k : Nat) : Prop :=
  ∀ (q mask : Nat) (sl labs : List Nat) (q' mask' : Nat) (sl' labs' : List Nat),
    typeOK q = true → typeOK q' = true →
    itemOK k q mask sl labs = true → itemOK k q' mask' sl' labs' = true →
    sl.length = labs'.length → sl'.length = labs.length →
    0 ≤ dirv S P k q mask sl (freeCnt q' mask') (bitsVal q' mask' labs') +
      dirv S P k q' mask' sl' (freeCnt q mask) (bitsVal q mask labs)

/-- **Dummy rates.** The rate of an inactive external slot meeting one label is nonnegative. -/
def DummyOK (S : Scores) (P : Prm) : Prop :=
  ∀ j q mask s, j < P.n → typeOK q = true → mask < 2 ^ nslots q → validM q mask = true →
    popc (nslots q) mask ≤ j → s ∈ extSlots q → isSingle (lmask q s) = true →
    mask.testBit s = false → 0 ≤ S.rt j q mask s

/-! ## Blocks

A block of `t` rows of type `ty` is described by the sources of its slots: `(0, e)` is the
external variable `e` (an outside label, or nothing), and `(i + 1, l)` is the local label `l` of
row `i` of the block. A selection `sel` gives for each row `0` (vacant) or `l + 1` (the local
label `l`); `ext` is the bit set of the external variables whose label is selected. The external
variables in one list of `groups` hold pairwise different labels. -/

/-- A block of `t` rows of type `ty` with `nv` external variables; `src` and `groups` are described
above. -/
structure BDesc where
  t : Nat
  ty : Nat
  nv : Nat
  src : List (List (Nat × Nat))
  groups : List (List Nat)

/-- The occupant of the slot described by `p` is selected. -/
def srcAct (sel : List Nat) (ext : Nat) (p : Nat × Nat) : Bool :=
  if p.1 == 0 then ext.testBit p.2 else sel.getD (p.1 - 1) 0 == p.2 + 1

/-- The mask of a list of slot descriptions. -/
def maskAux (sel : List Nat) (ext : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => (if srcAct sel ext p then 1 else 0) + 2 * maskAux sel ext ps

/-- The mask of row `i` of the block. -/
def maskOf (d : BDesc) (sel : List Nat) (ext i : Nat) : Nat := maskAux sel ext (d.src.getD i [])

/-- Every selected label is free in its row. -/
def selOK (d : BDesc) (sel : List Nat) (ext : Nat) : Bool :=
  (List.range d.t).all fun i =>
    force (sel.getD i 0) fun x => x == 0 || isFree d.ty (maskOf d sel ext i) (x - 1)

/-- All lists of length `t` with entries below `5`. -/
def sels : Nat → List (List Nat)
  | 0 => [[]]
  | t+1 => (sels t).flatMap fun l => (List.range 5).map fun x => x :: l

/-- The number of rows of the block with a selected label. -/
def filled (sel : List Nat) : Nat := sel.countP fun x => x != 0

/-- **The sum of a block.** Over all legal selections leaving some row vacant, and over the
vacant rows `i`: `ρ i d m`, with `d` the number of rows filled and `m` the mask of row `i`. -/
def blockSum (ρ : Nat → Nat → Nat → Int) (d : BDesc) (ext : Nat) : Int :=
  (((sels d.t).filter fun sel => sel.contains 0 && selOK d sel ext).map fun sel =>
    force (filled sel) fun fl =>
      (((List.range d.t).filter fun i => sel.getD i 0 == 0).map fun i =>
        force (maskOf d sel ext i) fun m => ρ i fl m).sum).sum

/-- The pattern `ext` of selected external variables can occur with `k` rows chosen outside. -/
def extOK (d : BDesc) (ext k : Nat) : Bool :=
  decide (ext < 2 ^ d.nv) && d.groups.all fun g => decide ((g.countP fun e => ext.testBit e) ≤ k)

/-- The score `H` of a vacant row in a block of `t` rows, with `k` rows chosen outside the block
and `j` rows chosen in all. -/
def Hsc (S : Scores) (P : Prm) (t k j q mask : Nat) : Int :=
  ((P.n - t - k : Nat) : Int) * (S.v j q mask + P.de j) + (k : Int) * S.w j q mask +
    sumRt S j q mask (extSlots q)

/-- The term of the telescoping inequality for one vacant row. -/
def resid (S : Scores) (P : Prm) (t k j q mask : Nat) : Int :=
  P.be j * (freeCnt q mask : Int) - P.al j - P.L * Hsc S P t k j q mask

/-- **Block groups.** -/
def BlockOK (S : Scores) (P : Prm) (d : BDesc) : Prop :=
  ∀ k ext, k + d.t ≤ P.n → extOK d ext k = true →
    0 ≤ blockSum (fun _ dd mask => resid S P d.t k (k + dd) d.ty mask) d ext

/-- A row that is its own block: all slots are external variables. -/
def descSing (q : Nat) : BDesc :=
  ⟨1, q, nslots q, [(List.range (nslots q)).map fun e => (0, e)], [List.range (nslots q)]⟩

/-- The two rows `A`, `B` of a separate nine-cycle `0 - 4 - 1 - a - 2 - b - 6 - c - 5 - 0`.
Local labels of `A`: `1, 0, 2, 3`; of `B`: `5, 4, 6, 7`. External variables: `a, b, c`, the two
neighbours of `3`, the two neighbours of `7`. -/
def descPair : BDesc :=
  ⟨2, 4, 7,
    [[(2, 1), (0, 0), (2, 0), (0, 1), (0, 3), (0, 4)],
     [(1, 1), (0, 2), (1, 0), (0, 1), (0, 5), (0, 6)]],
    [[0, 1, 2, 3, 4], [0, 1, 2, 5, 6]]⟩

/-- The three rows `A`, `B`, `C` of a folded nine-cycle; local labels of `C`: `b, a, c, spare`.
Two of the spares have the same two outside neighbours (variables `0`, `1`); row `j` is the
other one (variables `2`, `3`). -/
def descTriple (j : Nat) : BDesc :=
  ⟨3, 5, 4,
    [[(2, 1), (3, 1), (2, 0), (3, 0)] ++ (if j == 0 then [(0, 2), (0, 3)] else [(0, 0), (0, 1)]),
     [(1, 1), (3, 2), (1, 0), (3, 0)] ++ (if j == 1 then [(0, 2), (0, 3)] else [(0, 0), (0, 1)]),
     [(1, 2), (2, 2), (1, 0), (2, 0)] ++ (if j == 2 then [(0, 2), (0, 3)] else [(0, 0), (0, 1)])],
    [[0, 1, 2, 3]]⟩

/-- The seven kinds of blocks. -/
def descs : List BDesc :=
  [descSing 0, descSing 2, descSing 3, descPair, descTriple 0, descTriple 1, descTriple 2]

/-- **What the kernel checks of one order establish.** -/
structure Good (S : Scores) (P : Prm) : Prop where
  n_pos : 1 ≤ P.n
  L_nonneg : 0 ≤ P.L
  rel : ∀ j, j + 1 < P.n → ((j : Int) + 1) * P.be j = ((P.n : Int) - j - 1) * P.al (j + 1)
  pair : ∀ k, k + 2 ≤ P.n → PairOK S P k
  block : ∀ d, d ∈ descs → BlockOK S P d
  dummy : DummyOK S P

/-! ## Packed certificates

A certificate stores, for every size `j`, one natural number holding all scores of that size in
fields of 80 bits with offset `2 ^ 79`. Type `0` scores are stored by *key* (the numbers of labels
hit once and twice) and slot *class*, so that they are symmetric by construction. -/

/-- Field `i` of a packed table. -/
def fld (T i : Nat) : Int :=
  Int.subNatNat (T >>> (80 * i) % 1208925819614629174706176) 604462909807314587353088

/-- The key of a mask. -/
def keyOf (q mask : Nat) : Nat := if q == 0 then KEY0 >>> (5 * mask) % 32 else mask

/-- The class of a slot in a mask. -/
def clsOf (q mask s : Nat) : Nat := if q == 0 then CLS0 >>> (2 * (8 * mask + s)) % 4 else s

/-- The position of field `f` of a state in a packed table. -/
def tabIdx (q key f : Nat) : Nat := ((if q == 0 then 0 else q - 1) * 64 + key) * 8 + f

/-- The score `v` of a state in the packed table `T` of one size. -/
def vAt (T q mask : Nat) : Int := fld T (tabIdx q (keyOf q mask) 0)

/-- The score `w` of a state in the packed table `T` of one size. -/
def wAt (T q mask : Nat) : Int := fld T (tabIdx q (keyOf q mask) 1)

/-- The rate of slot `s` of a state in the packed table `T` of one size. -/
def rtAt (T q mask s : Nat) : Int := fld T (tabIdx q (keyOf q mask) (2 + clsOf q mask s))

/-- A packed certificate: the parameters, the table `tab` of the scores and the table `low` of lower
bounds for every size. -/
structure Cert where
  n : Nat
  L : Int
  al : List Int
  be : List Int
  de : List Int
  tab : List Nat
  low : List Nat

/-- The scores of a certificate. -/
def Cert.scores (c : Cert) : Scores where
  v j q mask := vAt (c.tab.getD j 0) q mask
  w j q mask := wAt (c.tab.getD j 0) q mask
  rt j q mask s := rtAt (c.tab.getD j 0) q mask s

/-- The parameters of a certificate. -/
def Cert.prm (c : Cert) : Prm :=
  ⟨c.n, c.L, fun j => c.al.getD j 0, fun j => c.be.getD j 0, fun j => c.de.getD j 0⟩

/-! ### The pair check

`low` holds, for every report `(h, g, f, bits)` of a row state (numbers of slots and of labels on
the link, number of free labels, availability bits) and every `(b, fv)`, a lower bound of the
directed sums `dirv … b fv` of the states with that report. -/

/-- The number of the report of a row state. -/
def repCode (q mask : Nat) (sl labs : List Nat) : Nat :=
  ((sl.length * 3 + labs.length) * 5 + freeCnt q mask) * 4 + bitsVal q mask labs

/-- The listed lower bound for the report `rc` at `(b, fv)`. -/
def lowAt (LT rc b fv : Nat) : Int := fld LT (rc * 20 + b * 4 + fv)

/-- The sum of the packed rates of the slots `sl`. -/
def sumRtAt (T q mask : Nat) (sl : List Nat) : Int := (sl.map (rtAt T q mask)).sum

/-- Every directed sum of the item is at least the listed lower bound of its report. -/
def chk1Item (T0 T1 LT : Nat) (de : Int) (q mask : Nat) (sl labs : List Nat) : Bool :=
  forceI (vAt T0 q mask + sumRtAt T0 q mask sl + de) fun c0 =>
  forceI (wAt T1 q mask + sumRtAt T1 q mask sl) fun c1 =>
  forceIL (sl.map fun s => wAt T1 q (mask ||| 1 <<< s) + sumRtAt T1 q (mask ||| 1 <<< s) sl) fun ds
    =>
  force (repCode q mask sl labs) fun rc =>
  force sl.length fun h =>
    (List.range 5).all fun b => (List.range (2 ^ h)).all fun fv =>
      decide (lowAt LT rc b fv ≤ c0 + ((b - popc h fv : Nat) : Int) * c1 + pick ds fv)

/-- `chk1Item` for every item of size `k`; those of type `0` are represented by `canon0`. -/
def chk1 (T0 T1 LT : Nat) (de : Int) (k : Nat) : Bool :=
  (canon0.all fun c => !decide (popc 8 c.1 ≤ k) || chk1Item T0 T1 LT de 0 c.1 c.2.1 c.2.2) &&
  [2, 3, 4, 5].all fun q => (List.range (2 ^ nslots q)).all fun mask =>
    !(validM q mask && decide (popc (nslots q) mask ≤ k)) ||
      (allLinks q).all fun lk => !(lk.1.all fun s => !mask.testBit s) ||
        chk1Item T0 T1 LT de q mask lk.1 lk.2

/-- The lower bounds of two matching reports have a nonnegative sum. -/
def chk2 (LT : Nat) : Bool :=
  [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)].all fun hg =>
    (List.range 5).all fun f => (List.range (2 ^ hg.2)).all fun bits =>
      (List.range 5).all fun b => (List.range (2 ^ hg.1)).all fun fl =>
        decide (0 ≤ lowAt LT (((hg.1 * 3 + hg.2) * 5 + f) * 4 + bits) b fl +
          lowAt LT (((hg.2 * 3 + hg.1) * 5 + b) * 4 + fl) f bits)

/-- The pair check of size `k`. -/
def Cert.chkPair (c : Cert) (k : Nat) : Bool :=
  force (c.tab.getD k 0) fun T0 => force (c.tab.getD (k + 1) 0) fun T1 =>
  force (c.low.getD k 0) fun LT => forceI (c.de.getD k 0) fun de =>
    chk1 T0 T1 LT de k && chk2 LT

/-- The read signature of an item: everything `chk1Item` reads. -/
def sigOf (q mask : Nat) (sl labs : List Nat) : List Nat :=
  [sl.length, labs.length, keyOf q mask, freeCnt q mask, bitsVal q mask labs, popc (nslots q) mask]
    ++
    sl.map (clsOf q mask) ++
    sl.flatMap fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s))

/-- Every type `0` item has the signature of the item of `canon0` that `HINT0` names. -/
def cov0 : Bool :=
  (List.range 256).all fun mask => (List.range 65).all fun li =>
    force (HINT0 >>> (7 * (mask * 65 + li)) % 128) fun h =>
      let lk := links0.getD li ([], [])
      let c := canon0.getD h (0, [], [])
      !(lk.1.all fun s => !mask.testBit s) ||
        (decide (h < canon0.length) && sigOf 0 mask lk.1 lk.2 == sigOf 0 c.1 c.2.1 c.2.2)

/-! ### The block check and the dummy check -/

/-- The sum of the block `d` is nonnegative for every admissible set of selected external labels. -/
def chkBlock (S : Scores) (P : Prm) (d : BDesc) (k : Nat) : Bool :=
  (List.range (2 ^ d.nv)).all fun ext =>
    !extOK d ext k ||
      decide (0 ≤ blockSum (fun _ dd mask => resid S P d.t k (k + dd) d.ty mask) d ext)

/-- The rate of every inactive external slot that meets one label is nonnegative. -/
def chkDummy (S : Scores) (j : Nat) : Bool :=
  [0, 2, 3, 4, 5].all fun q => (List.range (2 ^ nslots q)).all fun mask =>
    !(validM q mask && decide (popc (nslots q) mask ≤ j)) ||
      (extSlots q).all fun s => !(isSingle (lmask q s) && !mask.testBit s) ||
        decide (0 ≤ S.rt j q mask s)

/-- All checks of size `k`. -/
def Cert.levelOK (c : Cert) (k : Nat) : Bool :=
  (decide (c.n < k + 2) || c.chkPair k) &&
  (descs.all fun d => decide (c.n < k + d.t) || chkBlock c.scores c.prm d k) &&
  chkDummy c.scores k

/-- The relation between the sequences `al` and `be`, and the signs of `n` and `L`. -/
def Cert.headOK (c : Cert) : Bool :=
  decide (1 ≤ c.n) && decide (0 ≤ c.L) &&
  (List.range (c.n - 1)).all fun j =>
    ((j : Int) + 1) * c.be.getD j 0 == ((c.n : Int) - j - 1) * c.al.getD (j + 1) 0

end DegreeTwo.Count
