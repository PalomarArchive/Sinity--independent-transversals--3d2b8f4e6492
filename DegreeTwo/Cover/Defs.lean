module

public import DegreeTwo.Cert.OneRowDefs

@[expose] public section

/-!
# Coverage of the deletion certificates: computable definitions

Pure `Nat`/`List` code evaluated by the kernel. Nothing here mentions graphs;
`DegreeTwo.Cover.Sym`, `Frame` and `Enum` give the meaning.

Three layers.

* **Links.** The conflicts between two rows form a 4 × 4 bit matrix, a number
  below `2^16`. Thirteen generators (six transpositions of the labels of each
  row, and the exchange of the two rows) generate the 1,152 symmetries.
  `follow` walks from a code to a listed representative along generators,
  guided by a table of hints.
* **Slot configurations.** Delete `k` rows. Label `a < 4k` has the two slots
  `2a`, `2a+1`; conflicts inside the deleted rows occupy the first slots of a
  label in increasing order of the other end. A configuration is a list `p` of
  length `8k`: `p[S]` is the other slot of the outside label at the free slot
  `S`, or `S` itself. `enum` visits every configuration whose rows pass the
  one-row test, and `normB` is its boundary in the format of the certificates.
* **Internal conflicts.** `extEnum` visits every set of conflicts inside the
  deleted rows that is compatible with what is already known.
-/

namespace DegreeTwo.Cover
open DegreeTwo.Cert

/-! ## Evaluation order

The kernel substitutes arguments unevaluated and does not share the work of
evaluating them twice. `force t f` evaluates `t` once and passes the value on;
it is `f t`. -/

/-- `force t f = f t`, evaluating `t` once. -/
def force {α : Sort _} (t : Nat) (f : Nat → α) : α :=
  match t with
  | 0 => f 0
  | n+1 => f (Nat.succ n)

theorem force_eq {α : Sort _} (t : Nat) (f : Nat → α) : force t f = f t := by
  cases t <;> rfl

/-- `forceL l f = f l`, evaluating the entries of `l` once. -/
def forceL {α : Sort _} (l : List Nat) (f : List Nat → α) : α :=
  match l with
  | [] => f []
  | x :: xs => forceL xs fun ys => force x fun y => f (y :: ys)

theorem forceL_eq {α : Sort _} : ∀ (l : List Nat) (f : List Nat → α), forceL l f = f l
  | [], _ => rfl
  | x :: xs, f => by
    rw [forceL, forceL_eq xs]
    exact force_eq x _

/-- `forceLL l f = f l`, evaluating the entries of the lists in `l` once. -/
def forceLL {α : Sort _} (l : List (List Nat)) (f : List (List Nat) → α) : α :=
  match l with
  | [] => f []
  | x :: xs => forceLL xs fun ys => forceL x fun y => f (y :: ys)

theorem forceLL_eq {α : Sort _} : ∀ (l : List (List Nat)) (f : List (List Nat) → α),
    forceLL l f = f l
  | [], _ => rfl
  | x :: xs, f => by
    rw [forceLL, forceLL_eq xs]
    exact forceL_eq x _

/-! ## Links of two rows -/

/-- The number with bit `q` set exactly when `q < n` and `f q`. -/
def maskUpTo (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => maskUpTo f n + (if f n then 2^n else 0)

/-- The transposition of `i` and `j`. -/
def sw (i j x : Nat) : Nat := if x == i then j else if x == j then i else x

/-- Bit `4u + v` of a link code: row coordinate `u`, column coordinate `v`.
(Coordinate `u` stands for label `3 - u`; see `Sym.linkCode`.) -/
def swapRow (i j c : Nat) : Nat := maskUpTo (fun q => c.testBit (4 * sw i j (q / 4) + q % 4)) 16

/-- Exchange of two labels of the second row. -/
def swapCol (i j c : Nat) : Nat := maskUpTo (fun q => c.testBit (4 * (q / 4) + sw i j (q % 4))) 16

/-- Exchange of the two rows. -/
def transp (c : Nat) : Nat := maskUpTo (fun q => c.testBit (4 * (q % 4) + q / 4)) 16

/-- The six transpositions of four labels. -/
def tr : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The thirteen generators (every `g ≥ 12` is the exchange of the rows). -/
def gen (g c : Nat) : Nat :=
  if g < 6 then
    force (tr.getD g (0, 1)).1 fun i => force (tr.getD g (0, 1)).2 fun j => swapRow i j c
  else if g < 12 then
    force (tr.getD (g - 6) (0, 1)).1 fun i => force (tr.getD (g - 6) (0, 1)).2 fun j =>
      swapCol i j c
  else transp c

/-- The generator to apply at `c`: digit `c` of the hint table `H` in base 16. -/
def hintOf (H c : Nat) : Nat := (H >>> (4 * c)) &&& 15

/-- `c` reaches a representative in at most `fuel` generator steps, following the hints. -/
def follow (reps : List Nat) (H : Nat) : Nat → Nat → Bool
  | 0, c => reps.contains c
  | f+1, c => reps.contains c || force (gen (hintOf H c) c) fun c' => follow reps H f c'

/-- Every row and column of the bit matrix has at most two ones. -/
def degOK (c : Nat) : Bool :=
  (List.range 4).all fun u =>
    decide (((List.range 4).countP fun v => c.testBit (4 * u + v)) ≤ 2) &&
    decide (((List.range 4).countP fun v => c.testBit (4 * v + u)) ≤ 2)

/-- The orbit certificate: every admissible code reaches a representative. -/
def orbitOK (reps : List Nat) (H : Nat) (fuel : Nat) : Nat → Bool :=
  fun c => force c fun c => !degOK c || follow reps H fuel c

/-! ## Conflicts inside the deleted rows -/

/-- `(a, b)` or `(b, a)` is listed. -/
def inE (E : List (Nat × Nat)) (a b : Nat) : Bool :=
  E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Deleted neighbours of the deleted label `a`, in increasing order. -/
def intNbrs (k : Nat) (E : List (Nat × Nat)) (a : Nat) : List Nat :=
  (List.range (4 * k)).filter (inE E a)

/-- Entry `b + 1` when slot `S` holds the deleted label `b`, and `0` when `S` is free. -/
def intTab (k : Nat) (E : List (Nat × Nat)) : List Nat :=
  (List.range (8 * k)).map fun S =>
    match (intNbrs k E (S / 2))[S % 2]? with
    | some b => b + 1
    | none => 0

/-- All pairs of deleted labels in different rows, smaller label first, in lexicographic order. -/
def allPairs (k : Nat) : List (Nat × Nat) :=
  (List.range (4 * k)).flatMap fun a =>
    ((List.range (4 * k)).filter fun b => decide (a < b) && a / 4 != b / 4).map fun b => (a, b)

/-- The pair `e` contains `a`. -/
def touch (a : Nat) (e : Nat × Nat) : Bool := e.1 == a || e.2 == a

/-- Visit every sublist `acc` of the pairs that contains each pair of status `1`,
no pair of status `0`, and has at most two pairs at each label. -/
def extEnum (leafE : List (Nat × Nat) → Bool) (st : Nat × Nat → Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], acc => leafE acc
  | e :: rest, acc =>
    (st e == 1 || extEnum leafE st rest acc) &&
    (st e == 0 || decide (2 ≤ acc.countP (touch e.1)) || decide (2 ≤ acc.countP (touch e.2)) ||
      extEnum leafE st rest (acc ++ [e]))

/-! ## Slot configurations -/

/-- The slot joined to slot `S`, or `S` itself. -/
def partner (p : List Nat) (S : Nat) : Nat := p.getD S S

/-- An identifier of the label at slot `S`: the deleted label itself, or the
smaller slot of an outside label. -/
def content (k : Nat) (I p : List Nat) (S : Nat) : Nat :=
  force (I.getD S 0) fun x => if x == 0 then 4 * k + 1 + min S (partner p S) else x - 1

theorem content_eq (k : Nat) (I p : List Nat) (S : Nat) :
    content k I p S =
      if I.getD S 0 == 0 then 4 * k + 1 + min S (partner p S) else I.getD S 0 - 1 := by
  simp only [content, force_eq]

/-- The one-row slot pairing of deleted row `i` (compare `OneRow.pairing`):
two slots of the row are partners when they hold the same label. -/
def rowPairing (k : Nat) (I p : List Nat) (i : Nat) : List Nat :=
  forceL ((List.range 8).map fun s => content k I p (8 * i + s)) fun C =>
    (List.range 8).map fun s =>
      force (C.getD s 0) fun cs => ((List.range 8).find? fun t => t != s && C.getD t 0 == cs).getD s

theorem find?_congr' {p q : Nat → Bool} : ∀ {l : List Nat}, (∀ x ∈ l, p x = q x) →
    l.find? p = l.find? q
  | [], _ => rfl
  | x :: xs, h => by
    have hx : p x = q x := h x (List.mem_cons_self ..)
    have ht : xs.find? p = xs.find? q :=
      find?_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.find?, hx, ht]

theorem getD_map_range (f : Nat → Nat) {n s : Nat} (hs : s < n) :
    ((List.range n).map f).getD s 0 = f s := by
  simp [List.getD_eq_getElem?_getD, hs]

/-- The row pairing in plain form. -/
theorem rowPairing_eq (k : Nat) (I p : List Nat) (i : Nat) :
    rowPairing k I p i = (List.range 8).map fun s =>
      ((List.range 8).find? fun t =>
        t != s && content k I p (8 * i + t) == content k I p (8 * i + s)).getD s := by
  simp only [rowPairing, forceL_eq, force_eq]
  apply List.map_congr_left
  intro s hs
  rw [getD_map_range _ (List.mem_range.mp hs)]
  refine congrArg (fun o : Option Nat => o.getD s) ?_
  apply find?_congr'
  intro t ht
  rw [getD_map_range _ (List.mem_range.mp ht)]

/-- Deleted neighbours of the outside label at slot `S`, listed at its smaller slot. -/
def slotD (I p : List Nat) (S : Nat) : List Nat :=
  if I.getD S 0 != 0 then []
  else if partner p S == S then [S / 2]
  else if S < partner p S then [S / 2, partner p S / 2] else []

/-- Sort key reproducing the order of the exported boundaries; `0` for the empty list. -/
def dkey : List Nat → Nat
  | [a] => 64 * (a + 1)
  | [a, b] => 64 * (a + 1) + b + 1
  | _ => 0

/-- Insertion into a sorted list. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

/-- Insertion sort. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

/-- `32 * key + S` for every slot `S` that carries a boundary index (needs `8k ≤ 32`). -/
def keyed (k : Nat) (I p : List Nat) : List Nat :=
  (List.range (8 * k)).filterMap fun S =>
    force (dkey (slotD I p S)) fun d => if d == 0 then none else some (32 * d + S)

theorem keyed_eq (k : Nat) (I p : List Nat) :
    keyed k I p = (List.range (8 * k)).filterMap fun S =>
      if dkey (slotD I p S) == 0 then none else some (32 * dkey (slotD I p S) + S) := by
  simp only [keyed, force_eq]

/-- The slots that carry a boundary index, in certificate order. -/
def normSlots (k : Nat) (I p : List Nat) : List Nat := (isort (keyed k I p)).map (· % 32)

/-- The slot lists of a configuration, in certificate order. -/
def normD (k : Nat) (I p : List Nat) : List (List Nat) := (normSlots k I p).map (slotD I p)

/-- The boundary of a configuration, in the format of the certificates. -/
def normB (k : Nat) (E : List (Nat × Nat)) (I p : List Nat) : Boundary := ⟨k, E, normD k I p, []⟩

/-- The slot lists as one number, used as a lookup key. -/
def dcode (ds : List (List Nat)) : Nat := ds.foldr (fun d c => dkey d + 4096 * c) 0

/-- `B` has `k` rows, the conflicts `E`, the slot lists `D` and no forbidden pairs. -/
def eqB (B : Boundary) (k : Nat) (E : List (Nat × Nat)) (D : List (List Nat)) : Bool :=
  B.k == k && B.E == E && B.D == D && B.forb.isEmpty

/-- The boundary with slot list `D` is one of the listed entries. -/
def certAt (k : Nat) (E : List (Nat × Nat)) (tab : List (Nat × Entry)) (D : List (List Nat)) :
    Bool :=
  force (dcode D) fun key =>
    match tab.lookup key with
    | some c => eqB c.B k E D
    | none => false

/-- Candidates for the partner of slot `t` when no earlier slot points to it. -/
def fwdTab (k : Nat) (I : List Nat) : List (List Nat) :=
  (List.range (8 * k)).map fun t =>
    if I.getD t 0 != 0 then [t]
    else t :: ((List.range (8 * k)).filter fun a =>
      decide (t < a) && a / 2 != t / 2 && I.getD a 0 == 0)

/-- When the prefix `q` completes a row, that row passes the one-row test. -/
def rowCheck (k : Nat) (I q : List Nat) : Bool :=
  q.length % 8 != 0 ||
    force (q.length / 8 - 1) fun i => forceL (rowPairing k I q i) OneRow.allowedAbs

/-- Visit every configuration extending `pre`, slot by slot. A slot that an
earlier slot points to must point back; otherwise it is single or takes a later
free slot of another label that no earlier slot points to. Branches whose
extended prefix fails the one-row test of a completed row, or the extra
condition `allow`, are dropped. -/
def enum (k : Nat) (I : List Nat) (F : List (List Nat)) (allow : List Nat → Bool)
    (leaf : List Nat → Bool) : Nat → List Nat → Bool
  | 0, pre => leaf pre
  | n+1, pre =>
    force pre.length fun t => force (pre.idxOf t) fun b =>
      if b < t then
        forceL (pre ++ [b]) fun q => !(rowCheck k I q && allow q) || enum k I F allow leaf n q
      else
        forceL (pre.filter fun x => decide (t < x)) fun taken =>
          (F.getD t []).all fun a =>
            taken.contains a ||
              forceL (pre ++ [a]) fun q => !(rowCheck k I q && allow q) || enum k I F allow leaf n q

/-- The search in plain form. -/
theorem enum_succ (k : Nat) (I : List Nat) (F : List (List Nat)) (allow : List Nat → Bool)
    (leaf : List Nat → Bool) (n : Nat) (pre : List Nat) :
    enum k I F allow leaf (n + 1) pre =
      if pre.idxOf pre.length < pre.length then
        !(rowCheck k I (pre ++ [pre.idxOf pre.length]) && allow (pre ++ [pre.idxOf pre.length])) ||
          enum k I F allow leaf n (pre ++ [pre.idxOf pre.length])
      else
        (F.getD pre.length []).all fun a =>
          (pre.filter fun x => decide (pre.length < x)).contains a ||
            (!(rowCheck k I (pre ++ [a]) && allow (pre ++ [a])) ||
              enum k I F allow leaf n (pre ++ [a])) := by
  simp only [enum, force_eq, forceL_eq]

theorem rowCheck_eq (k : Nat) (I q : List Nat) :
    rowCheck k I q =
      (q.length % 8 != 0 || OneRow.allowedAbs (rowPairing k I q (q.length / 8 - 1))) := by
  simp only [rowCheck, force_eq, forceL_eq]

/-! ## Jobs -/

/-- The nine-cycle exception of `pivots`: outside labels on `1x`, `xy`, `5y`. -/
def nineAbs (T : List (List Nat)) : Bool :=
  [2, 3].any fun x => [6, 7].any fun y => T.contains [1, x] && T.contains [x, y] &&
    T.contains [5, y]

/-- Configurations set aside by a job instead of being certified. -/
def specialOf : Nat → List (List Nat) → Bool
  | 1, T => nineAbs T
  | 2, T => T.contains [3, 7]
  | 3, T => T == [[1, 3], [2, 6], [3, 7], [5, 7]]
  | _, _ => false

/-- Extra conditions on a branch, as a test of the extended prefix `q`. `1`: row 0
receives a donor. `2`: the outside labels of the path-and-edge boundary keep
their places after the third row is deleted. -/
def allowOf : Nat → Nat → List Nat → List Nat → Bool
  | 1, k, I, q =>
    q.length != 8 || forceL (rowPairing k I q 0) fun rp => !(OneRow.pairsOf rp).isEmpty
  | 2, _, _, q =>
    force (q.length - 1) fun t => force (q.getD t 0) fun a =>
      if t == 3 then a == 6 || a == 7
      else if t == 6 || t == 7 then a == 3 || a == 14 || a == 15
      else if t == 11 then a == 14 || a == 15
      else true
  | _, _, _, _ => true

theorem allowOf_one (k : Nat) (I q : List Nat) :
    allowOf 1 k I q = (q.length != 8 || !(OneRow.pairsOf (rowPairing k I q 0)).isEmpty) := by
  simp only [allowOf, forceL_eq]

theorem allowOf_two (k : Nat) (I q : List Nat) :
    allowOf 2 k I q =
      (if q.length - 1 == 3 then q.getD (q.length - 1) 0 == 6 || q.getD (q.length - 1) 0 == 7
      else if q.length - 1 == 6 || q.length - 1 == 7 then
        q.getD (q.length - 1) 0 == 3 || q.getD (q.length - 1) 0 == 14 ||
          q.getD (q.length - 1) 0 == 15
      else if q.length - 1 == 11 then q.getD (q.length - 1) 0 == 14 || q.getD (q.length - 1) 0 == 15
      else true) := by
  simp only [allowOf, force_eq]

/-- One enumeration: `k` deleted rows with internal conflicts `E`. `I`, `F` are
the derived tables, `keys`/`ents` the certificates, `d`/`pres` split the search. -/
structure Job where
  k : Nat
  E : List (Nat × Nat)
  I : List Nat
  F : List (List Nat)
  keys : List Nat
  ents : List Entry
  spec : Nat
  alw : Nat
  d : Nat
  pres : List (List Nat)

/-- The configuration `p` is set aside or has a certificate. -/
def Job.leaf (j : Job) (p : List Nat) : Bool :=
  forceLL (normD j.k j.I p) fun T => specialOf j.spec T || certAt j.k j.E (j.keys.zip j.ents) T

theorem Job.leaf_eq (j : Job) (p : List Nat) :
    j.leaf p = (specialOf j.spec (normD j.k j.I p) ||
      certAt j.k j.E (j.keys.zip j.ents) (normD j.k j.I p)) := by
  simp only [Job.leaf, forceLL_eq]

/-- The derived tables of the job are right. -/
def Job.pre (j : Job) : Bool :=
  j.I == intTab j.k j.E && j.F == fwdTab j.k j.I && decide (j.d ≤ 8 * j.k) && decide (j.k ≤ 4)

/-- Every admissible prefix of length `d` is listed in `pres`. -/
def Job.top (j : Job) : Bool :=
  enum j.k j.I j.F (allowOf j.alw j.k j.I) (fun pre => j.pres.contains pre) j.d []

/-- Every admissible configuration that extends `pre` passes. -/
def Job.sub (j : Job) (pre : List Nat) : Bool :=
  enum j.k j.I j.F (allowOf j.alw j.k j.I) j.leaf (8 * j.k - j.d) pre

/-- All prefixes of the list pass. -/
def Job.AllSub (j : Job) : List (List Nat) → Prop
  | [] => True
  | p :: ps => j.sub p = true ∧ Job.AllSub j ps

/-- Everything the kernel checks about a job. -/
structure Job.OK (j : Job) : Prop where
  pre : j.pre = true
  top : j.top = true
  sub : j.AllSub j.pres
  ents : AllOK j.ents

theorem Job.AllSub.mem {j : Job} : ∀ {l : List (List Nat)}, j.AllSub l → ∀ {p}, p ∈ l → j.sub p =
    true
  | [], _, _, hp => by cases hp
  | _ :: _, h, _, hp => by
    cases hp with
    | head => exact h.1
    | tail _ hm => exact Job.AllSub.mem h.2 hm

/-- A link code and the edge list it stands for: label `a < 4` of the first row
and label `b ≥ 4` of the second are joined when bit `4 (3 - a) + (7 - b)` is set. -/
def codeBit (c a b : Nat) : Bool :=
  (decide (a < 4) && decide (4 ≤ b) && decide (b < 8) && c.testBit (4 * (3 - a) + (7 - b))) ||
  (decide (b < 4) && decide (4 ≤ a) && decide (a < 8) && c.testBit (4 * (3 - b) + (7 - a)))

/-- The link code `c` and the list `E` describe the same conflicts. -/
def repOK (c : Nat) (E : List (Nat × Nat)) : Bool :=
  (List.range 8).all fun a => (List.range 8).all fun b => inE E a b == codeBit c a b

/-! ## The links that are set aside or need a third row -/

/-- The path with three conflicts. -/
def path3 : List (Nat × Nat) := [(0, 4), (0, 5), (1, 4)]

/-- The cycle with six conflicts. -/
def cycle6 : List (Nat × Nat) := [(0, 4), (0, 5), (1, 4), (1, 6), (2, 5), (2, 6)]

/-- The cycle with six conflicts, and a seventh conflict between the remaining labels. -/
def cycle7 : List (Nat × Nat) := [(0, 4), (0, 5), (1, 4), (1, 6), (2, 5), (2, 6), (3, 7)]

/-- The path with three conflicts, and a separate conflict. -/
def pathEdge : List (Nat × Nat) := [(0, 4), (0, 5), (1, 4), (2, 6)]

/-- The outside neighbours that `pathEdge` leaves open: each list is the set of deleted neighbours
of one label. -/
def pathExt : List (List Nat) := [[1, 3], [2, 6], [3, 7], [5, 7]]

/-- Which configurations a two-row job may set aside. -/
def specOK (spec : Nat) (E : List (Nat × Nat)) : Bool :=
  spec == 0 || (spec == 1 && E == path3) || (spec == 2 && (E == cycle6 || E == cycle7)) ||
    (spec == 3 && E == pathEdge)

/-- A two-row job for the link with code `e.1`. -/
structure LinkOK (e : Nat × Job) : Prop where
  ok : e.2.OK
  rep : repOK e.1 e.2.E = true
  shape : (e.2.k == 2 && e.2.alw == 0 && specOK e.2.spec e.2.E) = true

/-- Every listed job passes. -/
def AllLinks : List (Nat × Job) → Prop
  | [] => True
  | e :: es => LinkOK e ∧ AllLinks es

theorem AllLinks.mem : ∀ {l : List (Nat × Job)}, AllLinks l → ∀ {e}, e ∈ l → LinkOK e
  | [], _, _, he => by cases he
  | _ :: _, h, _, he => by
    cases he with
    | head => exact h.1
    | tail _ hm => exact AllLinks.mem h.2 hm

/-- Jobs with `k` rows, extra condition `alw` and nothing set aside. -/
def AllJobs (k alw : Nat) : List Job → Prop
  | [] => True
  | j :: js => (j.OK ∧ (j.k == k && j.alw == alw && j.spec == 0) = true) ∧ AllJobs k alw js

theorem AllJobs.mem {k alw : Nat} : ∀ {l : List Job}, AllJobs k alw l → ∀ {j}, j ∈ l →
    j.OK ∧ (j.k == k && j.alw == alw && j.spec == 0) = true
  | [], _, _, hj => by cases hj
  | _ :: _, h, _, hj => by
    cases hj with
    | head => exact h.1
    | tail _ hm => exact AllJobs.mem h.2 hm

/-- Status of a pair of deleted labels: `1` known conflict, `0` known non-conflict, `2` open. -/
def stOf (must : List (Nat × Nat)) (forbid : Nat × Nat → Bool) (e : Nat × Nat) : Nat :=
  if must.contains e then 1 else if forbid e then 0 else 2

/-- Third row through a common outside neighbour (label 8) of labels 3 and 7. -/
def stCycle (base : List (Nat × Nat)) : Nat × Nat → Nat :=
  stOf (base ++ [(3, 8), (7, 8)]) fun e => decide (e.2 < 8)

/-- Third row through the outside neighbour (label 8) of labels 2 and 6; the
labels 1, 3, 5, 7 have no neighbour in it. -/
def stPath : Nat × Nat → Nat :=
  stOf (pathEdge ++ [(2, 8), (6, 8)]) fun e =>
    decide (e.2 < 8) || e.1 == 1 || e.1 == 3 || e.1 == 5 || e.1 == 7

/-- Every admissible set of internal conflicts on `k` rows has a job, and all jobs pass. -/
structure ExtOK (st : Nat × Nat → Nat) (k alw : Nat) (jobs : List Job) : Prop where
  ext : extEnum (fun E => jobs.any fun j => j.E == E) st (allPairs k) [] = true
  jobs : AllJobs k alw jobs

end DegreeTwo.Cover
