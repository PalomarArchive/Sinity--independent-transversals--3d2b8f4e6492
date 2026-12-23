module

public import DegreeTwo.Entropy.Data.Prices

@[expose] public section

/-!
# Residual stars and their scores (core Lean)

A port of `Bucket.root` and of the charges in `fluxend/check.py` to functions that the kernel
evaluates. Label `a` of row `i` of a star is the number `4*i+a`; sets of labels are masks. The label
number 16 stands for a deleted label: every mask here is below `2^16`, so it has status 0 and is
never alive or selected.
-/

namespace DegreeTwo.Entropy
open DegreeTwo.Cover (force force_eq)

/-! ## Masks -/

/-- Bit `v` of `m`. -/
def tb (m v : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m v) 1) 1

/-- `b` as a number. -/
def bn (b : Bool) : Nat := cond b 1 0

/-- The number of bits of a mask of four labels. -/
def pop4 (m : Nat) : Nat := Nat.land (Nat.shiftRight 0x4332322132212110 (4 * m)) 15

/-- The part of a mask in row `i`, shifted to the labels 0 to 3. -/
def nib (m i : Nat) : Nat := Nat.land (Nat.shiftRight m (4 * i)) 15

/-- The number of bits of a mask of 16 labels. -/
def pop (m : Nat) : Nat := pop4 (nib m 0) + pop4 (nib m 1) + pop4 (nib m 2) + pop4 (nib m 3)

/-- The mask of row `i`. -/
def rowM (i : Nat) : Nat := Nat.shiftLeft 15 (4 * i)

/-- `m` without the labels of `l`. -/
def diff (m l : Nat) : Nat := Nat.land m (Nat.xor 65535 l)

/-! ## Stars -/

/-- `n` rows; `P` is the mask of the surviving labels; the conflicts of label `v` with surviving
labels are the 16 bits of `G` from bit `16*v` on. -/
structure Star where
  n : Nat
  P : Nat
  G : Nat
deriving DecidableEq

/-- The mask of the neighbours of `v`. -/
def Star.nb (S : Star) (v : Nat) : Nat := Nat.land (Nat.shiftRight S.G (16 * v)) 65535

/-- Fillings of `k` more rows from row `i` on: `x` is the mask of the labels chosen so far, `L` that
of the labels blocked by them. Each filling comes with the mask of all free labels. -/
def fillGo (S : Star) : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, x, L => [(x, diff S.P L)]
  | k+1, i, x, L =>
    let go := fun v => cond (tb S.P v && !tb L v)
      (force (Nat.lor x (Nat.shiftLeft 1 v)) fun x' => force (Nat.lor L (S.nb v)) fun L' =>
        fillGo S k (i+1) x' L') []
    force (4*i) fun b => go b ++ (go (b+1) ++ (go (b+2) ++ go (b+3)))

/-- The legal fillings `x` of the star, with the mask of the labels free at `x`. -/
def Star.fills (S : Star) : List (Nat × Nat) := fillGo S S.n 0 0 0

/-- Evaluate all entries of a list of pairs. -/
def forceP {α : Sort _} (l : List (Nat × Nat)) (f : List (Nat × Nat) → α) : α :=
  match l with
  | [] => f []
  | p :: l => force p.1 fun a => force p.2 fun b => forceP l fun l' => f ((a, b) :: l')

theorem forceP_eq {α : Sort _} : ∀ (l : List (Nat × Nat)) (f : List (Nat × Nat) → α),
    forceP l f = f l
  | [], _ => rfl
  | p :: l, f => by rw [forceP, force_eq, force_eq, forceP_eq l]

/-- The label selected by `x` in row `h`. -/
def sel (x h : Nat) : Nat := Nat.log2 (Nat.land x (rowM h))

/-- The labels blocked by the selections of `x` in the rows below `k` other than `i`, `j`. -/
def lostBut (S : Star) (x i j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cond (Nat.beq k i || Nat.beq k j) (lostBut S x i j k)
    (Nat.lor (S.nb (sel x k)) (lostBut S x i j k))

/-- The labels that survive the rows other than `i`, `j`. -/
def survive (S : Star) (x i j : Nat) : Nat := diff S.P (lostBut S x i j S.n)

/-- Status: 2 selected, 1 free, 0 blocked. -/
def st (x F v : Nat) : Nat := cond (tb x v) 2 (bn (tb F v))

/-- How a state index is computed: `none` for a row of type 0; `some (c, D)` for a row receiving
donors, of which `c` selected ones lie outside the star and `D` are those inside. -/
abbrev Hits := Option (Nat × Nat)

/-- The state index of a row with `m` free labels. -/
def idx (h : Hits) (x m : Nat) : Nat :=
  match h with
  | none => m
  | some (c, D) => match c + pop (Nat.land x D) with
    | 0 => 4 + m
    | 1 => 8 + m
    | _ => 11

/-! ## The selected label: arguments of `atom` -/

/-- Selected labels weigh `256^(k-1)` for their state `k`, and `256^11` more if `v` is selected. -/
def cellWt (h : Hits) (i v x F : Nat) : Nat :=
  Nat.pow 256 (idx h x (pop4 (nib F i)) - 1) + cond (tb x v) (Nat.pow 256 11) 0

/-- The sum of the weights of the fillings that agree with `c` on the rows of the mask `M`. -/
def cellW : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (y, w) :: l, M, c => cond (Nat.beq (Nat.land y M) c) (w + cellW l M c) (cellW l M c)

/-- The sets of rows below `k` other than `i`, as masks, with their sizes. -/
def subs (i : Nat) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | k+1 => cond (Nat.beq k i) (subs i k) (subs i k ++ (subs i k).map fun p =>
    (Nat.lor p.1 (rowM k), p.2 + 1))

/-- Sum over the labels `w` of row `j` in the mask `O`. -/
def sumRow (O j : Nat) (f : Nat → Nat) : Nat :=
  cond (tb O (4*j)) (f (4*j)) 0 + (cond (tb O (4*j+1)) (f (4*j+1)) 0 +
    (cond (tb O (4*j+2)) (f (4*j+2)) 0 + cond (tb O (4*j+3)) (f (4*j+3)) 0))

/-- The free alternatives to the selection of `x` in row `j`. -/
def options (x F j : Nat) : Nat := Nat.land (Nat.xor F x) (rowM j)

/-- The filling after switching row `j` to `w`. -/
def switch (x j w : Nat) : Nat := Nat.lor (Nat.xor x (Nat.land x (rowM j))) (Nat.shiftLeft 1 w)

/-- The labels free in row `i` after switching row `j` to `w` (`i ≠ j`). -/
def freeAfter (S : Star) (x i j w : Nat) : Nat :=
  Nat.land (diff (survive S x i j) (S.nb w)) (rowM i)

/-- The transfers between `x` and the switches in row `j`, in sixths of a unit: digit `k` in base 64
is the volume shared with fillings of state `k`. -/
def mass (S : Star) (h : Hits) (i x F m j : Nat) : Nat :=
  force (options x F j) fun O => force (6 / pop O) fun share =>
    sumRow O j fun w =>
      force (pop4 (nib (freeAfter S x i j w) i)) fun m2 =>
        cond (Nat.beq m 1 == Nat.beq m2 1) 0 (share * Nat.pow 64 (idx h (switch x j w) m2))

/-- The masses of the rows below `k` other than `i`, with the masks of the rows. -/
def masses (S : Star) (h : Hits) (i x F m : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => cond (Nat.beq k i) (masses S h i x F m k)
    ((rowM k, mass S h i x F m k) :: masses S h i x F m k)

/-- The number of rows with a transfer. -/
def movers : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => bn (!Nat.beq p.2 0) + movers l

/-- The total mass of the rows outside `M`. -/
def laterMass (M : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => cond (Nat.beq (Nat.land M p.1) 0) p.2 0 + laterMass M l

/-- The largest number of rows that can take part in a transfer at the state `k`. -/
def maxGet (k : Nat) : Nat := cond (Nat.ble k 5) 3 2

/-- A bound on the number of rows outside the star that take part in a transfer at `x`, where `v` is
selected in row `i`, `m` labels are free, the state is `k` and `c` rows of the star have
transfers. -/
def expo (S : Star) (i v F m k c : Nat) : Nat :=
  match m with
  | 1 => Nat.min (4 - pop4 (nib S.P i)) (maxGet k - c)
  | 2 => 2 - sumRow F i fun w => cond (Nat.beq w v) 0 (pop (S.nb w))
  | 3 => cond (Nat.beq k 7 && Nat.beq c 0 && Nat.beq 0
      (sumRow F i fun w => cond (Nat.beq w v) 0 (bn (Nat.ble 2 (pop (S.nb w)))))) 1 0
  | _ => 0

/-- The key of an atom: `n` rows counting the exterior ones that may move, `e` of them earlier, the
packed cell `W`, the state `k`, the interior volumes `mv`, the exterior volume `cap`. -/
def akey (n e W k mv cap : Nat) : Nat :=
  W + (k + 16 * (cap + 4 * (n + 8 * (e + 8 * mv)))) * Nat.pow 2 96

/-- The binomial coefficient `C(u, c)` for `u ≤ 3`. -/
def choose3 (u c : Nat) : Nat := Nat.land (Nat.shiftRight 0x1331012100110001 (16 * u + 4 * c)) 15

/-- Sum over the exterior rows that come later. -/
def capSum (at_ : Nat → Int) (n u e W k mv : Nat) : Nat → Int
  | 0 => 0
  | c+1 => capSum at_ n u e W k mv c +
      Int.ofNat (choose3 u c) * force (akey (n+u) (e+u-c) W k mv c) at_

/-- The `atom` terms at the filling `x`, summed over the sets of earlier rows. -/
def selSum (at_ : Nat → Int) (S : Star) (ys : List (Nat × Nat)) (x k u : Nat)
    (ms : List (Nat × Nat)) :
    List (Nat × Nat) → Int
  | [] => 0
  | p :: l =>
    (force (Nat.land x p.1) fun c => force (cellW ys p.1 c) fun W =>
      force (laterMass p.1 ms) fun mv =>
      capSum at_ S.n u p.2 W k mv (u+1)) + selSum at_ S ys x k u ms l

/-- The atoms of the selected label `v` at the filling `x`. -/
def selTerm (at_ : Nat → Int) (S : Star) (h : Hits) (sb ys : List (Nat × Nat)) (i v x F m k : Nat) :
    Int :=
  forceP (masses S h i x F m S.n) fun ms =>
    force (expo S i v F m k (movers ms)) fun u => selSum at_ S ys x k u ms sb

/-! ## The blocked label: restoration of the transfers -/

/-- Sum over the labels `w` of row `j` in the mask `O`, with integer values. -/
def sumRowI (O j : Nat) (f : Nat → Int) : Int :=
  cond (tb O (4*j)) (f (4*j)) 0 + (cond (tb O (4*j+1)) (f (4*j+1)) 0 +
    (cond (tb O (4*j+2)) (f (4*j+2)) 0 + cond (tb O (4*j+3)) (f (4*j+3)) 0))

/-- The shares of `v` in the restoration of the switches in the rows below `r`; `k` is the state at
`x`. -/
def moveTerm (S : Star) (h : Hits) (i v x F k : Nat) : Nat → Int
  | 0 => 0
  | j+1 =>
    cond (Nat.beq (Nat.land (Nat.land (S.nb v) x) (rowM j)) 0) 0
      (force (options x F j) fun O => sumRowI O j fun w =>
        force (freeAfter S x i j w) fun fr =>
          cond (tb fr v)
            (pMove k (idx h (switch x j w) (pop4 (nib fr i))) / Int.ofNat (pop O * pop (diff fr F)))
            0)
    + moveTerm S h i v x F k j

/-! ## Charges -/

/-- The charges `tot`, `f`, `b` and, for a row of type 0, `don`. -/
def base (q : Bool) (m s : Nat) : Int :=
  match s with
  | 0 => pB m + cond q 0 (pDon m 0)
  | 1 => pF m + cond q 0 (pDon m 1)
  | _ => pTot m - (Int.ofNat m - 1) * pF m - (4 - Int.ofNat m) * pB m + cond q 0 (pDon m 2)

/-- The code of the endpoint `w` in row `i` of a contact with row `j`. -/
def ecode (S : Star) (x F i j w : Nat) : Nat :=
  force (survive S x i j) fun A =>
    (pop4 (nib F i) * 3 + st x F w) * 10 + 2 * pop4 (nib A i) + bn (tb A w)

/-- The charge of an edge at the endpoint with code `a`; `t = 1` for an edge of a triangle. -/
def edge (t a b : Nat) : Int :=
  cond (Nat.beq (a % 2 + b % 2) 0) 0 (pEdge t a b - pEdge t b a)

/-- The first label of row `j` in the mask `m`, and 16 if there is none. -/
def firstIn (m j : Nat) : Nat :=
  cond (tb m (4*j)) (4*j)
    (cond (tb m (4*j+1)) (4*j+1) (cond (tb m (4*j+2)) (4*j+2) (cond (tb m (4*j+3)) (4*j+3) 16)))

/-- The two contacts of `v`, as pairs of a row and a label (16 if missing). `two = false`: one
contact in each of the rows `a`, `b`. `two = true`: both contacts in the row `a`. -/
def slots (S : Star) (v : Nat) (two : Bool) (a b : Nat) : List (Nat × Nat) :=
  force (S.nb v) fun N =>
    cond two (force (firstIn N a) fun w => [(a, w), (a, firstIn (diff N (Nat.shiftLeft 1 w)) a)])
      [(a, firstIn N a), (b, firstIn N b)]

/-- The report of row `i` in a triangle: the numbers of surviving labels, of those with one and of
those with two neighbours. -/
def report (S : Star) (i : Nat) : Nat :=
  sumRow S.P i fun v => match pop (S.nb v) with | 0 => 1 | 1 => 9 | _ => 65

/-- Three numbers in increasing order, packed in base 1024. -/
def sort3 (a b c : Nat) : Nat :=
  let lo := Nat.min a (Nat.min b c)
  let hi := Nat.max a (Nat.max b c)
  (lo * 1024 + (a + b + c - lo - hi)) * 1024 + hi

/-- The charge of a triangle at the root in row 0, given the reports of the three rows. -/
def triCharge (a b c : Nat) : Int :=
  force (sort3 a b c) fun z => 2 * pTri z a - pTri z b - pTri z c

/-- The charge of the edges at `v` listed in `sl`. -/
def edgeSum (S : Star) (t i v x F : Nat) : List (Nat × Nat) → Int
  | [] => 0
  | (j, w) :: l =>
    (force (ecode S x F i j v) fun a => force (ecode S x F j i w) fun b => edge t a b) +
      edgeSum S t i v x F l

/-- Whether the two contacts are the other corners of a triangle. -/
def isTri (S : Star) (sl : List (Nat × Nat)) : Bool :=
  match sl with
  | [(_, a), (_, b)] => !Nat.beq a 16 && !Nat.beq b 16 && tb (S.nb a) b
  | _ => false

/-! ## The net score of a root -/

/-- Sum over the fillings. -/
def sumF (f : Nat → Nat → Int) : List (Nat × Nat) → Int
  | [] => 0
  | (x, F) :: l => f x F + sumF f l

/-- The common denominator of the probabilities. -/
def RR : Int := 4324320

/-- The score of the root `v` at the filling `x`: transfers and atoms minus charges. -/
def rootAt (at_ : Nat → Int) (S : Star) (v : Nat) (h : Hits) (sb ys sl : List (Nat × Nat)) (t : Nat)
    (tri : Int) (i x F : Nat) : Int :=
  force (pop4 (nib F i)) fun m => force (idx h x m) fun k => force (st x F v) fun s =>
    (match s with
      | 0 => cond (Nat.beq m 1) (moveTerm S h i v x F k S.n) 0
      | 1 => 0
      | _ => selTerm at_ S h sb ys i v x F m k)
    - RR * (base h.isSome m s + cond (Nat.beq (pop (Nat.land (S.nb v) x)) 2)
      (pTwice (m + cond h.isSome 4 0)) 0
        + tri + edgeSum S t i v x F sl)

/-- The net score of the root `v` summed over the fillings `fl` of the star: `Bucket.root` of the
checker. -/
def rootNet (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (v : Nat) (h : Hits)
    (sl : List (Nat × Nat)) : Int :=
  force (v / 4) fun i =>
    forceP (subs i S.n) fun sb => forceP (fl.map fun p => (p.1, cellWt h i v p.1 p.2)) fun ys =>
      forceP sl fun sl =>
      force (bn (isTri S sl)) fun t =>
        force (report S 0) fun a => force (report S 1) fun b => force (report S 2) fun c =>
          sumF (rootAt at_ S v h sb ys sl t (cond (Nat.beq t 1) (triCharge a b c) 0) i) fl

/-! ## The nine kinds -/

/-- Charge at a label with status `s` of a type 0 row with `m` free labels whose own donor has
status `d`. -/
def donorCh (m s d : Nat) : Int :=
  pOnly m d +
    (pSelf m d 0 *
    (3 * Int.ofNat (bn (Nat.beq s 0)) - (4 - Int.ofNat m) + Int.ofNat (bn (Nat.beq d 0)))
    + (pSelf m d 1 *
      (3 * Int.ofNat (bn (Nat.beq s 1)) - (Int.ofNat m - 1) + Int.ofNat (bn (Nat.beq d 1)))
    + pSelf m d 2 * (3 * Int.ofNat (bn (Nat.beq s 2)) - 1 + Int.ofNat (bn (Nat.beq d 2)))))

/-- The charges of an ordinary root `v` whose row has the own donor `w` (16 if it is deleted). -/
def donorNet (fl : List (Nat × Nat)) (v w : Nat) : Int :=
  RR * sumF (fun x F => donorCh (pop4 (nib F 0)) (st x F v) (st x F w)) fl

/-- The balancing charge at the own donor `w` in row `i`. -/
def ownNet (fl : List (Nat × Nat)) (i w : Nat) : Int :=
  3 * RR * sumF (fun x F => pOnly (pop4 (nib F i)) (st x F w)) fl

/-- The charge of the spare `v` when `u` donors are selected. -/
def spareNet (fl : List (Nat × Nat)) (v u role : Nat) : Int :=
  RR * sumF (fun x F => pExtra role (pop4 (nib F 0)) (st x F v) u) fl

/-- The charge of the nonmutual wing `v` with donor `w` and centre `c`; `o` is 1 if the other donor
is selected. -/
def spoke (role x F v w c j o : Nat) : Int :=
  pWing role (pop4 (nib F 0)) (st x F v) (st x F c) (pop4 (nib F j)) (st x F w) o

/-- The charges of the nonmutual wing `v`. -/
def wingNet (fl : List (Nat × Nat)) (v w c j role : Nat) : Int :=
  RR * sumF (fun x F => spoke role x F v w c j (bn (Nat.beq c 16))) fl

/-- 1 if the label `v` of the star is deleted. -/
def dead (S : Star) (v : Nat) : Nat := bn (!tb S.P v)

/-- Row 0 is the row of the bridge, which is label 0; rows 1, 2 are `A`, `B` in the order of the
cycle. -/
def bridgeNet (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) : Int :=
  rootNet at_ S fl 0 none (slots S 0 false 1 2) - RR * sumF (fun x _ =>
    pCycCost (dead S 5 + 2 * bn (tb x 0) + 4 * dead S 9 + 8 * dead S 7 + 16 * dead S 11) +
    pCycCost (dead S 9 + 2 * bn (tb x 0) + 4 * dead S 5 + 8 * dead S 11 + 16 * dead S 7)) fl

/-- The charges of the core of type 3 at a filling: `D` is the mask of the three donors. -/
def coreCh (S : Star) (D x F : Nat) : Int :=
  force (pop4 (nib F 0)) fun k => force (pop (Nat.land x D)) fun u =>
    pRow (k+4) u - pTot k - pExtra 3 k (st x F 3) (Nat.min 2 u) +
      pFee 3 (Nat.pow 2 u - 1 + 8 * dead S 3)

/-- Row 0 is of type 3 with core 0, 1, 2 and spare 3; the donor `d j` of row `j` misses the label
`j - 1`. -/
def coreNet (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (d1 d2 d3 : Nat) : Int :=
  force (Nat.lor (Nat.shiftLeft 1 d1) (Nat.lor (Nat.shiftLeft 1 d2) (Nat.shiftLeft 1 d3))) fun D =>
    rootNet at_ S fl 0 (some (0, D)) [] +
      (rootNet at_ S fl 1 (some (0, D)) [] + (rootNet at_ S fl 2 (some (0, D)) [] +
      (rootNet at_ S fl d1 none [] + ownNet fl 1 d1 +
        (rootNet at_ S fl d2 none [] + ownNet fl 2 d2 +
        (rootNet at_ S fl d3 none [] + ownNet fl 3 d3 - RR * sumF (coreCh S D) fl)))))

/-- The part of the centre charge at the wing `j` (1 or 2) with donor `w`; `o` is the other
donor. -/
def armCh (kind j w o x F k : Nat) : Int :=
  cond (Nat.ble j kind) (pMut kind (pop4 (nib F j)) (st x F w) - pMut kind k (st x F j))
    (- spoke kind x F j w 0 j (bn (tb x o)))

/-- The bit of the deletion mask: the wing `j` is hit by its contact other than the donor `w`. -/
def armHit (S : Star) (j w x : Nat) : Nat :=
  bn (!tb S.P j || !Nat.beq (diff (Nat.land (S.nb j) x) (Nat.shiftLeft 1 w)) 0)

/-- The charge of a row of type 2 with `kind` mutual wings. -/
def centerCh (S : Star) (kind d1 d2 x F : Nat) : Int :=
  force (pop4 (nib F 0)) fun k => force (bn (tb x d1) + bn (tb x d2)) fun u =>
    pRow (k+4) u - pTot k - pExtra kind k (st x F 3) u + armCh kind 1 d1 d2 x F k +
      armCh kind 2 d2 d1 x F k
    + pFee kind (bn (tb x d1) + 2 * bn (tb x d2) + 4 * armHit S 1 d1 x +
      8 * armHit S 2 d2 x + 16 * dead S 3)
    - cond (Nat.beq kind 1)
        (pCyc (bn (tb x d2) + 2 * dead S 2 + 4 * dead S 5 + 8 * dead S 3 + 16 * dead S 7)) 0

/-- Row 0 is of type 2 with centre 0, wings 1, 2, spare 3 and donors `d1` on 01, `d2` on 02, in rows
1 and 2. The donor of a mutual wing (`j ≤ kind`) lies in a row with its own donors: the wing `j` and
another one, given by `c` selected ones outside the star and the mask `D` inside. -/
def donorRoot (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (kind j d : Nat)
    (mate : Nat × Nat) : Int :=
  cond (Nat.ble j kind)
    (rootNet at_ S fl d (some (mate.1, Nat.lor (Nat.shiftLeft 1 j) mate.2)) (slots S d true 0 0))
    (rootNet at_ S fl d none (slots S d true 0 0) + ownNet fl j d)

/-- The net score of the group of a row of type 2. -/
def centerNet (at_ : Nat → Int) (S : Star) (fl : List (Nat × Nat)) (kind d1 d2 : Nat)
    (m1 m2 : Nat × Nat) : Int :=
  rootNet at_ S fl 0 (some (0, Nat.lor (Nat.shiftLeft 1 d1) (Nat.shiftLeft 1 d2)))
    (slots S 0 false 1 2) +
    (donorRoot at_ S fl kind 1 d1 m1 +
      (donorRoot at_ S fl kind 2 d2 m2 - RR * sumF (centerCh S kind d1 d2) fl))

/-- A group with `d` roots and net score `net` over `M` fillings gains at least `GROUP / 4` per
root. -/
def okNet (d : Nat) (fl : List (Nat × Nat)) (net : Int) : Bool :=
  decide (GROUP * RR * (Int.ofNat (d * fl.length)) ≤ 4 * net)

end DegreeTwo.Entropy
