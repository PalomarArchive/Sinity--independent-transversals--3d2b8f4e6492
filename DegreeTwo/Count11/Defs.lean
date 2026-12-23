module

public import DegreeTwo.Count.DefsX

@[expose] public section

/-!
# The counting bound for eleven rows: computable definitions

Core Lean only. This file mirrors `qpfull/bivar/check.py` (see `qpfull/bivar/README.md`) in a form
the kernel can evaluate, on top of `DegreeTwo/Count/Defs.lean` (orders 4 to 10).
`scripts/export_count11.py` is the Python mirror.

The score of a vacant row of type `q` and mask `m` in a partial transversal of size `j` gains the
addition `x j q m = e j q m * (2 j - hits) + adjv j q m` (`xDef`):

* *counting hits*: `e j q m ≥ 0`, and `e j q m * (4 - b)` is added to the payment towards every row
  outside the block, `b` being the number of free labels of that row (`shiftS`, `PairOK11`);
* *counting row types*: `Lw j q + f * Lw (j + 1) q` with `Lw j q = u j * aq q + v j * bq n q`;
* *deleting a row*: for every listed pairing with coefficient `c` and list of images `imgs`,
  `- 2 ^ n * c` at size `0` and `⌈c * (number of images surviving m) / (number of images)⌉` at
  size `n - 1` (`c0Def`, `dlDef`).

The pair check distinguishes the reports by a *role* (`role`) and skips the combinations that
cannot occur between two receiving rows (`excl`).
-/

namespace DegreeTwo.Count11
open DegreeTwo.Count
open DegreeTwo.Cover (force forceL force_eq forceL_eq)

/-! ## The additions, in plain form -/

/-- The additions to the scores: `e j q mask` (hit counting), `x j q mask` (the total addition to
the score of a vacant row), the weights `u j`, `v j` of the row types, and for every type `q` the
list `mv q` of deletion terms `(c, images of a pairing)`. -/
structure Extra where
  e : Nat → Nat → Nat → Int
  x : Nat → Nat → Nat → Int
  u : Nat → Int
  v : Nat → Int
  mv : Nat → List (Int × List (List (Nat × Nat)))

/-- `a(q)` of the note: the sum over all rows is `n_0 - 2 n_2 - n_4`. -/
def aq (q : Nat) : Int := if q == 0 then 1 else if q == 2 then -2 else if q == 4 then -1 else 0

/-- `b(q)` of the note: the sum over all rows is `n - n n_3`. -/
def bq (n q : Nat) : Int := if q == 3 then 1 - (n : Int) else 1

/-- `L_j(q) = u_j a(q) + v_j b(q)`. -/
def Lw (E : Extra) (n j q : Nat) : Int := E.u j * aq q + E.v j * bq n q

/-- `⌈a / b⌉` for `b > 0`. -/
def cdiv (a : Int) (b : Nat) : Int := (a + (b : Int) - 1) / (b : Int)

/-- The deletion term of a row with mask `mask` at size `n - 1`. -/
def dlDef (mv : List (Int × List (List (Nat × Nat)))) (mask : Nat) : Int :=
  (mv.map fun m => cdiv (m.1 * ((m.2.countP fun π => survM π mask : Nat) : Int)) m.2.length).sum

/-- The deletion charge of a row at size `0`. -/
def c0Def (n : Nat) (mv : List (Int × List (List (Nat × Nat)))) : Int :=
  2 ^ n * (mv.map fun m => m.1).sum

/-- The row-type and deletion terms. -/
def adjv (E : Extra) (n j q mask : Nat) : Int :=
  Lw E n j q + (freeCnt q mask : Int) * Lw E n (j + 1) q -
    (if j == 0 then c0Def n (E.mv q) else 0) + (if j + 1 == n then dlDef (E.mv q) mask else 0)

/-- **The addition to the score of a vacant row.** -/
def xDef (E : Extra) (n j q mask : Nat) : Int :=
  E.e j q mask * (2 * (j : Int) - (hitsM q mask : Int)) + adjv E n j q mask

/-! ## Roles and the pair groups -/

/-- The role of a row in a link: `0` unless the row has donors (`q ≠ 0`) and the link has as many
slots as labels on its side (one conflict, or two independent conflicts); then `3` for type `3`,
`2` if the first slot of the link sits at the spare, `1` otherwise. -/
def role (q : Nat) (sl labs : List Nat) : Nat :=
  if q == 0 || sl.length != labs.length || sl.length == 0 then 0
  else if q == 3 then 3 else if lmask q (sl.getD 0 0) == 8 then 2 else 1

/-- The combinations of roles that do not occur (`nine/more`): two receiving rows of different
blocks are not joined to a row of type `3`, nor by two conflicts, nor by a conflict meeting no
spare. -/
def excl (x y h : Nat) : Bool :=
  x != 0 && y != 0 && (x == 3 || y == 3 || h == 2 || (x == 1 && y == 1))

/-- The scores with the hit payment `e * (4 - b)` towards a row with `b` free labels added to
both bases. -/
def shiftS (S : Scores) (e : Nat → Nat → Nat → Int) (b : Nat) : Scores :=
  ⟨fun j q m => S.v j q m + e j q m * (4 - (b : Int)),
   fun j q m => S.w j q m + e j q m * (4 - (b : Int)), S.rt⟩

/-- **Pair groups.** For two row states with matching links whose roles are not excluded, the
two directed sums (with the hit payments) together are nonnegative. -/
def PairOK11 (S : Scores) (E : Extra) (P : Prm) (k : Nat) : Prop :=
  ∀ (q mask : Nat) (sl labs : List Nat) (q' mask' : Nat) (sl' labs' : List Nat),
    typeOK q = true → typeOK q' = true →
    itemOK k q mask sl labs = true → itemOK k q' mask' sl' labs' = true →
    sl.length = labs'.length → sl'.length = labs.length →
    excl (role q sl labs) (role q' sl' labs') sl.length = false →
    0 ≤ dirv (shiftS S E.e (freeCnt q' mask')) P k q mask sl (freeCnt q' mask')
          (bitsVal q' mask' labs') +
      dirv (shiftS S E.e (freeCnt q mask)) P k q' mask' sl' (freeCnt q mask) (bitsVal q mask labs)

/-- **Block groups**, with the additions. -/
def BlockOK11 (S : Scores) (E : Extra) (P : Prm) (d : BDesc) : Prop :=
  ∀ k ext, k + d.t ≤ P.n → extOK d ext k = true →
    0 ≤ blockSum (fun _ dd mask =>
      resid S P d.t k (k + dd) d.ty mask - P.L * E.x (k + dd) d.ty mask) d ext

/-- **What the kernel checks of order eleven establish.** -/
structure Good11 (S : Scores) (E : Extra) (P : Prm) : Prop where
  two_le : 2 ≤ P.n
  L_nonneg : 0 ≤ P.L
  rel : ∀ j, j + 1 < P.n → ((j : Int) + 1) * P.be j = ((P.n : Int) - j - 1) * P.al (j + 1)
  pair : ∀ k, k + 2 ≤ P.n → PairOK11 S E P k
  block : ∀ d, d ∈ descs → BlockOK11 S E P d
  dummy : DummyOK S P
  e_nonneg : ∀ j q mask, j < P.n → typeOK q = true → mask < 2 ^ nslots q → validM q mask = true →
    popc (nslots q) mask ≤ j → 0 ≤ E.e j q mask
  x_eq : ∀ j q mask, j < P.n → typeOK q = true → mask < 2 ^ nslots q → validM q mask = true →
    popc (nslots q) mask ≤ j → E.x j q mask = xDef E P.n j q mask
  uv_nonneg : ∀ j, j ≤ P.n → 0 ≤ E.u j ∧ 0 ≤ E.v j
  mv_ok : ∀ q, typeOK q = true → ∀ m ∈ E.mv q,
    0 ≤ m.1 ∧ m.2 ≠ [] ∧ ∀ π ∈ m.2, pairingOK q π = true

/-! ## The packed certificate -/

/-- The position of a type code in the lists of the certificate. -/
def qIdx (q : Nat) : Nat := if q == 0 then 0 else q - 1

/-- The position of field `f` of a state in the table of `e` and `x`. -/
def xIdx (q key f : Nat) : Nat := (qIdx q * 64 + key) * 2 + f

/-- `e` of a state in the packed table `X` of one size. -/
def eAt (X q mask : Nat) : Int := fld X (xIdx q (keyOf q mask) 0)

/-- `x` of a state in the packed table `X` of one size. -/
def xAt (X q mask : Nat) : Int := fld X (xIdx q (keyOf q mask) 1)

/-- The deletion term of a state in the packed table `D`. -/
def dlAt (D q mask : Nat) : Int := fld D (qIdx q * 256 + mask)

/-- The certificate of order eleven: a certificate `c` as for the orders 4 to 10 (its `low` is not
used), the tables `xt` of `e` and `x` for every size, the lower bounds `low` of the pair check (for
every size, one table for every case `caseIdx`), the weights `u`, `v`, the deletion terms `mv` by
type (position `qIdx q`), their table `dlt` and their charges `c0`. -/
structure Cert11 where
  c : Cert
  xt : List Nat
  low : List (List Nat)
  u : List Int
  v : List Int
  mv : List (List (Int × List (List (Nat × Nat))))
  dlt : Nat
  c0 : List Int

/-- The additional scores of a certificate. -/
def Cert11.extra (C : Cert11) : Extra where
  e j q mask := eAt (C.xt.getD j 0) q mask
  x j q mask := xAt (C.xt.getD j 0) q mask
  u j := C.u.getD j 0
  v j := C.v.getD j 0
  mv q := C.mv.getD (qIdx q) []

/-! ### The pair check

`low` holds, for every case `(h, g, role)` (numbers of slots and of labels on the link, role), one
table: for every report `(f, bits)` of a row state (number of free labels, availability bits) and
every `(b, fv)`, a lower bound of the directed sums of the states of that case and report. -/

/-- The position of the table of the case: `h` slots, `g` labels, role `x`. -/
def caseIdx (h g x : Nat) : Nat :=
  if h == g then (if h == 0 then 0 else if h == 1 then 3 + x else 7 + x) else if h == 1 then 1
      else 2

/-- The number of the report of a row state within its case. -/
def repIdx (q mask : Nat) (labs : List Nat) : Nat := freeCnt q mask * 4 + bitsVal q mask labs

/-- Every directed sum of the item is at least the listed lower bound of its report. -/
def chk1Item11 (T0 T1 X0 X1 : Nat) (LT : List Nat) (de : Int) (q mask : Nat) (sl labs : List Nat) :
    Bool :=
  forceI (vAt T0 q mask + sumRtAt T0 q mask sl + de) fun c0 =>
  forceI (eAt X0 q mask) fun e0 =>
  forceI (wAt T1 q mask + sumRtAt T1 q mask sl) fun c1 =>
  forceI (eAt X1 q mask) fun e1 =>
  forceIL (sl.map fun s => wAt T1 q (mask ||| 1 <<< s) + sumRtAt T1 q (mask ||| 1 <<< s) sl) fun ds
    =>
  forceIL (sl.map fun s => eAt X1 q (mask ||| 1 <<< s)) fun es =>
  force (LT.getD (caseIdx sl.length labs.length (role q sl labs)) 0) fun T =>
  force (repIdx q mask labs) fun ri =>
  force sl.length fun h =>
    (List.range 5).all fun b => (List.range (2 ^ h)).all fun fv =>
      decide (lowAt T ri b fv ≤ c0 + e0 * (4 - (b : Int)) +
        ((b - popc h fv : Nat) : Int) * (c1 + e1 * (4 - (b : Int))) +
        pick ds fv + pick es fv * (4 - (b : Int)))

/-- `chk1Item11` for every item of size `k`; those of type `0` are represented by `canon0`. -/
def chk1_11 (T0 T1 X0 X1 : Nat) (LT : List Nat) (de : Int) (k : Nat) : Bool :=
  (canon0.all fun c => !decide (popc 8 c.1 ≤ k) || chk1Item11 T0 T1 X0 X1 LT de 0 c.1 c.2.1 c.2.2)
    &&
  [2, 3, 4, 5].all fun q => (List.range (2 ^ nslots q)).all fun mask =>
    !(validM q mask && decide (popc (nslots q) mask ≤ k)) ||
      (allLinks q).all fun lk => !(lk.1.all fun s => !mask.testBit s) ||
        chk1Item11 T0 T1 X0 X1 LT de q mask lk.1 lk.2

/-- The lower bounds of two matching reports with `h` and `g` slots and roles in `roles` have a
nonnegative sum, unless the roles are excluded. -/
def chk2x (LT : List Nat) (h g : Nat) (roles : List Nat) : Bool :=
  roles.all fun x => force (LT.getD (caseIdx h g x) 0) fun TL =>
    roles.all fun y => excl x y h || force (LT.getD (caseIdx g h y) 0) fun TR =>
      (List.range 5).all fun f => (List.range (2 ^ g)).all fun bits =>
        (List.range 5).all fun b => (List.range (2 ^ h)).all fun fl =>
          decide (0 ≤ lowAt TL (f * 4 + bits) b fl + lowAt TR (b * 4 + fl) f bits)

/-- The matching reports of every case have a nonnegative sum. -/
def chk2_11 (LT : List Nat) : Bool :=
  chk2x LT 0 0 [0] && chk2x LT 1 2 [0] && chk2x LT 2 1 [0] &&
    chk2x LT 1 1 [0, 1, 2, 3] && chk2x LT 2 2 [0, 1, 2, 3]

/-- The pair check of size `k`. -/
def Cert11.chkPair (C : Cert11) (k : Nat) : Bool :=
  force (C.c.tab.getD k 0) fun T0 => force (C.c.tab.getD (k + 1) 0) fun T1 =>
  force (C.xt.getD k 0) fun X0 => force (C.xt.getD (k + 1) 0) fun X1 =>
  forceL (C.low.getD k []) fun LT => forceI (C.c.de.getD k 0) fun de =>
    chk1_11 T0 T1 X0 X1 LT de k && chk2_11 LT

/-! ### The block check, the additions and the head -/

/-- The sum of the block `d`, with the additions `x`, is nonnegative. -/
def chkBlock11 (S : Scores) (E : Extra) (P : Prm) (d : BDesc) (k : Nat) : Bool :=
  (List.range (2 ^ d.nv)).all fun ext =>
    !extOK d ext k || decide (0 ≤ blockSum (fun _ dd mask =>
      resid S P d.t k (k + dd) d.ty mask - P.L * E.x (k + dd) d.ty mask) d ext)

/-- `adjv` read from the tables `c0` and `dlt`. -/
def Cert11.adjK (C : Cert11) (k q mask : Nat) : Int :=
  Lw C.extra C.c.n k q + (freeCnt q mask : Int) * Lw C.extra C.c.n (k + 1) q -
    (if k == 0 then C.c0.getD (qIdx q) 0 else 0) + (if k + 1 == C.c.n then dlAt C.dlt q mask else 0)

/-- The table of size `k` holds `e ≥ 0` and `x = xDef` for every state. -/
def Cert11.chkX (C : Cert11) (k : Nat) : Bool :=
  force (C.xt.getD k 0) fun X =>
    [0, 2, 3, 4, 5].all fun q => (List.range (2 ^ nslots q)).all fun mask =>
      !(validM q mask && decide (popc (nslots q) mask ≤ k)) ||
        forceI (eAt X q mask) fun e => decide (0 ≤ e) &&
          xAt X q mask == e * (2 * (k : Int) - (hitsM q mask : Int)) + C.adjK k q mask

/-- All checks of size `k`. -/
def Cert11.levelOK (C : Cert11) (k : Nat) : Bool :=
  (decide (C.c.n < k + 2) || C.chkPair k) &&
  (descs.all fun d => decide (C.c.n < k + d.t) || chkBlock11 C.c.scores C.extra C.c.prm d k) &&
  chkDummy C.c.scores k && C.chkX k

/-- The deletion terms have nonnegative coefficients and valid pairings. -/
def mvOK (q : Nat) (mv : List (Int × List (List (Nat × Nat)))) : Bool :=
  mv.all fun m => decide (0 ≤ m.1) && !m.2.isEmpty && m.2.all fun π => pairingOK q π

/-- The checks that do not depend on a size. -/
def Cert11.headOK (C : Cert11) : Bool :=
  C.c.headOK && decide (2 ≤ C.c.n) &&
  ((List.range (C.c.n + 1)).all fun j => decide (0 ≤ C.u.getD j 0) && decide (0 ≤ C.v.getD j 0)) &&
  [0, 2, 3, 4, 5].all fun q =>
    mvOK q (C.mv.getD (qIdx q) []) &&
    C.c0.getD (qIdx q) 0 == c0Def C.c.n (C.mv.getD (qIdx q) []) &&
    (List.range (2 ^ nslots q)).all fun mask =>
      dlAt C.dlt q mask == dlDef (C.mv.getD (qIdx q) []) mask

end DegreeTwo.Count11
