module

public import DegreeTwo.Count.DefsX
public import DegreeTwo.Count12.Consts

@[expose] public section

/-!
# The counting bound for twelve rows: computable definitions

Core Lean only. This file mirrors `qpfull/bivar/twelve/check.py` (see the `README.md` next to it)
in a form the kernel can evaluate, on top of `DegreeTwo/Count/Defs.lean`.
`scripts/export_count12.py` contains the Python mirror.

The score of a vacant row gains, over the scores of orders 4 to 10:

* `e (2 j - h)` (hits), paid as `e · (hits on the other row)` to every row outside the block;
* `s` (sender term), paid on a link on which the row sends a donor (`cp`);
* the one-row deletion terms `delAt`;
* at the levels `j ≥ f0`, `room · Σ λ_i fee_i` for the twelve *families of credits*
  (`i < 12`: family `i / 3` of the note, `λ = i % 3 + 1`), paid as `- fee_i · credit i` to every
  occupied row outside the block.
-/

namespace DegreeTwo.Count12
open DegreeTwo.Cover (force forceL force_eq forceL_eq)
open DegreeTwo.Count

/-! ## Small functions -/

/-- `max 0 x`. -/
def pos (x : Int) : Int := if x < 0 then 0 else x

/-- `forceILL l f = f l`, evaluating the entries of the lists in `l` once. -/
def forceILL {α : Sort _} (l : List (List Int)) (f : List (List Int) → α) : α :=
  match l with
  | [] => f []
  | x :: xs => forceILL xs fun ys => forceIL x fun y => f (y :: ys)

theorem forceILL_eq {α : Sort _} : ∀ (l : List (List Int)) (f : List (List Int) → α),
    forceILL l f = f l
  | [], _ => rfl
  | x :: xs, f => by
    rw [forceILL, forceILL_eq xs]
    exact forceIL_eq x _

/-- The number of active slots of a list that meet the label `a`. -/
def cntAux : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | l :: ls, m, a => (if m % 2 == 1 && l.testBit a then 1 else 0) + cntAux ls (m / 2) a

/-- The number of active slots of `mask` meeting the local label `a`. -/
def cntAct (q mask a : Nat) : Nat := cntAux (lmasks q) mask a

/-- Slot `s` is *exposed* in `mask`: some label it meets is met by exactly one active slot. -/
def exposedM (q mask s : Nat) : Bool :=
  (List.range 4).any fun a => slotHas q s a && cntAct q mask a == 1

/-- The number of active external slots. -/
def popExt (q mask : Nat) : Nat := ((extSlots q).filter fun s => mask.testBit s).length

/-- `R` of the note: the incidences of the fixed labels left outside the row, with `d` rows of the
block filled. -/
def room (q mask d : Nat) : Int := 2 * ((d : Int) + popExt q mask) - hitsM q mask

/-! ## The credits

A row outside the block of the vacant row `A` is described by: `ch`, the number of labels of `A`
that its chosen label meets (`0`: the row is in `V`); `so`: its chosen label is the only chosen
neighbour of some label of `A`; `cp`: two of its labels meet one label of `A`; `ct`: the number of
conflicts between the two rows; `b`: its number of free labels; `av`: the number of its free labels
meeting `A`; `dq`: its type code; `opp`: the number of hits on it. -/

/-- The bound on the donors among the targets of a row of type `dq`. -/
def zOf (dq ch : Nat) : Int :=
  if ch == 2 then 0 else if dq == 0 || dq == 4 then 1 else if dq == 5 then 2 else 0

/-- The credit of family `i` to a row of `V` with `c` possible choices; `d = 1` for a receiving
row, `0` for type `0`. -/
def creditV (i : Nat) (c d : Int) : Int :=
  if i < 3 then 2 * pos (((i % 3 : Nat) : Int) + 1 - pos (c - 1 - d))
  else 2 * pos (((i % 3 : Nat) : Int) + 2 - c)

/-- The credit of family `i` to a row of `U`. -/
def creditU (i ch : Nat) (so cp : Bool) (ct b av dq opp : Nat) : Int :=
  if i < 9 then
    if so && (decide (i < 6) || zOf dq ch == 0) then
      2 * ((b : Int) - 1 - (if cp then (av : Int) - 1 else 0)) -
        (((i % 3 : Nat) : Int) + 1) *
          (2 * (4 - (b : Int)) - opp - (if cp then 2 - (av : Int) else 0)) +
        (if decide (3 ≤ i) && decide (i < 6) then zOf dq ch else 0)
    else 0
  else 6 - (ct : Int) + ch - (((i % 3 : Nat) : Int) + 2) * opp

/-- **The credit of family `i`** to an occupied row outside the block. -/
def credit (i ch : Nat) (so cp : Bool) (ct b av dq opp : Nat) : Int :=
  if ch == 0 then creditV i ((b : Int) - av) (if dq == 0 then 0 else 1)
  else creditU i ch so cp ct b av dq opp

/-- All credits of a row, weighted by the fees. -/
def rebate (f : Nat → Int) (ch : Nat) (so cp : Bool) (ct b av dq opp : Nat) : Int :=
  ((List.range 12).map fun i => f i * credit i ch so cp ct b av dq opp).sum

/-- `Σ λ_i fee_i`. -/
def lamSum (f : Nat → Int) : Int :=
  ((List.range 12).map fun i => (((i % 3 : Nat) : Int) + 1) * f i).sum

/-! ## Scores -/

/-- The scores of order twelve: the scores of orders 4 to 10 (`base`), the coefficients `e`, `s`,
the fees `fee j q mask i` of the twelve families (used at the levels `j ≥ f0`), and the pairings
`mv q` of the deletion terms (coefficient, images of the pairing under the slot symmetries). -/
structure Sc12 where
  base : Scores
  e : Nat → Nat → Nat → Int
  s : Nat → Nat → Nat → Int
  fee : Nat → Nat → Nat → Nat → Int
  f0 : Nat
  mv : Nat → List (Nat × List (List (Nat × Nat)))

/-- The deletion term at the top level: `Σ ⌈c · (surviving images) / (images)⌉`. -/
def delTop (mv : List (Nat × List (List (Nat × Nat)))) (mask : Nat) : Int :=
  (mv.map fun m =>
    (((m.1 * (m.2.countP fun π => survM π mask) + m.2.length - 1) / m.2.length : Nat) : Int)).sum

/-- The deletion terms of a vacant row: `- 2 ^ n · Σ c` at the empty assignment, `delTop` when
all other rows are filled. -/
def delAt (n : Nat) (mv : List (Nat × List (List (Nat × Nat)))) (j mask : Nat) : Int :=
  (if j == 0 then -((2 ^ n * (mv.map fun m => m.1).sum : Nat) : Int) else 0) +
    (if j + 1 == n then delTop mv mask else 0)

/-- The part of a payment that does not depend on the fees: base (`w` towards an occupied row,
`v` towards a vacant one), rates of the slots of the link, `e · opp`, and `s` on a link on which
the row sends a donor. -/
def cst (S : Sc12) (j q mask : Nat) (sl : List Nat) (occ cp : Bool) (opp : Nat) : Int :=
  (if occ then S.base.w j q mask else S.base.v j q mask) + sumRt S.base j q mask sl +
    S.e j q mask * opp + (if cp then S.s j q mask else 0)

/-- The payment to an occupied row. -/
def occPay (S : Sc12) (j q mask : Nat) (sl : List Nat) (ch : Nat) (so cp : Bool)
    (ct b av dq opp : Nat) : Int :=
  cst S j q mask sl true cp opp -
    (if j < S.f0 then 0 else rebate (S.fee j q mask) ch so cp ct b av dq opp)

/-- **The directed sum.** All payments of the row `(q, mask)` with link slots `sl` (meeting its
labels `labs`) towards one other row, over a fixed partial transversal of size `k` avoiding both
rows and its extensions by a legal choice in the other row. The other row has `b` free labels,
type code `dq` and `opp` hits; bit `i` of `fv` says that the choice activating slot `sl[i]` is
legal. -/
def dir12 (S : Sc12) (P : Prm) (k q mask : Nat) (sl labs : List Nat) (b fv dq opp : Nat) : Int :=
  cst S k q mask sl false (sl.length == 2 && labs.length == 1) opp + P.de k +
    ((b - popc sl.length fv : Nat) : Int) *
      occPay S (k + 1) q mask sl 0 false (sl.length == 2 && labs.length == 1)
        (sl.map (slotSize q)).sum b (popc sl.length fv) dq opp +
    pick (sl.map fun s => occPay S (k + 1) q (mask ||| 1 <<< s) sl (slotSize q s)
        (exposedM q (mask ||| 1 <<< s) s) (sl.length == 2 && labs.length == 1)
        (sl.map (slotSize q)).sum b (popc sl.length fv) dq opp) fv

/-- The single slot of the link meets only the spare (for receiving rows). -/
def spareOf (q : Nat) (sl : List Nat) : Bool :=
  q != 0 && sl.length == 1 && lmask q (sl.headD 0) == 8

/-- Two receiving rows of different blocks have no conflict, or one conflict meeting a spare,
and then neither has type `3` (`nine/more`). `h`, `g` are the numbers of slots of the two sides. -/
def compat (q : Nat) (sp : Bool) (h g q' : Nat) (sp' : Bool) : Bool :=
  q == 0 || q' == 0 || h == 0 || (q != 3 && q' != 3 && h + g == 2 && (sp || sp'))

/-- **Pair groups.** -/
def PairOK12 (S : Sc12) (P : Prm) (k : Nat) : Prop :=
  ∀ (q mask : Nat) (sl labs : List Nat) (q' mask' : Nat) (sl' labs' : List Nat),
    typeOK q = true → typeOK q' = true →
    itemOK k q mask sl labs = true → itemOK k q' mask' sl' labs' = true →
    sl.length = labs'.length → sl'.length = labs.length →
    compat q (spareOf q sl) sl.length sl'.length q' (spareOf q' sl') = true →
    0 ≤ dir12 S P k q mask sl labs (freeCnt q' mask') (bitsVal q' mask' labs') q' (hitsM q' mask') +
      dir12 S P k q' mask' sl' labs' (freeCnt q mask) (bitsVal q mask labs) q (hitsM q mask)

/-- The score `H` of a vacant row in a block of `t` rows, with `k` rows chosen outside the block
and `j` rows chosen in all. -/
def Hsc12 (S : Sc12) (P : Prm) (t k j q mask : Nat) : Int :=
  Hsc S.base P t k j q mask + S.e j q mask * (2 * (j : Int) - hitsM q mask) +
    delAt P.n (S.mv q) j mask + S.s j q mask +
    (if j < S.f0 then 0 else room q mask (j - k) * lamSum (S.fee j q mask))

/-- What a vacant row keeps after its payments. -/
def resid12 (S : Sc12) (P : Prm) (t k j q mask : Nat) : Int :=
  P.be j * (freeCnt q mask : Int) - P.al j - P.L * Hsc12 S P t k j q mask

/-- **Block groups.** -/
def BlockOK12 (S : Sc12) (P : Prm) (d : BDesc) : Prop :=
  ∀ k ext, k + d.t ≤ P.n → extOK d ext k = true →
    0 ≤ blockSum (fun _ dd mask => resid12 S P d.t k (k + dd) d.ty mask) d ext

/-- Signs: `e`, `s` and the fees are nonnegative, and `s` is used by rows of type `0` only. -/
def SignOK (S : Sc12) (P : Prm) : Prop :=
  ∀ j q mask, j < P.n → typeOK q = true → mask < 2 ^ nslots q → validM q mask = true →
    popc (nslots q) mask ≤ j →
    0 ≤ S.e j q mask ∧ 0 ≤ S.s j q mask ∧ (q ≠ 0 → S.s j q mask = 0) ∧
      ∀ i, i < 12 → 0 ≤ S.fee j q mask i

/-- The listed images of the deletion pairings are valid pairings. -/
def DelOK (S : Sc12) : Prop :=
  ∀ q, typeOK q = true → ∀ m ∈ S.mv q, m.2 ≠ [] ∧ ∀ π ∈ m.2, pairingOK q π = true

/-- **What the kernel checks of order twelve establish.** -/
structure Good12 (S : Sc12) (P : Prm) : Prop where
  n_pos : 2 ≤ P.n
  L_nonneg : 0 ≤ P.L
  rel : ∀ j, j + 1 < P.n → ((j : Int) + 1) * P.be j = ((P.n : Int) - j - 1) * P.al (j + 1)
  pair : ∀ k, k + 2 ≤ P.n → PairOK12 S P k
  block : ∀ d, d ∈ descs → BlockOK12 S P d
  dummy : DummyOK S.base P
  sign : SignOK S P
  del : DelOK S

/-! ## Packed certificates

`base.tab` holds `v`, `w` and the rates as for orders 4 to 10; `xt` holds, for every size, `e`,
`s` and the twelve fees in sixteen fields per key. -/

/-- The position of field `f` of a state in the table `xt`. -/
def xIdx (q key f : Nat) : Nat := ((if q == 0 then 0 else q - 1) * 64 + key) * 16 + f

/-- The packed certificate of order twelve. -/
structure Cert12 where
  base : Cert
  xt : List Nat
  f0 : Nat
  mv : List (List (Nat × List (List (Nat × Nat))))
  /-- for every size, one row of lower bounds for each report -/
  low : List (List Nat)

/-- The scores of a certificate. -/
def Cert12.sc (c : Cert12) : Sc12 where
  base := c.base.scores
  e j q mask := fld (c.xt.getD j 0) (xIdx q (keyOf q mask) 0)
  s j q mask := fld (c.xt.getD j 0) (xIdx q (keyOf q mask) 1)
  fee j q mask i := fld (c.xt.getD j 0) (xIdx q (keyOf q mask) (2 + i))
  f0 := c.f0
  mv q := c.mv.getD q []

/-! ### Reports

The report of a row state with a link: numbers of slots and labels of the link, availability
bits, type code, spare flag, number of free labels, number of hits. `RIDX` numbers the reports
that occur (`NR` of them), `REPC` lists their codes, and `OPP.getD (h * 3 + g) []` lists the
reports `(index, position, b, fv, dq, spare, hits)` of the states with `g` slots and `h` labels
on the link (the possible opposite sides of a state with `h` slots and `g` labels). -/

/-- The hits of a mask, read off the key for type `0`. -/
def hitsK (q mask : Nat) : Nat := if q == 0 then popc 8 mask else hitsM q mask

/-- The code of a report. -/
def repCode12 (h g bits q sp f hits : Nat) : Nat :=
  (((((h * 3 + g) * 4 + bits) * 6 + q) * 2 + sp) * 5 + f) * 9 + hits

/-- Row `i` of the packed lower bounds. -/
def rowAt (rows i : Nat) : Nat := rows >>> (80 * NC * i) % 2 ^ (80 * NC)

/-- Field `i` of a row of lower bounds. -/
def lowF (row i : Nat) : Int := fld row i

/-- The state of a row at one level, as read by the pair check: `[c, e]` without fees and
`[c, e, ch, so, fee 0, …, fee 11]` with fees, where `c` is base plus rates plus `s`. `bi` is the
index of the key, `cls` the classes of the slots of the link. The eight fields of the key in `T`
and the sixteen in `X` are extracted once. -/
def stAt (T X : Nat) (fon : Bool) (bi : Nat) (cls : List Nat) (occ cp : Bool) (ch so : Nat) :
    List Int :=
  force (T >>> (640 * bi) % 2 ^ 640) fun rt =>
  force (X >>> (1280 * bi) % 2 ^ 1280) fun rx =>
  (fld rt (if occ then 1 else 0) + (cls.map fun c => fld rt (2 + c)).sum +
      (if cp then fld rx 1 else 0)) ::
    fld rx 0 ::
    (if fon then
      [(ch : Int), (so : Int), fld rx 2, fld rx 3, fld rx 4, fld rx 5, fld rx 6, fld rx 7,
        fld rx 8, fld rx 9, fld rx 10, fld rx 11, fld rx 12, fld rx 13]
    else [])

/-- The fee part of the payment to an occupied row, from a forced state. -/
def rebK (ch so a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Int) (cp : Bool) (ct b av dq opp : Nat) :
    Int :=
  if ch == 0 then
    forceI ((b : Int) - av) fun c =>
    forceI (pos (c - 1 - (if dq == 0 then 0 else 1))) fun g =>
      2 * (a0 * pos (1 - g) + a1 * pos (2 - g) + a2 * pos (3 - g) +
        (b0 + c0 + d0) * pos (2 - c) + (b1 + c1 + d1) * pos (3 - c) + (b2 + c2 + d2) * pos (4 - c))
  else
    forceI (2 * ((b : Int) - 1 - (if cp then (av : Int) - 1 else 0))) fun alt =>
    forceI (2 * (4 - (b : Int)) - opp - (if cp then 2 - (av : Int) else 0)) fun sg =>
    forceI (if ch == 2 then 0 else if dq == 0 || dq == 4 then 1 else if dq == 5 then 2 else 0) fun z
      =>
    forceI (6 - (ct : Int) + ch) fun dg =>
      (if so == 0 then 0 else
        (a0 + b0 + (if z == 0 then c0 else 0)) * (alt - sg) +
        (a1 + b1 + (if z == 0 then c1 else 0)) * (alt - 2 * sg) +
        (a2 + b2 + (if z == 0 then c2 else 0)) * (alt - 3 * sg) + (b0 + b1 + b2) * z) +
      d0 * (dg - 2 * opp) + d1 * (dg - 3 * opp) + d2 * (dg - 4 * opp)

/-- The payment to an occupied row, from a forced state. -/
def occK (st : List Int) (cp : Bool) (ct b av dq opp : Nat) : Int :=
  match st with
  | [c, e] => c + e * opp
  | [c, e, ch, so, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2] =>
    c + e * opp - rebK ch so a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 cp ct b av dq opp
  | _ => 0

/-- The payments to the occupied rows for the slots chosen by the bits of `fv`. -/
def pickK (cp : Bool) (ct b av dq opp : Nat) : List (List Int) → Nat → Int
  | [], _ => 0
  | st :: sts, fv => (if fv % 2 == 1 then occK st cp ct b av dq opp else 0) +
      pickK cp ct b av dq opp sts (fv / 2)

/-- The directed sum from forced states. -/
def dirK (c0 e0 : Int) (s1 : List Int) (ss : List (List Int)) (h : Nat) (cp : Bool)
    (ct b fv dq opp : Nat) : Int :=
  force (popc h fv) fun av =>
    c0 + e0 * opp + ((b - av : Nat) : Int) * occK s1 cp ct b av dq opp +
      pickK cp ct b av dq opp ss fv

/-- The exposure flag and the size of the `i`-th slot of the link, from its signature entry
`l = key :: classes`. For type `0` an active slot of class `2` is exposed; for the other types
the key is the mask and the class is the slot. -/
def soOf (q : Nat) (l : List Nat) (i : Nat) : Nat :=
  if q == 0 then (if l.getD (i + 1) 0 == 2 then 1 else 0)
  else if exposedM q (l.headD 0) (l.getD (i + 1) 0) then 1 else 0

/-- The size of the `i`-th slot of the link. -/
def szOf (q : Nat) (l : List Nat) (i : Nat) : Nat :=
  if q == 0 then 1 else slotSize q (l.getD (i + 1) 0)

/-- The position of a key in the packed tables. -/
def bIdx (q key : Nat) : Nat := (if q == 0 then 0 else q - 1) * 64 + key

/-- The states after activating each slot of the link in turn. -/
def ssAt (T1 X1 : Nat) (fon : Bool) (q : Nat) (cp : Bool) : List (List Nat) → Nat → List (List Int)
  | [], _ => []
  | l :: ls, i => stAt T1 X1 fon (bIdx q (l.headD 0)) l.tail true cp (szOf q l i) (soOf q l i) ::
      ssAt T1 X1 fon q cp ls (i + 1)

/-- The number of incidences on the link. -/
def ctAt (q : Nat) : List (List Nat) → Nat → Nat
  | [], _ => 0
  | l :: ls, i => szOf q l i + ctAt q ls (i + 1)

/-- The item check as a function of the read signature: the report of the item is the `li`-th,
and every directed sum towards a compatible opposite report is at least the listed bound. -/
def chkSig12 (T0 T1 X0 X1 : Nat) (fon : Bool) (rows : Nat) (de : Int)
    (q h g key f bits hits sp : Nat)
    (A : List Nat) (B : List (List Nat)) : Bool :=
  force (repCode12 h g bits q sp f hits) fun code =>
  force (RIDX >>> (9 * code) % 512) fun li =>
  decide (li < NR) && (REPC >>> (15 * li) % 32768 == code) &&
  force (rowAt rows li) fun row =>
  force (ctAt q B 0) fun ct =>
  forceIL (stAt T0 X0 false (bIdx q key) A false (h == 2 && g == 1) 0 0) fun s0 =>
  forceI (s0.headD 0 + de) fun c0 =>
  forceI (s0.getD 1 0) fun e0 =>
  forceIL (stAt T1 X1 fon (bIdx q key) A true (h == 2 && g == 1) 0 0) fun s1 =>
  forceILL (ssAt T1 X1 fon q (h == 2 && g == 1) B 0) fun ss =>
    (OPP.getD (h * 3 + g) []).all fun t =>
      !compat q (sp == 1) h g t.2.2.2.2.1 (t.2.2.2.2.2.1 == 1) ||
        decide (lowF row t.2.1 ≤
          dirK c0 e0 s1 ss h (h == 2 && g == 1) ct t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
            t.2.2.2.2.2.2)

def chk1Item12 (T0 T1 X0 X1 : Nat) (fon : Bool) (rows : Nat) (de : Int) (q mask : Nat)
    (sl labs : List Nat) : Bool :=
  chkSig12 T0 T1 X0 X1 fon rows de q sl.length labs.length (keyOf q mask) (freeCnt q mask)
    (bitsVal q mask labs) (hitsK q mask) (if spareOf q sl then 1 else 0) (sl.map (clsOf q mask))
    (sl.map fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s)))

/-- The item check for the canonical type `0` items `canon0[lo], …, canon0[lo + n - 1]`. -/
def chkC (T0 T1 X0 X1 : Nat) (fon : Bool) (rows : Nat) (de : Int) (k lo n : Nat) : Bool :=
  ((canon0.drop lo).take n).all fun c => !decide (popc 8 c.1 ≤ k) ||
    chk1Item12 T0 T1 X0 X1 fon rows de 0 c.1 c.2.1 c.2.2

/-- The item check for the items of type `q` with masks `lo, …, lo + n - 1`. -/
def chkQ (T0 T1 X0 X1 : Nat) (fon : Bool) (rows : Nat) (de : Int) (k q lo n : Nat) : Bool :=
  (List.range n).all fun i => force (lo + i) fun mask =>
    !(validM q mask && decide (popc (nslots q) mask ≤ k)) ||
      (allLinks q).all fun lk => !(lk.1.all fun s => !mask.testBit s) ||
        chk1Item12 T0 T1 X0 X1 fon rows de q mask lk.1 lk.2

/-- The report `a` (row `rowA`, position `posA`, type `q`, spare flag `sp`, with `h` slots and `g`
labels) against the reports `bs` with their rows `rbs`. -/
def chk2Inner (q : Nat) (sp : Bool) (h g rowA posA : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → List Nat → Bool
  | b :: bs, rb :: rbs =>
    (!compat q sp h g b.2.2.2.2.1 (b.2.2.2.2.2.1 == 1) ||
      decide (0 ≤ lowF rowA b.2.1 + lowF rb posA)) && chk2Inner q sp h g rowA posA bs rbs
  | _, _ => true

/-- The lower bounds of two compatible reports have a nonnegative sum. -/
def chk2_12 (rows : Nat) : Bool :=
  [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)].all fun hg =>
    forceL ((OPP.getD (hg.1 * 3 + hg.2) []).map fun b => rowAt rows b.1) fun rbs =>
      (OPP.getD (hg.2 * 3 + hg.1) []).all fun a =>
        force (rowAt rows a.1) fun rowA =>
          chk2Inner a.2.2.2.2.1 (a.2.2.2.2.2.1 == 1) hg.1 hg.2 rowA a.2.1
            (OPP.getD (hg.1 * 3 + hg.2) []) rbs

/-- All rows of lower bounds in one number: row `i` in the bits from `80 * NC * i`. -/
def packRows : List Nat → Nat
  | [] => 0
  | r :: rs => r + packRows rs <<< (80 * NC)

/-- The tables read by the pair check of size `k`: scores of the sizes `k` and `k + 1`, whether
fees are used at size `k + 1`, the lower bounds, and `δ_k`. -/
def Cert12.withTabs (c : Cert12) (k : Nat)
    (f : Nat → Nat → Nat → Nat → Bool → Nat → Int → Bool) : Bool :=
  force (c.base.tab.getD k 0) fun T0 => force (c.base.tab.getD (k + 1) 0) fun T1 =>
  force (c.xt.getD k 0) fun X0 => force (c.xt.getD (k + 1) 0) fun X1 =>
  force (packRows (c.low.getD k [])) fun rows => forceI (c.base.de.getD k 0) fun de =>
    f T0 T1 X0 X1 (!decide (k + 1 < c.f0)) rows de

/-- A part of the pair check for type `0`. -/
def Cert12.partC (c : Cert12) (k lo n : Nat) : Bool :=
  c.withTabs k fun T0 T1 X0 X1 fon rows de => chkC T0 T1 X0 X1 fon rows de k lo n

/-- A part of the pair check for type `q`. -/
def Cert12.partQ (c : Cert12) (k q lo n : Nat) : Bool :=
  c.withTabs k fun T0 T1 X0 X1 fon rows de => chkQ T0 T1 X0 X1 fon rows de k q lo n

/-- The matching reports of size `k` have a nonnegative sum. -/
def Cert12.part2 (c : Cert12) (k : Nat) : Bool :=
  force (packRows (c.low.getD k [])) fun rows => chk2_12 rows

/-- Every listed report is listed among the opposite sides of the swapped shape, with its index,
position and data. -/
def oppOK : Bool :=
  (List.range NR).all fun ri =>
    force (REPC >>> (15 * ri) % 32768) fun c =>
      let hg := c / 2160
      let t := (ri, RPOS >>> (7 * ri) % 128, c / 9 % 5, c / 540 % 4, c / 90 % 6, c / 45 % 2, c % 9)
      (OPP.getD (hg % 3 * 3 + hg / 3) []).getD t.2.1 (NR, 0, 0, 0, 0, 0, 0) == t &&
        decide (t.2.1 < NC)

/-! ### Blocks, signs, deletion -/

/-- The listed images of the deletion pairings are valid. -/
def chkDel (S : Sc12) : Bool :=
  [0, 2, 3, 4, 5].all fun q => (S.mv q).all fun m =>
    !m.2.isEmpty && m.2.all fun π => pairingOK q π

/-- The parameters of a certificate. -/
def Cert12.prm (c : Cert12) : Prm := c.base.prm

/-- `resid12` of the packed scores, extracting the fields of the key once: `T`, `X` are the
tables of size `j`. -/
def residK (c : Cert12) (T X : Nat) (t k j q mask : Nat) : Int :=
  force (bIdx q (keyOf q mask)) fun bi =>
  force (T >>> (640 * bi) % 2 ^ 640) fun rt =>
  force (X >>> (1280 * bi) % 2 ^ 1280) fun rx =>
    c.base.be.getD j 0 * (freeCnt q mask : Int) - c.base.al.getD j 0 - c.base.L *
      (((c.base.n - t - k : Nat) : Int) * (fld rt 0 + c.base.de.getD j 0) + (k : Int) * fld rt 1 +
        ((extSlots q).map fun s => fld rt (2 + clsOf q mask s)).sum +
        fld rx 0 * (2 * (j : Int) - hitsM q mask) + delAt c.base.n (c.mv.getD q []) j mask +
        fld rx 1 +
        (if j < c.f0 then 0 else room q mask (j - k) *
          (fld rx 2 + 2 * fld rx 3 + 3 * fld rx 4 + fld rx 5 + 2 * fld rx 6 + 3 * fld rx 7 +
            fld rx 8 + 2 * fld rx 9 + 3 * fld rx 10 + fld rx 11 + 2 * fld rx 12 + 3 * fld rx 13)))

/-- The block check of the packed scores, with the tables of the sizes `k, …, k + 2` forced. -/
def Cert12.chkBlockK (c : Cert12) (d : BDesc) (k : Nat) : Bool :=
  forceL ((List.range 3).map fun i => c.base.tab.getD (k + i) 0) fun Ts =>
  forceL ((List.range 3).map fun i => c.xt.getD (k + i) 0) fun Xs =>
    (List.range (2 ^ d.nv)).all fun ext =>
      !extOK d ext k ||
        decide (0 ≤ blockSum (fun _ dd mask =>
          residK c (Ts.getD dd 0) (Xs.getD dd 0) d.t k (k + dd) d.ty mask) d ext)

/-- The sign check of the packed scores. -/
def Cert12.chkSignK (c : Cert12) (j : Nat) : Bool :=
  force (c.xt.getD j 0) fun X =>
  [0, 2, 3, 4, 5].all fun q => (List.range (2 ^ nslots q)).all fun mask =>
    !(validM q mask && decide (popc (nslots q) mask ≤ j)) ||
      force (X >>> (1280 * bIdx q (keyOf q mask)) % 2 ^ 1280) fun rx =>
        decide (0 ≤ fld rx 0) && decide (0 ≤ fld rx 1) && (q == 0 || fld rx 1 == 0) &&
          (List.range 12).all fun i => decide (0 ≤ fld rx (2 + i))

/-- The pair check of size `k`, in the parts that the generated modules check one by one (the
kernel keeps every intermediate term of one check in memory). -/
def Cert12.pairLevel (c : Cert12) (k : Nat) : Bool :=
  decide (c.base.n < k + 2) ||
    (c.partC k 0 64 && c.partC k 64 64 &&
      c.partQ k 2 0 16 && c.partQ k 2 16 16 && c.partQ k 2 32 16 && c.partQ k 2 48 16 &&
      c.partQ k 3 0 32 && c.partQ k 4 0 32 && c.partQ k 4 32 32 && c.partQ k 5 0 64 &&
      c.part2 k)

/-- The block check of one description at size `k`. -/
def Cert12.blockPart (c : Cert12) (k i : Nat) : Bool :=
  force (descs.getD i (descSing 0)).t fun t => decide (c.base.n < k + t) ||
    c.chkBlockK (descs.getD i (descSing 0)) k

/-- All block, dummy and sign checks of size `k`. -/
def Cert12.blockLevel (c : Cert12) (k : Nat) : Bool :=
  c.blockPart k 0 && c.blockPart k 1 && c.blockPart k 2 && c.blockPart k 3 && c.blockPart k 4 &&
    c.blockPart k 5 && c.blockPart k 6 && chkDummy c.base.scores k && c.chkSignK k

/-- The checks that do not depend on a size. -/
def Cert12.headOK (c : Cert12) : Bool :=
  decide (2 ≤ c.base.n) && c.base.headOK && chkDel c.sc

end DegreeTwo.Count12
