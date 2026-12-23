module

public import DegreeTwo.Entropy.Statement
public import DegreeTwo.Entropy.DefsAtom

@[expose] public section

/-!
# The entropy argument: global definitions

Every status, state index, transfer and charge is defined from the graph and a full assignment `x`,
not inside a star.

`Layout G` collects the choices: local numbering of the rows that receive donors, padding rows, the
twelve rows of a row.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy

variable {R : Type} [Fintype R]

/-! ## Status and state -/

/-- `x` selects `v`. -/
def Sel (x : Choice R) (v : Vertex R) : Prop := x v.1 = v.2

/-- The neighbours of `v`. -/
def nbrs (G : Graph R) (v : Vertex R) : Finset (Vertex R) := univ.filter (G.adj v)

/-- The labels of row `r` without conflict with the selections of `x` in the rows of `S`. -/
def freeOn (G : Graph R) (S : Finset R) (x : Choice R) (r : R) : Finset Label :=
  univ.filter fun a => ∀ j ∈ S, ¬ G.adj (r, a) (j, x j)

/-- The free labels of row `r`. -/
def free (G : Graph R) (x : Choice R) (r : R) : Finset Label := freeOn G univ x r

/-- 2 selected, 1 free, 0 blocked. -/
def stat (G : Graph R) (x : Choice R) (v : Vertex R) : ℕ :=
  if Sel x v then 2 else if v.2 ∈ free G x v.1 then 1 else 0

/-- The number of selected donors to `r` in the rows of `S`. -/
def hitsOn (G : Graph R) (S : Finset R) (x : Choice R) (r : R) : ℕ :=
  ((donors G r).filter fun u => u.1 ∈ S ∧ Sel x u).card

/-- The state index of a row of type `q` with `m` free labels and `u` selected donors. -/
def stateOf (q m u : ℕ) : ℕ :=
  if q = 0 then m else if u = 0 then 4 + m else if u = 1 then 8 + m else 11

/-- The state index of row `r` seen from the rows of `S`. -/
def stateOn (G : Graph R) (S : Finset R) (x : Choice R) (r : R) : ℕ :=
  stateOf (qtype G r) (freeOn G S x r).card (hitsOn G S x r)

/-- The state index of row `r`. -/
def state (G : Graph R) (x : Choice R) (r : R) : ℕ := stateOn G univ x r

/-- The number of three-edge links of a row of type 2, and 3 for type 3. -/
def role (G : Graph R) (r : R) : ℕ :=
  if qtype G r = 3 then 3 else (univ.filter fun s => NineCycle G r s).card

/-! ## Tables -/

/-- The weight of the state `k` at the rank `r`. -/
def wt (r k : ℕ) : ℕ := (WEIGHT.getD r []).getD (k - 1) 0
/-- The rank is cut off at 12, so that the entry is positive at every legal assignment. -/
def pt (r k : ℕ) : ℕ := (PAST.getD (min r 12) []).getD (k - 1) 0

/-- The entry of `TRANSFERS` at `(i, j)`: `δ`, `α`, `β` at the rank `r`; zero if there is none. -/
def tr (i j r : ℕ) : ℕ × ℕ × ℕ :=
  match TRANSFERS.find? fun e => e.1 == i && e.2.1 == j with
  | some (_, _, d, a, b) => (d.getD r 0, a.getD r 0, b.getD r 0)
  | none => (0, 0, 0)

/-! ## The choices -/

/-- Local coordinates of a reduced graph. In a row `A` of type 2 the centre is `σ A 0`, the wings
are `σ A 1`, `σ A 2`, the spare is `σ A 3`; the donor `d A j` hits the centre and the wing `j`. In
type 3 the donor `d A j`, `j = 1, 2, 3`, misses the label `j - 1`. `br A` is the bridge of a row of
role 1. -/
structure Layout (G : Graph R) where
  σ : R → Equiv.Perm Label
  d : R → ℕ → Vertex R
  br : R → Vertex R
  hub : Vertex R → Option R
  pad : Vertex R → Finset R
  T : R → Finset R

namespace Layout
variable {G : Graph R} (L : Layout G)

/-- The label `a` of row `A` in the local numbering. -/
def lab (A : R) (a : Label) : Vertex R := (A, L.σ A a)

/-- The indices of the donors to `A`. -/
def dix (_ : Layout G) (A : R) : Finset ℕ :=
  if qtype G A = 3 then {1, 2, 3} else if qtype G A = 2 then {1, 2} else ∅

/-- The roots that form a group with the row `A`: the centre or the core, and the donors. -/
def roots (A : R) : Finset (Vertex R) :=
  (if qtype G A = 3 then {L.lab A 0, L.lab A 1, L.lab A 2}
    else if qtype G A = 2 then {L.lab A 0} else ∅) ∪
    (L.dix A).image (L.d A)

/-- The rows of the star of `v` other than its own. -/
def star (v : Vertex R) : Finset R :=
  match L.hub v with
  | some A => (insert A ((L.dix A).image fun j => (L.d A j).1)).erase v.1
  | none => (nbrs G v).image Prod.fst ∪ L.pad v

/-- The wing `j` of `A` is joined to its donor by a three-edge link. -/
def Mutual (_ : Layout G) (A : R) (j : ℕ) : Prop := qtype G A = 2 ∧ j ≤ role G A

/-! ## The scheme -/

/-- The assignments that agree with `x` outside the star of `v` (its own row included) and on the
rows of `P`. -/
def fill (v : Vertex R) (P : Finset R) (x : Choice R) : Finset (Choice R) :=
  cell G ((insert v.1 (L.star v))ᶜ ∪ P) x

/-- The free alternatives in row `j`. -/
def alts (_ : Layout G) (x : Choice R) (j : R) : Finset Label := (free G x j).erase (x j)

/-- The assignment `x` with row `j` changed to `w`. -/
def sw (_ : Layout G) (x : Choice R) (j : R) (w : Label) : Choice R := Function.update x j w

/-- The sum over the switches in row `j` that change whether row `A` has one free label: `f` for
those from which `A` receives, `h` for those to which it gives. The arguments of both are the state
with one free label and the other state. -/
def flux (x : Choice R) (A j : R) (f h : ℕ → ℕ → ℝ) : ℝ :=
  ∑ w ∈ L.alts x j,
    (if (free G x A).card = 1 ∧
      (free G (L.sw x j w) A).card ≠ 1 then f (state G x A) (state G (L.sw x j w) A)
      else if (free G x A).card ≠ 1 ∧
        (free G (L.sw x j w) A).card = 1 then h (state G (L.sw x j w) A) (state G x A)
      else 0) / (L.alts x j).card

/-- The weight moved to `x` by the later rows. -/
def gain (x : Choice R) (A : R) (E : Finset R) : ℝ :=
  ∑ j ∈ L.T A \ E,
    L.flux x A j (fun i k => (tr i k E.card).1 / UNIT) (fun i k => -((tr i k E.card).1 / UNIT))

/-- The linear terms for these transfers. -/
def tax (x : Choice R) (A : R) (E : Finset R) : ℝ :=
  ∑ j ∈ L.T A \ E,
    L.flux x A j (fun i k => (tr i k E.card).2.1 / UNIT) (fun i k => -((tr i k E.card).2.2 / UNIT))

/-- The weight at the rank of `E`, in the state seen from all rows. -/
def g (_ : Layout G) (A : R) (E : Finset R) (x : Choice R) : ℝ := wt E.card (state G x A) / UNIT

/-- The past weight at the rank of `E`, in the state seen from the rows of `E`. -/
def c (_ : Layout G) (A : R) (E : Finset R) (x : Choice R) : ℝ := pt E.card (stateOn G E x A) / UNIT

/-- The weight of the selected label before the transfers. -/
def rho0 (A : R) (E : Finset R) (x : Choice R) : ℝ :=
  (∑ y ∈ L.fill (A, x A) (E ∩ L.star (A, x A)) x, L.g A E y) /
    ((L.fill (A, x A) (E ∩ L.star (A, x A)) x).filter fun y => y A = x A).card

/-- The weight of the selected label; the value 1 is used only where it is irrelevant. -/
def rho (A : R) (E : Finset R) (x : Choice R) : ℝ :=
  if 0 < L.rho0 A E x + L.gain x A E then L.rho0 A E x + L.gain x A E else 1

/-! ## The integer terms at a root -/

/-- The labels `w` without conflict with the selections outside the star of `v`. -/
def Alive (v : Vertex R) (x : Choice R) (w : Vertex R) : Prop :=
  w.2 ∈ freeOn G (insert v.1 (L.star v))ᶜ x w.1

/-- The number of neighbours of `w` in the residual star of `v`. -/
def rdeg (v : Vertex R) (x : Choice R) (w : Vertex R) : ℕ :=
  ((nbrs G w).filter fun y => y.1 ∈ insert v.1 (L.star v) ∧ L.Alive v x y).card

/-- The transfers through row `j`, in sixths, packed in base 64 by the other state. -/
def massOf (x : Choice R) (A j : R) : ℕ :=
  ∑ w ∈ L.alts x j, if ((free G x A).card = 1 ↔ (free G (L.sw x j w) A).card = 1) then 0
    else 6 / (L.alts x j).card * 64 ^ state G (L.sw x j w) A

/-- The rows of the star with a transfer. -/
def moversOf (v : Vertex R) (x : Choice R) : ℕ :=
  ((L.star v).filter fun j => L.massOf x v.1 j ≠ 0).card

/-- The bound on the number of exterior rows with a transfer at the selected root `v`. -/
def expoOf (v : Vertex R) (x : Choice R) : ℕ :=
  let F := (free G x v.1).erase v.2
  match (free G x v.1).card with
  | 1 => min (4 - (univ.filter fun a => L.Alive v x (v.1, a)).card)
    (maxGet (state G x v.1) - L.moversOf v x)
  | 2 => 2 - ∑ a ∈ F, L.rdeg v x (v.1, a)
  | 3 => if state G x v.1 = 7 ∧ L.moversOf v x = 0 ∧ ∀ a ∈ F, L.rdeg v x (v.1, a) < 2 then 1 else 0
  | _ => 0

/-- The packed conditioning cell. -/
def cellOf (v : Vertex R) (P : Finset R) (x : Choice R) : ℕ :=
  ∑ y ∈ L.fill v P x, (256 ^ (state G y v.1 - 1) + if Sel y v then 256 ^ 11 else 0)

/-- The atoms at the selected root `v`. -/
def atomSum (v : Vertex R) (x : Choice R) : ℤ :=
  ∑ P ∈ (L.star v).powerset, ∑ l ∈ range (L.expoOf v x + 1),
    ((L.expoOf v x).choose l : ℤ) * atomVal TERMS ((L.star v).card + 1 + L.expoOf v x)
      (P.card + L.expoOf v x - l)
      (L.cellOf v P x) (state G x v.1) (∑ j ∈ L.star v \ P, L.massOf x v.1 j) l

/-- The restored terms at the blocked root `v`. -/
def moveSum (v : Vertex R) (x : Choice R) : ℤ :=
  if (free G x v.1).card = 1 ∧ ¬ Sel x v then
    ∑ j ∈ univ.erase v.1, ∑ w ∈ L.alts x j,
      if v.2 ∈ free G (L.sw x j w) v.1 then
        pMove (state G x v.1) (state G (L.sw x j w) v.1) /
          (((L.alts x j).card * (free G (L.sw x j w) v.1 \ free G x v.1).card : ℕ) : ℤ)
      else 0
  else 0

/-! ## Charges at a root, in price units, subtracted -/

/-- `tot`, `f`, `b`, `don`. -/
def baseCh (_ : Layout G) (x : Choice R) (v : Vertex R) : ℤ :=
  base (decide (qtype G v.1 ≠ 0)) (free G x v.1).card (stat G x v)

/-- The charge at a label with two selected neighbours. -/
def twiceCh (_ : Layout G) (x : Choice R) (v : Vertex R) : ℤ :=
  if ((nbrs G v).filter (Sel x)).card = 2 then
    pTwice ((free G x v.1).card + if qtype G v.1 = 0 then 0 else 4)
  else 0

/-- The code of the endpoint `v` of a contact with row `j`; `none` is a missing endpoint in row
`r`. -/
def code (_ : Layout G) (x : Choice R) (r j : R) (v : Option Label) : ℕ :=
  let S := freeOn G ({r, j} : Finset R)ᶜ x r
  ((free G x r).card * 3 + (v.elim 0 fun a => stat G x (r, a))) * 10 + 2 * S.card +
    v.elim 0 fun a => if a ∈ S then 1 else 0

/-- `v` lies in a conflict triangle. -/
def InTri (_ : Layout G) (v : Vertex R) : Prop := ∃ a b, G.adj v a ∧ G.adj v b ∧ G.adj a b

/-- The edges between the core of a row of type 3 and its donors carry no charge. -/
def Quiet (v : Vertex R) : Prop := ∃ A, L.hub v = some A ∧ qtype G A = 3

/-- The charges for the contacts of `v`. -/
def edgeCh (x : Choice R) (v : Vertex R) : ℤ :=
  if L.Quiet v then 0 else
    ∑ w ∈ nbrs G v, edge (if L.InTri v then 1 else 0) (L.code x v.1 w.1 (some v.2))
      (L.code x w.1 v.1 (some w.2))

/-- The charge for the missing contacts; `pad` is empty for the roots in a hub. -/
def dummyCh (x : Choice R) (v : Vertex R) : ℤ :=
  ∑ j ∈ L.pad v, edge 0 (L.code x v.1 j (some v.2)) (L.code x j v.1 none)

/-- The report of row `i` in a triangle with the rows `S`. -/
def reportOf (_ : Layout G) (x : Choice R) (S : Finset R) (i : R) : ℕ :=
  ∑ a ∈ freeOn G Sᶜ x i,
    match ((nbrs G (i, a)).filter fun y => y.1 ∈ S ∧ y.2 ∈ freeOn G Sᶜ x y.1).card with
    | 0 => 1 | 1 => 9 | _ => 65

/-- The charge of a triangle, as a sum over its two other corners. -/
def triCh (x : Choice R) (v : Vertex R) : ℤ :=
  if L.InTri v then
    let S := insert v.1 ((nbrs G v).image Prod.fst)
    let z := sort3sum S (L.reportOf x S)
    3 * pTri z (L.reportOf x S v.1) - ∑ i ∈ S, pTri z (L.reportOf x S i)
  else 0
where
  /-- Three reports in increasing order, packed in base 1024. -/
  sort3sum (S : Finset R) (f : R → ℕ) : ℕ :=
    ((S.val.map f).sort (· ≤ ·)).foldl (fun a b => a * 1024 + b) 0

/-- The spare. -/
def extraAt (x : Choice R) (A : R) : ℤ :=
  pExtra (role G A) (free G x A).card (stat G x (L.lab A 3)) (min 2 (hitsOn G univ x A))

/-- The nonmutual wing `j` (1 or 2) of `A`. -/
def wingAt (x : Choice R) (A : R) (j : ℕ) (a : Label) : ℤ :=
  pWing (role G A) (free G x A).card (stat G x (L.lab A a)) (stat G x (L.lab A 0))
    (free G x (L.d A j).1).card
    (stat G x (L.d A j)) (if Sel x (L.d A (3 - j)) then 1 else 0)

/-- The mutual wing `j` of `A` against its donor. -/
def mutAt (x : Choice R) (A : R) (j : ℕ) (a : Label) : ℤ :=
  pMut (role G A) (free G x (L.d A j).1).card (stat G x (L.d A j)) -
    pMut (role G A) (free G x A).card (stat G x (L.lab A a))

/-- The two wings with their indices. -/
def wings : Finset (ℕ × Label) := {(1, 1), (2, 2)}

/-- The bits of the separate nine-cycle at a row `A` of role 1. -/
def cycMask (x : Choice R) (A : R) : ℕ :=
  let B := (L.d A 1).1
  let on := fun v => if Sel x v then 1 else 0
  on (L.d A 2) + 2 * on (L.br A) + 4 * on (L.d B 2) +
    8 * (if stat G x (L.lab A 3) = 0 then 1 else 0) +
      16 * (if stat G x (L.lab B 3) = 0 then 1 else 0)

/-- The deletion mask of a row with donors. -/
def feeMask (x : Choice R) (A : R) : ℕ :=
  let bl := if stat G x (L.lab A 3) = 0 then 1 else 0
  if qtype G A = 3 then 2 ^ hitsOn G univ x A - 1 + 8 * bl
  else
    let on := fun j => if Sel x (L.d A j) then 1 else 0
    let hit := fun (j : ℕ) (a : Label) => if ∃ y ∈ nbrs G (L.lab A a), y ≠ L.d A j ∧
      Sel x y then 1 else 0
    on 1 + 2 * on 2 + 4 * hit 1 1 + 8 * hit 2 2 + 16 * bl

/-- The charges between a donor `w` in the type 0 row of `v` and that row. -/
def ownCh (_ : Layout G) (x : Choice R) (v : Vertex R) : ℤ :=
  if qtype G v.1 = 0 then
    ∑ a ∈ univ.filter (fun a => ∃ A, (v.1, a) ∈ donors G A),
      if a = v.2 then -(3 * pOnly (free G x v.1).card (stat G x v))
      else donorCh (free G x v.1).card (stat G x v) (stat G x (v.1, a))
  else 0

/-- The charges that cancel against a hub. -/
def linkCh (x : Choice R) (v : Vertex R) : ℤ :=
  (if qtype G v.1 ≠ 0 ∧ v = L.lab v.1 3 then L.extraAt x v.1 else 0) +
  (∑ p ∈ wings, if qtype G v.1 = 2 ∧ ¬ L.Mutual v.1 p.1 ∧
    v = L.lab v.1 p.2 then L.wingAt x v.1 p.1 p.2 else 0) +
  ∑ A ∈ univ.filter (fun A => qtype G A = 2 ∧ role G A = 1 ∧ L.br A = v), pCyc (L.cycMask x A)

/-- All charges at the root `v` that cancel or belong to a row, without the fees. -/
def rootCh (x : Choice R) (v : Vertex R) : ℤ :=
  L.baseCh x v + L.twiceCh x v + L.edgeCh x v + L.dummyCh x v + L.triCh x v +
    L.ownCh x v + L.linkCh x v

/-- The fee of the two-row deletion, charged at the bridge. -/
def cycFee (x : Choice R) (A : R) : ℤ := pCycCost (L.cycMask x A) - pCyc (L.cycMask x A)

/-- The charge of the hub `A` without its fee. The terms `mutAt` cancel over the two ends of a
mutual pair. -/
def hubCh (x : Choice R) (A : R) : ℤ :=
  pRow ((free G x A).card + 4) (hitsOn G univ x A) - pTot (free G x A).card - L.extraAt x A +
  (if qtype G A = 2 then ∑ p ∈ wings, if L.Mutual A p.1 then L.mutAt x A p.1 p.2 else -L.wingAt x A
    p.1 p.2 else 0) -
  (if qtype G A = 2 ∧ role G A = 1 then pCyc (L.cycMask x A) else 0)

/-- The fee of the deletion of the row `A`. -/
def fee (x : Choice R) (A : R) : ℤ := pFee (role G A) (L.feeMask x A)

/-! ## Scores -/

/-- The score of a root: atoms and restored terms minus charges, with the fee of the two-row
deletion at a bridge. -/
def score (x : Choice R) (v : Vertex R) : ℤ :=
  (if Sel x v then L.atomSum v x else 0) + L.moveSum v x -
    RR * (L.rootCh x v + ∑ A ∈ univ.filter (fun A => qtype G A = 2 ∧ role G A = 1 ∧ L.br A = v),
      L.cycFee x A)

/-- The score of the group of the hub `A`. -/
def hubScore (x : Choice R) (A : R) : ℤ :=
  ∑ v ∈ L.roots A, L.score x v - RR * (L.hubCh x A + L.fee x A)

/-- What is left of the charges at the row `A`. -/
def rowBias (_ : Layout G) (x : Choice R) (A : R) : ℤ :=
  let m := (free G x A).card
  let t : ℤ := ((univ.filter fun a => ((nbrs G (A, a)).filter (Sel x)).card = 2).card : ℤ)
  if qtype G A = 0 then pTot m + t * pTwice m + ((4 - m) * pDon m 0 + (m - 1) * pDon m 1 + pDon m 2)
  else pRow (m + 4) (hitsOn G univ x A) + t * pTwice (m + 4)

end Layout
end DegreeTwo.Entropy
